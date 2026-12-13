import Std.Tactic.BVDecide
import SATSMT.Basic

/-! # Session 3, part 1: Decision procedures inside Lean

Session 2 proofs were written by hand. These tactics search for them. Each one produces a
proof that Lean checks, so a bug in the search cannot prove a false statement.

Each takes a goal of a particular *shape*. Knowing the shape tells you which to reach for:

| Goal is about | Tactic |
|---|---|
| a finite yes/no question | `decide` |
| `+`, `<`, `≤` on `Nat` or `Int` | `omega` |
| equalities between function applications, plus case splits | `grind` |
| fixed-width machine integers (`BitVec`) | `bv_decide` |

The exercises here are written as comments. Type your `example` underneath. -/

namespace SATSMT.Automation

open SATSMT

/-! ## `decide`: brute force as a tactic

Session 1's solver tried every case. `decide` does the same for decidable statements.

    ⊢ (true && !true) = false        -- `decide` computes both sides and closes the goal

It also handles `∀ b : Bool, ...`, by trying both values. -/

example : (true && !true) = false := by
  decide

-- **Exercise:** prove `∀ b : Bool, (b || !b) = true`.
/- Solution:
example : ∀ b : Bool, (b || !b) = true := by decide
-/

/-! ## `omega`: linear arithmetic

A theory solver for linear integer arithmetic, a core SMT theory.

### Syntax: `∀`

`∀ x y : Nat, x < y → x + 1 ≤ y` reads "for all naturals `x` and `y`, if `x < y` then
`x + 1 ≤ y`". `omega` introduces the variables and the assumption by itself.

It does *not* handle products of two variables, such as `x * y`. -/

example : ∀ x y : Nat, x < y → x + 1 ≤ y := by
  omega

-- **Exercise:** prove `∀ x y : Nat, 2 * x = 2 * y → x = y`.
/- Solution:
example : ∀ x y : Nat, 2 * x = 2 * y → x = y := by omega
-/

/-! ## `grind`: SMT-style reasoning

`grind` combines congruence closure (from `x = y` conclude `f x = f y`), pattern-based
instantiation of lemmas (E-matching), case splits and arithmetic.

    h : x = y
    h2 : f x > 3
    ⊢ f y + 1 > 4        -- `f` is unknown, but `f x` and `f y` must be equal -/

example (x y : Nat) (f : Nat → Nat) (h : x = y) (h2 : f x > 3) : f y + 1 > 4 := by
  grind

-- **Exercise:** prove with `grind` that `f (f x) = x` when `f x = x`.
/- Solution:
example (x : Nat) (f : Nat → Nat) (h : f x = x) : f (f x) = x := by grind
-/

/-! ### Telling `grind` about our definitions

Recollect `clause_append` from Session 2: `++` on clauses means "or". Assume that we want to
prove it with `grind`. -/

theorem clause_append_try (a : Assignment) (c d : Clause) :
    evalClause a (c ++ d) = (evalClause a c || evalClause a d) := by
  induction c with
  | nil => sorry
  | cons l c ih => sorry

/-! **Experiment:** replace both `sorry`s with `grind`, and read the failure message. `grind`
does not unfold `evalClause`: it is our definition, and `grind` does not know it.

We could list the definitions every time, as in `grind [evalClause]`. Or we declare them once,
and every later `grind` in this file may use them:

    attribute [local grind] evalLit flipLit evalClause

`local` means: in this file only. You can also write `@[grind]` in front of a `def`. -/

attribute [local grind] evalLit flipLit evalClause

/-! Now plain `grind` closes both cases. The same works for a theorem: `@[grind =]` in front of
it means "whenever you see the left side, you may replace it by the right side". -/

@[grind =] theorem clause_append (a : Assignment) (c d : Clause) :
    evalClause a (c ++ d) = (evalClause a c || evalClause a d) := by
  induction c with
  | nil => grind
  | cons l c ih => grind

/-! Now `grind` uses `clause_append` by itself, with no hints, even twice in a row: -/

example (a : Assignment) (c d e : Clause) :
    evalClause a (c ++ d ++ e) = (evalClause a c || evalClause a d || evalClause a e) := by
  grind

/-! **Experiment:** delete `@[grind =]` in front of `clause_append`. What happens to the
example above? Put it back.

What `grind` still does not do: induction, and splitting on a value it has no reason to look
at. `evalLit a (flipLit l) = !evalLit a l` needs `cases l <;> grind`, not plain `grind`. Those
choices stay with you.

**Exercise:** declare `evalCNF` for `grind`, then prove that `++` on CNFs means "and", by
induction with `grind` in each case. -/

theorem cnf_append (a : Assignment) (φ ψ : CNF) :
    evalCNF a (φ ++ ψ) = (evalCNF a φ && evalCNF a ψ) := by
  sorry

/- Solution: put `attribute [local grind] evalCNF` above the theorem, then
  induction φ with
  | nil => grind
  | cons c φ ih => grind
-/

/-! ## `bv_decide`: bit-blasting to SAT

`BitVec 8` is the type of 8-bit words. `^^^` is bitwise xor, `&&&` is bitwise and.

The goal is negated and turned into CNF, one variable per bit. A SAT solver shows that the CNF
is UNSAT, and Lean checks the solver's certificate. If the CNF is satisfiable instead, you get
the satisfying values as a counterexample. -/

example (x y : BitVec 8) : x + y = y + x := by
  bv_decide

-- **Exercise:** prove `(x ^^^ y) ^^^ y = x` for `x y : BitVec 8`.
/- Solution:
example (x y : BitVec 8) : (x ^^^ y) ^^^ y = x := by bv_decide
-/

/-! Next: `CertificateDemo.lean` opens up the certificate. -/

/-! ## Optional: resolution, by hand

For practice with Session 2 tools, if you have time. From the clauses `l ∨ C` and `¬l ∨ D`,
conclude `C ∨ D`. Each line of an UNSAT certificate is checked by unit propagation, which is a
chain of such steps.

It uses `clause_append` from the `grind` section above. `flip_eval` says that flipping a
literal flips its value. -/

theorem flip_eval (a : Assignment) (l : Lit) : evalLit a (flipLit l) = !evalLit a l := by
  cases l <;> simp [evalLit, flipLit]

/-! **Exercise:** prove `resolution_sound`. On paper: if `l` is true, then `¬l` is false, so
`D` is true. If `l` is false, then `C` is true. Either way `C ∨ D` is true.

Hints: start with `rw [clause_append]` and `simp [evalClause, flip_eval] at h1 h2`, then look
at `h1` and `h2`. To split an "or" into two cases, write `obtain hl | hC := h1`, and start
each case with `·`. -/

theorem resolution_sound (a : Assignment) (l : Lit) (C D : Clause)
    (h1 : evalClause a (l :: C) = true) (h2 : evalClause a (flipLit l :: D) = true) :
    evalClause a (C ++ D) = true := by
  sorry

/- Solution:
  rw [clause_append]
  simp [evalClause, flip_eval] at h1 h2   -- turns `||` into `∨`
  obtain hl | hC := h1
  · obtain hnl | hD := h2
    · rw [hl] at hnl      -- `l` is true and `¬l` is true: impossible
      simp at hnl
    · simp [hD]           -- `D` is true
  · simp [hC]             -- `C` is true

Making it shorter: split on the value of `l`, and let `simp_all` finish both cases.
  cases hl : evalLit a l <;> simp_all [evalClause, flip_eval, clause_append]
-/

end SATSMT.Automation
