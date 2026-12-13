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

Recollect `clause_append` from Session 2: `++` on clauses means "or". It is proved again here,
because this file does not import the Session 2 file. `flip_eval` says that flipping a literal
flips its value. -/

theorem clause_append (a : Assignment) (c d : Clause) :
    evalClause a (c ++ d) = (evalClause a c || evalClause a d) := by
  induction c with
  | nil => simp [evalClause]
  | cons l c ih => simp [evalClause, ih, Bool.or_assoc]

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
