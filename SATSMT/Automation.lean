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

-- **TO DO:** prove `∀ b : Bool, (b || !b) = true`.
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

-- **TO DO:** prove `∀ x y : Nat, 2 * x = 2 * y → x = y`.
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

/-! Resolution soundness again. Plain `cases l <;> grind` FAILS here, because `grind` does not
unfold our definitions by itself. Try it and read the failure message: asserted facts,
equivalence classes and E-matching patterns. That is the state of an SMT solver. -/

theorem resolution_sound (a : Assignment) (l : Lit) (C D : Clause)
    (h1 : Clause.eval a (l :: C) = true) (h2 : Clause.eval a (l.negate :: D) = true) :
    Clause.eval a (C ++ D) = true := by
  cases l <;> grind [Clause.eval, Lit.eval, Lit.negate]

-- **TO DO:** prove with `grind` that `f (f x) = x` when `f x = x`.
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

-- **TO DO:** prove `(x ^^^ y) ^^^ y = x` for `x y : BitVec 8`.
/- Solution:
example (x y : BitVec 8) : (x ^^^ y) ^^^ y = x := by bv_decide
-/

/-! Next: `CertificateDemo.lean` opens up the certificate. -/

end SATSMT.Automation
