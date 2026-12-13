import SATSMT.Basic

/-! # Facts used in Session 2, with their proofs

Session 2 *states* these facts and uses them, without proving them, in the style of
GlimpseOfLean. Their proofs are here for the curious. They use a few tools that Session 2 does
not teach (`omega`, `simp only ... at *`, `cases` on a Boolean expression); Session 3 covers
some of them.

On live.lean-lang.org, the browser version of Session 2 already contains this file. -/

namespace SATSMT

/-- Doubling every list in `xs`, as `allBits` does, doubles the length. -/
theorem length_double (xs : List (List Bool)) :
    (xs.flatMap fun bs => [false :: bs, true :: bs]).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp
    omega   -- linear arithmetic: `1 + 1 + 2 * k = 2 * (k + 1)`

/-- "or" of two CNFs: join every clause of `φ` with every clause of `ψ`. -/
def cnfOr (φ ψ : CNF) : CNF := φ.flatMap fun c => ψ.map fun d => c ++ d

private theorem evalCNF_append (a : Assignment) (φ ψ : CNF) :
    evalCNF a (φ ++ ψ) = (evalCNF a φ && evalCNF a ψ) := by
  induction φ with
  | nil => simp [evalCNF]
  | cons c φ ih => simp [evalCNF, ih, Bool.and_assoc]

private theorem evalClause_append (a : Assignment) (c d : Clause) :
    evalClause a (c ++ d) = (evalClause a c || evalClause a d) := by
  induction c with
  | nil => simp [evalClause]
  | cons l c ih => simp [evalClause, ih, Bool.or_assoc]

/-- Putting the clause `c` in front of every clause of `ψ` gives "`c` or `ψ`". -/
theorem eval_map_append (a : Assignment) (c : Clause) (ψ : CNF) :
    evalCNF a (ψ.map fun d => c ++ d) = (evalClause a c || evalCNF a ψ) := by
  induction ψ with
  | nil => simp [evalCNF]
  | cons d ψ ih =>
    simp only [List.map_cons, evalCNF]
    rw [ih, evalClause_append]
    cases evalClause a c <;> simp

/-- `cnfOr` really computes "or". -/
theorem eval_or (a : Assignment) (φ ψ : CNF) :
    evalCNF a (cnfOr φ ψ) = (evalCNF a φ || evalCNF a ψ) := by
  induction φ with
  | nil => simp [cnfOr, evalCNF]
  | cons c φ ih =>
    simp only [cnfOr, List.flatMap_cons] at *
    rw [evalCNF_append, ih, eval_map_append]
    simp only [evalCNF]
    cases evalClause a c <;> cases evalCNF a φ <;> cases evalCNF a ψ <;> rfl

end SATSMT
