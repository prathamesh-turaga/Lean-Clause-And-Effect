import Lean
import SATSMT.Basic

/-! # Session 3, part 3: Writing your own tactics

A tactic is a program that writes proofs. Three levels, from simple to powerful. -/

namespace SATSMT.Tactics

open SATSMT

attribute [local simp] evalLit evalClause evalCNF

/-! ## Level 1: `macro`, a name for a sequence of tactics

    macro "sat_simp" : tactic => `(tactic| simp [...] at *)

Read it as: "whenever the tactic `sat_simp` is written, replace it by this other tactic". The
part in backticks, `` `(tactic| ...) ``, is **quoted syntax**: a piece of Lean code treated as
data. -/

macro "sat_simp" : tactic => `(tactic| simp [evalLit, evalClause, evalCNF] at *)

example : ¬ Satisfiable [[]] := by
  intro h
  obtain ⟨a, h⟩ := h
  sat_simp

/-! ## Level 2: `macro_rules`, a portfolio of strategies

`syntax "sat_auto" : tactic` declares the new word without giving it a meaning. Each
`macro_rules` line then adds a meaning. Later rules are tried first, and Lean moves on when one
fails. Solver portfolios work in a similar way.

In `(sat_simp; done)`, the `;` runs tactics in sequence, and `done` fails if any goal is left,
which makes Lean try the next strategy. -/

syntax "sat_auto" : tactic
macro_rules | `(tactic| sat_auto) => `(tactic| decide)
macro_rules | `(tactic| sat_auto) => `(tactic| (sat_simp; done))
macro_rules | `(tactic| sat_auto) => `(tactic| grind)

example : ¬ Satisfiable [[]] := by
  intro h
  obtain ⟨a, h⟩ := h
  sat_auto

example : (true && false) = false := by
  sat_auto

-- **Exercise:** write `macro "my_crush" : tactic` that tries `decide`, then `simp_all`,
-- then `grind`, with `first | _ | _ | _`.
/- Solution:
macro "my_crush" : tactic => `(tactic| first | decide | simp_all | grind)
-/

/-! ## Level 3: `elab`, a tactic that looks at the goal (demo only)

A macro only rewrites text. An `elab` tactic is a program that can *read* the goal.

A satisfying assignment is a certificate: give the bits, and the tactic builds the assignment,
then `decide` checks it. Line by line:

* `getMainGoal` fetches the current goal, and `getType` its statement.
* `whnf` unfolds definitions until the outermost symbol shows, here `∃`.
* `isAppOfArity ``Exists 2` checks that the goal really is an "exists".
* `throwError` stops with a message of our own.
* `evalTactic` runs a tactic that we built as quoted syntax; `$bs` splices in the argument. -/

open Lean Elab Tactic Meta in
elab "witness_from" bs:term : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← whnf (← goal.getType)          -- unfolds `Satisfiable` to `∃ a, ...`
  unless t.isAppOfArity ``Exists 2 do
    throwError "witness_from: goal is not `Satisfiable φ`, got{indentExpr t}"
  evalTactic (← `(tactic| exact ⟨fun i => ($bs : List Bool).getD i false, by decide⟩))

example : Satisfiable [[.pos 0, .pos 1], [.neg 0]] := by
  witness_from [false, true]

/-! **Experiment:** uncomment the example below, which uses `witness_from` on the wrong kind of
goal. Which line of the tactic produces the error message you see? Comment it out again
afterwards. -/
-- example : 1 = 1 := by
--   witness_from [true]

end SATSMT.Tactics
