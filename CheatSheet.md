# Lean cheat sheet

## Syntax

| Write | Meaning |
|---|---|
| `def f (x : Nat) : Nat := x + 1` | define a function |
| `inductive T \| a \| b` | define a type by listing its constructors |
| `match x with \| .a => … \| .b => …` | case analysis in a program |
| `fun x => …` | function without a name |
| `#eval e` | run a program |
| `#check e` | show the type |
| `theorem name : P := …` / `example : P := …` | named / unnamed proof |
| `by` | start writing tactics |
| `sorry` | hole, to be filled later |

## Tactics

Session 1: `rfl`, `cases`, `simp`, `<;>`, `decide`. Session 2: the rest.

| Tactic | Example |
|---|---|
| `rfl` | `CNF.eval (fun _ => true) [[.pos 0]] = true` |
| `simp [defs]` | `simp [negate]` unfolds and simplifies |
| `decide` | `solve pigeonhole32 6 = none` (runs the solver) |
| `cases p` | one goal for `sanchi`, one for `jhutho` |
| `t <;> s` | `cases p <;> simp [negate]` |
| `intro x` | assume an assignment, or the left side of `→` |
| `exact e` | `exact ⟨a, h⟩` |
| `unfold f` | `unfold Satisfiable` |
| `⟨a, h⟩` / `exists a` | give a satisfying assignment for `Satisfiable φ` |
| `obtain ⟨a, h⟩ := h'` | take the satisfying assignment out of `h' : Satisfiable φ`; also splits an "and" |
| `·` | focus on one goal after a split |
| `rcases h with h \| h` | split "literal true or rest of clause true" |
| `rintro ⟨a, h⟩` | `intro` and `obtain` together |
| `induction φ` | prove a fact for every list of clauses, or every formula tree |
| `rw [eq]` | `rw [eval_append] at h` |
| `simp at h` | simplify a hypothesis |
| `simp?` | show which facts `simp` used |
| `simp only [..]` | simplify with just these facts |

## Automation (Session 3)

| Tactic | What it does |
|---|---|
| `decide` | runs a decision procedure (brute force) |
| `omega` | linear arithmetic over `Nat` and `Int` |
| `grind` | congruence closure, E-matching, case splits |
| `bv_decide` | bit-blasts to SAT and checks the certificate |
| `bv_decide?` | same, and suggests a replayable proof |
| `bv_check "f.lrat"` | checks a saved certificate, no solver |

## Coming from Mathlib

| Mathlib | Core Lean |
|---|---|
| `lemma` | `theorem` |
| `use x` | `exists x` or `exact ⟨x, _⟩` |
| `ℕ` | `Nat` |
| `ℝ` | not in core |
| `ring`, `linarith` | `omega`, `grind` |
| `tauto` | `grind`, `decide` |
