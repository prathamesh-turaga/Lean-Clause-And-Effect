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
| `∀ x, P x` / `∃ x, P x` | for all / there exists (type `\forall`, `\exists`) |
| `P → Q` | if `P` then `Q` (type `\to`) |

## Tactics

| Session | Tactic | Example |
|---|---|---|
| 1 | `rfl` | `evalCNF (fun _ => true) [[.pos 0]] = true`: both sides compute to the same thing |
| 1 | `decide` | `solve chain3 3 = none` (runs the solver) |
| 1 | `cases p` | one goal for `sachcha`, one for `jhutha` |
| 1 | `simp [defs]` | `simp [negate]` unfolds and simplifies |
| 1 | `t <;> s` | `cases p <;> simp [negate]`: run `s` on every goal `t` made |
| 2 | `unfold f` | `unfold Satisfiable` |
| 2 | `exact e` | `exact ⟨a, h⟩` |
| 2 | `⟨a, h⟩` | give a satisfying assignment `a` and the proof `h` that it works |
| 2 | `intro h` | assume the left side of `→`, or take an arbitrary `x` for `∀ x` |
| 2 | `obtain ⟨a, h⟩ := h'` | take the witness out of `h' : Satisfiable φ`; also splits an "and" |
| 2 | `induction φ with …` | prove a fact for every list of clauses, or every formula tree |
| 2 | `rw [eq]` / `rw [← eq]` | rewrite with `eq`, left to right / right to left |
| 2 | `rw [eq] at h`, `simp … at h` | the same, in the hypothesis `h` |
| 2 | `have h : P := …` | prove an intermediate fact, then use it (forwards) |
| 2 | `apply e` | work backwards: with `e : P → Q` and goal `Q`, the goal becomes `P` |
| 3 | `obtain h₁ \| h₂ := h` | split an "or" into two cases (optional exercise) |
| 3 | `·` | start the proof of one case |

## Automation (Session 3)

| Tactic | What it does |
|---|---|
| `decide` | tries every case (brute force) |
| `omega` | linear arithmetic over `Nat` and `Int` |
| `grind` | SMT-style reasoning: congruence closure, E-matching, case splits, arithmetic |
| `simp_all` | simplifies the goal and every hypothesis with each other |
| `attribute [local grind] f g` | lets `grind` unfold your definitions `f` and `g`, in this file |
| `@[grind =] theorem …` | lets `grind` rewrite with this equation by itself |
| `bv_decide` | bit-blasts a `BitVec` goal to SAT; Lean checks the solver's certificate |
| `bv_decide?` | the same, and saves the certificate |
| `bv_check "f.lrat"` | checks a saved certificate, with no solver |

## Your own tactics (Session 3)

| Write | Meaning |
|---|---|
| `macro "name" : tactic => `(tactic\| …)` | a new name for a sequence of tactics |
| `syntax "name" : tactic` then `macro_rules` | several strategies; the newest is tried first |
| `first \| t₁ \| t₂` | try `t₁`; if it fails, try `t₂` |
| `elab "name" : tactic => do …` | a tactic that can read the goal |

## Coming from Mathlib

| Mathlib | Core Lean |
|---|---|
| `lemma` | `theorem` |
| `use x` | `exact ⟨x, _⟩` |
| `ℕ` | `Nat` |
| `ℝ` | not in core |
| `ring`, `linarith` | `omega`, `grind` |
| `tauto` | `grind`, `decide` |
