/- Browser version for live.lean-lang.org, made by tools/web.py. Do not edit by hand. -/

-- Shared definitions (SATSMT/Basic.lean)
namespace SATSMT

abbrev Assignment := Nat → Bool

inductive Formula where
  | var (n : Nat)
  | not (f : Formula)
  | and (f g : Formula)
  | or (f g : Formula)
  deriving Repr, DecidableEq

def Formula.eval (a : Assignment) : Formula → Bool
  | .var n => a n
  | .not f => !(f.eval a)
  | .and f g => f.eval a && g.eval a
  | .or f g => f.eval a || g.eval a

def Formula.size : Formula → Nat
  | .var _ => 1
  | .not f => f.size + 1
  | .and f g => f.size + g.size + 1
  | .or f g => f.size + g.size + 1

inductive Lit where
  | pos (n : Nat)
  | neg (n : Nat)
  deriving Repr, DecidableEq

abbrev Clause := List Lit
abbrev CNF := List Clause

def evalLit (a : Assignment) : Lit → Bool
  | .pos n => a n
  | .neg n => !(a n)

/-- The opposite literal: `xₙ` becomes `¬xₙ` and back. -/
def flipLit : Lit → Lit
  | .pos n => .neg n
  | .neg n => .pos n

def evalClause (a : Assignment) : Clause → Bool
  | [] => false
  | l :: c => evalLit a l || evalClause a c

def evalCNF (a : Assignment) : CNF → Bool
  | [] => true
  | c :: φ => evalClause a c && evalCNF a φ

def Satisfiable (φ : CNF) : Prop := ∃ a, evalCNF a φ = true

def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (allBits n).flatMap fun bs => [false :: bs, true :: bs]

def toAssign (bs : List Bool) : Assignment := fun i => bs.getD i false

def solve (φ : CNF) (n : Nat) : Option (List Bool) :=
  (allBits n).find? fun bs => evalCNF (toAssign bs) φ

end SATSMT

-- Facts used in Session 2 (SATSMT/S2Facts.lean)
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


/-! # Session 2: Prove your programs correct

In Session 1 we wrote programs (evaluators, a solver) and checked them on a few inputs with
`#eval`, or by splitting into a few cases. Today we prove facts about them for **every**
input: every number of variables, every CNF, every formula.

## Plan for today

0. A quick recap of CNFs and the solver from Session 1.             (5 min)
1. A satisfying assignment proves that a CNF is satisfiable.          (2.0)
2. Our solver tries exactly `2ⁿ` assignments, for every `n`.            (2.1, induction on numbers)
3. Counting literals adds up, for every pair of CNFs.                  (2.1, induction on lists)
4. If a whole CNF is satisfiable, so are its parts.                    (2.2, step-by-step proofs)
5. Converting a formula to CNF keeps its meaning.                      (2.3, induction on trees)

## Recap of tactics

A proof starts with `by`. The infoview shows what you **have** above the `⊢` and what you must
**prove** after it. From Session 1 you already know:

| Tactic | Effect on the goal |
|---|---|
| `rfl` | closes `A = B` when both sides compute to the same thing |
| `decide` | runs a yes/no program to close the goal |
| `cases p` | one goal per constructor of `p` |
| `simp [f]` | simplifies, unfolding `f` |
| `t <;> s` | runs `s` on every goal made by `t` |

Today adds nine: `unfold`, `exact`, `⟨_, _⟩`, `induction`, `rw`, `have`, `obtain`, `apply`,
`intro`.

## Facts we use without proving them

Like GlimpseOfLean, this session sometimes *states* a fact and uses it, without proving it
here. You already do this with library facts such as `Nat.mul_comm` (`a * b = b * a`). Our own
such facts are proved in `SATSMT/S2Facts.lean`, for the curious.

The definitions from Session 1 are imported from `SATSMT/Basic.lean`.
In this browser version they are pasted in at the top of this file. -/

namespace SATSMT.S2Ex

open SATSMT

/-! ## Recap: CNFs and the solver (5 min)

Recollect from Session 1:

* A clause is a list of literals, true when **at least one** literal is true.
* A CNF is a list of clauses, true when **every** clause is true.
* `evalCNF a φ` computes the value of the CNF `φ` under the assignment `a`. It has two lines,
  one for `[]` and one for `c :: φ` (the first clause `c`, then the rest `φ`):

      def evalCNF (a : Assignment) : CNF → Bool
        | [] => true
        | c :: φ => evalClause a c && evalCNF a φ

* `solve φ n` tries all assignments of x₀, ..., xₙ₋₁, listed by `allBits n`. It answers
  `some bits` (satisfiable, with a witness) or `none` (unsatisfiable). -/

-- (x₀ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁): exactly one of x₀, x₁
def exactlyOneCNF : CNF := [[.pos 0, .pos 1], [.neg 0, .neg 1]]

-- x₀; x₀ → x₁; x₁ → x₂; ¬x₂: unsatisfiable
def chain3 : CNF := [[.pos 0], [.neg 0, .pos 1], [.neg 1, .pos 2], [.neg 2]]

#eval evalCNF (fun n => n == 0) exactlyOneCNF
#eval allBits 2
#eval solve exactlyOneCNF 2
#eval solve chain3 3

/-! ## 2.0 SAT means "a witness exists" (15 min)

When a SAT solver says "satisfiable", it also hands you an assignment, and you can check it
yourself. Let us see that idea in Lean. Move the cursor to the end of each line below and
observe the infoview. -/

#check evalCNF (fun _ => true) [[.pos 0]]
#check Satisfiable [[.pos 0]]

/-! **Observe and Infer:** the first has type `Bool`, the second has type `Prop`. What do you
think the difference is? Write your guess as a comment on the line below before reading on. -/

-- My guess:

/-! ### `Bool` and `Prop`

`evalCNF` is a *program*: it computes a `Bool`, `true` or `false`. `Satisfiable φ` is a
*statement*, of type `Prop`. Lean does not compute a statement; we prove it.

    def Satisfiable (φ : CNF) : Prop := ∃ a, evalCNF a φ = true

Read `∃ a, ...` as "there exists an assignment `a` such that ..." (type `∃` as `\exists`).
There are infinitely many assignments `Nat → Bool`, so Lean cannot try them all. Instead *we*
supply one, called the **witness**.

**Experiment:** write `#eval Satisfiable []` on a new line and read the error. A statement is
not something to run. Delete the line again.

Here is our first proof of a statement. Move the cursor across each line and watch the goal
change. Attempt to infer what each line is doing, then cross-check with the explanation
below. -/

example : Satisfiable [] := by
  unfold Satisfiable
  exact ⟨fun _ => true, rfl⟩

/-! ### `unfold`: look inside a definition

    ⊢ Satisfiable []                 -- before `unfold Satisfiable`
    ⊢ ∃ a, evalCNF a [] = true       -- after

### `exact` and `⟨_, _⟩`: give the proof

`exact e` closes the goal when `e` is a proof of exactly that goal. A proof of `∃ a, P a` is a
pair: a witness, and a proof that it works. It is written `⟨a, h⟩` (type `\<` and `\>`).

    exact ⟨fun _ => true, rfl⟩
    -- witness: `fun _ => true`, the assignment that makes every variable true
    -- proof:   `rfl`, compute the value of the CNF, as in Session 1

For those who know some logic: this is the "∃-introduction" rule. If you have not met that
name, feel free to ignore it. -/

/-! **Exercise:** give a satisfying assignment. (Live demo first, then try it yourself.)
Hint: `fun n => n == 0` makes only x₀ true. -/

example : Satisfiable [[.pos 0], [.neg 1]] := by
  unfold Satisfiable
  sorry

--**Experiment and Observe:** replace your witness by `fun _ => true`. Which clause fails?
--Correct it back.

/-! **Exercise:** in the recap, `solve exactlyOneCNF 2` gave `some [true, false]`. Turn that
answer into a proof. `toAssign` turns the list of Booleans into an assignment. (Live demo
first, then try it yourself.) -/

example : Satisfiable exactlyOneCNF := by
  unfold Satisfiable
  sorry

--**Reflect:** why is `rfl` enough here? What does Lean compute when it checks it?

/-! If you proved the above, you turned a solver's answer into a proof that Lean checked. This
is exactly how a SAT answer is trusted: not by trusting the solver, but by checking the
witness. -/

/-! ## 2.1 Induction: numbers, then lists (30 min)

### Numbers

Recollect that `allBits n` lists every assignment of `n` variables. -/

#eval (allBits 0).length
#eval (allBits 1).length
#eval (allBits 2).length
#eval (allBits 3).length

/-! **Observe and Infer:** what is the length of `allBits n`, for any `n`?

Assume that we want to prove the answer for **every** `n`, not just the few we can `#eval`.
`cases` cannot help: a `Bool` has two values, but `n` has infinitely many.

Let us start with a simpler function, which only counts. -/

-- `numAssign n` counts the assignments of `n` variables: one for no variables,
-- and twice as many for each extra variable.
def numAssign (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | n + 1 => 2 * numAssign n

/-! Here is a proof that `numAssign n = 2 ^ n` for every `n`. Move the cursor across each line,
including inside the list after `rw`, and watch the goal. Attempt to infer what each line is
doing, then cross-check with the explanation below. -/

theorem numAssign_eq (n : Nat) : numAssign n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numAssign, ih, Nat.pow_succ, Nat.mul_comm]

/-! ### `induction`

A natural number is `0` or `n + 1`. To prove a fact for every `n`:

* prove it for `0` (the `zero` case);
* prove it for `n + 1`, **assuming it already holds for `n`** (the `succ` case).

That assumption is the **induction hypothesis**, named `ih`. It is the induction you know from
school, written as a proof. In the `succ` case the infoview shows:

    ih : numAssign n = 2 ^ n
    ⊢ numAssign (n + 1) = 2 ^ (n + 1)

### `rw`: rewrite with an equation

If `e : A = B`, then `rw [e]` replaces `A` by `B` in the goal. `rw [e₁, e₂, ...]` does several
rewrites in order. A name of a definition also works: `rw [numAssign]` replaces
`numAssign (n + 1)` by its definition.

    rw [numAssign]       ⊢ 2 * numAssign n = 2 ^ (n + 1)
    rw [ih]              ⊢ 2 * 2 ^ n = 2 ^ (n + 1)          -- the induction hypothesis
    rw [Nat.pow_succ]    ⊢ 2 * 2 ^ n = 2 ^ n * 2            -- `2^(n+1) = 2^n * 2`
    rw [Nat.mul_comm]    closes the goal                     -- `a * b = b * a`

`Nat.pow_succ` and `Nat.mul_comm` are facts from Lean's library. When the two sides become
identical, `rw` closes the goal by itself.

For those who know functional programming: `numAssign` is defined by recursion, and the proof
follows the same two cases. A proof by induction is a recursive function that builds proofs.
Feel free to ignore this if it does not help. -/

--**Experiment and Observe:** delete `ih` from the list after `rw`. Where does the proof get
--stuck? Correct it back.

/-! ### A fact we use without proving it

Recollect how `allBits` builds the next list:

    | n+1 => (allBits n).flatMap fun bs => [false :: bs, true :: bs]

`flatMap` turns every list `bs` into two: one with `false` in front, one with `true` in front.
So the length doubles. We state this as a fact, and use it:

    length_double (xs : List (List Bool)) :
      (xs.flatMap fun bs => [false :: bs, true :: bs]).length = 2 * xs.length

Its proof is in `SATSMT/S2Facts.lean`. You can use `length_double` in `rw`, exactly like
`Nat.mul_comm`. -/

#check length_double

/-! **Exercise:** our solver from Session 1 really tries `2ⁿ` assignments.
Hint: follow `numAssign_eq` line by line. Use `allBits` where it used `numAssign`, and add
`length_double` right after it. -/

theorem allBits_length (n : Nat) : (allBits n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    sorry

/-! If you proved the above, you proved a fact about a program for *every* input, which no
amount of testing with `#eval` can do.

### Lists

Recollect that a list is `[]` or `c :: φ`. Induction works the same way: prove the fact for
`[]`, then for `c :: φ`, assuming it holds for `φ`.

    induction φ with
    | nil => ...          -- the empty list
    | cons c φ ih => ...  -- first clause `c`, rest `φ`, and `ih` about `φ`

Our example counts the literals of a CNF. -/

def numLits (φ : CNF) : Nat :=
  match φ with
  | [] => 0
  | c :: φ => c.length + numLits φ

#eval numLits [[.pos 0, .neg 1], [.pos 2]]
#eval numLits [[.neg 3]]
#eval numLits ([[.pos 0, .neg 1], [.pos 2]] ++ [[.neg 3]])

/-! **Observe and Infer:** how is the count for `φ ++ ψ` related to the counts for `φ` and `ψ`?

Assume that we want to prove this for every pair of CNFs. We will fill in the proof below
later; first, an experiment. -/

example (φ ψ : CNF) : numLits (φ ++ ψ) = numLits φ + numLits ψ := by
  sorry

--**Experiment:** replace the `sorry` above by `simp [numLits]` and read the message:
--"simp made no progress". `simp` cannot see inside a list of unknown length. That is what
--induction is for. Put the `sorry` back.

/-! Here is the proof, one step at a time. Move the cursor across each line. -/

theorem numLits_append (φ ψ : CNF) : numLits (φ ++ ψ) = numLits φ + numLits ψ := by
  induction φ with
  | nil => simp [numLits]                       -- `[] ++ ψ` is `ψ`, and `numLits [] = 0`
  | cons c φ ih =>
    rw [List.cons_append]                       -- `(c :: φ) ++ ψ = c :: (φ ++ ψ)`
    rw [numLits, numLits]                       -- unfold `numLits` on both sides
    rw [ih]                                     -- the induction hypothesis
    rw [Nat.add_assoc]                          -- `(x + y) + z = x + (y + z)`

/-! **Making it shorter.** Give `simp` the induction hypothesis and `Nat.add_assoc` as extra
facts, and it does all four rewrites in one go:

    | cons c φ ih => simp [numLits, ih, Nat.add_assoc]

**Exercise:** go back to the example above `numLits_append` and replace its `sorry` with
`induction φ with`, the same `nil` line, and this shorter `cons` line. -/

/-! ## 2.2 Step-by-step proofs with `have` (15 min)

If a CNF is UNSAT, adding more clauses keeps it UNSAT. That is why a small UNSAT core is enough
to show that a whole problem is UNSAT. We prove it in two steps.

First a fact we need: joining two CNFs is taking "and" of their values. Its proof is the short
proof of `numLits_append`, with `Bool.and_assoc` (`(x && y) && z = x && (y && z)`) in place of
`Nat.add_assoc`. -/

theorem eval_append (a : Assignment) (φ ψ : CNF) :
    evalCNF a (φ ++ ψ) = (evalCNF a φ && evalCNF a ψ) := by
  induction φ with
  | nil => simp [evalCNF]
  | cons c φ ih => simp [evalCNF, ih, Bool.and_assoc]

/-! Assume that a CNF `φ ++ ψ` is satisfiable. On paper we would argue:

1. Take an assignment `a` that satisfies `φ ++ ψ`.
2. Then `a` makes both `φ` and `ψ` true.
3. So `a` makes `φ` true.
4. So `φ` is satisfiable, with the same witness `a`.

The Lean proof below follows these four lines. Move the cursor across each line, and match it
with the paper proof. -/

theorem sat_left (φ ψ : CNF) (h : Satisfiable (φ ++ ψ)) : Satisfiable φ := by
  obtain ⟨a, ha⟩ := h                       -- 1. take the witness `a` for `φ ++ ψ`
  have hboth : (evalCNF a φ && evalCNF a ψ) = true := by
    rw [← eval_append]                       -- 2. turn it back into `evalCNF a (φ ++ ψ)`
    exact ha
  rw [Bool.and_eq_true] at hboth             -- 2. a Bool "and" is true: both sides are true
  obtain ⟨hφ, _⟩ := hboth                    -- 3. keep the part about `φ`
  exact ⟨a, hφ⟩                              -- 4. the same witness works for `φ`

/-! ### What is new above

* `obtain ⟨a, ha⟩ := h` takes a proof of `∃ a, ...` apart: you get the witness `a` and the
  proof `ha` that it works. It also takes an "and" apart: `obtain ⟨hφ, hψ⟩ := hboth`.
  `_` means "I do not need this part", as in the patterns of Session 1.
* `have name : claim := by ...` proves an intermediate claim, like one line of a paper proof,
  and adds it to what you have.
* `rw [← e]` rewrites from right to left (type `←` as `\l`).
* `rw [e] at h` rewrites in the hypothesis `h` instead of the goal.
* `Bool.and_eq_true` says that `(x && y) = true` is the same as `x = true ∧ y = true`.
  It turns a computation (`&&`) into a statement (`∧`, type `\and`), which `obtain` can split. -/

--**Experiment and Observe:** delete the `rw [Bool.and_eq_true] at hboth` line. The error from
--`obtain` is long and technical; the point is that `obtain` can split a statement (`∧`), but
--not a computation (`&&`). Correct it back.

/-! **Exercise (no proof to copy this time):** the order of the clauses does not matter. If
`φ ++ ψ` is satisfiable, so is `ψ ++ φ`.

First write the paper proof as a comment: which assignment is the witness, and why does it
work? Then write the Lean proof. You will need `obtain`, `eval_append` (in both directions),
and one new library fact: `Bool.and_comm` says `(x && y) = (y && x)`. -/

-- My paper proof:

theorem sat_swap (φ ψ : CNF) (h : Satisfiable (φ ++ ψ)) : Satisfiable (ψ ++ φ) := by
  sorry

/-! If you proved the above, you wrote a proof without a template: you chose the witness, and
the steps that show it works. -/

/-! ### `apply`: work backwards from the goal

So far we worked **forwards**: from what we have, `have` derives something new, until `exact`
can close the goal. We can also work **backwards**, from the goal. Below, the CNF has three
parts, and we want the first one alone. Move the cursor across each line and watch the goal. -/

example (φ ψ χ : CNF) (h : Satisfiable ((φ ++ ψ) ++ χ)) : Satisfiable φ := by
  apply sat_left φ ψ               -- ⊢ Satisfiable (φ ++ ψ)
  apply sat_left (φ ++ ψ) χ        -- ⊢ Satisfiable ((φ ++ ψ) ++ χ)
  exact h

/-! **Observe and Infer.** `sat_left φ ψ` says: if `φ ++ ψ` is satisfiable, then `φ` is. The goal
was the conclusion, `Satisfiable φ`. After `apply`, the goal became the assumption,
`Satisfiable (φ ++ ψ)`. Read `apply` as "to prove this, it is enough to prove that".

* `apply e`, where `e` proves "if `P` then `Q`" and the goal is `Q`, leaves the goal `P`.
* This is modus ponens, used backwards. In the talk: modus ponens is function application.

The same proof, forwards: -/

example (φ ψ χ : CNF) (h : Satisfiable ((φ ++ ψ) ++ χ)) : Satisfiable φ := by
  have hφψ : Satisfiable (φ ++ ψ) := sat_left (φ ++ ψ) χ h
  exact sat_left φ ψ hφψ

--**Experiment and Observe:** in the first proof, write `apply sat_left` without `φ ψ`. Does it
--still work? How does Lean know what `φ` and `ψ` are? (Hint: look at the goal.)

/-! ### `¬` and `intro`

`¬ P` (type `\not`) means "if `P`, then `False`". So a proof of `¬ P` is a function: give it a
proof of `P`, and it returns a proof of `False`, a contradiction.

* `intro h` assumes the `P` in `¬ P` (or in `P → Q`) and calls the assumption `h`.
* If `h : ¬ P` and `hp : P`, then `h hp` is a proof of `False`.

For those who know the Curry–Howard correspondence: this is it. A proof of "if `P` then `Q`"
is a function from proofs of `P` to proofs of `Q`. Feel free to ignore it otherwise.

On paper: assume `φ ++ ψ` is satisfiable. Then `φ` is satisfiable, by `sat_left`. But we were
told it is not. Contradiction. -/

/-! **Exercise:** adding clauses keeps a CNF unsatisfiable. Follow the paper proof above.
Hint: start with `intro hsat`. Then either work forwards (use `have` and `sat_left` to get
`Satisfiable φ`, and finish with `exact`), or backwards: the goal is now `False`, so which
hypothesis can you `apply`? -/

theorem unsat_append (φ ψ : CNF) (h : ¬ Satisfiable φ) : ¬ Satisfiable (φ ++ ψ) := by
  sorry

--**Reflect:** if you worked forwards, try it backwards, and the other way round. Which one
--matches the paper proof better? Which one would you find first?

--**Reflect:** say the proof of `unsat_append` in one sentence of English.

/-! ## 2.3 Formula to CNF, proved correct (20 min)

Solvers only accept CNF, so every formula is converted first. If the converter has a bug, the
solver answers the wrong question, however good the solver is. So we write a converter and
prove it correct.

First, a type for formulas in **negation normal form** (NNF): "not" appears only directly on a
variable. We built `MyBool` and `Formula` the same way in Session 1. -/

inductive NNF where
  | pos (n : Nat)       -- the variable xₙ
  | neg (n : Nat)       -- ¬xₙ
  | and (f g : NNF)
  | or (f g : NNF)
  deriving Repr

def evalNNF (a : Assignment) (f : NNF) : Bool :=
  match f with
  | .pos n => a n
  | .neg n => !a n
  | .and f g => evalNNF a f && evalNNF a g
  | .or f g => evalNNF a f || evalNNF a g

/-! ### The converter

* "and" of two CNFs: put the two lists of clauses together, with `++`.
* "or" of two CNFs: join every clause of the first with every clause of the second. This is
  the function `cnfOr`, defined in `SATSMT/S2Facts.lean` as

      def cnfOr (φ ψ : CNF) : CNF := φ.flatMap fun c => ψ.map fun d => c ++ d

`map f` (from Lean's library) applies `f` to every element of a list. Recollect that `flatMap`
does the same, and then joins the resulting lists into one. -/

#eval [1, 2, 3].map fun x => x * 10
#eval cnfOr [[.pos 0], [.pos 1]] [[.neg 2]]

/-! **Observe and Infer:** above, the first CNF says "x₀ and x₁", and the second says "¬x₂".
What does the result say? Which law of logic is this? -/

def toCNF (f : NNF) : CNF :=
  match f with
  | .pos n => [[.pos n]]
  | .neg n => [[.neg n]]
  | .and f g => toCNF f ++ toCNF g
  | .or f g => cnfOr (toCNF f) (toCNF g)

-- (x₀ ∧ x₁) ∨ ¬x₂
#eval toCNF (.or (.and (.pos 0) (.pos 1)) (.neg 2))

/-! **Exercise:** write (x₀ ∨ ¬x₁) ∧ x₂ as an `NNF`. Then uncomment the `#eval` below it, but
first predict its output. -/

def myNNF : NNF :=
  sorry

-- #eval toCNF myNNF    -- expect: [[SATSMT.Lit.pos 0, SATSMT.Lit.neg 1], [SATSMT.Lit.pos 2]]  (uncomment when done)

/-! ### Two facts about lists

`eval_append` (2.2) says that `++` on CNFs means "and". The same holds for clauses, with "or".

**Exercise:** prove it. Copy the proof of `eval_append`: use `evalClause` for `evalCNF`, and
`Bool.or_assoc` (`(x || y) || z = x || (y || z)`) for `Bool.and_assoc`. -/

theorem clause_append (a : Assignment) (c d : Clause) :
    evalClause a (c ++ d) = (evalClause a c || evalClause a d) := by
  sorry

/-! The second fact we state and use without proving it here: `cnfOr` really means "or".

    eval_or (a : Assignment) (φ ψ : CNF) :
      evalCNF a (cnfOr φ ψ) = (evalCNF a φ || evalCNF a ψ)

Its proof, in `SATSMT/S2Facts.lean`, takes two inductions, one inside the other, and uses
`clause_append`. -/

#check eval_or

/-! ### The main theorem

The CNF has the same value as the formula, under every assignment.

`induction` works on every `inductive` type, so also on `NNF`. There is one case per
constructor. Where a constructor has two subformulas, you get two induction hypotheses:

    induction f with
    | pos n => ...                  -- a leaf: no hypothesis
    | neg n => ...                  -- a leaf: no hypothesis
    | and f g ihf ihg => ...        -- `ihf` is about `f`, `ihg` is about `g`
    | or f g ihf ihg => ...

In the `and` case, the infoview shows:

    ihf : evalCNF a (toCNF f) = evalNNF a f
    ihg : evalCNF a (toCNF g) = evalNNF a g
    ⊢ evalCNF a (toCNF (f.and g)) = evalNNF a (f.and g)

Move the cursor across each line of the `and` case and watch the goal. -/

theorem toCNF_eval (a : Assignment) (f : NNF) : evalCNF a (toCNF f) = evalNNF a f := by
  induction f with
  | pos n => simp [toCNF, evalNNF, evalCNF, evalClause, evalLit]   -- compute
  | neg n => simp [toCNF, evalNNF, evalCNF, evalClause, evalLit]   -- compute
  | and f g ihf ihg =>
    rw [toCNF]            -- ⊢ evalCNF a (toCNF f ++ toCNF g) = ...
    rw [evalNNF]          -- ... = (evalNNF a f && evalNNF a g)
    rw [eval_append]      -- `++` is "and"
    rw [ihf, ihg]         -- both induction hypotheses
  | or f g ihf ihg =>
    -- **Exercise:** the `or` case. Follow the `and` case. Which fact replaces `eval_append`?
    sorry

--**Experiment and Observe:** change the `or` line of `toCNF` to `toCNF f ++ toCNF g`. Which
--case of the proof breaks, and why? Correct it back.

/-! If you proved the above, you proved a CNF converter correct for every formula. A converter
inside a real solver needs exactly this kind of guarantee. -/

/-! ## Before next time (5 min)

The converter is correct, but look at the size of what it produces.
`pairs k` is (x₀ ∧ x₁) ∨ (x₂ ∧ x₃) ∨ ... with `k + 1` pairs. -/

def pairs (k : Nat) : NNF :=
  match k with
  | 0 => .and (.pos 0) (.pos 1)
  | k + 1 => .or (.and (.pos (2*k+2)) (.pos (2*k+3))) (pairs k)

#eval (toCNF (pairs 0)).length
#eval (toCNF (pairs 1)).length
#eval (toCNF (pairs 2)).length
#eval (toCNF (pairs 3)).length

/-! **Observe and Infer:** how does the number of clauses grow? How many clauses for 30 pairs?
Write your guess on the line below before reading on. -/

-- My guess:

/-! It doubles with every pair, so 30 pairs give about a billion clauses. Real solvers use
**Tseitin's encoding** instead, which adds new variables. Its result is not equivalent to the
formula, only *equisatisfiable*:

    Satisfiable φ ↔ Satisfiable (tseitin φ)

That statement uses `Satisfiable` and witnesses from the start of today.

So far our solver can only prove SAT, by giving a witness. Session 3: solvers that also prove
UNSAT, by handing Lean a certificate that it checks. -/

/-! ## Stretch (for fast finishers) -/

def numClauses (φ : CNF) : Nat :=
  match φ with
  | [] => 0
  | _ :: φ => 1 + numClauses φ

/-! **Exercise (stretch):** the same as `numLits_append`, for clauses. -/

theorem numClauses_append (φ ψ : CNF) :
    numClauses (φ ++ ψ) = numClauses φ + numClauses ψ := by
  sorry

/-! **Exercise (stretch):** the same as `sat_left`, for the right part. -/

theorem sat_right (φ ψ : CNF) (h : Satisfiable (φ ++ ψ)) : Satisfiable ψ := by
  sorry

/-! **Exercise (stretch):** the empty clause is unsatisfiable.
Hint: `intro h`, then `obtain ⟨a, ha⟩ := h`, then `simp [evalCNF, evalClause] at ha`.
(`simp ... at ha` simplifies `ha`. If it becomes `False`, the goal is closed.) -/

theorem not_sat_empty : ¬ Satisfiable [[]] := by
  sorry

-- An evaluator that stops at the first false clause, as a solver would.
def checkCNF (a : Assignment) (φ : CNF) : Bool :=
  match φ with
  | [] => true
  | c :: φ => if evalClause a c then checkCNF a φ else false

/-! **Exercise (stretch):** it gives the same answers as `evalCNF`.
Hint: induction on `φ`. In the `cons` case: `unfold checkCNF`, `rw [ih]`, then
`cases hc : evalClause a c <;> simp [evalCNF, hc]`
(`cases hc : e` splits on the value of `e` and remembers it as `hc`). -/

theorem check_eq_eval (a : Assignment) (φ : CNF) : checkCNF a φ = evalCNF a φ := by
  sorry

/-! **Exercise (stretch):** when `solve` says SAT, the answer is right, for every CNF.
Hints: `unfold solve at h`, then `have hp := List.find?_some h` (whatever `find?` returns
passed the test), then `simpa using hp` (simplify `hp` and the goal, then close the goal
with `hp`). -/

theorem solve_sound (φ : CNF) (n : Nat) (bs : List Bool) (h : solve φ n = some bs) :
    evalCNF (toAssign bs) φ = true := by
  sorry

end SATSMT.S2Ex
