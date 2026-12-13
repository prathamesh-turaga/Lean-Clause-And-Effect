/- Browser version for live.lean-lang.org, made by tools/web.py. Do not edit by hand. -/

-- Shared definitions (SATSMT/Basic.lean)
namespace SATSMT

abbrev Assignment := Nat → Bool

inductive Formula where
  | var (n : Nat)
  | not (f : Formula)
  | and (f g : Formula)
  | or (f g : Formula)
  deriving Repr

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

/-- Negate a formula by pushing the negation inward (De Morgan). -/
def Formula.pushNeg : Formula → Formula
  | .var n => .not (.var n)
  | .not f => f
  | .and f g => .or f.pushNeg g.pushNeg
  | .or f g => .and f.pushNeg g.pushNeg

inductive Lit | pos (n : Nat) | neg (n : Nat)
  deriving Repr, DecidableEq
abbrev Clause := List Lit
abbrev CNF := List Clause

def Lit.eval (a : Assignment) : Lit → Bool | .pos n => a n | .neg n => !a n
def Lit.negate : Lit → Lit | .pos n => .neg n | .neg n => .pos n
def Clause.eval (a : Assignment) (c : Clause) : Bool := c.any (Lit.eval a)
def CNF.eval (a : Assignment) (φ : CNF) : Bool := φ.all (Clause.eval a)
def Satisfiable (φ : CNF) : Prop := ∃ a, φ.eval a = true

def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (allBits n).flatMap fun bs => [false :: bs, true :: bs]
def toAssign (bs : List Bool) : Assignment := fun i => bs.getD i false
def solve (φ : CNF) (n : Nat) : Option (List Bool) :=
  (allBits n).find? fun bs => φ.eval (toAssign bs)

end SATSMT


/-! # Session 2: Prove your programs correct

In Session 1 you wrote programs (a solver, evaluators, an encoding) and checked them on a few
inputs. Today you prove facts about them for **every** input: every number of variables, every
CNF, every formula.

## Plan for today

1. A satisfying assignment proves that a CNF is satisfiable.  (2.0)
2. Your solver tries exactly `2ⁿ` assignments, for every `n`.   (2.1, induction on numbers)
3. Counting literals adds up, for every pair of CNFs.          (2.1, induction on lists)
4. If a whole CNF is satisfiable, so are its parts.            (2.2, step-by-step proofs)
5. Converting a formula to CNF keeps its meaning.              (2.3, induction on trees)

## Recap

A proof starts with `by`. The infoview shows what you **have** above the `⊢` and what you must
**prove** after it. You already know:

| Tactic | Effect on the goal |
|---|---|
| `rfl` | closes `A = B` when both sides compute to the same thing |
| `decide` | runs a yes/no program to close the goal |
| `cases p` | one goal per constructor of `p` |
| `simp [f]` | simplifies, unfolding `f` |
| `t <;> s` | runs `s` on every goal made by `t` |

Today adds eight: `unfold`, `exact`, `⟨_, _⟩`, `induction`, `rw`, `have`, `obtain`, `intro`.

The definitions from Session 1 are imported from `SATSMT/Basic.lean`.
In this browser version they are pasted in at the top of this file. -/

namespace SATSMT.S2Ex

open SATSMT

/-! ## 2.0 SAT means "a witness exists" (15 min)

When a SAT solver says "satisfiable", it also gives you an assignment, and you can check it
yourself. Here is that idea in Lean.

Look at this proof first. What do you think each line does? -/

example : Satisfiable [] := by
  unfold Satisfiable
  exact ⟨fun _ => true, rfl⟩

/-! ### `Bool` and `Prop`

Session 1's `CNF.eval` is a *program*: it computes a `Bool`, `true` or `false`.
`Satisfiable φ` is a *statement*, of type `Prop`. Lean does not compute it; you prove it.

    def Satisfiable (φ : CNF) : Prop := ∃ a, φ.eval a = true

Read `∃ a, ...` as "there exists an assignment `a` such that ..." (type `∃` as `\exists`).
There are infinitely many assignments `Nat → Bool`, so Lean cannot try them all. Instead *you*
supply one, called the **witness**.

Try it: `#eval CNF.eval (fun _ => true) [[]]` works, but `#eval Satisfiable []` gives an error.
A statement is not something to run.

### `unfold`: look inside a definition

    ⊢ Satisfiable []                 -- before `unfold Satisfiable`
    ⊢ ∃ a, CNF.eval a [] = true      -- after

### `exact` and `⟨_, _⟩`: give the proof

`exact e` closes the goal when `e` is a proof of exactly that goal. A proof of `∃ a, P a` is a
pair: a witness, and a proof that it works. It is written `⟨a, h⟩` (type `\<` and `\>`).

    exact ⟨fun _ => true, rfl⟩
    -- witness: `fun _ => true`, the assignment that makes every variable true
    -- proof:   `rfl`, compute the value of the CNF, as in Session 1

`fun _ => true` is a function without a name (a *lambda term*): it ignores its input `_` and
returns `true`. -/

-- **TO DO:** give a satisfying assignment. (Live demo, then try it yourself.)
-- Hint: `fun n => n == 0` makes only x₀ true.
example : Satisfiable [[.pos 0], [.neg 1]] := by
  unfold Satisfiable
  sorry

-- Try: replace your witness by `fun _ => true`, and read the error. Which clause fails?

/-! The pigeonhole CNF from Session 1, with two pigeons and two holes. `solve` printed
`some [false, true, true, false]`, and `toAssign` turns that list of bits into an assignment. -/

def pigeonhole22 : CNF :=
  [ [.pos 0, .pos 1], [.pos 2, .pos 3],   -- each pigeon is in some hole
    [.neg 0, .neg 2],                     -- hole 0 does not hold both
    [.neg 1, .neg 3] ]                    -- hole 1 does not hold both

-- **TO DO:** turn the solver's answer into a proof. (Live demo, then try it yourself.)
example : Satisfiable pigeonhole22 := by
  unfold Satisfiable
  sorry

/- **REFLECT:** why is `rfl` enough here? What does Lean compute when it checks it? -/

/-! ## 2.1 Induction: numbers, then lists (30 min)

### Numbers

`allBits n` lists every assignment of `n` variables. We expect `2ⁿ` of them. We want to prove
that for **every** `n`, not just the few we can `#eval`. `cases` cannot help, because `n` has
infinitely many values.

Start with a simpler function that only counts. Read the proof first. -/

-- `numAssign n` counts the assignments of `n` variables: one for no variables,
-- and twice as many for each extra variable.
def numAssign : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * numAssign n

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
`numAssign (n + 1)` by its definition. Move your cursor after each item in the list and watch
the goal:

    rw [numAssign]       ⊢ 2 * numAssign n = 2 ^ (n + 1)
    rw [ih]              ⊢ 2 * 2 ^ n = 2 ^ (n + 1)          -- the induction hypothesis
    rw [Nat.pow_succ]    ⊢ 2 * 2 ^ n = 2 ^ n * 2            -- `2^(n+1) = 2^n * 2`
    rw [Nat.mul_comm]    closes the goal                     -- `a * b = b * a`

`Nat.pow_succ` and `Nat.mul_comm` are facts from Lean's library. When the two sides become
identical, `rw` closes the goal by itself.

Try it: delete `ih` from the list. Where does the proof get stuck? -/

/-! Now the real program. Each step of `allBits` turns every list into two, so it doubles the
length. That fact is given below, with its proof; you do not need to read the proof. -/

theorem length_double (xs : List (List Bool)) :
    (xs.flatMap fun bs => [false :: bs, true :: bs]).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp
    -- `omega` proves goals built from numbers, `+`, `-`, `=` and `<`, such as
    -- `1 + 1 + 2 * k = 2 * (k + 1)`. It is a decision procedure: it searches for a proof by
    -- itself, and Lean checks that proof. It cannot handle `x * y` with two variables.
    -- Session 3 shows more tactics like it.
    omega

-- **TO DO:** the solver from Session 1 really tries `2ⁿ` assignments.
-- Hint: the same as `numAssign_eq`, with `allBits` for `numAssign`, and `length_double` after it.
theorem allBits_length (n : Nat) : (allBits n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    sorry

/-! ### Lists

A list is `[]` or `c :: φ` (first element `c`, then the rest `φ`). Induction works the same way:
prove the fact for `[]`, then for `c :: φ` assuming it holds for `φ`.

    induction φ with
    | nil => ...          -- the empty list
    | cons c φ ih => ...  -- first clause `c`, rest `φ`, and `ih` about `φ`

Our example: counting the literals of a CNF. Joining two CNFs (`++`) should add their counts. -/

def numLits : CNF → Nat
  | [] => 0
  | c :: φ => c.length + numLits φ

-- Try `simp [numLits]` alone first: Lean says "simp made no progress". It cannot see inside
-- a list of unknown length. That is what induction is for.
theorem numLits_append (φ ψ : CNF) : numLits (φ ++ ψ) = numLits φ + numLits ψ := by
  induction φ with
  | nil => simp [numLits]                       -- `[] ++ ψ` is `ψ`, and `numLits [] = 0`
  | cons c φ ih =>
    rw [List.cons_append]                       -- `(c :: φ) ++ ψ = c :: (φ ++ ψ)`
    rw [numLits, numLits]                       -- unfold `numLits` on both sides
    rw [ih]                                     -- the induction hypothesis
    rw [Nat.add_assoc]                          -- `(x + y) + z = x + (y + z)`

-- The same proof, shorter: give `simp` the induction hypothesis as one more fact.
example (φ ψ : CNF) : numLits (φ ++ ψ) = numLits φ + numLits ψ := by
  induction φ with
  | nil => simp [numLits]
  | cons c φ ih => simp [numLits, ih, Nat.add_assoc]

def numClauses : CNF → Nat
  | [] => 0
  | _ :: φ => 1 + numClauses φ

-- **TO DO:** the same for clauses. Follow `numLits_append` line by line.
theorem numClauses_append (φ ψ : CNF) :
    numClauses (φ ++ ψ) = numClauses φ + numClauses ψ := by
  sorry

/-! ## 2.2 Step-by-step proofs with `have` (15 min)

If a CNF is UNSAT, adding more clauses keeps it UNSAT. That is why a small UNSAT core is enough
to show that a whole problem is UNSAT. We prove it in two steps.

First a fact we need, given with its proof: joining two CNFs is taking "and" of their values. -/

theorem eval_append (a : Assignment) (φ ψ : CNF) :
    CNF.eval a (φ ++ ψ) = (φ.eval a && ψ.eval a) := by
  simp [CNF.eval]

/-! Read this proof as you would read a proof on paper. Each `have` is one line of it. -/

theorem sat_left (φ ψ : CNF) (h : Satisfiable (φ ++ ψ)) : Satisfiable φ := by
  obtain ⟨a, ha⟩ := h                       -- take the witness `a` for `φ ++ ψ`
  have hboth : (φ.eval a && ψ.eval a) = true := by
    rw [← eval_append]                       -- turn `φ.eval a && ψ.eval a` back into `(φ ++ ψ).eval a`
    exact ha
  rw [Bool.and_eq_true] at hboth             -- a Bool "and" is true: both sides are true
  obtain ⟨hφ, _⟩ := hboth                    -- keep the part about `φ`
  exact ⟨a, hφ⟩                              -- the same witness works for `φ`

/-! ### What is new above

* `obtain ⟨a, ha⟩ := h` takes a proof of `∃ a, ...` apart: you get the witness `a` and the
  proof `ha` that it works. It also takes an "and" apart: `obtain ⟨hφ, hψ⟩ := hboth`.
  `_` means "I do not need this part".
* `have name : claim := by ...` proves an intermediate claim and adds it to what you have.
* `rw [← e]` rewrites from right to left (type `←` as `\l`).
* `rw [e] at h` rewrites in the hypothesis `h` instead of the goal.
* `Bool.and_eq_true` says that `(x && y) = true` is the same as `x = true ∧ y = true`.
  It turns a computation (`&&`) into a statement (`∧`, type `\and`), which `obtain` can split. -/

-- **TO DO:** the same for the right part. Copy `sat_left` and change what you need.
theorem sat_right (φ ψ : CNF) (h : Satisfiable (φ ++ ψ)) : Satisfiable ψ := by
  sorry

/-! ### `¬` and `intro`

`¬ P` (type `\not`) means "if `P`, then `False`". So a proof of `¬ P` is a function: give it a
proof of `P`, and it returns a proof of `False`, a contradiction.

* `intro h` assumes the `P` in `¬ P` (or in `P → Q`) and calls the assumption `h`.
* If `h : ¬ P` and `hp : P`, then `h hp` is a proof of `False`. -/

-- **TO DO:** adding clauses keeps a CNF unsatisfiable.
-- Hint: `intro hsat`, then `have hφ : Satisfiable φ := sat_left φ ψ hsat`, then `exact h hφ`.
theorem unsat_append (φ ψ : CNF) (h : ¬ Satisfiable φ) : ¬ Satisfiable (φ ++ ψ) := by
  sorry

/- **REFLECT:** say the proof of `unsat_append` in one sentence of English. -/

/-! ## 2.3 Formula to CNF, proved correct (25 min)

Solvers only accept CNF, so every formula is converted first. If the converter has a bug, the
solver answers the wrong question, however good it is. So we write a converter and prove it
correct.

First, a type for formulas in **negation normal form** (NNF): "not" appears only directly on a
variable. You built `MyBool` and `Formula` the same way in Session 1. -/

inductive NNF where
  | pos (n : Nat)       -- the variable xₙ
  | neg (n : Nat)       -- ¬xₙ
  | and (f g : NNF)
  | or (f g : NNF)
  deriving Repr

def NNF.eval (a : Assignment) : NNF → Bool
  | .pos n => a n
  | .neg n => !a n
  | .and f g => f.eval a && g.eval a
  | .or f g => f.eval a || g.eval a

/-! ### The converter

* "and" of two CNFs: put the two lists of clauses together, with `++`.
* "or" of two CNFs: join every clause of the first with every clause of the second.
  This is the distributive law, `(A ∧ B) ∨ C = (A ∨ C) ∧ (B ∨ C)`. -/

def CNF.or (φ ψ : CNF) : CNF := φ.flatMap fun c => ψ.map fun d => c ++ d

def NNF.toCNF : NNF → CNF
  | .pos n => [[.pos n]]
  | .neg n => [[.neg n]]
  | .and f g => f.toCNF ++ g.toCNF
  | .or f g => CNF.or f.toCNF g.toCNF

-- (x₀ ∧ x₁) ∨ ¬x₂
#eval (NNF.or (.and (.pos 0) (.pos 1)) (.neg 2)).toCNF
-- expect: [[SATSMT.Lit.pos 0, SATSMT.Lit.neg 2], [SATSMT.Lit.pos 1, SATSMT.Lit.neg 2]]

-- **TO DO:** write (x₀ ∨ ¬x₁) ∧ x₂ as an `NNF`. Then uncomment the `#eval` below it, but
-- first predict its output.
def myNNF : NNF :=
  sorry

-- #eval myNNF.toCNF    -- expect: [[SATSMT.Lit.pos 0, SATSMT.Lit.neg 1], [SATSMT.Lit.pos 2]]  (uncomment when done)

/-! ### Two facts about lists, given

`eval_append` (from 2.2) says that `++` means "and". The fact below says that `CNF.or` means
"or". Its proof takes two inductions on lists, so it is given. You do not need to read it. -/

theorem clause_append (a : Assignment) (c d : Clause) :
    Clause.eval a (c ++ d) = (c.eval a || d.eval a) := by
  simp [Clause.eval]

theorem eval_map_append (a : Assignment) (c : Clause) (ψ : CNF) :
    CNF.eval a (ψ.map fun d => c ++ d) = (c.eval a || ψ.eval a) := by
  induction ψ with
  | nil => simp [CNF.eval]
  | cons d ψ ih =>
    simp only [List.map_cons, CNF.eval, List.all_cons] at *
    rw [ih, clause_append]
    cases c.eval a <;> simp

theorem eval_or (a : Assignment) (φ ψ : CNF) :
    (CNF.or φ ψ).eval a = (φ.eval a || ψ.eval a) := by
  induction φ with
  | nil => simp [CNF.or, CNF.eval]
  | cons c φ ih =>
    simp only [CNF.or, List.flatMap_cons] at *
    rw [eval_append, ih, eval_map_append]
    simp only [CNF.eval, List.all_cons]
    cases c.eval a <;> cases φ.all (Clause.eval a) <;> cases ψ.all (Clause.eval a) <;> rfl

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

    ihf : CNF.eval a f.toCNF = NNF.eval a f
    ihg : CNF.eval a g.toCNF = NNF.eval a g
    ⊢ CNF.eval a (f.and g).toCNF = NNF.eval a (f.and g) -/

theorem toCNF_eval (a : Assignment) (f : NNF) : f.toCNF.eval a = f.eval a := by
  induction f with
  | pos n => simp [NNF.toCNF, NNF.eval, CNF.eval, Clause.eval, Lit.eval]   -- compute
  | neg n => simp [NNF.toCNF, NNF.eval, CNF.eval, Clause.eval, Lit.eval]   -- compute
  | and f g ihf ihg =>
    rw [NNF.toCNF]        -- ⊢ CNF.eval a (f.toCNF ++ g.toCNF) = ...
    rw [NNF.eval]         -- ... = (NNF.eval a f && NNF.eval a g)
    rw [eval_append]      -- `++` is "and"
    rw [ihf, ihg]         -- both induction hypotheses
  | or f g ihf ihg =>
    -- **TO DO:** the `or` case. Follow the `and` case; which fact replaces `eval_append`?
    sorry

/- **REFLECT:** where in this proof would a bug in `NNF.toCNF` show up? Try it: change the
`or` line of `NNF.toCNF` to `f.toCNF ++ g.toCNF` and see which case breaks. -/

/-! ## Before next time (5 min)

The converter is correct, but look at the size of what it produces.
`pairs k` is (x₀ ∧ x₁) ∨ (x₂ ∧ x₃) ∨ ... with `k + 1` pairs. -/

def pairs : Nat → NNF
  | 0 => .and (.pos 0) (.pos 1)
  | k + 1 => .or (.and (.pos (2*k+2)) (.pos (2*k+3))) (pairs k)

#eval (List.range 6).map fun k => (pairs k).toCNF.length    -- expect: [2, 4, 8, 16, 32, 64]

/-! The CNF doubles with every pair. Real solvers use **Tseitin's encoding** instead, which adds
new variables. Its result is not equivalent to the formula, only *equisatisfiable*:

    Satisfiable φ ↔ Satisfiable (tseitin φ)

That statement uses `Satisfiable` and witnesses from this morning.

So far our solver can only prove SAT, by giving a witness. Session 3: solvers that also prove
UNSAT, by handing Lean a certificate that it checks. -/

/-! ## Stretch (for fast finishers) -/

-- **TO DO:** (stretch) the empty clause is unsatisfiable.
-- Hint: `intro h`, then `obtain ⟨a, ha⟩ := h`, then `simp [CNF.eval, Clause.eval] at ha`.
-- (`simp ... at ha` simplifies `ha`. If it becomes `False`, the goal is closed.)
theorem not_sat_empty : ¬ Satisfiable [[]] := by
  sorry

-- An evaluator that stops at the first false clause, as a solver would.
def CNF.check (a : Assignment) : CNF → Bool
  | [] => true
  | c :: φ => if Clause.eval a c then CNF.check a φ else false

-- **TO DO:** (stretch) it gives the same answers as `CNF.eval`.
-- Hint: induction on `φ`. In the `cons` case: `unfold CNF.check`, `rw [ih]`, then
-- `cases hc : Clause.eval a c <;> simp [CNF.eval, hc]`
-- (`cases hc : e` splits on the value of `e` and remembers it as `hc`).
theorem check_eq_eval (a : Assignment) (φ : CNF) : CNF.check a φ = φ.eval a := by
  sorry

-- **TO DO:** (stretch) when `solve` says SAT, the answer is right, for every CNF.
-- Hints: `unfold solve at h`, then `have hp := List.find?_some h` (whatever `find?` returns
-- passed the test), then `simpa using hp` (simplify `hp` and the goal, then close the goal
-- with `hp`).
theorem solve_sound (φ : CNF) (n : Nat) (bs : List Bool) (h : solve φ n = some bs) :
    φ.eval (toAssign bs) = true := by
  sorry

end SATSMT.S2Ex
