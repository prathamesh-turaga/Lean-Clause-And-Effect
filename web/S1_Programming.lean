/- Browser version for live.lean-lang.org, made by tools/web.py. Do not edit by hand. -/

/-! # Session 1: Write it, then check it

Lean is two things at once: a programming language, and a proof assistant that checks
mathematical claims about your programs. Today you write a small SAT solver, and after each
piece of code you *check* something about it.

## How to read this file

* Text between `/-` and `-/`, and text after `--`, is a comment. Lean ignores it.
* Put your cursor after a command such as `#eval` and read the answer in the **Lean infoview**,
  the panel on the right. In VS Code, open it with the `∀` icon.
* A red underline is an error. Hover over it and read the first line.
* Exercises are marked in bold. Replace the placeholder with your own answer. An orange
  underline means "this is still unfinished".
* Symbols are typed with a backslash, then space: `\to` gives `→`, `\and` gives `∧`,
  `\not` gives `¬`, `\forall` gives `∀`. Hover over any symbol to see how to type it. -/

namespace SATSMT.S1Ex

/-! ## 1.0 Orientation (10 min)

### Syntax: defining a function

    def strange_add (a b : Nat) := 2 * a + b

Read it as: "define `strange_add`, taking `a` and `b`, both natural numbers (`Nat`), returning
`2 * a + b`". The colon means "has type". The `:=` means "is defined as".

You can also state the result type, which is good practice:

    def strange_add (a b : Nat) : Nat := 2 * a + b

To *call* a function, write the arguments after it with spaces: `strange_add 3 4`, not
`strange_add(3, 4)`. Brackets only group: `strange_add (1 + 2) 4`.

### Syntax: asking Lean questions

* `#eval e` runs the program `e` and prints the result.
* `#check e` prints the type of `e` without running it.
 -/

def strange_add (a b : Nat) := 2 * a + b

#eval strange_add 3 4      -- expect: 10
#check strange_add         -- expect: SATSMT.S1Ex.strange_add (a b : Nat) : Nat

/-! ### The operations on `Bool`

Lean has a built-in type `Bool` with two values, `true` and `false`. There are three
operations on them:

    !a         "not a"       true when `a` is false
    a && b     "a and b"     true when both are true
    a || b     "a or b"      true when at least one is true

Brackets group, as in arithmetic: `!(a || b)`. -/

#eval !true                -- expect: false
#eval true && false        -- expect: false
#eval true || false        -- expect: true
#eval !(true || false)     -- expect: false

-- "nand" is "not and": `false` only when both inputs are `true`.
def nand (a b : Bool) : Bool :=
 ! (a && b)

#eval nand true true       -- expect: false
#eval nand true false      -- expect: true

/-! **Exercise:** back to numbers. Define `sum_sq`, which computes `a * a + b * b`, following
`strange_add` above. Then uncomment the `#eval`s below to test it on some values. -/

def sum_sq (a b : Nat) : Nat :=
  sorry

-- #eval sum_sq 3 4           -- expect: 25  (uncomment when done)
-- #eval sum_sq 0 5           -- expect: 25  (uncomment when done)
-- #eval sum_sq 1 1           -- expect: 2  (uncomment when done)

/-! ## 1.1 Build your own truth values (15 min)

Lean already has `Bool`. We build our own copy first, so nothing is magic.

### Syntax: a new type with `inductive`

    inductive MyBool where
      | sachcha
      | jhutha

This says: a `MyBool` is `sachcha` (true) or `jhutha` (false), and *nothing else*. Each line
after a `|` is a **constructor**, a way of building a value. A SAT solver's truth values are
no more than this. -/

inductive MyBool where
  | sachcha
  | jhutha
  deriving Repr, DecidableEq

/- ### The line `deriving Repr, DecidableEq` asks Lean to write two helpers for us: how to print a
`MyBool`, and a small decision procedure which enables testing  how to decide whether two of them are equal. This is a fairly simple for a two constant type and can be done on our own.

### Writing functions by cases: a function by cases

Consider a simple function on negate, which is given below:

    def negate : MyBool → MyBool
      | sachcha => jhutha
      | jhutha => sachcha

`MyBool → MyBool` is the type of functions from `MyBool` to `MyBool` (type `→` as `\to`).
Each line reads "pattern `=>` result". Lean checks that no case is missing. Delete one line
and see what it says.

The same thing can name the argument first and then inspect it with `match`:

    def negate (p : MyBool) : MyBool :=
      match p with
      | sachcha => jhutha
      | jhutha => sachcha

With two arguments, patterns are separated by commas, and `_` matches anything. -/

-- `open` lets us write `sachcha` instead of `MyBool.sachcha`.
-- Without it, Lean reads a bare `sachcha` in a pattern as a new variable!
open MyBool

def negate : MyBool → MyBool
  | sachcha => jhutha
  | jhutha => sachcha

-- eval below, evaluates the function. Observe carefully on the right panel where you might notice that Lean prints the full name: `SATSMT.S1Ex.MyBool.jhutha`, which  is our `jhutha`.

#eval negate sachcha

 -- expect: SATSMT.S1Ex.MyBool.jhutha

/-! Now we will write the functions "and" and "or". We will first write "and" in multiple ways to show the ways one writes definitions in Lean. First spell out all four cases. -/

def naive_and : MyBool → MyBool → MyBool
  | sachcha, sachcha => sachcha
  | sachcha, jhutha => jhutha
  | jhutha, sachcha => jhutha
  | jhutha, jhutha => jhutha

#eval naive_and sachcha jhutha   -- expect: SATSMT.S1Ex.MyBool.jhutha

/-! **A note on `MyBool → MyBool → MyBool` (currying).** Read the arrows from the right:
`MyBool → (MyBool → MyBool)`. So `naive_and` takes *one* argument and returns a function,
which takes the second argument. `naive_and sachcha jhutha` means `(naive_and sachcha) jhutha`.
Giving only the first argument is fine: the result is a function still waiting for the
second one. This is called **currying**, and it is how every function with several
arguments works in Lean. -/

#check naive_and sachcha    -- expect: naive_and sachcha : MyBool → MyBool

-- Shorter: `_` is a wildcard that matches anything.
def shorter_and : MyBool → MyBool → MyBool
  | sachcha, sachcha => sachcha
  | _, _ => jhutha

#eval shorter_and sachcha sachcha -- expect: SATSMT.S1Ex.MyBool.sachcha

-- Shortest: look only at `p`.
def my_and (p q : MyBool) : MyBool :=
  match p with
  | sachcha => q
  | jhutha => jhutha

--**Reflect**  : Why does the this work?

#eval my_and sachcha jhutha      -- expect: SATSMT.S1Ex.MyBool.jhutha

def my_or (p q : MyBool) : MyBool :=
  match p with
  | sachcha => sachcha
  | _ => q

--**Reflect**: Why does this work? And why do we use _, can we use that in the previous definition of "my_and" as well?

#eval my_or jhutha sachcha

-- expect: SATSMT.S1Ex.MyBool.sachcha

/- ## 1.2 First proofs: `rfl`, `cases`, `simp`, `<;>` (35 min)

Three versions of "and". Do they do the same thing? `#eval` can test a few inputs; a proof
covers *all* of them. An equivalence checker asks a SAT solver the same question: "is there an
input on which the two programs differ?"

### Stating and proving

### `rfl`: compute both sides

Let us write our first proof, which is given by the following statement. Scroll your cursor down at the end of `rfl` and  see the changes on the right panel. Remove the `by rfl` and see the right handed panel. rewrite it. -/

example : negate (negate sachcha) = sachcha := by rfl

/- * `example` states something without giving it a name. `theorem my_name` gives it the name `my_name`. For instance `theorem soundness_of_propLogic`.

* After the `:` comes the claim.
* `by` starts a **tactic proof**: a list of instructions, one per line, indented.

 ### The goal

Put your cursor right on example  or inside a proof. The infoview shows the **goal state**:

  ⊢ negate (negate sachcha) = sachcha

Above the `⊢` is what you *have*. After the `⊢` is what you must *prove*. A tactic changes
the goal. When the infoview says "No goals", you are done. -/

/- **Exercise**: Remove the `sorry` below and complete the proof. -/

example : negate (negate (negate sachcha)) = jhutha := by
  sorry

--**Experiment and Observe:** Replace `jhutha` above with `sachcha` and see what happens? Correct it back.

/- `sorry` :
`sorry` is a placeholder that tells Lean to accept a proof or definition as finished for now, so the rest of the file still checks. Lean marks every use with a "declaration uses `sorry`" warning, so you can see what's still missing; in these exercises, each `sorry` is a gap for you to fill in.

Write `sorry` wherever a proof or value should go, either after := or as a step inside by, to skip that part for now, then come back and replace it with the real answer.
-/

/- Assume that we want to prove a more general case. that negation of the negation of a Boolean proposition is the proposition itself. We can state the claim (not the proof yet), using the following syntax: -/

example (p : MyBool) : negate (negate p) = p := by
  sorry
--**Experiment** Replace the above with `rfl` and notice what happens?

/-`rfl` does direct computation, whereas `p` above was a variable, which does not lend itself direct computation, unless the cases are spelled out. We use `cases p with` to spell out the cases. -/

/- ### The goal

Put your cursor inside a proof. The infoview will now show the **goal state** as:

    p : MyBool
    ⊢ negate (negate p) = p

Above the `⊢` is what you *have*, that is `p` is a variable of the type `MyBool`. After the `⊢` is what you must *prove*. A tactic changes
the goal. When the infoview says "No goals", you are done. -/

example (p : MyBool) : negate (negate p) = p := by
  cases p with
  | sachcha =>
    simp[negate]
  | jhutha =>
    simp[negate]

-- Pause a second: Observe and attempt to infer what each line is doing, by moving the cursor across each line. Cross check your understanding with the definition below.

/- ### `cases`: one goal per constructor

With an unknown `p`, `negate p` cannot compute: which line of `negate` applies? `cases p`
splits the proof into one goal for each constructor of `p`:

    ⊢ negate (negate sachcha) = sachcha      -- case sachcha
    ⊢ negate (negate jhutha) = jhutha      -- case jhutha

### `simp`: simplify

`simp [f, g]` rewrites the goal with the definitions of `f` and `g`, and other simple facts,
until it cannot go further. If what is left is obviously true, the goal is closed. For those who understand the terminology, simp essentially performs simplification using either definitions of theorems which of are of the a = b, by rewriting a as b, and on, till it hits a normal form.

/-**Making it shorter**-/
### `<;>`: on every goal

`t <;> s` runs `t`, then runs `s` on *every* goal that `t` produced. -/

/- Notice above that the proofs above for both the cases, are similar, so we can use the following syntactic sugar to club the above two cases-/

example (p : MyBool) : negate (negate p) = p := by
  cases p <;> simp[negate]

--**Observe** put your cursor at various points on the proof above to notice what is changing on the infoview on the right.

-- **Exercise:** Try to prove the following using the cases method.
example (p : MyBool) : negate (negate (negate p)) = negate p := by
  sorry

/- - For proof by cases on two variables, split on both. `cases p <;> cases q` makes four goals, one for each
combination of values, and `simp` closes each of them. This is De Morgan's law for "and". -/

example (p q : MyBool) : my_and p q = negate (my_or (negate p) (negate q)) := by
 cases p <;> cases q <;> simp[negate, my_or, my_and]

/-**Defining Implication**: We will now define implication as follows-/

-- Implication as "not p, or q". No `match`: call `negate` and `my_or`. This is essentially the definition : p → q being defined as ¬p ∨ q
def implies_or (p q : MyBool) : MyBool := my_or (negate p) q

#eval implies_or sachcha jhutha  -- expect: SATSMT.S1Ex.MyBool.jhutha

-- Let us write another function, `my_impl`, which does a case analysis on p and returns the appropriate value. We leave it as an **exercise** for you to fill in and replace the sorry's with the appropriate answer.

def my_implies (p q : MyBool) : MyBool := match p with
 | sachcha =>
   sorry
 | jhutha =>
   sorry

-- **Exercise:** You want to check that your implication implementation is correct, or that the indirect way of writing it that we did is correct. One way of check that your implication is correct is to check your implication implementation against a 'trusted' implication. Assume that you can trust the implication definition provided `implies_or` and try to prove that `my_impl` returns the same value on every element.'

/- **Prove the following equivalence of proofs**-/
example (p q : MyBool) : my_implies p q = implies_or p q := by
  sorry

--If you proved the above, you did indeed prove your first equivalence of programs in Lean. Notice that my_implies and implies_or lend themselves to evaluations. And as functions, they are indeed programs, and we showed that these two programs are equivalence.

-- **Exercise (if time permits):** the naive and the short "and" agree. Hint: split on `p`, then on `q`.
example (p q : MyBool) : naive_and p q = my_and p q := by
  sorry

-- **Exercise (if time permits):** Prove the following lemma, which translates to the statement that `p → (q → p)` is a tautology.

example (p q : MyBool) :
implies_or p (implies_or q p)  = sachcha := by
  sorry

/- ## Infinite Types: The type defined above using `inductive` was a finite type consisting of just two elements. Types with (countably) infinite elements can be define using structural induction as follows: -/
/-! ## 1.3 Formulas as trees (30 min)

An `inductive` type can contain itself, which gives us trees. A propositional formula is a
tree: variables at the leaves, connectives inside. From here on we switch to Lean's `Bool`. Some examples of an inductive type:

### Syntax: constructors with arguments

    inductive Formula where
      | var (n : Nat)
      | not (f : Formula)
      | and (f g : Formula)
      | or (f g : Formula)

So `Formula.var 0` is the variable x₀, and `Formula.not (Formula.var 0)` is ¬x₀. When Lean
already knows the type (how?) it expects, you may drop the prefix and write `.not (.var 0)`.
-/
inductive Formula where
  | var (n : Nat)
  | not (f : Formula)
  | and (f g : Formula)
  | or (f g : Formula)
  deriving Repr, DecidableEq

/- Consider a following list of terms in the `Formula` type created above, The comment above each one shows the
formula in the usual notation.
First, two written out in full, so you can see which constructor builds what: -/

-- x₀
def justX0 : Formula := Formula.var 0

-- ¬x₀
def notX0 : Formula := Formula.not (Formula.var 0)

#eval notX0

/- Writing `Formula.` every time is long. After `: Formula`, Lean knows that a `Formula` is
expected, so `.not` can only mean `Formula.not`, and `.var` only `Formula.var`. The same
term, written short: -/

def notX0' : Formula := .not (.var 0)

example : notX0 = notX0' := rfl    -- the same term

/- From now on we use the short form. One connective at a time: -/

-- x₀ ∧ x₁
def bothX0X1 : Formula := .and (.var 0) (.var 1)

-- x₀ ∨ ¬x₀   (true whatever x₀ is)
def excludedMiddle : Formula := .or (.var 0) (.not (.var 0))

-- x₀ ∧ ¬x₀   (false whatever x₀ is: unsatisfiable)
def contradiction : Formula := .and (.var 0) (.not (.var 0))

/- There is no constructor for "implies". We write x₀ → x₁ as ¬x₀ ∨ x₁, just like
`implies_or` in 1.1: -/

-- x₀ → x₁
def x0ImpliesX1 : Formula := .or (.not (.var 0)) (.var 1)

/- Brackets nest the same way the formula does. Read a term from the outside in: the first
constructor is the root of the tree. -/

-- ¬(x₀ ∧ x₁)   "not both"
def notBoth : Formula := .not (.and (.var 0) (.var 1))

-- x₀ ∨ x₁ ∨ x₂   "at least one", the shape of a clause
def atLeastOne : Formula := .or (.var 0) (.or (.var 1) (.var 2))

-- (x₀ ∨ x₁) ∧ ¬(x₀ ∧ x₁)   "exactly one", as in the pigeonhole problem
--
--          and
--         /    \
--       or      not
--      /  \      |
--    x₀    x₁   and
--              /   \
--            x₀     x₁
def exactlyOne : Formula := .and (.or (.var 0) (.var 1)) (.not (.and (.var 0) (.var 1)))

-- **Exercise:** write x₁ ∧ ¬x₂.
def myFormula1 : Formula :=
  sorry

/- We write our first function, which is the function that takes a natural number and returns a formula. We use recursion to write the function-/
open Nat

def nconj (n : Nat) : Formula :=
  match n with
  | 0 => (.var 0)
  | succ n => .and (.var (succ n)) (nconj (n))

#eval (nconj 4)
/- The above function for any `nconj n` returns a formula which represents `(xₙ ∧ (xₙ₋₁ ∧ ..(x₁ ∧ x₀))))))..) ))`-/

/-Now we write a recursive formula, which takes a formula and returns the number of variable occurences in the formula (not the number of variables in the formula).-/

def count_vars (f : Formula) : Nat :=
match f with
| (.var _) => 1
| (.not p) => count_vars p
| (.or p q) => count_vars p + count_vars q
| (.and p q) => count_vars p + count_vars q

/- Now we define a recursive function from a formula type to a formula type, which takes a Formula and returns the dual Formula obtained by replaced every ∨ with and ∧ and every ∧ with an ∨ in the formula-/

def form_dual (f : Formula) : Formula :=
match f with
| (.var n) => (.var n)
| (.not p) => .not (form_dual p)
| (.or p q) => (.and (form_dual p)
(form_dual q))
| (.and p q) => (.or (form_dual p)
(form_dual q))

#eval form_dual (.and (.or (.var 0) (.var 1)) (.and (.var 2) (.var 3)))
/- Now we want to define an evaluation function which takes a function which assigns Boolean values to natural numbers, and evaluates the formula through the truth-table semantics. -/

/-`abbrev Assignment := Nat → Bool` gives a shorter name to a type. An assignment is a function
that takes a variable number and returns its truth value.-/

abbrev Assignment := Nat → Bool

/- ### Syntax: recursion and dot notation

A function on trees calls itself on the subtrees. Because the function is *named*
`Formula.eval`, you may write `f.eval a` to mean `Formula.eval a f`.
-/

def Formula.eval (a : Assignment) : Formula → Bool
  | .var n => a n                       -- a variable: look up its value in `a`
  | .not f => !(f.eval a)               -- "not f": find the value of `f`, then flip it with `!`
  | .and f g => f.eval a && g.eval a    -- "f and g": find both values, combine with `&&`
  | .or f g => f.eval a || g.eval a     -- "f or g": find both values, combine with `||`

-- **NOTE** `f.eval a` means "the value of the formula `f` under the assignment `a`".

/- ### Syntax: `fun`

When we want to enter functions as inputs to eval, we can either name them under def and pass them as an argument, or use a function defined by an unnamed function given by the syntax. Those familiar with with functional programming may notice that is just the syntax for a λ function defined by λ x, y stated as fun x => y. [If you don't know functional programming, feel free to ignore it]
`fun n => n == 0` is a function without a name: given `n`, answer whether `n` equals `0`.
(`==` is a test that returns a `Bool`; `=` is a claim that you prove.) . When a value is stated next to it, it applies this function to the argument. Move the cursor next to the end of each eval line to see the outcome on InfoView-/

#eval (fun n => n == 0) 0

#eval (fun n => n == 0) 1

--The  function `fun _ => true` takes any value and returns true. `_` represents that for any value the function returns true

#eval (fun _ => true ) 0

#eval (fun _ => true) 1

--**Try Above:** replace _ with an n and see what happens

/- These functions aren't restricted to functions acting on Bool type, consider the following function:  `fun n => n + 1` is a function that has no name. Read it as "the function that takes `n`
and returns `n + 1`". You can apply it directly, like a named function:-/

#eval (fun n => n + 1) 4

--Now we observe what happens when we apply it to an eval function.
def formula1 : Formula := .and (.var 0) (.not (.var 1))

def formula2 : Formula := .or (.var 0) (.not (.var 1))

example : formula1.eval (fun _ => true) = false := by rfl

example : formula2.eval (fun _ => true) = true := by
  sorry
--**Fill in the sorry above**

--another example: **Observe** How we write functions using conditions if _ then _ else.
#eval formula1.eval (fun n => (if (n == 0) then true else false))

-- **Exercise:** count the nodes of a formula (variables and connectives). Assume that a variable has a size 1, and a negation has a size 1.
-- Replace the placeholder line by one line per constructor, as in `Formula.eval` above.
def Formula.size : Formula → Nat
  | _ => sorry

-- #eval formula1.size    -- expect: 4  (uncomment when done)

-- **Exercise (if time permits):** check your `size` with a proof (needs your `Formula.size` above).
example : formula1.size = 4 := by
  sorry

/-! ## 1.4 CNF as lists (15 min; if we run out of time, read it before Session 2)

Solvers do not take trees. They take a formula in **conjunctive normal form** (CNF):

* a **literal** is a variable or its negation: `x₀` or `¬x₀`;
* a **clause** is an "or" of literals, such as `x₀ ∨ ¬x₁`; you met this shape as `atLeastOne`;
* a **CNF** is an "and" of clauses.

In Lean, a clause is a *list* of literals, and a CNF is a *list* of clauses.

### Lists

* `[]` is the empty list. `[1, 2, 3]` is a list of three numbers. All elements of a list have
  the same type: `[1, 2, 3]` has type `List Nat`.
* `x :: xs` is the list whose first element is `x`, followed by the list `xs`.
  So `[1, 2, 3]` is the same as `1 :: [2, 3]`.

Every list is either `[]` or `x :: xs`. These work like the two constructors of a type, so a
function on lists has two lines, one for each, just like the functions on `Formula` in 1.3. -/

#eval 1 :: [2, 3]    -- expect: [1, 2, 3]

/-! ### Literals, clauses, CNFs

A literal is like `Formula.var`, but with a sign. `abbrev` gives a type a second name, as we
did for `Assignment` in 1.3. -/

inductive Lit where
  | pos (n : Nat)       -- the literal xₙ
  | neg (n : Nat)       -- the literal ¬xₙ
  deriving Repr, DecidableEq

abbrev Clause := List Lit    -- a clause is a list of literals
abbrev CNF := List Clause    -- a CNF is a list of clauses

-- x₀ ∨ ¬x₁
def clause1 : Clause := [.pos 0, .neg 1]

-- (x₀ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁): "at least one" and "not both". Compare `exactlyOne` in 1.3.
def exactlyOneCNF : CNF := [[.pos 0, .pos 1], [.neg 0, .neg 1]]

/-! ### Evaluating them

Three functions, each with the same shape as `Formula.eval` in 1.3. We give them different
names, so it is always clear which one is meant. -/

-- A literal: look up the variable, and flip it if the literal is negative.
def evalLit (a : Assignment) : Lit → Bool
  | .pos n => a n
  | .neg n => !(a n)

-- A clause is true when at least one of its literals is true.
def evalClause (a : Assignment) : Clause → Bool
  | [] => false                                 -- no literals: none of them can be true
  | l :: c => evalLit a l || evalClause a c     -- the first literal, or one of the rest

-- A CNF is true when every clause is true.
def evalCNF (a : Assignment) : CNF → Bool
  | [] => true                                  -- no clauses: none of them can be false
  | c :: φ => evalClause a c && evalCNF a φ     -- the first clause, and all the rest

/-! What Lean computes for `evalClause a clause1`, where `a` makes only x₁ true:

    evalClause a [.pos 0, .neg 1]
  = evalLit a (.pos 0) || evalClause a [.neg 1]
  = a 0 || (evalLit a (.neg 1) || evalClause a [])
  = false || (!(a 1) || false)
  = false || (false || false)
  = false

Type `φ` as `\phi`. -/

#eval evalClause (fun n => n == 1) clause1    -- expect: false
#eval evalClause (fun _ => true) clause1      -- expect: true

/-! ### The tree and the list say the same thing

`(x, y)` is a pair. Below, each line evaluates the tree `exactlyOne` from 1.3 and the CNF
`exactlyOneCNF` under the same assignment, and shows both answers side by side. -/

#eval (exactlyOne.eval (fun n => n == 0), evalCNF (fun n => n == 0) exactlyOneCNF)
-- expect: (true, true)
#eval (exactlyOne.eval (fun _ => true), evalCNF (fun _ => true) exactlyOneCNF)
-- expect: (false, false)

/-! Session 2 writes a program that turns any tree into a CNF, and proves that the two always
give the same answer.

### An unsatisfiable CNF

"x₀ is true; x₀ implies x₁; x₁ implies x₂; x₂ is false." Each "implies" is a clause
`¬x ∨ y`, as in `implies_or` (1.1). The facts cannot all hold: x₀ forces x₁, which forces
x₂, but x₂ is false. -/

def chain3 : CNF := [[.pos 0], [.neg 0, .pos 1], [.neg 1, .pos 2], [.neg 2]]

#eval evalCNF (fun _ => true) chain3     -- expect: false   (the last clause fails)
#eval evalCNF (fun _ => false) chain3    -- expect: false   (the first clause fails)

-- **Exercise:** write as a CNF: "at least one of x₀, x₁, x₂ is true; x₀ is false; x₁ is false".
def myCNF : CNF :=
  sorry

-- #eval evalCNF (fun n => n == 2) myCNF    -- expect: true  (uncomment when done)

/-! ## 1.5 Run a solver (10 min; if we run out of time, read it before Session 2)

A brute-force solver tries every assignment of the first `n` variables, `2ⁿ` of them, and
stops at the first one that makes the CNF true.

The three definitions below are the whole solver. **You do not need to read how they work
today.** The optional section at the end of this file explains them. -/

-- Every list of `n` bits: the `2ⁿ` assignments of x₀, ..., xₙ₋₁.
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (allBits n).flatMap fun bs => [false :: bs, true :: bs]

#eval allBits 0
#eval allBits 1
#eval allBits 2
#eval allBits 3

--**Observe and Infer:** What is this function doing?

/-
**`flatMap f`** applies `f` to every element, where `f` returns a list, and joins the results
into one list. Below, each number becomes two numbers: -/

#eval [1, 2, 3].flatMap fun x => [x, x * 10]    -- expect: [1, 10, 2, 20, 3, 30]-/

-- Turn a list of Booleans into an assignment: bit `i` is the value of xᵢ (missing bits are false).
def toAssign (bs : List Bool) : Assignment := fun i => bs.getD i false

/-! **`getD i d`** returns the element at position `i`, counting from `0`. If there is no such
position, it returns the default `d`. -/

#eval [true, false].getD 1 false                 -- expect: false
#eval [true, false].getD 7 false                -- expect: false

#eval [true, false].getD 7 true               -- expect: true

-- Try every assignment of `n` variables; return the first one that makes `φ` true.
def solve (φ : CNF) (n : Nat) : Option (List Bool) :=
  (allBits n).find? fun bs => evalCNF (toAssign bs) φ

/-
**`find? p`** returns the first element that passes the test `p`, or `none`. -/

#eval [1, 2, 3, 4].find? fun x => x > 2         -- expect: some 3
#eval [1, 2, 3, 4].find? fun x => x > 9         -- expect: none

/-! ### `Option`: an answer that may be missing

`solve` returns an `Option (List Bool)`, which is one of two things:

* `some bits`: satisfiable, and `bits` is a satisfying assignment (x₀ first);
* `none`: no assignment of the first `n` variables works, so the CNF is UNSAT. -/

/-Recollect that exactlyOneCNF is the formula `(x₀ ∨ x₁) ∧ (¬x₀ ∨ ¬ x₁)` -/

#eval solve exactlyOneCNF 2

-- It is satisfied for x₀ = True and x₁ = False. 

#eval solve chain3 3           -- expect: none

/-! ### `decide`: a proof by running the solver

`#eval` only *shows* an answer. `decide` runs the same program inside Lean's proof checker,
and turns a "yes" into a proof. Here the program being run is our own solver, so this is a
proof that `chain3` is unsatisfiable. -/

example : solve chain3 3 = none := by
  decide

/-! Try it: replace `chain3` by `exactlyOneCNF` above. `decide` fails, and says why. -/

-- **Exercise:** run the solver on your `myCNF`. Which variable must be true?
-- #eval solve myCNF 3    -- expect: some [false, false, true]  (uncomment when done)

-- **Exercise:** add one clause to `myCNF` so that it becomes unsatisfiable.
def myUnsat : CNF :=
  sorry

-- **Exercise:** prove that it is unsatisfiable (needs your `myUnsat` above).
example : solve myUnsat 3 = none := by
  sorry

/-! ## Before next time

You proved a CNF unsatisfiable by running a solver *inside* Lean, checking all 8 assignments.
With 100 variables that is `2¹⁰⁰` assignments. And every proof today was about *specific*
inputs, or a split into a few cases. Next session: proofs about *all* CNFs, of any size.
Session 3: how real solvers convince Lean without trying every assignment. -/

/-! ## Optional: how the solver works

The solver uses three functions on lists from Lean's library.

**`flatMap f`** applies `f` to every element, where `f` returns a list, and joins the results
into one list. Below, each number becomes two numbers: -/

#eval [1, 2, 3].flatMap fun x => [x, x * 10]    -- expect: [1, 10, 2, 20, 3, 30]

/-! In the same way, `allBits (n+1)` turns every bit list of length `n` into two: one with
`false` in front, and one with `true` in front.

**`find? p`** returns the first element that passes the test `p`, or `none`. -/

#eval [1, 2, 3, 4].find? fun x => x > 2         -- expect: some 3
#eval [1, 2, 3, 4].find? fun x => x > 9         -- expect: none

/-! Lean cannot print a function, so `#eval toAssign [true]` gives an error. That is why
`solve` returns the list of bits, and not the assignment. -/

/-! ## Stretch (for fast finishers) -/

-- **Exercise (stretch):** exclusive or: true when the two inputs differ.
def my_xor (p q : MyBool) : MyBool :=
  sorry

-- #eval my_xor sachcha sachcha      -- expect: SATSMT.S1Ex.MyBool.jhutha  (uncomment when done)

-- **Exercise (stretch):** "exclusive or" means "p and not q, or not p and q" (needs your `my_xor`).
example (p q : MyBool) :
    my_xor p q = my_or (my_and p (negate q)) (my_and (negate p) q) := by
  sorry

-- **Exercise (stretch):** list the variables of a formula (repeats are fine). `++` joins lists.
def Formula.vars : Formula → List Nat
  | _ => sorry

-- #eval formula1.vars    -- expect: [0, 1]  (uncomment when done)

-- **Exercise (stretch):** like `nconj` in 1.3, but with "or": xₙ ∨ (xₙ₋₁ ∨ ... (x₁ ∨ x₀)).
def ndisj (n : Nat) : Formula :=
  sorry

-- #eval ndisj 1    -- expect: SATSMT.S1Ex.Formula.or (SATSMT.S1Ex.Formula.var 1) (SATSMT.S1Ex.Formula.var 0)  (uncomment when done)

-- Fun extra: notation. `local` keeps it inside this file.
local infixr:35 " ∧ₘ " => my_and    -- type \and then \_m
local infixr:30 " ∨ₘ " => my_or

#eval (sachcha ∧ₘ jhutha) ∨ₘ sachcha   -- expect: SATSMT.S1Ex.MyBool.sachcha

end SATSMT.S1Ex
