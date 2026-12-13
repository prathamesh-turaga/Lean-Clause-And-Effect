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

-- **TO DO:** "nand" is "not and": `false` only when both inputs are `true`.
def nand (a b : Bool) : Bool :=
 ! (a && b)

 -- **Correction**: Change this example to an arithmetic example


-- **Suggest**: a simple eval to test it on some values
-- #eval nand true true     -- expect: false  (uncomment when done)
-- #eval nand true false    -- expect: true  (uncomment when done)

/-! ## 1.1 Build your own truth values (15 min)

Lean already has `Bool`. We build our own copy first, so nothing is magic.

### Syntax: a new type with `inductive`

    inductive MyBool where
      | sanchi
      | jhutho

This says: a `MyBool` is `sanchi` (true) or `jhutho` (false), and *nothing else*. Each line
after a `|` is a **constructor**, a way of building a value. A SAT solver's truth values are
no more than this. -/


inductive MyBool where
  | sanchi
  | jhutho
  deriving Repr, DecidableEq


/- ### The line `deriving Repr, DecidableEq` asks Lean to write two helpers for us: how to print a
`MyBool`, and a small decision procedure which enables testing  how to decide whether two of them are equal. This is a fairly simple for a two constant type and can be done on our own.

### Writing functions by cases: a function by cases

Consider a simple function on negate, which is given below:

    def negate : MyBool → MyBool
      | sanchi => jhutho
      | jhutho => sanchi

`MyBool → MyBool` is the type of functions from `MyBool` to `MyBool` (type `→` as `\to`).
Each line reads "pattern `=>` result". Lean checks that no case is missing. Delete one line
and see what it says.

The same thing can name the argument first and then inspect it with `match`:

    def negate (p : MyBool) : MyBool :=
      match p with
      | sanchi => jhutho
      | jhutho => sanchi

With two arguments, patterns are separated by commas, and `_` matches anything. -/


-- `open` lets us write `sanchi` instead of `MyBool.sanchi`.
-- Without it, Lean reads a bare `sanchi` in a pattern as a new variable!
open MyBool

def negate : MyBool → MyBool
  | sanchi => jhutho
  | jhutho => sanchi

-- Lean prints the full name: `SATSMT.S1Ex.MyBool.jhutho` is our `jhutho`.
#eval negate sanchi             -- expect: SATSMT.S1Ex.MyBool.jhutho

/-! Now "and", three times. First spell out all four cases. -/

def naive_and : MyBool → MyBool → MyBool
  | sanchi, sanchi => sanchi
  | sanchi, jhutho => jhutho
  | jhutho, sanchi => jhutho
  | jhutho, jhutho => jhutho

#eval naive_and sanchi jhutho   -- expect: SATSMT.S1Ex.MyBool.jhutho

-- Shorter: `_` is a wildcard that matches anything.
def shorter_and : MyBool → MyBool → MyBool
  | sanchi, sanchi => sanchi
  | _, _ => jhutho

#eval shorter_and sanchi sanchi -- expect: SATSMT.S1Ex.MyBool.sanchi

-- Shortest: look only at `p`.
def my_and (p q : MyBool) : MyBool :=
  match p with
  | sanchi => q
  | jhutho => jhutho

#eval my_and sanchi jhutho      -- expect: SATSMT.S1Ex.MyBool.jhutho

def my_or (p q : MyBool) : MyBool :=
  match p with
  | sanchi => sanchi
  | jhutho => q

#eval my_or jhutho sanchi       -- expect: SATSMT.S1Ex.MyBool.sanchi

/-! ### Implication, twice

`p → q` is false only when `p` is true and `q` is false. Define it in two different ways.
In the next section you prove that the two agree. -/

-- **TO DO:** implication by cases. Do not call `negate` or `my_or` here.
def my_implies (p q : MyBool) : MyBool :=
  sorry

-- #eval my_implies sanchi jhutho  -- expect: SATSMT.S1Ex.MyBool.jhutho  (uncomment when done)
-- #eval my_implies jhutho jhutho  -- expect: SATSMT.S1Ex.MyBool.sanchi  (uncomment when done)

-- **TO DO:** implication as "not p, or q". No `match`: call `negate` and `my_or`.
def implies_or (p q : MyBool) : MyBool :=
  sorry

-- #eval implies_or sanchi jhutho  -- expect: SATSMT.S1Ex.MyBool.jhutho  (uncomment when done)

/-! ## 1.2 First proofs: `rfl`, `cases`, `simp`, `<;>` (20 min)

Three versions of "and". Do they do the same thing? `#eval` can test a few inputs; a proof
covers *all* of them. An equivalence checker asks a SAT solver the same question: "is there an
input on which the two programs differ?"

### Stating and proving

Assume that we want to prove that negation of the negation of a Boolean proposition is the proposition itself. We can state the claim (not the proof yet), using the following syntax:

    example (p : MyBool) : negate (negate p) = p := by
      ...

* `example` states something without giving it a name. `theorem my_name` gives it a name.
* `(p : MyBool)` is what we are given: an arbitrary `p` of the type `MyBool`.
* After the `:` comes the claim.
* `by` starts a **tactic proof**: a list of instructions, one per line, indented. -/

/- ### The goal

Put your cursor inside a proof. The infoview shows the **goal state**:

    p : MyBool
    ⊢ negate (negate p) = p

Above the `⊢` is what you *have*. After the `⊢` is what you must *prove*. A tactic changes
the goal. When the infoview says "No goals", you are done. -/

example (p : MyBool) : negate (negate p) = p := by
  cases p with
  | sanchi =>
    simp[negate]
  | jhutho =>
    simp[negate]

-- Pause a second: Observe and attempt to infer what each line is doing. Cross check it with the definition below.

/- ### `cases`: one goal per constructor

With an unknown `p`, `negate p` cannot compute: which line of `negate` applies? `cases p`
splits the proof into one goal for each constructor of `p`:

    ⊢ negate (negate sanchi) = sanchi      -- case sanchi
    ⊢ negate (negate jhutho) = jhutho      -- case jhutho

### `simp`: simplify

`simp [f, g]` rewrites the goal with the definitions of `f` and `g`, and other simple facts,
until it cannot go further. If what is left is obviously true, the goal is closed.

### `<;>`: on every goal

`t <;> s` runs `t`, then runs `s` on *every* goal that `t` produced. -/


/- Notice above that the proofs above for both the cases, are similar, so we can use the following syntactic suger to club the above two cases-/

example (p : MyBool) : negate (negate p) = p := by
  cases p <;> simp[negate]


/-
### `rfl`: compute both sides

Actually we just cheated you with the above proof, there are many simpler ways of proving the above rule using more powerful tactics. Though cases are quite useful often enough that it deserved an introduction. One of the tactics, one can directly apply to the above example is `rfl`. `rfl` (for "reflexivity") proves `A = B` when both sides compute to the same value. -/

example : negate (negate sanchi) = sanchi := by
  rfl




-- Watch the infoview as you move down through each proof.

-- One input: just compute.


-- Every input: split into the two cases.


-- The same proof, shorter. Forget `<;>` and `simp` only works on the first goal.
example (p : MyBool) : negate (negate p) = p := by
  cases p <;> simp [negate]

--**TO DO:** Try to prove the following using the cases method **
example (p : MyBool) : negate (negate (negate p)) = negate p := by sorry

/- We can generalise the above to two adjectives, for instance : -/
example (p q : MyBool) : my_and p q = negate (my_or (negate p) (negate q)) := by
 cases p <;> cases q <;> simp[negate, my_or, my_and]



-- **TO DO:** your two implications agree (needs your `my_implies` and `implies_or`).
-- Hint: split on `p`, then on `q`, and give `simp` the names of all the definitions involved.
example (p q : MyBool) : my_implies p q = implies_or p q := by
  sorry

-- **TO DO:** the naive and the short "and" agree. Hint: split on `p`, then on `q`.
example (p q : MyBool) : naive_and p q = my_and p q := by
  sorry

/-! ## 1.3 Formulas as trees (15 min)

An `inductive` type can contain itself, which gives us trees. A propositional formula is a
tree: variables at the leaves, connectives inside. From here on we switch to Lean's `Bool`.

### Syntax: constructors with arguments

    inductive Formula where
      | var (n : Nat)
      | not (f : Formula)
      | and (f g : Formula)
      | or (f g : Formula)

So `Formula.var 0` is the variable x₀, and `Formula.not (Formula.var 0)` is ¬x₀. When Lean
already knows the type (how?) it expects, you may drop the prefix and write `.not (.var 0)`.

### Syntax: `abbrev`

`abbrev Assignment := Nat → Bool` gives a shorter name to a type. An assignment is a function
that takes a variable number and returns its truth value.

### Syntax: recursion and dot notation

A function on trees calls itself on the subtrees. Because the function is *named*
`Formula.eval`, you may write `f.eval a` to mean `Formula.eval a f`.

### Syntax: `fun`

`fun n => n == 0` is a function without a name: given `n`, answer whether `n` equals `0`.
(`==` is a test that returns a `Bool`; `=` is a claim that you prove.) -/

abbrev Assignment := Nat → Bool

inductive Formula where
  | var (n : Nat)
  | not (f : Formula)
  | and (f g : Formula)
  | or (f g : Formula)
  deriving Repr, DecidableEq

/- **TO ADD**: Examples of formulae written using the above language.  -/


--Given a formulat and a choice of assigment, which maps variables to Boolean values, we will now evaluate our formulae using Formula.eval function below.

-- A recursive function follows the shape of the tree.
-- `f.eval a` means "the value of the formula `f` under the assignment `a`".
def Formula.eval (a : Assignment) : Formula → Bool
  | .var n => a n                       -- a variable: look up its value in `a`
  | .not f => !(f.eval a)               -- "not f": find the value of `f`, then flip it with `!`
  | .and f g => f.eval a && g.eval a    -- "f and g": find both values, combine with `&&`
  | .or f g => f.eval a || g.eval a     -- "f or g": find both values, combine with `||`

--Correction: Examples are unclear here, can we do something simpler and more interesting right away. Like a function which takes all the values to true or false and checking how a formula evalues under that.

-- x₀ ∧ ¬x₁
def formula1 : Formula := .and (.var 0) (.not (.var 1))

-- `fun n => ...` is a function without a name. This one makes only x₀ true.
#eval formula1.eval (fun _ => true) = false

--**Try Above:** replace _ with an n and see what happens

  -- expect: true

-- The same fact, now as a proof.
example : formula1.eval (fun _ => true) = false := by rfl


-- **TO Add:** Explicitly list the size of a single variable formula below.

-- **TO DO:** count the nodes of a formula (variables and connectives).
-- Replace the placeholder line by one line per constructor, as in `Formula.eval` above.
def Formula.size : Formula → Nat
  | _ => sorry

-- #eval formula1.size    -- expect: 4  (uncomment when done)

-- **TO DO:** check your `size` with a proof (needs your `Formula.size` above).
example : formula1.size = 4 := by
  sorry

/-! ## 1.4 CNF as lists (15 min)

Solvers do not take trees. They take CNF: a list of clauses, each a list of literals.

### Syntax: lists

* `[]` is the empty list, `[1, 2, 3]` is a list of three numbers.
* `x :: xs` is the list with first element `x`, followed by the list `xs`.
* `xs ++ ys` joins two lists.
* `xs.length` is the number of elements: `[1, 2, 3].length` is `3`.
* `List Lit` is the type "list of literals". -/

inductive Lit where
  | pos (n : Nat)
  | neg (n : Nat)
  deriving Repr, DecidableEq

abbrev Clause := List Lit
-- abbrev is esentially giving us syntax sugar for a List of Lit. Under def, an abbrev automatically unfolds to the core definition without invocation of its definition.

abbrev CNF := List Clause

/-
### Syntax: asking about all the elements

**To Add** What are c and f and φ below.

* `c.any f` asks "does `f` hold for **some** element of `c`?" That is a clause.
* `φ.all f` asks "does `f` hold for **every** element of `φ`?" That is a formula.

So `c.any (Lit.eval a)` reads "some literal of `c` is true under `a`".

`Clause.eval a` with only `a` supplied is itself a function, still waiting for the clause.
This is called **partial application**, and it is why `φ.all (Clause.eval a)` makes sense.

Type `φ` as `\phi`. -/



def Lit.eval (a : Assignment) : Lit → Bool
  | .pos n => a n
  | .neg n => !a n

def Clause.eval (a : Assignment) (c : Clause) : Bool := c.any (Lit.eval a)
def CNF.eval (a : Assignment) (φ : CNF) : Bool := φ.all (Clause.eval a)

#eval Clause.eval (fun _ => true) [.neg 0, .pos 1]             -- expect: true
#eval CNF.eval (fun _ => true) [[.pos 0], [.neg 1]]            -- expect: false

-- A warm-up encoding: 2 pigeons, 2 holes. Variable `2*i + h` says "pigeon i is in hole h".
def pigeonhole22 : CNF :=
  [ [.pos 0, .pos 1], [.pos 2, .pos 3],   -- each pigeon is in some hole
    [.neg 0, .neg 2],                     -- hole 0 does not hold both
    [.neg 1, .neg 3] ]                    -- hole 1 does not hold both

-- Putting every pigeon in every hole breaks the "does not hold both" clauses.
example : CNF.eval (fun _ => true) pigeonhole22 = false := by
  rfl

-- **TO DO:** 3 pigeons (0, 1, 2) and 2 holes (0, 1). Variable `2*i + h` as above.
-- Each pigeon is in some hole, and no hole has two pigeons.
def pigeonhole32 : CNF :=
  sorry

-- #eval pigeonhole32.length    -- expect: 9  (uncomment when done)

/-! ## 1.5 A brute-force solver, and a proof of UNSAT (15 min)

Try all `2ⁿ` assignments. We list them as lists of bits, then turn each into a function.

### Syntax: recursion on numbers

A `Nat` is either `0` or `n+1` for some `n`, so we can define a function by those two cases.

### Syntax: `Option`

`Option α` is either `some x` (found) or `none` (not found). Our solver will answer with an
`Option`: `some bits` means satisfiable, with `bits` a satisfying assignment, and `none` means
UNSAT.

Lean cannot print a function, so `#eval toAssign [true]` shows an error. That is why `solve`
returns the list of bits. -/

/-! ### Three list functions the solver needs

**`flatMap f`** applies `f` to every element, where `f` returns a list, and joins the results
into one list. Below, each number becomes two numbers: -/

#eval [1, 2, 3].flatMap fun x => [x, x * 10]    -- expect: [1, 10, 2, 20, 3, 30]

/-! In the same way we get all bit lists of length `n+1`: each list of length `n` becomes two,
one with `false` in front and one with `true` in front.

**`find? p`** returns the first element that passes the test `p`. -/

#eval [1, 2, 3, 4].find? fun x => x > 2         -- expect: some 3
#eval [1, 2, 3, 4].find? fun x => x > 9         -- expect: none

/-! **`getD i d`** returns the element at position `i`, counting from `0`. If there is no such
position, it returns the default `d`. -/

#eval [true, false].getD 1 true                 -- expect: false
#eval [true, false].getD 7 true                 -- expect: true

def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (allBits n).flatMap fun bs => [false :: bs, true :: bs]

#eval allBits 2    -- expect: [[false, false], [true, false], [false, true], [true, true]]

def toAssign (bs : List Bool) : Assignment := fun i => bs.getD i false

def solve (φ : CNF) (n : Nat) : Option (List Bool) :=
  (allBits n).find? fun bs => φ.eval (toAssign bs)

#eval solve pigeonhole22 4    -- expect: some [false, true, true, false]
-- #eval solve pigeonhole32 6    -- expect: none  (uncomment when done)

/-! ### `decide`: run a decision procedure

Some claims are yes/no questions that a program can answer: are these two lists equal? is this
`Option` equal to `none`? `decide` runs that program inside Lean's proof checker, and a "yes"
becomes a proof. Here the program being run is *our own solver*.

    ⊢ solve pigeonhole22 4 = some [false, true, true, false]     -- `decide` closes this

If the answer is "no", `decide` fails and says the claim is false. Try changing a bit. -/

example : solve pigeonhole22 4 = some [false, true, true, false] := by
  decide

-- **TO DO:** prove that 3 pigeons do not fit in 2 holes (needs your `pigeonhole32`).
example : solve pigeonhole32 6 = none := by
  sorry

/-! ## Before next time

You just proved a formula UNSAT by running a solver *inside* Lean, checking all 64
assignments. With 100 variables that is `2¹⁰⁰` assignments. And every proof today was about
*specific* inputs or a two-case split. Next session: proofs about *all* formulas, of any size.
Session 3: how real solvers convince Lean without trying every assignment. -/

/-! ## Stretch (for fast finishers) -/

-- **TO DO:** (stretch) exclusive or: true when the two inputs differ.
def my_xor (p q : MyBool) : MyBool :=
  sorry

-- #eval my_xor sanchi sanchi      -- expect: SATSMT.S1Ex.MyBool.jhutho  (uncomment when done)

-- **TO DO:** (stretch) De Morgan for "or".
example (p q : MyBool) : negate (my_or p q) = my_and (negate p) (negate q) := by
  sorry

-- **TO DO:** (stretch) list the variables of a formula (repeats are fine). `++` joins lists.
def Formula.vars : Formula → List Nat
  | _ => sorry

-- #eval formula1.vars    -- expect: [0, 1]  (uncomment when done)

-- **TO DO:** (stretch) negate a formula by pushing `not` inward:
-- ¬(f ∧ g) becomes ¬f ∨ ¬g, ¬(f ∨ g) becomes ¬f ∧ ¬g, ¬¬f becomes f.
-- Session 2 proves that your definition is correct.
def Formula.pushNeg : Formula → Formula
  | _ => sorry

-- #eval formula1.pushNeg    -- expect: SATSMT.S1Ex.Formula.or (SATSMT.S1Ex.Formula.not (SATSMT.S1Ex.Formula.var 0)) (SATSMT.S1Ex.Formula.var 1)  (uncomment when done)

-- **TO DO:** (stretch) 3-colour a triangle. Variable `3*v + c` says "vertex v has colour c".
-- Then check it is satisfiable: `(solve triangle3col 9).isSome = true := by decide`.
-- (`x.isSome` is `true` when the `Option` `x` is a `some`, and `false` when it is `none`.)
def triangle3col : CNF :=
  sorry

-- Fun extra: notation. `local` keeps it inside this file.
local infixr:35 " ∧ₘ " => my_and    -- type \and then \_m
local infixr:30 " ∨ₘ " => my_or

#eval (sanchi ∧ₘ jhutho) ∨ₘ sanchi   -- expect: SATSMT.S1Ex.MyBool.sanchi

end SATSMT.S1Ex
