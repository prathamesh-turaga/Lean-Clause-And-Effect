/-! Shared definitions for Sessions 2 and 3: the same definitions you write in Session 1.
On live.lean-lang.org, paste this file above a Session 2/3 file and delete its `import` lines
for `SATSMT.Basic`. -/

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
