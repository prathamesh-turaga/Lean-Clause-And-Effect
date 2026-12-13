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
