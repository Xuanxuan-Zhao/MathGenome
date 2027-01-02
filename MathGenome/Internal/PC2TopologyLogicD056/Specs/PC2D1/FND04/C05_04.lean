import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SynCCC

namespace PC2D1.FND04.SynCCC
open Evidence Evidence.Equations
universe u
noncomputable section
variable {Atom : Type u}

def product : List (Nat × Ty Atom) → Ty Atom
  | [] => .one
  | e :: l => .prod (product l) e.2

open Classical in
def nested (S : Action Atom) (x : Nat) (A : Ty Atom) :
    (l : List (Nat × Ty Atom)) → (x,A) ∈ l → Hom (product l) A
  | [], h => False.elim (List.not_mem_nil h)
  | e :: l, h =>
    if he : (x,A) = e then
      by subst e; exact q (product l) A
    else
      comp S (p (product l) e.2) (nested S x A l ((List.mem_cons.mp h).resolve_left he))

def projections (S : Action Atom) (Γ : Ctx Atom) : Tuple (input (product Γ.entries)) Γ :=
  fun x A m => nested S x A Γ.entries m

/-- The chosen quotient CCC interprets each atom as its own type.
HEq accounts for the recursive computation of the two endpoint types. -/
def Represents (S : Action Atom) (L : Laws S) : Prop :=
  letI := category S L
  let D := chosen S L
  (∀ A : Ty Atom, D.ty Ty.atom A = A) ∧
  (∀ Γ : Ctx Atom, D.context Ty.atom Γ = product Γ.entries) ∧
  ∀ {Γ : Ctx Atom} {A : Ty Atom} (t : Tm Γ A),
    HEq (D.term Ty.atom t) (S.sub (projections S Γ) (cls t))

def Expected.classifying : Prop :=
  ∀ Atom : Type u, ∃ (S : Action Atom) (L : Laws S), Represents S L
end
end PC2D1.FND04.SynCCC
