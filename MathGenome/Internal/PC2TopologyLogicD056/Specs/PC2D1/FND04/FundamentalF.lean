import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C02_06

namespace PC2D1.FND04.FundamentalF
open Poly CandidateOps
universe u
variable {O : Type u}

abbrev Env (O : Type u) := Nat → Set (Tm O)

def replace {α : Type u} (ρ : Nat → α) (X : Nat) (v : α) (Y : Nat) :=
  if Y = X then v else ρ Y

/-- The stack supplies meanings for pointers, independently of free names. -/
def eval {n : Nat} (ρ : Env O) (b : Fin n → Set (Tm O)) : TypeTree O n → Set (Tm O)
  | .atom _ => {M | SN M}
  | .var (.free X) => ρ X
  | .var (.bound i) => b i
  | .arr A B => arrow (eval ρ b A) (eval ρ b B)
  | .all A => quant fun _ R => eval ρ (Fin.cases R.val b) A

def interp (ρ : Env O) (A : Ty O) := eval ρ Fin.elim0 A

def occurs {n : Nat} (X : Nat) : TypeTree O n → Prop
  | .atom _ | .var (.bound _) => False
  | .var (.free Y) => Y = X
  | .arr A B => occurs X A ∨ occurs X B
  | .all A => occurs X A

namespace Expected
def interpType := {O : Type u} → Env O → Ty O → Set (Tm O)
def candidate : Prop := ∀ {O : Type u} (ρ : Env O), (∀ X, Candidate (ρ X)) →
  ∀ A, Candidate (interp ρ A)
def support : Prop := ∀ {O : Type u} (ρ τ : Env O) (A : Ty O),
  (∀ X, occurs X A → ρ X = τ X) → interp ρ A = interp τ A
def forallInterp : Prop := ∀ {O : Type u} (ρ : Env O) (X : Nat) (A : Ty O),
  interp ρ (Ty.forallTy X A) = quant fun _ R => interp (replace ρ X R.val) A
def semanticSubst : Prop := ∀ {O : Type u} (ρ : Env O) (X : Nat) (A B : Ty O),
  interp ρ (A.subst (tyOne X B)) = interp (replace ρ X (interp ρ B)) A
def fundamental : Prop := ∀ {O : Type u} {s : Fragment} {Δ : Delta} {Γ : Gamma O}
  {M : Tm O} {C : Ty O}, HasType s Δ Γ M C →
  ∀ (ρ : Env O) (θ : Nat → Ty O) (σ : Nat → Tm O), (∀ X, Candidate (ρ X)) →
  (∀ x A, (x,A) ∈ Γ → σ x ∈ interp ρ A) → M.subst θ σ ∈ interp ρ C
end Expected
end PC2D1.FND04.FundamentalF
