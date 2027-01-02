import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MuSemantics

namespace PC2D1.FND04.Mu.Expected
universe u v

def den_preimage : Prop :=
  ∀ (M : Modal.Model.{u}) (N : Modal.Model.{v}) (π : M.W → N.W),
    (∀ a b, M.R a b → N.R (π a) (π b)) →
    (∀ a y, N.R (π a) y → ∃ b, M.R a b ∧ π b = y) →
    (∀ p, M.val p = π ⁻¹' N.val p) →
    ∀ (A : Formula) (ρ : Env M) (σ : Env N),
      (∀ x ∈ A.fv, ρ x = π ⁻¹' σ x) →
      den M A ρ = π ⁻¹' den N A σ

def closed_bisim : Prop :=
  ∀ (M : Modal.Model.{u}) (N : Modal.Model.{v}) (Z : M.W → N.W → Prop),
    Modal.Model.Bisimulation Set.univ M N Z →
    ∀ (a : M.W) (b : N.W), Z a b →
      ∀ A : Formula, A.Closed → ∀ (ρ : Env M) (σ : Env N),
        (a ∈ den M A ρ ↔ b ∈ den N A σ)

end PC2D1.FND04.Mu.Expected
