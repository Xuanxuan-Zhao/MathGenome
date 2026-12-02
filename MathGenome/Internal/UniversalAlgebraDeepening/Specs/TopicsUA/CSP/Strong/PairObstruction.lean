import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.CongruenceBridge
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! The two-step case of SA07 in a single ambient algebra. -/

namespace TopicsUA.CSP.Strong.PairObstructionSpec

open UniversalAlgebra
open OperationIdentitiesSpec (signature)

universe u

/-- Two incompatible individual steps have the same type. For dividing
steps the labels determine the ends of the bridge and, in PC type, coincide. -/
def strongPairObstruction : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}
    {B₁ B₂ C₁ C₂ : Set A} {T₁ T₂ : StepsSpec.StepType M},
    let individual : StepsSpec.StepType M → Prop
      | .BA | .C | .S | .L _ | .PC _ => True
      | .D _ | .multiple _ => False
    individual T₁ → individual T₂ →
    StepsSpec.isStrong M () B₁ → StepsSpec.isStrong M () B₂ →
    StepsSpec.isStep () T₁ C₁ B₁ → StepsSpec.isStep () T₂ C₂ B₂ →
    C₁ ∩ C₂ = ∅ → (C₁ ∩ B₂).Nonempty → (B₁ ∩ C₂).Nonempty →
    let hasBridge := fun (σ τ : Congruence M) =>
      ∃ R : Set ((A × A) × (A × A)),
        Bridges.Spec.IsBridge σ τ R ∧
        Bridges.Spec.diagonal R = {p | Relation.Comp σ τ p.1 p.2}
    (T₁ = .BA ∧ T₂ = .BA) ∨ (T₁ = .C ∧ T₂ = .C) ∨
      (∃ σ τ, T₁ = .L σ ∧ T₂ = .L τ ∧ hasBridge σ τ) ∨
      (∃ σ τ, T₁ = .PC σ ∧ T₂ = .PC τ ∧ hasBridge σ τ ∧ σ = τ)

end TopicsUA.CSP.Strong.PairObstructionSpec
