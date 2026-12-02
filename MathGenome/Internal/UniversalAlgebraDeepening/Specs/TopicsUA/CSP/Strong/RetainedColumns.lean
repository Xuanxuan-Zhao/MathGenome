import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! The full-column assertion of SA05 for two strong restrictions. -/

namespace TopicsUA.CSP.Strong.RetainedColumnsSpec

open UniversalAlgebra StepsSpec
open OperationIdentitiesSpec (signature)

universe u v

def retainedFullColumn : Prop :=
  ∀ {n : ℕ} {A : Type u} {B : Type v} [Finite A] [Finite B]
    {M : Algebra (signature n) A} {N : Algebra (signature n) B}
    {R : Set (A × B)} {C : Set A} {D : Set B}
    (σ : Congruence M) (hC : IsSubuniverse M C),
      AbsorptionSpec.compatible M N R → AbsorptionSpec.subdirect R →
      isStrong M () C → isStrong N () D → (R ∩ (C ×ˢ D)).Nonempty →
      CentersSpec.noProperBinaryAbsorber (quotientImageAlgebra σ hC) →
      CentersSpec.noProperCenter (quotientImageAlgebra σ hC) () →
      (∃ b : B, ∀ q : quotientImage σ C, ∃ a ∈ C,
        σ.quotientMap a = q.val ∧ (a, b) ∈ R) →
      ∃ b ∈ D, ∀ q : quotientImage σ C, ∃ a ∈ C,
        σ.quotientMap a = q.val ∧ (a, b) ∈ R

end TopicsUA.CSP.Strong.RetainedColumnsSpec
