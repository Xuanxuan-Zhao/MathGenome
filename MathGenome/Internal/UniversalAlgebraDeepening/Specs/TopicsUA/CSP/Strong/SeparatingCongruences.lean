import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! The maximal separating congruences of SA09. -/

namespace TopicsUA.CSP.Strong.SeparatingCongruencesSpec

open UniversalAlgebra StepsSpec
open OperationIdentitiesSpec (signature)

universe u

/-- Each maximal congruence separating the multiple restriction from (D) after
saturation is an intersection of congruences of the specified dividing type
whose least strict extensions contain the square of the parent. -/
def separatingCongruences : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}
    {t : DividingType} {B C D : Set A} {δ : Congruence M},
    isStrong M () B → isStrong M () D → multipleStep (M := M) () t C B →
    Disjoint C D → (B ∩ D).Nonempty →
    Disjoint (saturation δ C) D →
    (∀ η : Congruence M, δ ≤ η → Disjoint (saturation η C) D → η ≤ δ) →
    ∃ Γ : Set (Congruence M),
      (∀ τ ∈ Γ, dividingType t τ ∧ B ×ˢ B ⊆ leastExtension τ) ∧ δ = sInf Γ

end TopicsUA.CSP.Strong.SeparatingCongruencesSpec
