import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.PrincipalCriterion

open Set MulOpposite TopologicalSpace
open scoped ContDiff Manifold

namespace Specs.GeoEleven.SectionChanges

open Specs.GeoEleven.BundleCharts

/-- Local sections determine unique smooth transitions. They satisfy the normalized
cocycle identities, and a smooth change of section acts by the usual gauge formula. -/
def principalSectionTransitionsType : Prop :=
  ∀ {EB EP EH : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
    {B P H : Type*}
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [ChartedSpace EB B]
    [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [ChartedSpace EP P]
    [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [ChartedSpace EH H]
    [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EP) ∞ P]
    [Group H] [LieGroup 𝓘(ℝ, EH) ∞ H] [MulAction Hᵐᵒᵖ P]
    (π : P → B), SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π →
    ∀ {ι : Type*} (U : ι → Opens B) (s : ∀ i, U i → P),
      (∀ i, SmoothLocalBundleSectionValue (EB := EB) (EP := EP) π (U i) (s i)) →
      ∃ g : ∀ i j, ↥(U i ⊓ U j) → H,
        (∀ i j, ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EH) ∞ (g i j)) ∧
        (∀ i j (b : B) (hi : b ∈ U i) (hj : b ∈ U j) (a : H),
          op a • s i ⟨b, hi⟩ = s j ⟨b, hj⟩ ↔ a = g i j ⟨b, hi, hj⟩) ∧
        (∀ i (b : B) (hi : b ∈ U i), g i i ⟨b, hi, hi⟩ = 1) ∧
        (∀ i j k (b : B) (hi : b ∈ U i) (hj : b ∈ U j) (hk : b ∈ U k),
          g i j ⟨b, hi, hj⟩ * g j k ⟨b, hj, hk⟩ = g i k ⟨b, hi, hk⟩) ∧
        ∀ (h : ∀ i, U i → H), (∀ i, ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EH) ∞ (h i)) →
          let s' (i : ι) (b : U i) := op (h i b) • s i b
          let g' (i j : ι) (b : ↥(U i ⊓ U j)) :=
            (h i ⟨b.val, b.property.1⟩)⁻¹ * g i j b * h j ⟨b.val, b.property.2⟩
          (∀ i, SmoothLocalBundleSectionValue (EB := EB) (EP := EP) π (U i) (s' i)) ∧
          (∀ i j, ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EH) ∞ (g' i j)) ∧
          ∀ i j (b : B) (hi : b ∈ U i) (hj : b ∈ U j) (a : H),
            op a • s' i ⟨b, hi⟩ = s' j ⟨b, hj⟩ ↔ a = g' i j ⟨b, hi, hj⟩

/-- A smooth section exists exactly when the bundle is smoothly and equivariantly
isomorphic over the base to the product bundle. -/
def principalBundleSection_iff_trivialType : Prop :=
  ∀ {EB EP EH : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
    {B P H : Type*}
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [ChartedSpace EB B]
    [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [ChartedSpace EP P]
    [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [ChartedSpace EH H]
    [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EP) ∞ P]
    [Group H] [LieGroup 𝓘(ℝ, EH) ∞ H] [MulAction Hᵐᵒᵖ P]
    (π : P → B), SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π →
    ((∃ s : B → P, SmoothBundleSectionValue (EB := EB) (EP := EP) π s) ↔
      ∃ e : P ≃ₘ⟮𝓘(ℝ, EP), 𝓘(ℝ, EB).prod 𝓘(ℝ, EH)⟯ (B × H),
        (∀ p, (e p).1 = π p) ∧
        ∀ (p : P) (h : H), e (op h • p) = ((e p).1, (e p).2 * h))

end Specs.GeoEleven.SectionChanges
