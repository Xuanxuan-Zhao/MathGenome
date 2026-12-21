import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.SectionChanges
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.PrincipalGluing

open MulOpposite TopologicalSpace
open scoped ContDiff Manifold

namespace Specs.GeoEleven.PrincipalTransitions

open BundleCharts BundleGluing PrincipalGluing SectionChanges

universe uB uH uι uEB uEH uP uEP

/-- Gluing on the quotient of the local products recovers the input transitions
by division between the canonical sections. -/
def principalGluingRecoversTransitionsType : Prop :=
  ∀ {B : Type uB} {H : Type uH} {ι : Type uι} {EB : Type uEB} {EH : Type uEH}
    [TopologicalSpace B] [TopologicalSpace H] [Group H]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    [ChartedSpace EB B] [ChartedSpace EH H] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EH]
    [T2Space B] [T2Space H] [SecondCountableTopology B] [SecondCountableTopology H]
    [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EH) ∞ H] [LieGroup 𝓘(ℝ, EH) ∞ H]
    {U : ι → Opens B} (_cover : ∀ b : B, ∃ i, b ∈ U i)
    (g : ∀ i j, (U i ⊓ U j : Opens B) → H)
    (hId : ∀ i (b : U i), g i i ⟨b, b.property, b.property⟩ = 1)
    (hComp : ∀ i j k {b : B} (hi : b ∈ U i) (hj : b ∈ U j) (hk : b ∈ U k),
      g i j ⟨b, hi, hj⟩ * g j k ⟨b, hj, hk⟩ = g i k ⟨b, hi, hk⟩),
    (∀ i j, ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EH) ∞ (g i j)) →
    let D := leftMultiplicationCocycle g hId hComp
    let P := TotalSpace D
    let s (i : ι) (b : U i) := includeProduct D i (b, 1)
    T2Space P ∧ SecondCountableTopology P ∧
    ∃ C : ChartedSpace (EB × EH) P, letI := C
      IsManifold 𝓘(ℝ, EB × EH) ∞ P ∧
      ∃ A : MulAction Hᵐᵒᵖ P, letI := A
        (∀ i (b : U i) h k, op k • includeProduct D i (b, h) =
          includeProduct D i (b, h * k)) ∧
        SmoothPrincipalBundleValue (EB := EB) (EP := EB × EH) (EH := EH) H (projection D) ∧
        (∀ i, SmoothLocalBundleSectionValue (EB := EB) (EP := EB × EH) (projection D) (U i) (s i)) ∧
        (∀ i j (b : (U i ⊓ U j : Opens B)) h,
          op h • s i ⟨b, b.property.1⟩ = s j ⟨b, b.property.2⟩ ↔ h = g i j b) ∧
        ∃ c : ι → PrincipalBundleChart (EB := EB) (EP := EB × EH) (EH := EH) H (projection D),
          (∀ i, (c i).baseSet = U i) ∧
          (∀ i (b : U i) h, (c i).chart.symm (b.val, h) = includeProduct D i (b, h)) ∧
          (∀ i j (b : (U i ⊓ U j : Opens B)) h,
            (c i).chart ((c j).chart.symm (b.val, h)) = (b.val, g i j b * h)) ∧
          (∀ i j (b : (U i ⊓ U j : Opens B)),
            ((c i).chart (s i ⟨b, b.property.1⟩)).2⁻¹ *
              ((c i).chart (s j ⟨b, b.property.2⟩)).2 = g i j b)

/-- Sections and transitions, converse gluing, and the global section criterion
for smooth principal bundles. -/
def principalTransitionsType : Prop :=
  principalSectionTransitionsType.{uEB, uEP, uEH, uB, uP, uH, uι} ∧
    principalGluingRecoversTransitionsType.{uB, uH, uι, uEB, uEH} ∧
    principalBundleSection_iff_trivialType.{uEB, uEP, uEH, uB, uP, uH}

end Specs.GeoEleven.PrincipalTransitions
