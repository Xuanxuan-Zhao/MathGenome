import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.BundleGluing
import Mathlib.Geometry.Manifold.Algebra.LieGroup

open Set TopologicalSpace MulOpposite
open scoped ContDiff Manifold

namespace Specs.GeoEleven.PrincipalGluing

open BundleGluing BundleCharts

/-- Left multiplication by the transition functions, from chart j to chart i. -/
def leftMultiplicationCocycle {B H ι : Type*} [TopologicalSpace B] [Group H]
    {U : ι → Opens B} (g : ∀ i j, (U i ⊓ U j : Opens B) → H)
    (hId : ∀ i (b : U i), g i i ⟨b, b.property, b.property⟩ = 1)
    (hComp : ∀ i j k {b : B} (hi : b ∈ U i) (hj : b ∈ U j) (hk : b ∈ U k),
      g i j ⟨b, hi, hj⟩ * g j k ⟨b, hj, hk⟩ = g i k ⟨b, hi, hk⟩) :
    Cocycle U H where
  change i j b h := g i j b * h
  identity i b h := by rw [hId, one_mul]
  comp := by
    intro i j k b hi hj hk h
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * h) (hComp i j k hi hj hk))

/-- Smooth principal gluing on the quotient of the given local products.
The canonical sections are the classes of the local identity elements. -/
def principalGluingType : Prop :=
  ∀ {B H ι EB EH : Type*}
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
        (∃ c : ι → PrincipalBundleChart (EB := EB) (EP := EB × EH) (EH := EH) H (projection D),
          (∀ i, (c i).baseSet = U i) ∧
          (∀ i (b : U i) h, (c i).chart.symm (b.val, h) = includeProduct D i (b, h)) ∧
          (∀ i j (b : (U i ⊓ U j : Opens B)) h,
            (c i).chart ((c j).chart.symm (b.val, h)) = (b.val, g i j b * h))) ∧
        (∀ i, SmoothLocalBundleSectionValue (EB := EB) (EP := EB × EH) (projection D) (U i) (s i)) ∧
        (∀ i j (b : (U i ⊓ U j : Opens B)) h,
          s j ⟨b, b.property.2⟩ = op h • s i ⟨b, b.property.1⟩ ↔ h = g i j b)

end Specs.GeoEleven.PrincipalGluing
