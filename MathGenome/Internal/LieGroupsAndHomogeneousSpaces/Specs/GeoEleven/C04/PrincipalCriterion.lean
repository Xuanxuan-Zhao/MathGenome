import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.PrincipalShear

open Set MulOpposite TopologicalSpace
open scoped ContDiff Manifold

namespace Specs.GeoEleven.PrincipalCriterion

open _root_.GeoEleven
open Specs.GeoEleven.BundleCharts Specs.GeoEleven.PrincipalShear

section
variable {EB EP EH : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {B P H : Type*}
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace P] [ChartedSpace EP P]

/-- The shear onto the equal-projection locus with the induced embedded
manifold structure. The equation specifies its forward map. -/
def ShearDiffeomorphism (H : Type*) [TopologicalSpace H] [ChartedSpace EH H]
    [Group H] [MulAction Hᵐᵒᵖ P] (π : P → B) : Prop :=
  letI : ChartedSpace (EP × EP) (P × P) := prodChartedSpace EP P EP P
  letI : ChartedSpace (EP × EH) (P × H) := prodChartedSpace EP P EH H
  let S : Set (P × P) := {z | π z.1 = π z.2}
  ∃ c : ChartedSpace (PairModel EP EB) S,
    IsSliceAtlas (E := EP × EP) (BaseCoordinates EB) S c ∧
    (letI := c
     IsManifold 𝓘(ℝ, PairModel EP EB) ∞ S ∧
     ∃ e : (P × H) ≃ₘ⟮𝓘(ℝ, EP).prod 𝓘(ℝ, EH), 𝓘(ℝ, PairModel EP EB)⟯ S,
       ∀ z : P × H, (e z).val = (z.1, op z.2 • z.1))
end

/-- Any local section yields the principal chart, with division given by
the second coordinate of the inverse shear. -/
def principalBundleChartOfSectionType : Prop :=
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
    (π : P → B), ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EB) ∞ π → Function.Surjective π →
    SmoothActions.SmoothRightActionValue (E := EH) (G := H) (M := P) 𝓘(ℝ, EP) →
    RightActionOverValue H π →
    letI : ChartedSpace (EP × EP) (P × P) := prodChartedSpace EP P EP P
    letI : ChartedSpace (EP × EH) (P × H) := prodChartedSpace EP P EH H
    let S : Set (P × P) := {z | π z.1 = π z.2}
    ∀ [c : ChartedSpace (PairModel EP EB) S] [IsManifold 𝓘(ℝ, PairModel EP EB) ∞ S],
      IsSliceAtlas (E := EP × EP) (BaseCoordinates EB) S c →
      ∀ (e : (P × H) ≃ₘ⟮𝓘(ℝ, EP).prod 𝓘(ℝ, EH), 𝓘(ℝ, PairModel EP EB)⟯ S),
        (∀ z : P × H, (e z).val = (z.1, op z.2 • z.1)) →
        ∀ (U : Opens B) (s : U → P) (hs : SmoothLocalBundleSectionValue (EB := EB) (EP := EP) π U s),
          ∃ d : PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π,
            d.baseSet = U ∧
            (∀ (b : U) (h : H), d.chart.symm (b.val, h) = op h • s b) ∧
            ∀ (p : P) (hp : π p ∈ U),
              d.chart p =
                (π p, (e.symm ⟨(s ⟨π p, hp⟩, p), hs.2 ⟨π p, hp⟩⟩).2)

/-- The chart and submersion-plus-shear criteria for the given action agree. -/
def principalBundle_iff_shearType : Prop :=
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
    (π : P → B),
    SmoothActions.SmoothRightActionValue (E := EH) (G := H) (M := P) 𝓘(ℝ, EP) →
    RightActionOverValue H π →
    (SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π ↔
      Function.Surjective π ∧ SmoothSubmersion 𝓘(ℝ, EP) 𝓘(ℝ, EB) π ∧
        ShearDiffeomorphism (EB := EB) (EP := EP) (EH := EH) H π)

/-- The submersion and shear criterion yields smooth torsor fibers for the
restricted action, with equivariant orbit diffeomorphisms. -/
def principalBundleFiberOfShearType : Prop :=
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
    (π : P → B), Function.Surjective π → SmoothSubmersion 𝓘(ℝ, EP) 𝓘(ℝ, EB) π →
    SmoothActions.SmoothRightActionValue (E := EH) (G := H) (M := P) 𝓘(ℝ, EP) →
    RightActionOverValue H π →
    ShearDiffeomorphism (EB := EB) (EP := EP) (EH := EH) H π →
    ∃ hπ : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π,
      ∀ b : B, principalBundleFiber π hπ b

end Specs.GeoEleven.PrincipalCriterion
