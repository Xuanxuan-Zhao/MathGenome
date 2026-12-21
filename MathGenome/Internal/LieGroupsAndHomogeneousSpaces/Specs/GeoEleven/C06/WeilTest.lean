import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.HaarProbability
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Analysis.Complex.Basic

open Set MeasureTheory
open scoped Pointwise Manifold ContDiff CompactlySupported

namespace Specs.GeoEleven.C06.WeilTest

/-- The common closed fiber support over a compact set of representatives. -/
def uniformFiberSupportType : Prop :=
  ∀ {G X 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TopologicalSpace X] [RCLike 𝕜]
    (H : Subgroup G) (f : C_c(G, 𝕜)) (s : X → G) (K : Set X),
    IsClosed (H : Set G) → IsCompact K → ContinuousOn s K →
    let L : Set H := Subtype.val ⁻¹' ((s '' K)⁻¹ * tsupport (f : G → 𝕜))
    IsCompact L ∧ ∀ x ∈ K, tsupport (fun h : H => f (s x * (h : G))) ⊆ L

/-- Evaluation on every representative, closed support, and equivariance for
the left action, with the action on functions given by inverse pullback. -/
def IsFiberAverage {G 𝕜 : Type*} [Group G] [TopologicalSpace G] [RCLike 𝕜]
    {H : Subgroup G} [MeasurableSpace H] (μ : Measure H)
    (T : C_c(G, 𝕜) →ₗ[𝕜] C_c(G ⧸ H, 𝕜)) : Prop :=
  (∀ (f : C_c(G, 𝕜)) (g : G), T f (g : G ⧸ H) = ∫ h : H, f (g * (h : G)) ∂μ) ∧
  (∀ f, tsupport (T f : G ⧸ H → 𝕜) ⊆ QuotientGroup.mk '' tsupport (f : G → 𝕜)) ∧
  (∀ (a : G) (f f' : C_c(G, 𝕜)), (∀ g : G, f' g = f (a⁻¹ * g)) →
    ∀ x : G ⧸ H, T f' x = T f (a⁻¹ • x))

/-- Positive real averaging and its complexification on the same quotient. -/
def HasWeilTest {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} [MeasurableSpace H] (μ : Measure H) : Prop :=
  ∃ (T : C_c(G, ℝ) →ₗ[ℝ] C_c(G ⧸ H, ℝ)) (TC : C_c(G, ℂ) →ₗ[ℂ] C_c(G ⧸ H, ℂ)),
    IsFiberAverage μ T ∧ IsFiberAverage μ TC ∧
    (∀ f, 0 ≤ f → 0 ≤ T f) ∧
    (∀ (f : C_c(G, ℂ)) (x : G ⧸ H),
      (TC f x).re = T (f.compLeft ⟨Complex.re, Complex.continuous_re⟩) x ∧
      (TC f x).im = T (f.compLeft ⟨Complex.im, Complex.continuous_im⟩) x)

def existsWeilTestType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [μ.IsHaarMeasure], IsClosed (H : Set G) → HasWeilTest μ

section Lie

def existsWeilTestLieType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G) (μ : @Measure H (borel H)), (hH : IsClosed (H : Set G)) →
    letI := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞) (G := G)
    letI : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
    letI : LocallyCompactSpace H := hH.locallyCompactSpace
    letI : MeasurableSpace H := borel H
    Specs.D11.Ch21.HaarDefinition.leftHaarValue μ → HasWeilTest μ

end Lie

end Specs.GeoEleven.C06.WeilTest
