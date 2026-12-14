import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakGradientField
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.WeakComparison

/-! The coordinate weak equations in the proof of GEO-07, C05.04. -/

open Set TopologicalSpace MeasureTheory
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.BundleOperationsData P202.MetricData
open Geo0701.WeakLaplacianSpec
open P201Specs P201Specs.InteriorH2
open scoped InnerProductSpace

namespace Geo0701.WeakChartEquationSpec

universe u

/-- Every relatively compact open coordinate subdomain, in particular every
relatively compact coordinate ball, has an H¹ representative of the pullback. -/
def LocallyH1Statement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (U : Opens M) (f : M → ℝ)
    (c : TangentIndex S), 1 ≤ n → locallyLipschitz g U f →
    LocallyH (chartDomain c U) 1 (f ∘ (chart c).symm)

/-- The coordinate energy is the manifold gradient pairing for the test
transported by the chart and extended by zero. -/
def CoordinateIdentityStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (U : Opens M) (f : M → ℝ)
    (G : (p : M) → TangentSpace S p) (c : TangentIndex S),
    letI : MeasurableSpace M := borel M
    1 ≤ n → locallyLipschitz g U f → isWeakGradient g U f G →
    ∀ (V : Domain n), RelativelyCompactIn V (chartDomain c U) →
    ∀ v : H ℝ V 1, (hUnderlying V 1 v : Space n → ℝ) =ᵐ[domainMeasure V]
      (f ∘ (chart c).symm) →
    ∀ (ψ : Test ℝ V) (φ : GlobalSmooth S),
      tsupport φ.val ⊆ (chart c).source ∩ (U : Set M) →
      EqOn φ.val (ψ ∘ chart c) (chart c).source →
      IntegrableOn (testPairing g G φ) U (P202.CutNullData.volume g) →
      (∫ p in (U : Set M), testPairing g G φ p ∂P202.CutNullData.volume g) =
        ∫ x in V, inner ℝ (coefficientOperator g c x (hGradient v x)) (P201Specs.gradient ψ x)

/-- The homogeneous weak equation on all representing local H¹ classes. -/
def HarmonicStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (U : Opens M) (f : M → ℝ)
    (c : TangentIndex S), 1 ≤ n → locallyLipschitz g U f → weakLaplacianEq g U f 0 →
    LocalWeakEquation (chartDomain c U) (coefficientOperator g c)
      (f ∘ (chart c).symm) 0

/-- With Δ = div grad, distributional superharmonicity gives the P201
supersolution for −div(A∇·) with zero zeroth-order coefficient and load. -/
def SuperharmonicStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (U : Opens M) (f : M → ℝ)
    (c : TangentIndex S), 1 ≤ n → locallyLipschitz g U f → weakLaplacianLE g U f 0 →
    ∀ V : Domain n, RelativelyCompactIn V (chartDomain c U) →
    ∀ v : H ℝ V 1, (hUnderlying V 1 v : Space n → ℝ) =ᵐ[domainMeasure V]
      (f ∘ (chart c).symm) →
    WeakComparison.Supersolution V (coefficientMatrix g c) 0 0 v

end Geo0701.WeakChartEquationSpec
