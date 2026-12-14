import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CutLocusNull
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ScalarCalculus
import MathGenome.LinearPDE.Topics.P201.Elliptic

/-! Weak scalar calculus for GEO-07, C05.01 and C05.04. The manifold sign is
`Δ = div grad`. Euclidean test spaces, measures and distributions are those of P201. -/

open Set TopologicalSpace MeasureTheory
open scoped NNReal
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.BundleOperationsData P202.MetricData

namespace Geo0701.WeakLaplacianSpec

noncomputable section

universe u

def ChartType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    (c : TangentIndex S) → OpenPartialHomeomorph M (P201Specs.Space n)

/-- The given smooth chart, with its model subtype removed and its values put
in the Euclidean norm via `WithLp.toLp 2`. -/
def chart : ChartType := fun {n} {_} _ {_} c =>
  c.val.transHomeomorph
    ((Homeomorph.Set.univ (Euclidean n)).trans (PiLp.homeomorph 2 _).symm)

def ChartDomainType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    (c : TangentIndex S) → (U : Opens M) → P201Specs.Domain n

/-- The coordinate image of the part of `U` in the chart source. -/
def chartDomain : ChartDomainType := fun {_} {M} _ {_} c U =>
  ⟨(chart c).target ∩ (chart c).symm ⁻¹' (U : Set M),
    (chart c).isOpen_inter_preimage_symm U.isOpen⟩

def LocallyLipschitzType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    (g : RiemannianMetric S) → (U : Opens M) → (u : M → ℝ) → Prop

/-- Local Lipschitzness on the open domain, using the distance from (g). -/
def locallyLipschitz : LocallyLipschitzType := fun {_} {M} _ {_} g U u =>
  ∀ p ∈ U, ∃ V : Opens M, p ∈ V ∧ V ≤ U ∧
    ∃ C : ℝ≥0, ∀ x ∈ V, ∀ y ∈ V,
      |u x - u y| ≤ (C : ℝ) * P202.CompleteExponentialData.lengthDistance g x y

def IsTestType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    (U : Opens M) → (φ : GlobalSmooth S) → Prop

/-- Real smooth tests with compact topological support contained in the domain. -/
def isTest : IsTestType := fun {_} {M} _ {_} U φ =>
  HasCompactSupport φ.val ∧ tsupport φ.val ⊆ (U : Set M)

def IsWeakGradientType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    (g : RiemannianMetric S) → (U : Opens M) → (u : M → ℝ) →
      (G : (p : M) → TangentSpace S p) → Prop

/-- In each chart the metric-dual components of `G` are the weak partial
derivatives of `u`. The ambient representatives are used only on the open domain. -/
def isWeakGradient : IsWeakGradientType := fun {n} {_} _ {S} g U u G =>
  ∀ c : TangentIndex S,
    let Ω := chartDomain c U
    let q := (chart c).symm
    let uCoord := fun x => u (q x)
    LocallyIntegrableOn uCoord Ω (P201Specs.spatialMeasure n) ∧
      ∀ i : Fin n,
        let component := fun x => (((P202.ConnectionData.tangentBundle S).trivialization c) ⟨q x, G (q x)⟩).2 i
        let covComponent := fun x => pairing g (q x) (G (q x))
          (P202.LeviCivitaData.coordinateVector c i (q x))
        LocallyIntegrableOn component Ω (P201Specs.spatialMeasure n) ∧
          LocallyIntegrableOn covComponent Ω (P201Specs.spatialMeasure n) ∧
          P201Specs.distributionDerivative ({i} : P201Specs.MultiIndex n)
            (P201Specs.regularDistribution Ω uCoord) =
            P201Specs.regularDistribution Ω covComponent

def TestPairingType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    (g : RiemannianMetric S) → (G : (p : M) → TangentSpace S p) →
      (φ : GlobalSmooth S) → M → ℝ

/-- The scalar integrand for the weak action of the Laplacian. -/
def testPairing : TestPairingType := fun {_} {_} _ {_} g G φ p =>
  pairing g p (G p) ((P202.ScalarData.gradient g φ).val p)

def WeakLaplacianType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    (g : RiemannianMetric S) → (U : Opens M) → (u f : M → ℝ) → Prop

/-- `Δu ≤ f` in distributions, tested against all nonnegative tests. -/
def weakLaplacianLE : WeakLaplacianType := fun {_} {M} _ {S} g U u f =>
  letI : MeasurableSpace M := borel M
  let μ := P202.CutNullData.volume g
  LocallyIntegrableOn f U μ ∧
    ∃ G : (p : M) → TangentSpace S p,
      isWeakGradient g U u G ∧
        ∀ φ : GlobalSmooth S, isTest U φ → (∀ p ∈ U, 0 ≤ φ.val p) →
          IntegrableOn (testPairing g G φ) U μ ∧
          IntegrableOn (fun p => f p * φ.val p) U μ ∧
          -(∫ p in (U : Set M), testPairing g G φ p ∂μ) ≤
            ∫ p in (U : Set M), f p * φ.val p ∂μ

/-- `Δu = f` in distributions, tested against all real tests. -/
def weakLaplacianEq : WeakLaplacianType := fun {_} {M} _ {S} g U u f =>
  letI : MeasurableSpace M := borel M
  let μ := P202.CutNullData.volume g
  LocallyIntegrableOn f U μ ∧
    ∃ G : (p : M) → TangentSpace S p,
      isWeakGradient g U u G ∧
        ∀ φ : GlobalSmooth S, isTest U φ →
          IntegrableOn (testPairing g G φ) U μ ∧
          IntegrableOn (fun p => f p * φ.val p) U μ ∧
          -(∫ p in (U : Set M), testPairing g G φ p ∂μ) =
            ∫ p in (U : Set M), f p * φ.val p ∂μ

def ChartDensityType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    (g : RiemannianMetric S) → (c : TangentIndex S) → P201Specs.Space n → ℝ

/-- The Riemannian density in Euclidean coordinates on the chart target. -/
def chartDensity : ChartDensityType := fun {_} {_} _ {_} g c x =>
  P202.ScalarData.rho g c ((chart c).symm x)

def CoefficientMatrixType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    (g : RiemannianMetric S) → (c : TangentIndex S) → P201Specs.Dirichlet.MatrixField n

/-- The divergence-form coefficient `A = ρ (gᵢⱼ)⁻¹` on the chart target. -/
def coefficientMatrix : CoefficientMatrixType := fun {_} {_} _ {_} g c x =>
  chartDensity g c x • (P202.LeviCivitaData.metricMatrix g c ((chart c).symm x))⁻¹

def CoefficientOperatorType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    (g : RiemannianMetric S) → (c : TangentIndex S) →
      P201Specs.Space n → P201Specs.Space n →L[ℝ] P201Specs.Space n

/-- P201's continuous linear operator associated to the coefficient matrix. -/
def coefficientOperator : CoefficientOperatorType := fun {_} {_} _ {_} g c x =>
  P201Specs.Dirichlet.matrixOperator (coefficientMatrix g c x)

end

end Geo0701.WeakLaplacianSpec
