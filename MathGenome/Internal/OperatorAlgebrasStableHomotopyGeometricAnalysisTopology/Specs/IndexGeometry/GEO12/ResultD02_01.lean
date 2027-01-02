import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeClosed

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeBounds
open _root_.IndexGeometry.GEO12.GaugeClosed (Forms)
set_option synthInstance.maxSize 4096

/-- D02.01 in scaled unit ball coordinates. The parameter ranges over a
compact smooth family of inverse metrics (including constant Euclidean
and scaled normal coordinate families). B bounds the maximum of the
component L² norms. The output uses the product W¹² norm. Smoothness
is up to the closed ball. Coulomb tests include arbitrary boundary values. -/
def criticalCoulomb : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : BoundaryHodge.Metrics T)
    (r : ℕ) (G : Gauge.StructureGroup r),
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (t : T), let p : ℝ≥0 := 3
    letI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by norm_num [p]⟩
    ∀ A : Forms r p, Connection G A → (∀ i, SmoothRep (A i)) →
    ∀ B : ℝ, 0 ≤ B → B < ε →
    (∀ i j u v, eLpNorm (fun x => strength A i j x u v) 2 BoundaryHodge.μ ≤
      ENNReal.ofReal B) →
    ∃ (g : Coeff BoundaryHodge.ball p r 2) (a : Forms r p) (b : Forms r 2),
      GaugeMap G g ∧ SmoothRep g ∧ Acts A g a ∧ (∀ i, SmoothRep (a i)) ∧
      Coulomb m t a ∧ (∀ i, value (b i) =ᵐ[BoundaryHodge.μ] value (a i)) ∧ ‖b‖ ≤ C * B
end Specs.IndexGeometry.GEO12

namespace IndexGeometry.GEO12.NormalGauge
open BoundaryHodge GaugeClosed
open scoped _root_.Manifold ContDiff InnerProductSpace
variable {T : Type} [TopologicalSpace T] (m : Metrics T) (t : T)
  {r : ℕ} (G : Gauge.StructureGroup r)

def tensorSq (x : X) (F : D → D → Gauge.Mat r) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, m.inv t x i k * m.inv t x j l * G.inner (F i j) (F k l)

def energy {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : Forms r p) :=
  eLpNorm (fun x => Real.sqrt (m.density t x *
    tensorSq m t G x (fun i j => GaugeSpaces.strength A i j x) / 2)) 2 μ

def gamma (x : X) (i j k : D) :=
  let d := fun (a b c : D) => partialAt (fun y => (m.inv t y)⁻¹ b c) a x
  ∑ l, m.inv t x k l * (d i j l + d j i l - d l i j) / 2

/-- In the metric rescaled to radius one the two terms represent
radius⁻¹ times the physical L² norm and the physical L² norm of ∇a. -/
def scaledNorm (b : Forms r 2) :=
  let a := fun x i => GaugeSpaces.value (b i) x
  let da := fun x i j => GaugeSpaces.partialAt (b j) i x -
    ∑ k, gamma m t x i j k • a x k
  eLpNorm (fun x => Real.sqrt (m.density t x *
    (∑ i, ∑ j, m.inv t x i j * G.inner (a x i) (a x j)))) 2 μ +
  eLpNorm (fun x => Real.sqrt (m.density t x * tensorSq m t G x (da x))) 2 μ

variable {M : Manifold} (h : RiemannianMetric M) (o : M)

def orthonormal (E : X ≃ₗ[ℝ] Tangent M o) : Prop :=
  ∀ v w, h.g o (E v) (E w) = ⟪v,w⟫_ℝ

namespace Coordinates
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.MaximalFlowData
  P202.ConnectionData P202.GeodesicData P202.LeviCivitaData P202.ExponentialData

/-- All tangent identifications are the differential of the identity
followed by the native chart comparison. -/
structure Presentation (N : Manifold) (h : IndexGeometry.GEO12.RiemannianMetric N) where
  S : SmoothManifold N.dim .euclidean N
  metric : P202.MetricData.RiemannianMetric S
  conn : Connection (tangentBundle S)
  flow : CurveFamily (Phase S)
  equiv : ∀ p, SmoothManifolds.TangentData.TangentSpace S p ≃ₗ[ℝ]
      SmoothManifolds.TangentData.TangentSpace N.presentation p
  toSmooth : IsSmoothMap N.presentation S id
  fromSmooth : IsSmoothMap S N.presentation id
  differential : ∀ p, SmoothManifolds.DifferentialData.IsDifferential S N.presentation id p
      (equiv p).toLinearMap
  isometry : ∀ p v w, P202.MetricData.pairing metric p v w =
    h.g p ((Atlas.tangentEquiv N p).symm (equiv p v)) ((Atlas.tangentEquiv N p).symm (equiv p w))
  levi : IsLeviCivita metric conn
  maximal : P202.GeodesicData.IsMaximalFamily S conn flow


namespace Presentation
variable {N : Manifold} {h : IndexGeometry.GEO12.RiemannianMetric N}
variable (P : Presentation N h)

def native (p : N) := (P.equiv p).trans (Atlas.tangentEquiv N p).symm

/-- The time-one exponential on the given manifold. The initial vector
is carried by the inverse differential of the isometric identity map.
The maximal geodesic has to be defined through time one. -/
def reaches (p : N) (v : Tangent N p) (y : N) : Prop :=
  (⟨p,(P.native p).symm v⟩ : Phase P.S) ∈ exponentialDomain P.flow ∧
  fiberExponential P.flow p ((P.native p).symm v) = y
end Presentation
end Coordinates

def normal (E : X ≃ₗ[ℝ] Tangent M o) (s : ℝ) : Prop :=
  ∃ (_P : Coordinates.Presentation M h) (e : OpenPartialHomeomorph X M),
    Metric.closedBall (0 : X) 1 ⊆ e.source ∧ e 0 = o ∧
    ContMDiffOn 𝓘(ℝ, X) M.model ∞ e e.source ∧
    ContMDiffOn M.model 𝓘(ℝ, X) ∞ e.symm e.target ∧
    (∀ x ∈ e.source, _P.reaches o (s • E x) (e x)) ∧
    ∀ x ∈ Metric.closedBall (0 : X) 1, ∀ i j : D,
      let J := mfderiv 𝓘(ℝ, X) M.model e x
      (m.inv t x)⁻¹ i j = (s ^ 2)⁻¹ *
        h.g (e x) (J (EuclideanSpace.single i 1)) (J (EuclideanSpace.single j 1))

end IndexGeometry.GEO12.NormalGauge

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeBounds
open _root_.IndexGeometry.GEO12.GaugeClosed (Forms)
open _root_.IndexGeometry.GEO12.NormalGauge
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- All centers, orthonormal frames and sufficiently small positive radii
are covered by one compact family. Connections are expressed in the
scaled exponential chart. Both estimates use the given invariant pairing. -/
def normalCriticalCoulomb : Prop :=
  ∀ (M : Manifold), Closed M → M.dim = 4 → ∀ h : RiemannianMetric M,
  ∃ R : ℝ, 0 < R ∧ ∃ (T : Type) (_ : TopologicalSpace T) (_ : CompactSpace T)
    (m : BoundaryHodge.Metrics T),
    (∀ o : M, (∃ E, orthonormal h o E) ∧
      ∀ E, orthonormal h o E → ∀ s : ℝ, 0 < s → s ≤ R → ∃ t, normal m t h o E s) ∧
    ∀ (r : ℕ) (G : Gauge.StructureGroup r),
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : T,
    let p : ℝ≥0 := 3
    letI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by norm_num [p]⟩
    ∀ A : Forms r p, Connection G A → (∀ i, SmoothRep (A i)) →
    energy m t G A < ENNReal.ofReal ε →
    ∃ (g : Coeff BoundaryHodge.ball p r 2) (a : Forms r p) (b : Forms r 2),
      GaugeMap G g ∧ SmoothRep g ∧ Acts A g a ∧ (∀ i, SmoothRep (a i)) ∧
      Coulomb m t a ∧ (∀ i, value (b i) =ᵐ[BoundaryHodge.μ] value (a i)) ∧
      scaledNorm m t G b ≤ ENNReal.ofReal C * energy m t G A
end Specs.IndexGeometry.GEO12
