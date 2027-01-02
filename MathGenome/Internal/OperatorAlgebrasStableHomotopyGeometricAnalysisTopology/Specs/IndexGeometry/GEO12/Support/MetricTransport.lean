import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.AtlasComparison
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0103

noncomputable section
open scoped Manifold ContDiff Topology
open Filter P202.ConnectionData P202.LeviCivitaData
open SmoothManifolds.BundleOperationsData
set_option maxHeartbeats 1000000
namespace IndexGeometry.GEO12.Transport
open Geometry Atlas
variable {M : Manifold}

def field (X : TangentField M) := fun x => tangentEquiv M x (X x)

def index (a : M) : TangentIndex M.presentation :=
  ⟨chart M a, M.compatible (chart_mem_atlas _ a)⟩

def Matches (g : RiemannianMetric M) (h : P202.MetricData.RiemannianMetric M.presentation) :=
  ∀ x v w, P202.MetricData.pairing h x (tangentEquiv M x v) (tangentEquiv M x w) = g.g x v w

def Germ (X : TangentField M) (A : Field M.presentation) (x : M) :=
  ∀ᶠ y in 𝓝 x, A.val y = field X y
end IndexGeometry.GEO12.Transport

namespace Specs.IndexGeometry.GEO12.Transport
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Atlas _root_.IndexGeometry.GEO12.Transport

def fieldType := {M : Manifold} → TangentField M → ∀ x, SmoothManifolds.TangentData.TangentSpace M.presentation x
def fieldValue : fieldType := @field

def smooth_iff : Prop := ∀ {M : Manifold} {U : Set M}, IsOpen U → ∀ X : TangentField M,
  VectorFieldOn M U X ↔ ∀ x ∈ U, ∃ A : Field M.presentation, Germ X A x

def derivative_eq : Prop := ∀ {M : Manifold} {U : Set M}, IsOpen U → ∀ {f : M → ℝ},
  ScalarOn M U f → ∀ {x : M}, x ∈ U → ∀ v : Tangent M x,
    scalarDerivative M.presentation f x (tangentEquiv M x v) = d f x v

def bracket_eq : Prop := ∀ {M : Manifold} {X Y : TangentField M} {A B : Field M.presentation}
  {x : M}, Germ X A x → Germ Y B x →
  (P202.TorsionMetricData.bracket A B).val x = field (bracket X Y) x

def frame_eq : Prop := ∀ {M : Manifold} (a x : M), x ∈ (chart M a).source → ∀ i,
  field (coordField a i) x = coordinateVector (index a) i x

def existence : Prop := ∀ {M : Manifold} (g : RiemannianMetric M),
  ∃ h : P202.MetricData.RiemannianMetric M.presentation, Matches g h ∧
    ∃ C : Connection (tangentBundle M.presentation), IsLeviCivita h C

def nabla_eq : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ {U : Set M}, IsOpen U → ∀ {Y : TangentField M},
  VectorFieldOn M U Y → ∀ {x : M}, x ∈ U → ∀ v : Tangent M x,
    pointDerivative C (field Y) x (tangentEquiv M x v) = tangentEquiv M x (leviCivita g Y x v)

def symbols : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ (c : TangentIndex M.presentation)
  (p : (tangentBundle M.presentation).baseSet c) (k i j : Fin M.dim),
  christoffel C c p k i j = (1 / 2 : ℝ) * ∑ l : Fin M.dim,
    (metricMatrix h c p.val)⁻¹ k l *
      (scalarDerivative M.presentation (fun q => metricMatrix h c q j l) p.val (coordinateVector c i p.val) +
       scalarDerivative M.presentation (fun q => metricMatrix h c q i l) p.val (coordinateVector c j p.val) -
       scalarDerivative M.presentation (fun q => metricMatrix h c q i j) p.val (coordinateVector c l p.val))
end Specs.IndexGeometry.GEO12.Transport
