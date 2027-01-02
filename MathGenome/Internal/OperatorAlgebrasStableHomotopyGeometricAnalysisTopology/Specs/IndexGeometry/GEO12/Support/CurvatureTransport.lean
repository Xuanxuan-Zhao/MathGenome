import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0201
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0202

noncomputable section
open scoped Manifold ContDiff Topology
open Filter P202.ConnectionData P202.LeviCivitaData
open SmoothManifolds.BundleOperationsData
open P202.CurvatureData (CurvatureTensor RepresentsCurvature curvatureForm)
open P202.SecondBianchiData P202.InducedConnectionData P202.TensorCommutatorData
open P202.RicciData (scalarCurvature ricciDerivative divergenceRicci)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace IndexGeometry.GEO12.Transport
open Geometry Atlas
variable {M : Manifold}

def RAt (g : RiemannianMetric M) (x : M) (u v w : Tangent M x) :=
  curvature g (extend x u) (extend x v) (extend x w) x

def DRic (g : RiemannianMetric M) (x : M) (u v w : Tangent M x) :=
  d (fun y => ricci g y (extend x v y) (extend x w y)) x u -
    ricci g x (leviCivita g (extend x v) x u) w -
    ricci g x v (leviCivita g (extend x w) x u)

def DR (g : RiemannianMetric M) (x : M) (u v w z : Tangent M x) :=
  leviCivita g (curvature g (extend x v) (extend x w) (extend x z)) x u -
    RAt g x (leviCivita g (extend x v) x u) w z -
    RAt g x v (leviCivita g (extend x w) x u) z -
    RAt g x v w (leviCivita g (extend x z) x u)
end IndexGeometry.GEO12.Transport

namespace Specs.IndexGeometry.GEO12.CurvatureTransport
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Atlas _root_.IndexGeometry.GEO12.Transport

def representative : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∃! T : CurvatureTensor M.presentation, RepresentsCurvature C T

def curvature_eq : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ T : CurvatureTensor M.presentation, RepresentsCurvature C T →
  ∀ {U : Set M}, IsOpen U → ∀ {X Y Z : TangentField M},
  VectorFieldOn M U X → VectorFieldOn M U Y → VectorFieldOn M U Z →
  ∀ x ∈ U, T.val x (field X x) (field Y x) (field Z x) = field (curvature g X Y Z) x

def RAt_eq : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ T : CurvatureTensor M.presentation, RepresentsCurvature C T →
  ∀ (x : M) (u v w : Tangent M x), T.val x ((tangentEquiv M x) u) ((tangentEquiv M x) v) ((tangentEquiv M x) w) = (tangentEquiv M x) (RAt g x u v w)

def rm_eq : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ T : CurvatureTensor M.presentation, RepresentsCurvature C T →
  ∀ (x : M) (u v w z : Tangent M x), curvatureForm h T x ((tangentEquiv M x) u) ((tangentEquiv M x) v) ((tangentEquiv M x) w) ((tangentEquiv M x) z) = rm g x u v w z

def coordinate_curvature : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ T : CurvatureTensor M.presentation, RepresentsCurvature C T →
  ∀ (a x : M), x ∈ (chart M a).source → ∀ i j k,
    ((tangentBundle M.presentation).trivialization (index a)
      ⟨x, T.val x (coordinateVector (index a) i x) (coordinateVector (index a) j x)
        (coordinateVector (index a) k x)⟩).2 =
      components a x (curvature g (coordField a i) (coordField a j) (coordField a k) x) ∧
    SmoothManifolds.FrameData.VectorSmoothAt M.presentation.smoothStructure.val
      (fun y => components a y (curvature g (coordField a i) (coordField a j) (coordField a k) y)) x

def symmetries : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ T : CurvatureTensor M.presentation, RepresentsCurvature C T →
  ∀ (x : M) (u v w z : Tangent M x),
    rm g x u v w z = -rm g x v u w z ∧ rm g x u v w z = -rm g x u v z w ∧
    rm g x u v w z = rm g x w z u v ∧
    RAt g x u v w + RAt g x v w u + RAt g x w u v = 0

def second_bianchi : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ T : CurvatureTensor M.presentation, RepresentsCurvature C T →
  ∀ (x : M) (u v w z : Tangent M x),
    covariantDerivative C T x ((tangentEquiv M x) u) ((tangentEquiv M x) v) ((tangentEquiv M x) w) ((tangentEquiv M x) z) = (tangentEquiv M x) (DR g x u v w z) ∧
    DR g x u v w z + DR g x v w u z + DR g x w u v z = 0

def ricci_eq : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ T : CurvatureTensor M.presentation, RepresentsCurvature C T →
  ∀ (x : M) (v w : Tangent M x), P202.RicciData.ricci T x ((tangentEquiv M x) v) ((tangentEquiv M x) w) = ricci g x v w

def scalar_eq : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ T : CurvatureTensor M.presentation, RepresentsCurvature C T →
  scalarCurvature h T = scalar g

def contractions : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ T : CurvatureTensor M.presentation, RepresentsCurvature C T →
  ∀ (x : M) (b : Frame M x), orthonormal g x b →
    (∀ v w, ricci g x v w = ∑ i, rm g x (b i) v w (b i)) ∧
    scalar g x = ∑ i, ricci g x (b i) (b i)

def contracted_bianchi : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ T : CurvatureTensor M.presentation, RepresentsCurvature C T →
  ∀ (x : M) (z : Tangent M x),
    (∀ u v, ricciDerivative C T x ((tangentEquiv M x) u) ((tangentEquiv M x) v) ((tangentEquiv M x) z) = DRic g x u v z) ∧
    divergenceRicci h C T x ((tangentEquiv M x) z) = traceMetric g x (fun u v => DRic g x u v z) ∧
    traceMetric g x (fun u v => DRic g x u v z) = (1 / 2 : ℝ) * d (scalar g) x z

def dual_action : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ T : CurvatureTensor M.presentation, RepresentsCurvature C T →
  ∀ D : DualBundle (tangentBundle M.presentation), letI := D.space.topology
  ∀ K : Connection D.space.bundle, DualRule C D K →
  ∀ (X Y : Field M.presentation) (lam : Section D.space.bundle) (x : M) (u v w : Tangent M x),
    X.val x = (tangentEquiv M x) u → Y.val x = (tangentEquiv M x) v →
    (commutator K X Y lam).val x ((tangentEquiv M x) w) = -lam.val x ((tangentEquiv M x) (RAt g x u v w))

def mixed_action : Prop := ∀ {M : Manifold} (g : RiemannianMetric M)
  (h : P202.MetricData.RiemannianMetric M.presentation) (C : Connection (tangentBundle M.presentation)),
  Matches g h → IsLeviCivita h C → ∀ T : CurvatureTensor M.presentation, RepresentsCurvature C T →
  let B := tangentBundle M.presentation
  letI := (mixedDualBundle B).space.topology
  (∃ D K, MixedFamilyRule B C D K ∧ MixedContractionRule B K) ∧
  ∀ D K, MixedFamilyRule B C D K →
  ∀ l : List Bool, letI := (mixedBundle B l).topology
  ∀ (X Y : Field M.presentation) (s : Section (mixedBundle B l).bundle) (x : M) (u v : Tangent M x),
    X.val x = (tangentEquiv M x) u → Y.val x = (tangentEquiv M x) v →
    ∃ A : Module.End ℝ (SmoothManifolds.TangentData.TangentSpace M.presentation x),
      (∀ w, A ((tangentEquiv M x) w) = (tangentEquiv M x) (RAt g x u v w)) ∧
      (commutator (K l) X Y s).val x = mixedAction
        (SmoothManifolds.TangentData.TangentSpace M.presentation) x A l (s.val x)

end Specs.IndexGeometry.GEO12.CurvatureTransport
