import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SpinAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompatibleDirac

namespace Specs.IndexGeometry.GEO12.C0501
open _root_.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Geometry _root_.IndexGeometry.GEO12.Spin

def spinors : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {o : Orientation M}
    (P : FrameLift g o false), Even M.dim →
    ∃ (E : SmoothBundle M ℂ) (f : SpinCoordinates E) (C : CliffordModule g E)
      (G : Grading C), Associated P f ∧ SpinMetric P f C.h ∧ SpinAction P f C.c ∧
      SpinConnection P f (fun _ _ _ => 0) C.D ∧ Chirality P f G.gamma

/-- Every Hermitian tensor product with its product connection and induced action. -/
def product : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {E W T : SmoothBundle M ℂ}
    (C : CliffordModule g E) (G : Grading C) (h : W.Metric) (D : W.Connection)
    (F : TensorFrame E W T) (k : T.Metric) (P : T.Connection) (a : Action T),
    Twist C h D F k P a →
    ∃ (B : CliffordModule g T) (H : Grading B),
      B.h = k ∧ B.D = P ∧ B.c = a ∧ H.gamma = twistedGamma G F

def graded : Prop :=
  (∀ {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
    (C : CliffordModule g E) (G : Grading C) (x : M),
    (∀ u : E.fiber x, ∃! p : E.fiber x × E.fiber x,
      G.gamma x p.1 = p.1 ∧ G.gamma x p.2 = -p.2 ∧ u = p.1 + p.2) ∧
    (∀ u v, G.gamma x u = u → G.gamma x v = -v → C.h.h x u v = 0) ∧
    ∀ (s : Sec E) (b : Frame M x), orthonormal g x b →
      dirac C s x = ∑ i, C.c x (b i) (covD C.D s x (b i))) ∧
  CompatibleDirac.odd ∧ CompatibleDirac.symmetry

end Specs.IndexGeometry.GEO12.C0501
