import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Spin
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Integration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MetricTransport

noncomputable section
namespace Specs.IndexGeometry.GEO12.CompatibleDirac
open _root_.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Geometry _root_.IndexGeometry.GEO12.Spin

def odd : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
    (C : CliffordModule g E) (G : Grading C) (s : E.Section) (x : M),
    dirac C (fun y => G.gamma y (s.val y)) x = -G.gamma x (dirac C s.val x)

def symmetry : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
    (C : CliffordModule g E) (s t : E.Section) (L : ℂ →L[ℝ] ℝ),
    let f := fun x => L (C.h.h x (dirac C s.val x) (t.val x) -
      C.h.h x (s.val x) (dirac C t.val x))
    (∃ X : TangentField M, VectorFieldOn M Set.univ X ∧
      (∀ x v, g.g x v (X x) = L (C.h.h x (C.c x v (s.val x)) (t.val x))) ∧
      divergence g X = f) ∧
    ∃ G : P202.MetricData.RiemannianMetric M.presentation,
      _root_.IndexGeometry.GEO12.Transport.Matches g G ∧ P202.GreenData.IntegralZero G f

def square : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
    (C : CliffordModule g E), ∃ V : EndField E,
    (∀ x u v, C.h.h x (V x u) v = C.h.h x u (V x v)) ∧
    ∀ U, IsOpen U → ∀ s : Sec E, E.SectionOn U s →
      E.SectionOn U (dirac C s) ∧ E.SectionOn U (fun y => V y (s y)) ∧
      ∀ x ∈ U, dirac C (dirac C s) x = roughLaplacian g C.D s x + V x (s x) ∧
      ∀ b : Frame M x, orthonormal g x b →
        dirac C s x = (∑ i, C.c x (b i) (covD C.D s x (b i))) ∧
        V x (s x) = ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
          C.c x (b i) (C.c x (b j)
            (bundleCurvature C.D (extend x (b i)) (extend x (b j)) s x))
end Specs.IndexGeometry.GEO12.CompatibleDirac
