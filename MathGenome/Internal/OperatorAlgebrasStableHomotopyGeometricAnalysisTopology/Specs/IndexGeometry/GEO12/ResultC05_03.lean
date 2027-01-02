import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC05_01

namespace Specs.IndexGeometry.GEO12.C0503
open _root_.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Geometry _root_.IndexGeometry.GEO12.Spin
open scoped TensorProduct

/-- The coefficient term is specified on spanning pure tensors, using any
local smooth extension of the coefficient vector and any orthonormal basis. -/
def formula : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {o : Orientation M}
    {E W T : SmoothBundle M ℂ} (P : FrameLift g o false)
    (f : SpinCoordinates E) (C : CliffordModule g E),
    Associated P f → SpinMetric P f C.h → SpinAction P f C.c →
    SpinConnection P f (fun _ _ _ => 0) C.D →
    (∀ U, IsOpen U → ∀ s : Sec E, E.SectionOn U s → ∀ x ∈ U,
      dirac C (dirac C s) x = roughLaplacian g C.D s x + ((scalar g x : ℂ)/4) • s x) ∧
    ∀ (h : W.Metric) (D : W.Connection) (F : TensorFrame E W T)
      (k : T.Metric) (B : T.Connection) (a : Action T) (H : Twist C h D F k B a),
    let d := twistedDirac C h D F k B a H
    ∃ V : EndField T,
      (∀ x u v, k.h x (V x u) v = k.h x u (V x v)) ∧
      (∀ U, IsOpen U → ∀ t : Sec W, W.SectionOn U t → ∀ x ∈ U,
        ∀ b : Frame M x, orthonormal g x b → ∀ u : E.fiber x,
        V x (F x (u ⊗ₜ[ℂ] t x)) =
          ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
            a x (b i) (a x (b j) (F x (u ⊗ₜ[ℂ]
              bundleCurvature D (extend x (b i)) (extend x (b j)) t x)))) ∧
      ∀ U, IsOpen U → ∀ s : Sec T, T.SectionOn U s →
        T.SectionOn U (fun y => V y (s y)) ∧ ∀ x ∈ U,
        d (d s) x = roughLaplacian g B s x + ((scalar g x : ℂ)/4) • s x + V x (s x)

end Specs.IndexGeometry.GEO12.C0503
