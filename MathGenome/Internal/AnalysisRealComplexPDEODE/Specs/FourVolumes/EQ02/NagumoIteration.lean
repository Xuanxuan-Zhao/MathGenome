import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.BoxIteration

open Set Metric Filter
namespace FourVolumes.EQ02
universe u

def NagumoIterationSpec : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {s a b M h : ℝ} {ξ : E}
    (_ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (_hle : h ≤ a) (_hm : M*h ≤ b),
    ContinuousOn (Function.uncurry f) (Icc s (s+a) ×ˢ closedBall ξ b) →
    (∀ p ∈ Icc s (s+a) ×ˢ closedBall ξ b, ‖f p.1 p.2‖ ≤ M) →
    (∀ t ∈ Ioc s (s+a), ∀ y ∈ closedBall ξ b, ∀ z ∈ closedBall ξ b,
      ‖f t y - f t z‖ ≤ ‖y - z‖ / (t-s)) →
    (∃ x, ClassicalIVP (Icc s (s+a) ×ˢ closedBall ξ b) f (Icc s (s+h)) x s ξ) ∧
    ∃ H : PicardPreserves f (⟨s, left_mem_Icc.mpr (le_add_of_nonneg_right hh.le)⟩ :
        ↥(Icc s (s+h))) (⟨ξ, mem_closedBall_self hb.le⟩ : ↥(closedBall ξ b)),
      ∀ x, ClassicalIVP (Icc s (s+a) ×ˢ closedBall ξ b) f (Icc s (s+h)) x s ξ →
        TendstoUniformlyOn (fun n => ballPathFun (picardFromInitial f _ _ H n))
          x atTop (Icc s (s+h))

end FourVolumes.EQ02
