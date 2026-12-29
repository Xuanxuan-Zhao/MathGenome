import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.PicardMap
import Mathlib.Tactic.Linarith

open Set
namespace FourVolumes.EQ02

theorem commonInterval :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type*} [MetricSpace P] {f : ℝ → E → P → E}
    {s₀ a : ℝ} {ξ₀ : E} {b : ℝ} {p₀ : P} {r M L h : ℝ},
    ContinuousOn (fun z : (ℝ × E) × P => f z.1.1 z.1.2 z.2)
      (ClosedBox s₀ a ξ₀ b ×ˢ Metric.closedBall p₀ r) →
    (∀ z ∈ ClosedBox s₀ a ξ₀ b, ∀ p ∈ Metric.closedBall p₀ r, ‖f z.1 z.2 p‖ ≤ M) →
    0 ≤ L → (∀ p ∈ Metric.closedBall p₀ r, ∀ t ∈ Icc (s₀ - a) (s₀ + a),
      ∀ x ∈ Metric.closedBall ξ₀ b, ∀ y ∈ Metric.closedBall ξ₀ b,
        ‖f t x p - f t y p‖ ≤ L * ‖x - y‖) →
    0 < h → h ≤ a → M * h ≤ b / 2 → L * h < 1 →
    ∀ p ∈ Metric.closedBall p₀ r, ∀ ξ : E, ‖ξ - ξ₀‖ ≤ b / 2 →
    let J := Icc (s₀ - h / 2) (s₀ + h / 2)
    ∀ s ∈ J, ∃ x : ℝ → E, ClassicalIVP (ClosedBox s₀ a ξ₀ b) (FieldSlice f p) J x s ξ ∧
      ∀ y, ClassicalIVP (ClosedBox s₀ a ξ₀ b) (FieldSlice f p) J y s ξ → EqOn y x J := by

  intro E _ _ _ P _ f s₀ a ξ₀ b p₀ r M L h hc hm hL hl hh ha room small p hp ξ hξ J s hs
  have sub : J ⊆ Icc (s₀ - a) (s₀ + a) := by
    rintro t ⟨ht, ht'⟩
    constructor <;> linarith
  have hj : SolutionInterval J := by
    have lt : s₀ - h / 2 < s₀ + h / 2 := by linarith
    exact ⟨ordConnected_Icc, _, left_mem_Icc.mpr lt.le, _, right_mem_Icc.mpr lt.le, lt.ne⟩
  have time : ∀ t ∈ J, |t - s| ≤ h := by
    rintro t ⟨ht, ht'⟩
    exact abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hball : ξ ∈ Metric.closedBall ξ₀ b := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [norm_nonneg (ξ - ξ₀)]
  have bound (t) (ht : t ∈ J) := hm (t, ξ) ⟨sub ht, hball⟩ p hp
  have hM := (norm_nonneg _).trans (bound s hs)
  by_cases hb : 0 < b
  · have hf : BoxBound (FieldSlice f p) s₀ a ξ₀ b M := by
      refine ⟨hh.trans_le ha, hb, hM, ?_, fun z hz => hm z hz p hp⟩
      exact hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hz => ⟨hz, hp⟩)
    have lip : BoxLipschitz (FieldSlice f p) s₀ a ξ₀ b L := ⟨hL, hl p hp⟩
    obtain ⟨H, _, crit, solve⟩ := picardMap_estimates (s := (⟨s, hs⟩ : J))
      (ξ := ⟨ξ, hball⟩) (h := h) hf lip hj sub time (show ‖ξ - ξ₀‖ + M * h ≤ b by linarith)
    obtain ⟨z, _, uniq, sol, _⟩ := solve small
    refine ⟨ballPathFun z, sol, fun y hy => ?_⟩
    let w : BallPath J ξ₀ b :=
      ⟨fun t => ⟨y t, (hy.1.2.1 t t.property).2⟩,
        (continuousOn_iff_continuous_domRestrict.mp hy.1.2.2.1).subtype_mk _⟩
    have eq (t) (ht : t ∈ J) : ballPathFun w t = y t := ballPathFun_apply w ⟨t, ht⟩
    suffices w = z by
      rw [← this]
      exact fun t ht => (eq t ht).symm
    apply uniq
    apply (crit w).mpr
    have cw := ballPathFun_continuousOn w
    have gw : GraphIn (ClosedBox s₀ a ξ₀ b) J (ballPathFun w) := by
      intro t ht
      rw [eq t ht]
      exact hy.1.2.1 t ht
    refine ⟨⟨hj, gw, cw, hf.2.2.2.1.comp (continuousOn_id.prodMk cw) gw, ?_⟩,
      hs, (eq s hs).trans hy.2.2⟩
    intro t ht
    rw [eq t ht]
    exact (hy.1.2.2.2.2 t ht).congr eq (eq t ht)
  · have zero : b = 0 := by linarith [norm_nonneg (ξ - ξ₀)]
    have m : M ≤ 0 := nonpos_of_mul_nonpos_left (by linarith : M * h ≤ 0) hh
    have van (t) (ht : t ∈ J) : FieldSlice f p t ξ = 0 :=
      norm_le_zero_iff.mp ((bound t ht).trans m)
    refine ⟨fun _ => ξ, ⟨⟨hj, fun t ht => ⟨sub ht, hball⟩, continuousOn_const,
      continuousOn_const.congr van, ?_⟩, hs, rfl⟩, fun y hy t ht => ?_⟩
    · intro t ht
      rw [van t ht]
      exact (hasDerivAt_const t ξ).hasDerivWithinAt
    · have hyb : y t ∈ Metric.closedBall ξ₀ b := (hy.1.2.1 t ht).2
      simp [zero] at hyb hball
      exact hyb.trans hball.symm

end FourVolumes.EQ02
