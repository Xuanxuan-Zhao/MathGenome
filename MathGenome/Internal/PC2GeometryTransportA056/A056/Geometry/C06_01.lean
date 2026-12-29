import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C06_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GMeanWidth

open MeasureTheory Metric
open scoped RealInnerProductSpace
namespace A056.Geometry
open MeanWidth

lemma mean_le_half_diam {n : ℕ} [NeZero n] (K : ConvexBody (E n)) :
    mean K ≤ diam (K : Set (E n)) / 2 := by
  let g : O n := LinearIsometryEquiv.neg ℝ
  have h : ∀ u : UnitSphere n, H K u + H (rot K g) u ≤ diam (K : Set (E n)) := by
    intro u
    rw [rotH]
    change bodySupport K u.val + bodySupport K (-u.val) ≤ _
    obtain ⟨x,hx,ex⟩ := (support_max K u.val).1
    obtain ⟨y,hy,ey⟩ := (support_max K (-u.val)).1
    dsimp only at ex ey
    rw [← ex, ← ey, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    have hu : ‖u.val‖ = 1 := by simp
    apply (real_inner_le_norm _ _).trans
    rw [hu, mul_one, ← dist_eq_norm]
    exact dist_le_diam_of_mem K.isCompact.isBounded hx hy
  have hi := integral_mono ((intH K).add (intH (rot K g)))
    (integrable_const (diam (K : Set (E n))) (μ := σ₀ n)) h
  have he : (∫ u, H (rot K g) u ∂σ₀ n) = mean K := by
    simp_rw [rotH]
    exact invariant (H K) g
  simp only [Pi.add_apply] at hi
  rw [integral_add (intH K) (intH (rot K g)), he, integral_const] at hi
  simp only [probReal_univ, one_smul] at hi
  unfold mean at *
  linarith

theorem isodiametric_and_mean_width : C06_01Spec.isodiametric_and_mean_width := by
  intro n _ hn K
  obtain ⟨hm,hv,he⟩ := mean_width_inequality hn K
  have hc := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hm (mean_le_half_diam K) n) (κ n).toReal_nonneg
  refine ⟨hv.trans hc, hv, fun hi => ⟨⟨?_, ?_⟩, he hi⟩⟩
  · intro eq
    exact (he hi).mp (le_antisymm hv (hc.trans eq.ge))
  · rintro ⟨c,r,hr,hK⟩
    change volume.real (K : Set (E n)) = (κ n).toReal * (diam (K : Set (E n)) / 2) ^ n
    rw [hK, ballVol c hr.le, diam_closedBall_eq c hr.le, mul_div_cancel_left₀ _ two_ne_zero]

end A056.Geometry
