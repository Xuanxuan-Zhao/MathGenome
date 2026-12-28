import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D02_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MultiplierBound
import Batteries.Tactic.OpenPrivate

open MeasureTheory TopologicalSpace VariationalNotes VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.Penalty
open Obstacle.Spec
open private inner_bound from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MultiplierBound
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

private lemma contact_lower {α : Type} [MeasurableSpace α] {μ : Measure α}
    (a t b : Lp ℝ 2 μ) {ε : ℝ} (he : 0 < ε)
    (hb : Lp.posPart a = ε • b) (hat : ∀ᵐ x ∂μ, a x ≤ t x) :
    ε * ‖b‖ ^ 2 ≤ inner ℝ b t := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_right, ← hb,
    L2.inner_def, L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _)
  have h := Lp.coeFn_smul ε b
  rw [← hb] at h
  filter_upwards [hat, Lp.coeFn_posPart a, h] with x hx hp hs
  rw [Pi.smul_apply, smul_eq_mul, hp] at hs
  simp only [Real.inner_apply, hp]
  rcases le_total (a x) 0 with ha|ha
  · rw [max_eq_right ha] at hs
    rw [(mul_eq_zero.mp hs.symm).resolve_left he.ne']
    simp
  · rw [max_eq_left ha] at hs ⊢
    exact mul_le_mul_of_nonneg_left hx (nonneg_of_mul_nonneg_right (hs ▸ ha) he)

private lemma rate {r ε b l G : ℝ} (he : 0 < ε) (hl : 0 ≤ l) (hg : l ≤ G)
    (h : r ^ 2 ≤ ε * (l * b - b ^ 2)) :
    r ≤ 1 / 2 * Real.sqrt ε * G := by
  have H : r ^ 2 ≤ (1 / 2 * Real.sqrt ε * l) ^ 2 := by
    calc
      _ ≤ ε * (l * b - b ^ 2) := h
      _ ≤ ε * (l ^ 2 / 4) := by
        apply mul_le_mul_of_nonneg_left _ he.le
        nlinarith only [sq_nonneg (b - l / 2)]
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt he.le]; ring
  have hr : r ≤ 1 / 2 * Real.sqrt ε * l :=
    le_of_sq_le_sq H (by positivity)
  exact hr.trans (mul_le_mul_of_nonneg_left hg (by positivity))

variable {d : ℕ} (Ω : Opens (Domain d))

private lemma error_sq (f : H1Zero Ω 1 →L[ℝ] ℝ) (ψ u v : H1Zero Ω 1)
    (l : Lp ℝ 2 (domainMeasure Ω)) (hl : load Ω l = negLaplacian Ω u - f)
    (hn : ∀ᵐ x ∂domainMeasure Ω, 0 ≤ l x)
    (hu : u ∈ feasible Ω Exponent.two ψ)
    (hc : (negLaplacian Ω u - f) (u - ψ) = 0)
    {ε : ℝ} (he : 0 < ε)
    (hv : negLaplacian Ω v = f + load Ω (multiplier Ω ψ ε v)) :
    ‖gradTwo Ω (v-u)‖ ^ 2 ≤ ε * (‖l‖ * ‖multiplier Ω ψ ε v‖ - ‖multiplier Ω ψ ε v‖ ^ 2) := by
  let b := multiplier Ω ψ ε v
  have hb : Lp.posPart (valueTwo Ω (ψ-v)) = ε • b := by
    rw [map_sub]
    exact (smul_inv_smul₀ he.ne' (violation Ω ψ v)).symm
  have lower : ε * ‖b‖ ^ 2 ≤ load Ω b (u-v) := by
    refine contact_lower _ (valueTwo Ω (u-v)) b he hb ?_
    rw [map_sub, map_sub]
    have rep (w : H1Zero Ω 1) : (valueTwo Ω w : Domain d → ℝ) = scalar Ω Exponent.two w :=
      lpExponentEquiv_coe (domainMeasure Ω)
        (show Exponent.two.ennreal = 2 by norm_num [Exponent.two, Exponent.ennreal])
        (scalar Ω Exponent.two w)
    change ∀ᵐ x ∂domainMeasure Ω, scalar Ω Exponent.two ψ x ≤ scalar Ω Exponent.two u x at hu
    filter_upwards [hu, Lp.coeFn_sub (valueTwo Ω ψ) (valueTwo Ω v),
      Lp.coeFn_sub (valueTwo Ω u) (valueTwo Ω v)] with x hx h1 h2
    rw [h1,h2,Pi.sub_apply,Pi.sub_apply,rep ψ,rep u]
    exact sub_le_sub hx le_rfl
  have upper : load Ω l (ψ-v) ≤ ε * ‖b‖ * ‖l‖ := by
    change inner ℝ l (valueTwo Ω (ψ-v)) ≤ _
    rw [real_inner_comm]
    have h := inner_bound (valueTwo Ω (ψ-v)) l hn
    rw [hb, norm_smul, Real.norm_of_nonneg he.le] at h
    exact h
  have diff : ‖gradTwo Ω (v-u)‖ ^ 2 =
      negLaplacian Ω u (u-v) - negLaplacian Ω v (u-v) := by
    rw [← norm_neg, ← map_neg, neg_sub, ← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [map_sub]
    rw [inner_sub_left]
    rfl
  rw [← hl] at hc
  rw [hv, add_apply] at diff
  have eq := DFunLike.congr_fun hl (u-v)
  rw [sub_apply] at eq
  have splitEq : load Ω l (u-v) = load Ω l (u-ψ) + load Ω l (ψ-v) := by
    rw [← map_add, sub_add_sub_cancel]
  change ‖gradTwo Ω (v-u)‖ ^ 2 ≤ ε * (‖l‖ * ‖b‖ - ‖b‖ ^ 2)
  change _ = _ - (f (u-v) + load Ω b (u-v)) at diff
  linarith only [diff, eq, splitEq, hc, upper, lower]

theorem quadraticPenalty : Spec.QuadraticPenalty := by
  refine ⟨euler, penaltyLimit, ?_⟩
  intro d hd Ω hΩ f ψ u g hg hu hm U hU
  obtain ⟨l,hl,_,hn,hg',_⟩ := multiplierLimit hd Ω hΩ f ψ u g hg hu hm U hU
  refine ⟨l,hl,hg',fun ε he => ⟨(multiplierEstimate hd Ω hΩ f ψ g hg ε he (U ε) (hU ε he)).2, ?_⟩⟩
  have hc : (negLaplacian Ω u - f) (u - ψ) = 0 := by
    cases d with
    | zero => exact False.elim (Nat.lt_irrefl _ hd)
    | succ n => exact (((D02_06.poissonObstacle Ω hΩ f ψ).2 u hu).1.mp hm).2
  exact rate he (norm_nonneg _) hg' (error_sq Ω f ψ u (U ε) l hl hn hu hc he
    ((euler hd Ω hΩ f ψ ε he).2 _ (hU ε he)))

end FourVolumeAnalysis.AN17.Penalty
