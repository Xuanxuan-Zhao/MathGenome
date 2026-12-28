import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_04
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.LebesgueCircle

noncomputable section
open MeasureTheory Filter ExpandedFA.PartIV.PositiveHarmonic Set
open scoped Topology
namespace FourVolumeAnalysis.AN04.Poisson
open CircleMeasure LebesgueCircle

local instance : IsProbabilityMeasure circleHaar := probability

private lemma kernel_bound {z : ℂ} {ζ : Circle} {A r : ℝ}
    (hA : 1 < A) (hz : ‖z‖ < 1) (hc : ‖z - ζ‖ < A * (1 - ‖z‖))
    (η : Circle) (hr : 0 < r)
    (h : r ≤ 1 - ‖z‖ ∨ r ≤ ‖(η : ℂ) - ζ‖) :
    P z η ≤ 2 * (1 + A)^2 * (1 - ‖z‖) / r^2 := by
  have hd : 1 - ‖z‖ ≤ ‖(η : ℂ) - z‖ := by
    simpa using norm_sub_norm_le (η : ℂ) z
  have ha : 0 < A := by linarith
  have hb : r ≤ (1 + A) * ‖(η : ℂ) - z‖ := by
    rcases h with h|h
    · nlinarith [norm_nonneg ((η : ℂ) - z)]
    · linarith [
        mul_le_mul_of_nonneg_left hd ha.le,
        show ‖(η : ℂ) - ζ‖ ≤ ‖(η : ℂ) - z‖ + ‖z - ζ‖ from
          norm_sub_le_norm_sub_add_norm_sub _ _ _]
  have hp : 0 < ‖(η : ℂ) - z‖ := by linarith
  change (1 - ‖z‖^2) / ‖(η : ℂ) - z‖^2 ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 2 * (1 - ‖z‖) * r^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (1 - ‖z‖)]) (sq_nonneg _)
    _ ≤ 2 * (1 - ‖z‖) * ((1 + A) * ‖(η : ℂ) - z‖)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hb 2) (by linarith)
    _ = _ := by ring

private lemma split_bound {F f d : Circle → ℝ} (hF : Integrable F circleHaar)
    (hf : Integrable f circleHaar) (hF0 : ∀ x, 0 ≤ F x) (hf0 : ∀ x, 0 ≤ f x)
    (hd : Continuous d) (S : Set Circle) (hS : MeasurableSet S)
    (r k : ℝ) (hk : 0 ≤ k) (hb : ∀ x ∈ S, F x ≤ k * f x) :
    (∫ x in S, F x ∂circleHaar) ≤
      k * (∫ x in {x | d x ≤ r}, f x ∂circleHaar) +
      ∫ x in {x | r < d x}, F x ∂circleHaar := by
  have hm : MeasurableSet {x | d x ≤ r} := measurableSet_le hd.measurable measurable_const
  have hn : MeasurableSet {x | r < d x} := measurableSet_lt measurable_const hd.measurable
  rw [← integral_indicator hS, ← integral_indicator hm, ← integral_indicator hn,
    ← integral_const_mul, ← integral_add ((hf.indicator hm).const_mul k) (hF.indicator hn)]
  apply integral_mono (hF.indicator hS) (((hf.indicator hm).const_mul k).add (hF.indicator hn))
  intro x
  simp only [Pi.add_apply, indicator, mem_ofPred_eq]
  split_ifs <;> first | linarith [hf0 x, hF0 x, mul_nonneg hk (hf0 x)] |
    exact (hb x (by assumption)).trans (by linarith [hF0 x])

private lemma dyadic {F f d : Circle → ℝ} (hF : Integrable F circleHaar)
    (hf : Integrable f circleHaar) (hF0 : ∀ x, 0 ≤ F x) (hf0 : ∀ x, 0 ≤ f x)
    (hd : Continuous d) {C δ e t : ℝ} (hC : 0 < C) (hδ : 0 < δ) (he : 0 < e)
    (ht : 0 < t) (hsmall : δ < t)
    (hm : ∀ s, 0 < s → s < t → (∫ x in {x | d x ≤ s}, f x ∂circleHaar) ≤ e * s)
    (hb : ∀ r, 0 < r → ∀ x, r ≤ δ ∨ r ≤ d x → F x ≤ C * δ / r^2 * f x) :
    (∫ x, F x ∂circleHaar) ≤ 5 * C * e + C * δ / (t/2)^2 * ∫ x, f x ∂circleHaar := by
  let B := C * δ / (t/2)^2 * ∫ x, f x ∂circleHaar
  have tail (n : ℕ) (r : ℝ) (hr : 0 < r) (hn : (1/2 : ℝ)^n * t ≤ r) :
      (∫ x in {x | r < d x}, F x ∂circleHaar) ≤ 4 * C * δ * e / r + B := by
    induction n generalizing r <;> by_cases h : t ≤ 2*r
    all_goals try
        have ht' : 0 < t/2 := by positivity
        have hi := hf.const_mul (C * δ / (t/2)^2)
        refine le_add_of_nonneg_of_le (by positivity) ?_
        calc
          _ ≤ ∫ x in {x | r < d x}, C * δ / (t/2)^2 * f x ∂circleHaar :=
            setIntegral_mono_on hF.integrableOn hi.integrableOn
              (measurableSet_lt measurable_const hd.measurable)
              (fun x hx => hb _ ht' x (.inr (by change r < d x at hx; linarith)))
          _ ≤ ∫ x, C * δ / (t/2)^2 * f x ∂circleHaar :=
            setIntegral_le_integral hi (Eventually.of_forall fun x =>
              mul_nonneg (by positivity) (hf0 x))
          _ = B := integral_const_mul _ _
    rename_i n ih
    rw [pow_succ] at hn
    have hr' : 0 < 2*r := by positivity
    refine (split_bound hF hf hF0 hf0 hd _ (measurableSet_lt measurable_const hd.measurable)
      (2*r) (C * δ / r^2) (by positivity)
      (fun x hx => hb r hr x (.inr (le_of_lt hx)))).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (hm _ hr' (lt_of_not_ge h))
      (by positivity)) (ih (2*r) hr' (by linarith))).trans_eq ?_
    field_simp
    ring
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ ht) (by norm_num : (1/2 : ℝ) < 1)
  have hi := split_bound hF hf hF0 hf0 hd univ MeasurableSet.univ δ (C * δ / δ^2)
    (by positivity) (fun x _ => hb _ hδ x (.inl le_rfl))
  rw [setIntegral_univ] at hi
  refine hi.trans ((add_le_add (mul_le_mul_of_nonneg_left (hm δ hδ hsmall)
    (by positivity)) (tail n δ hδ ((lt_div_iff₀ ht).mp hn).le)).trans_eq ?_)
  dsimp [B]
  field_simp
  ring

theorem convergence :
    ∀ {g : Circle → ℂ}, Integrable g circleHaar →
      (∀ ζ : Circle, LebesguePoint g ζ →
        ∀ A : ℝ, 1 < A →
          Tendsto (fun z : ℂ => ∫ η, P z η • g η ∂circleHaar)
            (𝓝[Hardy.cone A (circleEquiv.symm ζ)] (ζ : ℂ)) (𝓝 (g ζ))) ∧
      (∀ᵐ ζ ∂circleHaar, LebesguePoint g ζ) := by
  intro g hg
  refine ⟨?_, ae_lebesguePoint hg⟩
  intro ζ hζ A hA
  let C := 2 * (1 + A)^2
  have ha : 0 < A := by linarith
  have hC : 0 < C := by unfold C; positivity
  let f := fun η => ‖g η - g ζ‖
  have hf : Integrable f circleHaar := (hg.sub (integrable_const _)).norm
  let d := fun η : Circle => ‖(η : ℂ) - ζ‖
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε / (10 * C)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨t, ht, hm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((chord_isLittleO hg hζ).bound he)
  change 0 < t at ht
  have hmass (s : ℝ) (hs : 0 < s) (hst : s < t) :
      (∫ x in {x | d x ≤ s}, f x ∂circleHaar) ≤ e * s := by
    have h := hm (show s ∈ Ioo 0 t from ⟨hs, hst⟩)
    change ‖∫ x in {x | d x ≤ s}, f x ∂circleHaar‖ ≤ e * ‖s‖ at h
    rw [Real.norm_of_nonneg hs.le] at h
    exact (le_abs_self _).trans h
  let L := 𝓝[Hardy.cone A (circleEquiv.symm ζ)] (ζ : ℂ)
  have hδ : Tendsto (fun z : ℂ => 1 - ‖z‖) L (𝓝 0) := by
    have h : Tendsto id L (𝓝 (ζ : ℂ)) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h.norm
  have hfar := (((hδ.const_mul C).div_const ((t/2)^2)).mul_const
    (∫ x, f x ∂circleHaar))
  rw [mul_zero, zero_div, zero_mul] at hfar
  filter_upwards [self_mem_nhdsWithin, hδ.eventually (gt_mem_nhds ht),
    hfar.eventually (gt_mem_nhds (half_pos hε))] with z hz hs htail
  change z ∈ Metric.ball (0 : ℂ) 1 ∧
    ‖z - Hardy.η (circleEquiv.symm ζ)‖ < A * (1 - ‖z‖) at hz
  rw [Metric.mem_ball, dist_zero_right, ← coe_circleEquiv, Homeomorph.apply_symm_apply] at hz
  have hp := sub_pos.mpr hz.1
  have hP : Integrable (P z) circleHaar := integrable_circlePoissonKernel _ hz.1
  have hmul : Integrable (fun η => P z η • g η) circleHaar := by
    refine hg.bdd_smul (φ := P z) (C * (1 - ‖z‖) / (1 - ‖z‖)^2)
      hP.aestronglyMeasurable (Eventually.of_forall fun η => ?_)
    rw [Real.norm_of_nonneg (P_pos hz.1 η).le]
    exact kernel_bound hA hz.1 hz.2 η hp (.inl le_rfl)
  have hconst : Integrable (fun η => P z η • g ζ) circleHaar := hP.smul_const _
  rw [dist_eq_norm, show (∫ η, P z η • g η ∂circleHaar) - g ζ =
      ∫ η, P z η • g η - P z η • g ζ ∂circleHaar by
    rw [integral_sub hmul hconst, integral_smul_const, integral_P hz.1, one_smul]]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  refine (dyadic (hmul.sub hconst).norm hf (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (show Continuous d by unfold d; fun_prop)
    hC hp he ht hs hmass ?_).trans_lt ?_
  · intro r hr x hx
    change ‖P z x • g x - P z x • g ζ‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (P_pos hz.1 x).le]
    exact mul_le_mul_of_nonneg_right (kernel_bound hA hz.1 hz.2 x hr hx) (norm_nonneg _)
  · change C * (1 - ‖z‖) / (t/2)^2 * (∫ x, f x ∂circleHaar) < ε/2 at htail
    have heq : 5 * C * e = ε/2 := by unfold e; field_simp; ring
    linarith

end FourVolumeAnalysis.AN04.Poisson
