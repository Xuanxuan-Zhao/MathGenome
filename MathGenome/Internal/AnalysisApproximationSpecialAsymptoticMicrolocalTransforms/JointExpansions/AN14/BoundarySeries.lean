import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GeneralSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_STIRLING
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.BoundarySeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Complex Filter Topology Asymptotics
namespace JointExpansions.AN14
noncomputable section

private lemma invNatLimit : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma singleRatio (a b : ℂ) :
    ∃ e : ℕ → ℂ, e =O[atTop] (fun n => (n : ℝ)⁻¹) ∧
    ∀ᶠ n : ℕ in atTop, Gamma (n+a) / Gamma (n+b) = (n : ℂ) ^ (a-b) * (1 + e n) := by
  obtain ⟨C,R,_,_,h⟩ := gammaRatioSector (Real.pi/2) (by positivity)
    (by linarith [Real.pi_pos]) {a} {b} isCompact_singleton isCompact_singleton
  let e (n : ℕ) := (Gamma (n+a) / Gamma (n+b)) / (n : ℂ) ^ (a-b) - 1
  have he : ∀ᶠ n : ℕ in atTop, ‖e n‖ ≤ C * ‖(n : ℝ)⁻¹‖ ∧
      Gamma (n+a) / Gamma (n+b) = (n : ℂ) ^ (a-b) * (1 + e n) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
      eventually_gt_atTop 0] with n hn hn'
    obtain ⟨d,hd,eq⟩ := h n (by simpa using hn)
      (by simp; linarith [Real.pi_pos]) a rfl b rfl
    have ne : (n : ℂ) ^ (a-b) ≠ 0 := cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr hn'.ne'))
    have ed : e n = d := by
      unfold e
      rw [eq, mul_div_cancel_left₀ _ ne, add_sub_cancel_left]
    rw [ed]
    exact ⟨by simpa [div_eq_mul_inv] using hd, eq⟩
  exact ⟨e, IsBigO.of_bound C (he.mono fun _ h => h.1), he.mono fun _ h => h.2⟩

private lemma prodRatio {ι : Type} (a b : ι → ℂ) (s : Finset ι) :
    ∃ e : ℕ → ℂ, e =O[atTop] (fun n => (n : ℝ)⁻¹) ∧
    ∀ᶠ n : ℕ in atTop, (∏ i ∈ s, Gamma (n+a i) / Gamma (n+b i)) =
      (n : ℂ) ^ (∑ i ∈ s, (a i-b i)) * (1 + e n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, isBigO_zero _ _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨e,he,ee⟩ := singleRatio (a i) (b i)
    obtain ⟨d,hd,ed⟩ := ih
    have hed : (fun n => e n * d n) =O[atTop] (fun n => (n : ℝ)⁻¹) := by
      simpa using he.mul ((hd.trans_tendsto invNatLimit).isBigO_one ℝ)
    refine ⟨_, (he.add hd).add hed, ?_⟩
    filter_upwards [ee, ed, eventually_gt_atTop 0] with n h₁ h₂ hn
    rw [Finset.prod_insert hi, Finset.sum_insert hi, h₁, h₂, cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
    ring

theorem boundaryAsymptotic : Expected.boundaryAsymptotic := by
  intro q a b ha hb σ C
  let c : Fin (q+1) → ℂ := Fin.cons 1 b
  obtain ⟨e,he,ee⟩ := prodRatio a c Finset.univ
  refine ⟨div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => Gamma_ne_zero (hb j))
    (Finset.prod_ne_zero_iff.mpr fun i _ => Gamma_ne_zero (ha i)), e, he, ?_⟩
  have hs : (∑ i, (a i - c i)) = -1 - σ := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_succ c]
    simp [c, σ]
    ring
  filter_upwards [ee] with n hn
  rw [hs] at hn
  rw [mul_assoc, ← hn, Finset.prod_div_distrib, Fin.prod_univ_succ (fun i => Gamma (n+c i))]
  have hr (x : ℂ) (hx : allowed x) : rising x n = Gamma (n+x) / Gamma x := by
    rw [add_comm, Gamma_add_nat_div_Gamma_eq _ hx]
    rfl
  unfold generalCoeff C
  simp_rw [fun i => hr (a i) (ha i), fun i => hr (b i) (hb i), Finset.prod_div_distrib]
  simp only [c, Fin.cons_zero, Fin.cons_succ, Gamma_nat_eq_factorial]
  rw [← mul_div_assoc, div_div_eq_mul_div]
  ring

private lemma boundaryTheta {q : ℕ} (a : Fin (q+1) → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i, allowed (a i)) (hb : ∀ j, allowed (b j)) (z : ℂ) (hz : ‖z‖ = 1) :
    (fun n : ℕ => (n : ℝ) ^ (-1 - ((∑ j, b j) - ∑ i, a i).re)) =Θ[atTop]
      (fun n => ‖generalCoeff a b n * z ^ n‖) := by
  obtain ⟨hc,e,he,ee⟩ := boundaryAsymptotic a b ha hb
  let C := (∏ j, Gamma (b j)) / ∏ i, Gamma (a i)
  apply isTheta_of_div_tendsto_nhds_ne_zero _ (norm_ne_zero_iff.mpr (show C ≠ 0 from hc))
  have ht : Tendsto (fun n => ‖C‖ * ‖1 + e n‖) atTop (𝓝 ‖C‖) := by
    simpa using (tendsto_const_nhds (x := ‖C‖)).mul
      ((tendsto_const_nhds (x := (1 : ℂ))).add (he.trans_tendsto invNatLimit)).norm
  apply ht.congr'
  filter_upwards [ee, eventually_gt_atTop 0] with n hn hp
  rw [hn, norm_mul, norm_pow, hz, one_pow, mul_one, norm_mul, norm_mul,
    norm_natCast_cpow_of_pos hp, sub_re, neg_re, one_re, mul_right_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem boundaryAbsolute : Expected.boundaryAbsolute := by
  intro q a b ha hb z hz
  have h := boundaryTheta a b ha hb z hz
  constructor
  · intro hs
    have := Real.summable_nat_rpow.mp (summable_of_isBigO_nat hs h.1)
    linarith
  · intro hs
    exact summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by linarith)) h.2

private lemma powerError {s : ℂ} (hs : s.re < 0) {e : ℕ → ℂ}
    (he : e =O[atTop] (fun n => (n : ℝ)⁻¹)) :
    Summable (fun n : ℕ => (n : ℂ) ^ s * e n) := by
  have hp : (fun n : ℕ => (n : ℂ) ^ s) =O[atTop] (fun n => (n : ℝ) ^ s.re) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norm_natCast_cpow_of_pos hn, one_mul]
    exact le_abs_self _
  apply summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (show s.re - 1 < -1 by linarith))
  refine (hp.mul he).congr' .rfl ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.rpow_sub_one (by positivity), div_eq_mul_inv]

private lemma powerVariation {s : ℂ} (hs : s.re < 0) :
    Summable (fun n : ℕ => ((n+1 : ℕ) : ℂ) ^ s - (n : ℂ) ^ s) := by
  let e (n : ℕ) := (1 + (n : ℂ)⁻¹) ^ s - 1
  have hd : DifferentiableAt ℂ (fun x : ℂ => (1+x) ^ s) 0 :=
    (differentiableAt_const _ |>.add differentiableAt_id).cpow_const (by simp)
  have ht : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using invNatLimit.ofReal
  have he : e =O[atTop] (fun n => (n : ℝ)⁻¹) := by
    have h : e =O[atTop] (fun n => (n : ℂ)⁻¹) := by
      simpa [Function.comp_def, e] using hd.isBigO_sub.comp_tendsto ht
    exact h.trans (IsBigO.of_bound 1 (Eventually.of_forall fun n => by simp))
  apply (powerError hs he).congr_atTop
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have heq : 1 + (n : ℂ)⁻¹ = ((n+1 : ℕ) : ℂ) / n := by
    push_cast
    field_simp
  have hdiv := div_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) (n+1)) (Nat.cast_nonneg n) s
  simp only [ofReal_natCast] at hdiv
  unfold e
  rw [heq, hdiv, mul_sub, mul_one, mul_div_cancel₀ _ (cpow_ne_zero_iff.mpr (.inl h0))]

private lemma coeffVariation {q : ℕ} (a : Fin (q+1) → ℂ) (b : Fin q → ℂ)
    (ha : ∀ i, allowed (a i)) (hb : ∀ j, allowed (b j))
    (hs : -1 < ((∑ j, b j) - ∑ i, a i).re) :
    Summable (fun n => generalCoeff a b (n+1) - generalCoeff a b n) := by
  obtain ⟨_,e,he,ee⟩ := boundaryAsymptotic a b ha hb
  let C := (∏ j, Gamma (b j)) / ∏ i, Gamma (a i)
  let s := -1 - ((∑ j, b j) - ∑ i, a i)
  have h : s.re < 0 := by
    simp only [s, sub_re, neg_re, one_re] at hs ⊢
    linarith
  have herr := powerError h he
  have hsum := ((powerVariation h).add (((summable_nat_add_iff 1).mpr herr).sub herr)).mul_left C
  apply hsum.congr_atTop
  filter_upwards [ee, (tendsto_add_atTop_nat 1).eventually ee] with n hn hn'
  rw [hn', hn]
  unfold C s
  ring

private lemma circleParts (u : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (hv : Summable (fun n => u (n+1) - u n))
    (ht : Tendsto (fun n => u n * z ^ n) atTop (𝓝 0)) :
    ∃ L : ℂ, Tendsto (fun N => ∑ n ∈ Finset.range N, u n * z ^ n) atTop (𝓝 L) := by
  let v (n : ℕ) := (u (n+1) - u n) * z ^ (n+1)
  have hs : Summable v := by
    apply Summable.of_norm
    simpa [v, norm_mul, norm_pow, hz] using hv.norm
  have hid (N : ℕ) :
      ((∑ n ∈ Finset.range N, v n) + u 0 - u N * z ^ N) =
        (∑ n ∈ Finset.range N, u n * z ^ n) * (1-z) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul, ← ih]
      unfold v
      rw [pow_succ]
      ring
  have h0 := sub_ne_zero.mpr (Ne.symm hne)
  refine ⟨_, ((((hs.hasSum.tendsto_sum_nat).add_const (u 0)).sub ht).div_const (1-z)).congr'
    (Eventually.of_forall fun N => ?_)⟩
  rw [hid, mul_div_cancel_right₀ _ h0]

theorem boundaryOrdinary : Expected.boundaryOrdinary := by
  intro q a b ha hb z hz hne
  have h := boundaryTheta a b ha hb z hz
  let r := ((∑ j, b j) - ∑ i, a i).re
  constructor
  · rintro ⟨L,hL⟩
    have ht : Tendsto (fun n => generalCoeff a b n * z ^ n) atTop (𝓝 0) := by
      simpa [Finset.sum_range_succ] using (hL.comp (tendsto_add_atTop_nat 1)).sub hL
    have hp := h.tendsto_zero_iff.mpr (tendsto_zero_iff_norm_tendsto_zero.mp ht)
    by_contra! hle
    obtain ⟨n, hn, hn'⟩ := ((hp.eventually (gt_mem_nhds zero_lt_one)).and
      (eventually_ge_atTop 1)).exists
    exact hn.not_ge (Real.one_le_rpow (by exact_mod_cast hn') (by linarith))
  · intro hr
    apply circleParts _ _ hz hne (coeffVariation a b ha hb hr)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply h.tendsto_zero_iff.mp
    change Tendsto (fun n : ℕ => (n : ℝ) ^ (-1-r)) atTop (𝓝 0)
    rw [show -1-r = -(1+r) by ring]
    exact (tendsto_rpow_neg_atTop (show 0 < 1+r by unfold r; linarith)).comp
      tendsto_natCast_atTop_atTop

end
end JointExpansions.AN14
