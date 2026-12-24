import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtJointMinimum
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Mobius

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtJointSteps
open Filter Set Function
open scoped Topology

noncomputable section

namespace YeChenII.RtJointMinimum

open DiskSpec CoefficientSpec DegreeDefsSpec RatdefsSpec LimitSpec
open RtTranslationsSpec RtJointStepsSpec RtJointMinimumSpec
open QcIntegrationSpec

private theorem sphereFinite_finiteChart {x : S} (h : x ≠ sphereInfty) :
    sphereFinite (finiteChart x) = x := by
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe z => rfl

private theorem affine_coordinate {d : ℕ} (T : StepCharts d) (p q : MobiusTriple)
    (Y : ℕ → ℂ → S) (n : ℕ) (hs : deriv (T.Z p q Y n) 0 ≠ 0) (x : ℂ) :
    T.P p q Y n (T.Pinv p q Y n x) = x := by
  simp only [StepCharts.P, StepCharts.Pinv]
  field_simp
  ring

private theorem return_coincidence {d : ℕ} (f : Rat d) (T : StepCharts d)
    (p q : MobiusTriple) (Y : ℕ → ℂ → S) (n j : ℕ) (y : ℂ)
    (hq : q.val.1 = sphereInfty) (hH : T.H p.val.1 = p.val.1)
    (hg : T.g.val = T.H ∘ f.val ∘ T.H.symm)
    (hy : Y n y ≠ p.val.1) (h0 : Y n 0 ≠ p.val.1)
    (hz : T.returnPoint p q Y j n 0 ≠ sphereInfty)
    (hs : deriv (T.Z p q Y n) 0 ≠ 0)
    (hA0 : T.Smap p q Y n 0 = 0)
    (hAy : T.Smap p q Y n y = T.returnMap p q Y j n 0) :
    RatdefsSpec.ratIterate f j (Y n 0) = Y n y := by
  have hM : mobiusNormalization p q p.val.1 = sphereInfty :=
    (YeChenII.mobiusNormalization_unique p q).2.1.trans hq
  have hleft : LeftInverse (mobiusNormalization q p) (mobiusNormalization p q) :=
    (YeChenII.mobiusNormalization_inverse p q).2.2.1
  have hfin (x : ℂ) (hx : Y n x ≠ p.val.1) :
      mobiusNormalization p q (T.H (Y n x)) ≠ sphereInfty := by
    intro hx'
    exact hx (T.H.injective (hleft.injective (hx'.trans hM.symm) |>.trans hH.symm))
  have hP0 : mobiusNormalization p q (T.H (Y n 0)) = sphereFinite (T.P p q Y n 0) := by
    rw [← sphereFinite_finiteChart (hfin 0 h0)]
    exact congrArg sphereFinite ((affine_coordinate T p q Y n hs _).symm.trans
      (congrArg (T.P p q Y n) hA0))
  have hPy : mobiusNormalization p q (T.H (Y n y)) = T.returnPoint p q Y j n 0 := by
    rw [← sphereFinite_finiteChart (hfin y hy), ← sphereFinite_finiteChart hz]
    apply congrArg sphereFinite
    exact (affine_coordinate T p q Y n hs _).symm.trans
      ((congrArg (T.P p q Y n) hAy).trans (affine_coordinate T p q Y n hs _))
  have hsemi : Semiconj T.H f.val T.g.val := by
    intro x
    simp [hg]
  have hret : T.returnPoint p q Y j n 0 =
      mobiusNormalization p q (T.H (RatdefsSpec.ratIterate f j (Y n 0))) := by
    change mobiusNormalization p q
      (RatdefsSpec.ratIterate T.g j
        (mobiusNormalization q p (sphereFinite (T.P p q Y n 0)))) = _
    rw [← hP0, hleft]
    exact congrArg (mobiusNormalization p q) ((hsemi.iterate_right j (Y n 0)).symm)
  exact T.H.injective (hleft.injective (hret.symm.trans hPy.symm))

private theorem earlier_time_coefficients {h k j : ℕ} {a m : ℤ}
    (hk : 0 < k) (hkh : k < h) (hj : 0 < j) (hjh : j < h)
    (ht : (j : ℤ) = a * (h : ℤ) + m * (k : ℤ)) :
    m ≠ 0 ∧ |a| ≤ |m| := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hkh' : (k : ℤ) < h := by exact_mod_cast hkh
  have hh' : (0 : ℤ) < h := hk'.trans hkh'
  have hj' : (0 : ℤ) < j := by exact_mod_cast hj
  have hjh' : (j : ℤ) < h := by exact_mod_cast hjh
  have hm : m ≠ 0 := by
    intro he
    rw [he, zero_mul, add_zero] at ht
    by_cases ha : a ≤ 0
    · rw [ht] at hj'
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ha hh'.le)) hj'
    · have ha' : 1 ≤ a := by omega
      have hprod := mul_le_mul_of_nonneg_right ha' hh'.le
      rw [one_mul, ← ht] at hprod
      omega
  refine ⟨hm, ?_⟩
  rcases lt_or_gt_of_ne hm with hmneg | hmpos
  · have hmk0 := mul_neg_of_neg_of_pos hmneg hk'
    have hmk := mul_lt_mul_of_neg_left hkh' hmneg
    have haprod : 0 < a * (h : ℤ) := by linarith
    have ha : 0 < a := pos_of_mul_pos_left haprod hh'.le
    have hprod : (a + m) * (h : ℤ) < 1 * (h : ℤ) := by
      rw [add_mul, one_mul]
      linarith
    have ham : a + m < 1 := lt_of_mul_lt_mul_right hprod hh'.le
    rw [abs_of_pos ha, abs_of_neg hmneg]
    omega
  · have hmk0 := mul_pos hmpos hk'
    have hmk := mul_lt_mul_of_pos_left hkh' hmpos
    have hprod : a * (h : ℤ) < 1 * (h : ℤ) := by
      rw [one_mul]
      linarith
    have ha : a < 1 := lt_of_mul_lt_mul_right hprod hh'.le
    have hprod' : 0 < (a + m) * (h : ℤ) := by
      rw [add_mul]
      linarith
    have ham : 0 < a + m := pos_of_mul_pos_left hprod' hh'.le
    rw [abs_of_nonpos (by omega : a ≤ 0), abs_of_pos hmpos]
    omega

private theorem displacement_lower_bound {L : ℂ ≃L[ℝ] ℂ} {A : ℂ → ℂ}
    {u v y : ℂ} {e : ℝ} {a m : ℤ} (hm : m ≠ 0) (ha : |a| ≤ |m|)
    (hy : y = a • u + m • v) (he : ‖A y - L y‖ < e)
    (hgap : 0 ≤ ‖L v‖ - ‖L u‖) :
    ‖L v‖ - ‖L u‖ - e ≤ ‖A y‖ := by
  have ha' : |(a : ℝ)| ≤ |(m : ℝ)| := by exact_mod_cast ha
  have hm' : (1 : ℝ) ≤ |(m : ℝ)| := by
    have h : (1 : ℤ) ≤ |m| := by
      rcases lt_or_gt_of_ne hm with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    exact_mod_cast h
  have htriangle : ‖m • L v‖ ≤ ‖L y‖ + ‖a • L u‖ := by
    have hx : m • L v = L y - a • L u := by
      rw [hy, map_add, map_zsmul, map_zsmul]
      abel
    rw [hx]
    exact norm_sub_le _ _
  rw [norm_zsmul ℝ, norm_zsmul ℝ, Real.norm_eq_abs, Real.norm_eq_abs] at htriangle
  have hmul := mul_le_mul_of_nonneg_right ha' (norm_nonneg (L u))
  have hmul' := mul_le_mul_of_nonneg_right hm' hgap
  have htriangle' : ‖L y‖ ≤ ‖A y‖ + ‖A y - L y‖ := by
    simpa [norm_sub_rev] using (norm_le_insert' (L y) (A y))
  rw [one_mul, mul_sub] at hmul'
  linarith

private theorem disk_norm_lt {K : ℝ} {z : ℂ} (hz : z ∈ DiskSpec.disk 0 K) : ‖z‖ < K := by
  simpa [DiskSpec.disk, Metric.mem_ball, dist_zero_right] using hz

private theorem normalized_short_vector (b : ℂ) (D : ℝ) :
    (‖b‖ / D) • (b / (‖b‖ : ℂ)) = b / (D : ℂ) := by
  by_cases hb : b = 0
  · simp [hb]
  rw [Complex.real_smul, Complex.ofReal_div]
  have hn : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hb)
  calc
    _ = (‖b‖ : ℂ) * b / ((D : ℂ) * (‖b‖ : ℂ)) := div_mul_div_comm _ _ _ _
    _ = b / (D : ℂ) := by
      rw [mul_comm (‖b‖ : ℂ) b]
      exact mul_div_mul_right b (D : ℂ) hn

theorem joint_earlier_return_bound_conditional
    (steps : joint_transverse_steps_type) : joint_earlier_return_bound_type := by
  classical
  intro d hd outer inner f μ r Y h k δ D b c
  dsimp only
  intro hμ hinv hdata _ _ hfield hb hc hdet hsteps hcoinc
  obtain ⟨p, q, B, C, short, T, hp, hp₂, hq, hq₂, hB, hBC, hi,
    hBn, hCn, hcase, hfixed, hv, heta, hjoint⟩ :=
    steps hd outer inner f μ r Y h k δ D b c hμ hinv hdata hfield hb hc hdet hsteps
  refine ⟨p, q, B, C, short, T, hp, hp₂, hq, hq₂, hB, hBC, hi,
    hBn, hCn, hcase, hfixed, hv, heta, hjoint, ?_⟩
  let F := freeFilter inner
  let O := freeFilter outer
  let ρ := fun n => ‖b n‖ / D n
  let Bn := fun n => b n / (‖b n‖ : ℂ)
  let Cn := fun n => c n / (D n : ℂ)
  let u := fun n => ρ n • Bn n
  let v := stepDirection short B C
  have hD (n : ℕ) : 0 < D n := (hdata n).2.2.2.2.2.1.trans_le
    (hdata n).2.2.2.2.2.2
  have hu (n : ℕ) : u n = b n / (D n : ℂ) := normalized_short_vector _ _
  obtain ⟨Cb, hCb⟩ := Asymptotics.isBigO_iff.mp hb.1.2
  obtain ⟨Cc, hCc⟩ := Asymptotics.isBigO_iff.mp hc.1.2
  have hbounded : ∀ᶠ n in F, ‖u n‖ + ‖Cn n‖ ≤ max Cb 0 + Cc := by
    filter_upwards [hCb, hCc] with n hn hn'
    have hδ := (hdata n).2.2.2.2.2.1
    have hδD := (hdata n).2.2.2.2.2.2
    have hb' : ‖b n‖ / D n ≤ max Cb 0 := by
      apply (div_le_iff₀ (hD n)).2
      simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (b n)), abs_of_pos hδ] at hn
      exact hn.trans (mul_le_mul (le_max_left _ _) hδD hδ.le (le_max_right _ _))
    have hc' : ‖c n‖ / D n ≤ Cc := by
      apply (div_le_iff₀ (hD n)).2
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (c n)), abs_of_pos (hD n)]
        using hn'
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hD n)]
    have heq : ‖Cn n‖ = ‖c n‖ / D n := by
      simp only [Cn, norm_div, Complex.norm_real, Real.norm_of_nonneg (hD n).le]
    rw [heq]
    exact add_le_add hb' hc'
  intro ε hε
  let e : ℝ := min ε 1 / 8
  have he : 0 < e := div_pos (lt_min hε zero_lt_one) (by norm_num)
  have heε : 8 * e ≤ ε := by dsimp [e]; linarith [min_le_left ε (1 : ℝ)]
  have he₁ : 8 * e ≤ 1 := by dsimp [e]; linarith [min_le_right ε (1 : ℝ)]
  have hηsmall : ∀ᶠ l in O, ∀ᶠ n in F,
      stepScale short l (ρ n) < e / (‖v‖ + 1) := by
    have hpos : 0 < e / (‖v‖ + 1) := div_pos he (by positivity)
    have hsmall : ∀ᶠ i : ℕ × ℕ in O.curry F,
        stepScale short i.1 (ρ i.2) < e / (‖v‖ + 1) := by
      filter_upwards [Metric.tendsto_nhds.mp heta _ hpos] with i hi
      exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hi)
    exact eventually_curry_iff.mp hsmall
  have hlpos : ∀ᶠ l in O, 1 ≤ l := outer.property (eventually_ge_atTop 1)
  change ∀ᶠ l in O, ∀ᶠ n in F, ∀ j : ℕ, 0 < j → j < h n →
    (T l).returnPoint p q Y j n 0 = sphereInfty ∨
      1 - ε ≤ ‖(T l).returnMap p q Y j n 0‖
  filter_upwards [hlpos, hηsmall] with l hl hlη
  let A := (T l).Smap p q Y
  let Ainv := (T l).Sinv p q Y r
  let L := (T l).L
  let C₀ := max Cb 0 + Cc
  let K : ℝ := 3 + C₀ + (2 + 1) * ‖L.symm.toContinuousLinearMap‖
  have hf := hfixed l hl
  dsimp only [FixedStepLimits] at hf
  obtain ⟨_, _, _, _, _, hH, hg, _, _, _, _, _, hcharts, hA, _, hK, hformula, hlimits⟩ := hf
  have hK' := hK 2 C₀ le_rfl hbounded
  have hclose := hA.2 (Metric.closedBall 0 K) (isCompact_closedBall _ _) (subset_univ _) e he
  have hzero : (0 : ℂ) ∈ Metric.closedBall 0 2 := by simp
  have hH₀ : (T l).H p.val.1 = p.val.1 := by
    have hh := hH.1.2.2 (0 : Fin 3)
    simpa using hh
  filter_upwards [hlη, hK', hclose, hformula 2 le_rfl, hlimits 2 le_rfl e he, hcoinc K]
    with n hnη hnK hnclose hnformula hnlim hncoinc
  obtain ⟨hId, hA0, hderiv⟩ := hcharts n
  have h0 : (0 : ℂ) ∈ DiskSpec.disk 0 (r n) := by
    simpa [DiskSpec.disk, Metric.mem_ball] using (hdata n).1
  have hAinv0 : Ainv n 0 = 0 := by
    change chartInverse (DiskSpec.disk 0 (r n)) (A n) 0 = 0
    conv_lhs => arg 3; rw [← hA0]
    exact hId.leftInvOn_invFunOn h0
  change (T l).Sinv p q Y r n 0 = 0 at hAinv0
  have hnerror (x : ℂ) (hx : x ∈ DiskSpec.disk 0 K) : ‖A n x - L x‖ < e :=
    by simpa only [dist_eq_norm] using
      hnclose x (by simpa [Metric.mem_closedBall, dist_zero_right] using (disk_norm_lt hx).le)
  have hFu : (T l).returnMap p q Y (h n) n 0 = A n (u n) := by
    simpa only [hAinv0, zero_add] using (hnformula 0 hzero).2.2.1
  have hGc : (T l).returnMap p q Y (k n) n 0 = A n (Cn n) := by
    simpa only [hAinv0, zero_add] using (hnformula 0 hzero).2.2.2
  obtain ⟨hηpos, hnlim⟩ := hnlim
  have hFsmall : ‖A n (u n)‖ < e := by
    let η := stepScale short l (ρ n)
    have heq : ‖A n (u n) / (η : ℂ) - v‖ < e := by
      simpa only [hFu, sub_zero] using (hnlim 0 hzero).1
    have hquot := norm_le_insert' (A n (u n) / (η : ℂ)) v
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hηpos] at hquot
    have hprod : ‖A n (u n)‖ < (‖v‖ + 1) * η :=
      (div_lt_iff₀ hηpos).mp (hquot.trans_lt (by linarith))
    rw [mul_comm] at hprod
    exact hprod.trans ((lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp hnη)
  have hGsmall : ‖A n (Cn n) - 1‖ < e := by
    simpa only [hGc, zero_add] using (hnlim 0 hzero).2
  have hLu : ‖L (u n)‖ < 2 * e := by
    have huK : u n ∈ DiskSpec.disk 0 K := by
      simpa only [hAinv0, zero_add] using (hnK.2 0 hzero).2.2.1
    have ht := norm_le_insert' (L (u n)) (A n (u n))
    rw [norm_sub_rev] at ht
    linarith [hnerror _ huK]
  have hLc : 1 - 2 * e < ‖L (Cn n)‖ := by
    have hcK : Cn n ∈ DiskSpec.disk 0 K := by
      simpa only [hAinv0, zero_add] using (hnK.2 0 hzero).2.2.2
    have ht := norm_le_insert' (A n (Cn n)) (L (Cn n))
    have ht' := norm_le_insert' (1 : ℂ) (A n (Cn n))
    rw [norm_one, norm_sub_rev] at ht'
    linarith [hnerror _ hcK]
  intro j hj hjh
  by_cases hinf : (T l).returnPoint p q Y j n 0 = sphereInfty
  · exact Or.inl hinf
  right
  let z := (T l).returnMap p q Y j n 0
  change 1 - ε ≤ ‖z‖
  by_cases hz : ‖z‖ ≤ 2
  · have hzball : z ∈ Metric.closedBall 0 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    obtain ⟨hzimage, hyK, _, _⟩ := hnK.2 z hzball
    let y := Ainv n z
    have hyU : y ∈ DiskSpec.disk 0 (r n) := hnK.1 hyK
    have hyz : A n y = z := Function.invFunOn_eq hzimage
    have homit (x : ℂ) (hx : x ∈ DiskSpec.disk 0 (r n)) : Y n x ≠ p.val.1 := by
      intro hEq
      exact ((hdata n).2.2.1 hx) (hEq.symm ▸ hp)
    have hco := return_coincidence f (T l) p q Y n j y hq hH₀ hg
      (homit y hyU) (homit 0 h0) hinf hderiv hA0 hyz
    let w := y * (D n : ℂ)
    have hDn : (D n : ℂ) ≠ 0 := by exact_mod_cast (hD n).ne'
    have hwy : w / (D n : ℂ) = y := mul_div_cancel_right₀ _ hDn
    have hw : ‖w‖ ≤ K * D n := by
      rw [show w = y * (D n : ℂ) from rfl, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hD n)]
      exact mul_le_mul_of_nonneg_right (disk_norm_lt hyK).le (hD n).le
    obtain ⟨a, m, hwm, htime⟩ := hncoinc j w hj hjh hw h0
      (by simpa only [hwy] using hyU) (by simpa only [hwy] using hco)
    obtain ⟨hm, ha⟩ := earlier_time_coefficients (hdata n).2.2.2.1
      (hdata n).2.2.2.2.1 hj hjh htime
    have hyn : y = a • u n + m • Cn n := by
      rw [← hwy, hwm, hu]
      simp only [Cn, div_eq_mul_inv, add_mul, smul_mul_assoc]
    have hbnd := displacement_lower_bound hm ha hyn (hnerror y hyK)
      (show 0 ≤ ‖L (Cn n)‖ - ‖L (u n)‖ by linarith)
    rw [hyz] at hbnd
    linarith
  · linarith [lt_of_not_ge hz]

end YeChenII.RtJointMinimum

theorem _root_.«YeChenII».«RtJointMinimum».«joint_earlier_return_bound» : _root_.«YeChenII».«RtJointMinimumSpec».«joint_earlier_return_bound_type» :=
  @_root_.«YeChenII».«RtJointMinimum».«joint_earlier_return_bound_conditional» (@_root_.«YeChenII».«RtJointSteps».«joint_transverse_steps»)
