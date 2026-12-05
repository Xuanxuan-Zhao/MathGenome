import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.PacketBessel
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.UpperTreeBlocks
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecificLimits.Basic
import Batteries.Tactic.OpenPrivate

/-! Smooth frequency projections for the active scales of an upper tree. -/

open MeasureTheory Set FourierTransform
open scoped FourierTransform Convolution Classical ENNReal

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

noncomputable section

open private phase phase_mul_phase fourier_real_phase profile_decay from
  MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.PacketBessel
open private DyadicInterval.length_le_right_of_length_lt from
  MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.PacketBessel

private theorem center_eq_lower_add (I : DyadicInterval) :
    I.center = I.lower + I.length / 2 := by
  change ((I.2 : ℝ) + 1 / 2) * I.length = (I.2 : ℝ) * I.length + I.length / 2
  ring

private theorem left_upper_eq_center (I : DyadicInterval) : I.left.upper = I.center := by
  change (((2 * I.2 : ℤ) : ℝ) + 1) * I.left.length = ((I.2 : ℝ) + 1 / 2) * I.length
  rw [I.left_length]
  push_cast
  ring

private theorem frequency_length_eq_inv (P : Tile) : P.frequency.length = P.length⁻¹ :=
  eq_inv_of_mul_eq_one_right (Tile.length_mul_frequency_length P)

private theorem frequency_length_le_iff {P R : Tile} :
    P.frequency.length ≤ R.frequency.length ↔ R.length ≤ P.length := by
  rw [frequency_length_eq_inv, frequency_length_eq_inv]
  exact inv_le_inv₀ P.length_pos R.length_pos

private theorem right_subset_of_length_le {I J : DyadicInterval} {ξ : ℝ}
    (h : I.length ≤ J.length) (hI : ξ ∈ I.right.carrier) (hJ : ξ ∈ J.right.carrier) :
    I.right.carrier ⊆ J.right.carrier := by
  apply DyadicInterval.subset_of_length_le_of_mem _ hI hJ
  simpa using div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)

private theorem subset_right_of_length_lt {I J : DyadicInterval} {ξ : ℝ}
    (h : I.length < J.length) (hI : ξ ∈ I.carrier) (hJ : ξ ∈ J.right.carrier) :
    I.carrier ⊆ J.right.carrier :=
  DyadicInterval.subset_of_length_le_of_mem (DyadicInterval.length_le_right_of_length_lt h) hI hJ

private def frequencyBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 3 / 5
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def cutoffProfile : SchwartzMap ℝ ℂ :=
  (frequencyBump.hasCompactSupport.comp_left (Complex.ofReal_zero)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp frequencyBump.contDiff)

private theorem cutoffProfile_one {u : ℝ} (h : |u| ≤ 1 / 2) :
    cutoffProfile u = 1 := by
  change ((frequencyBump u : ℝ) : ℂ) = 1
  rw [frequencyBump.one_of_mem_closedBall, Complex.ofReal_one]
  simpa [Metric.mem_closedBall, Real.dist_eq, frequencyBump] using h

private theorem cutoffProfile_zero {u : ℝ} (h : 3 / 5 ≤ |u|) :
    cutoffProfile u = 0 := by
  change ((frequencyBump u : ℝ) : ℂ) = 0
  rw [frequencyBump.zero_of_le_dist, Complex.ofReal_zero]
  simpa [Real.dist_eq, frequencyBump] using h

private def cutoffKernel (I : DyadicInterval) : SchwartzMap ℝ ℂ :=
  let dilation := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 I.length I.length_pos.ne')
  (I.length : ℂ) • SchwartzMap.smulLeftCLM ℂ (phase I.center)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ dilation (𝓕⁻ cutoffProfile))

private theorem cutoffKernel_apply (I : DyadicInterval) (t : ℝ) :
    cutoffKernel I t =
      (I.length : ℂ) * (phase I.center t * (𝓕⁻ cutoffProfile) (I.length * t)) := by
  have hPhase : (phase I.center).HasTemperateGrowth := by
    unfold phase
    exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)
  unfold cutoffKernel
  simp [SchwartzMap.smulLeftCLM_apply_apply hPhase, smul_eq_mul, mul_comm t I.length]

private theorem fourier_cutoffKernel (I : DyadicInterval) (ξ : ℝ) :
    (𝓕 (cutoffKernel I)) ξ = cutoffProfile ((ξ - I.center) / I.length) := by
  rw [SchwartzMap.fourier_coe, fourier_real_phase]
  let ψ := 𝓕⁻ cutoffProfile
  let a := (ξ - I.center) / I.length
  change (∫ t, phase (-ξ) t * cutoffKernel I t) = cutoffProfile a
  have hchange (t : ℝ) :
      phase (-ξ) t * cutoffKernel I t =
        (I.length : ℂ) * (phase (-a) (I.length * t) * ψ (I.length * t)) := by
    rw [cutoffKernel_apply]
    have hphase : phase (-ξ) t * phase I.center t = phase (-a) (I.length * t) := by
      rw [phase_mul_phase, phase]
      congr 3
      dsimp [a]
      field_simp [I.length_pos.ne']
      ring
    calc
      _ = (I.length : ℂ) * ((phase (-ξ) t * phase I.center t) * ψ (I.length * t)) := by ring
      _ = _ := by rw [hphase]
  simp only [hchange]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun t => phase (-a) t * ψ t), abs_of_pos (inv_pos.mpr I.length_pos)]
  rw [← fourier_real_phase, ← SchwartzMap.fourier_coe]
  simp only [ψ, fourier_fourierInv_eq, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ I.length_pos.ne',
    Complex.ofReal_one, one_mul]

private theorem fourier_cutoffKernel_one {I : DyadicInterval} {ξ : ℝ}
    (hξ : ξ ∈ I.carrier) : (𝓕 (cutoffKernel I)) ξ = 1 := by
  rw [fourier_cutoffKernel]
  apply cutoffProfile_one
  rw [abs_div, abs_of_pos I.length_pos, div_le_iff₀ I.length_pos, abs_le]
  change I.lower ≤ ξ ∧ ξ < I.upper at hξ
  have hc := center_eq_lower_add I
  have hw := I.upper_sub_lower
  exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩

private theorem fourier_cutoffKernel_zero_of_preceding (φ : SchwartzMap ℝ ℂ)
    (hφ : AdmissibleProfile φ) (P : Tile) {I : DyadicInterval} {ξ : ℝ}
    (hI : I.carrier ⊆ P.frequency.right.carrier)
    (hξ : ξ ∈ tsupport (𝓕 (packet φ P))) : (𝓕 (cutoffKernel I)) ξ = 0 := by
  rw [fourier_cutoffKernel]
  apply cutoffProfile_zero
  rw [abs_div, abs_of_pos I.length_pos, le_div_iff₀ I.length_pos]
  apply le_trans _ (neg_le_abs _)
  have hwidth := DyadicInterval.length_le_of_subset hI
  rw [DyadicInterval.right_length] at hwidth
  rw [DyadicInterval.right_carrier] at hI
  have hleft := ((Ico_subset_Ico_iff I.lower_lt_upper).1 hI).1
  have hgap := (packet_fourier_support φ hφ P hξ).2
  change ξ ≤ P.frequency.left.upper - P.frequency.length / 8 at hgap
  rw [left_upper_eq_center] at hgap
  rw [center_eq_lower_add I]
  linarith only [hwidth, hleft, hgap, I.length_pos]

private def synthesis (φ : SchwartzMap ℝ ℂ) (T : Finset Tile)
    (b : Tile → ℂ) : SchwartzMap ℝ ℂ :=
  ∑ P ∈ T, b P • packetSchwartz φ P

@[simp] private theorem synthesis_apply (φ : SchwartzMap ℝ ℂ) (T : Finset Tile)
    (b : Tile → ℂ) (x : ℝ) :
    synthesis φ T b x = ∑ P ∈ T, b P * packet φ P x := by
  simp [synthesis, smul_eq_mul]

private def cutoffConvolution (I : DyadicInterval) (u : SchwartzMap ℝ ℂ) :
    SchwartzMap ℝ ℂ :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) u (cutoffKernel I)

private theorem fourier_packet_cutoff (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ)
    {P : Tile} {I : DyadicInterval} {ξ : ℝ}
    (hP : ξ ∈ P.frequency.right.carrier) (hI : ξ ∈ I.carrier) (η : ℝ) :
    (𝓕 (packetSchwartz φ P)) η * (𝓕 (cutoffKernel I)) η =
      if P.frequency.length ≤ I.length then (𝓕 (packetSchwartz φ P)) η else 0 := by
  have hpacket : (𝓕 (packetSchwartz φ P)) η = 𝓕 (packet φ P) η := by
    rw [SchwartzMap.fourier_coe]
    rw [show (packetSchwartz φ P : ℝ → ℂ) = packet φ P from
      funext (packetSchwartz_apply φ P)]
  rw [hpacket]
  by_cases hs : η ∈ tsupport (𝓕 (packet φ P))
  · by_cases h : P.frequency.length ≤ I.length
    · have hsub := DyadicInterval.subset_of_length_le_of_mem h (P.frequency.right_subset hP) hI
      have hη := hsub (P.frequency.left_subset (packet_fourier_support_subset_left φ hφ P hs))
      simp [h, fourier_cutoffKernel_one hη]
    · have hsub := subset_right_of_length_lt (lt_of_not_ge h) hI hP
      simp [h, fourier_cutoffKernel_zero_of_preceding φ hφ P hsub hs]
  · have hzero : 𝓕 (packet φ P) η = 0 := by
      by_contra hz
      exact hs (subset_tsupport _ hz)
    simp [hzero]

/-- The multiplier at a dyadic interval containing the top frequency keeps precisely
the packets whose frequency intervals fit inside it. -/
private theorem cutoffConvolution_eq (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ)
    (T : Finset Tile) (Q : Tile) (hT : IsUpperTree T Q)
    (b : Tile → ℂ) (I : DyadicInterval) (hI : Q.frequency.center ∈ I.carrier) :
    cutoffConvolution I (synthesis φ T b) =
      synthesis φ (T.filter (fun P => P.frequency.length ≤ I.length)) b := by
  apply (fourierEquiv ℂ (SchwartzMap ℝ ℂ)).injective
  apply SchwartzMap.ext
  intro η
  simp only [fourierEquiv_apply, cutoffConvolution, SchwartzMap.fourier_convolution,
    SchwartzMap.pairing_apply_apply, synthesis, fourier_sum, fourier_smul,
    sum_apply, smul_apply, smul_eq_mul, Finset.sum_filter]
  change ((∑ P ∈ T, b P * (𝓕 (packetSchwartz φ P)) η) * (𝓕 (cutoffKernel I)) η) =
    ∑ P ∈ T, (𝓕 (if P.frequency.length ≤ I.length then b P • packetSchwartz φ P else 0)) η
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [mul_assoc, fourier_packet_cutoff φ hφ (hT.2 P hP) hI η]
  split <;> simp_all [smul_eq_mul]

private theorem frequency_length_le_right_iff {P R : Tile} :
    P.frequency.length ≤ R.frequency.right.length ↔ P.frequency.length < R.frequency.length :=
  ⟨fun h => h.trans_lt (by rw [DyadicInterval.right_length]; linarith [R.frequency.length_pos]),
    DyadicInterval.length_le_right_of_length_lt⟩

private theorem selected_block_eq (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ)
    (T : Finset Tile) (Q : Tile) (hT : IsUpperTree T Q) (b : Tile → ℂ)
    (J : DyadicInterval) (v : ℝ) :
    let S := T.filter (fun P => 4 * J.length ≤ P.length ∧ v ∈ P.frequency.right.carrier)
    S.Nonempty → ∃ A ∈ S, ∃ B ∈ S,
      synthesis φ S b = cutoffConvolution A.frequency (synthesis φ T b) -
        cutoffConvolution B.frequency.right (synthesis φ T b) := by
  classical
  dsimp only
  let S := T.filter (fun P => 4 * J.length ≤ P.length ∧ v ∈ P.frequency.right.carrier)
  intro hS
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image S (fun P => P.frequency.length) hS
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image S (fun P => P.frequency.length) hS
  refine ⟨A, hA, B, hB, ?_⟩
  have hAt := Finset.mem_of_mem_filter A hA
  have hBt := Finset.mem_of_mem_filter B hB
  have hAmin := hmin A hA
  have hSiff (P : Tile) (hP : P ∈ T) :
      P ∈ S ↔ B.frequency.length ≤ P.frequency.length ∧
        P.frequency.length ≤ A.frequency.length := by
    refine ⟨fun hp => ⟨hmin P hp, hmax P hp⟩, fun ⟨h₁, h₂⟩ => ?_⟩
    have hBprops := (Finset.mem_filter.mp hB).2
    exact Finset.mem_filter.mpr ⟨hP,
      (Finset.mem_filter.mp hA).2.1.trans (frequency_length_le_iff.mp h₂),
      right_subset_of_length_le h₁ (hT.2 B hBt) (hT.2 P hP) hBprops.2⟩
  rw [cutoffConvolution_eq φ hφ T Q hT b A.frequency (A.frequency.right_subset (hT.2 A hAt)),
    cutoffConvolution_eq φ hφ T Q hT b B.frequency.right (hT.2 B hBt)]
  change synthesis φ S b = _
  unfold synthesis
  simp only [S, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P hP => ?_
  have h := hSiff P hP
  simp only [S, Finset.mem_filter, hP, true_and] at h
  simp only [frequency_length_le_right_iff, h]
  by_cases hlow : P.frequency.length < B.frequency.length
  · simp [hlow, not_le_of_gt hlow, (hlow.trans_le hAmin).le]
  · simp [hlow, le_of_not_gt hlow]

private theorem dyadic_radius (a : ℝ) (ha : 0 ≤ a) :
    ∃ n : ℕ, 2 ^ n ≤ 1 + a ∧ a < 2 * 2 ^ n := by
  obtain ⟨n, hl, hu⟩ := exists_nat_pow_near (show 1 ≤ 1 + a by linarith)
    (show (1 : ℝ) < 2 by norm_num)
  exact ⟨n, hl, by rw [pow_succ'] at hu; linarith⟩

/-- A kernel with quadratic decay at scale `s` is dominated by a geometric sum
of interval averages, all on intervals containing `y`. -/
private theorem lintegral_kernel_le_maximal (u : SchwartzMap ℝ ℂ)
    (k : ℝ → ℂ) {D s x y : ℝ} (hD : 0 < D) (hs : 0 < s) (hxy : |y - x| ≤ s)
    (hk : ∀ t, ‖k t‖ ≤ D / s / (1 + |t| / s) ^ 2) :
    (∫⁻ z, ‖u z * k (x - z)‖ₑ) ≤
      ENNReal.ofReal (8 * D) * intervalMaximal (u : ℝ → ℂ) y := by
  let r (n : ℕ) := 2 * (2 : ℝ) ^ n * s
  let ball (n : ℕ) := Ioo (x - r n) (x + r n)
  let weight (n : ℕ) := ENNReal.ofReal (D / s / ((2 : ℝ) ^ n) ^ 2)
  let term (n : ℕ) (z : ℝ) := weight n * (ball n).indicator (fun t => ‖u t‖ₑ) z
  let M := intervalMaximal (u : ℝ → ℂ) y
  have hMeas (n : ℕ) : Measurable (term n) :=
    measurable_const.mul (u.continuous.enorm.measurable.indicator measurableSet_Ioo)
  have hpoint (z : ℝ) : ‖u z * k (x - z)‖ₑ ≤ ∑' n, term n z := by
    obtain ⟨n, hlo, hhi⟩ := dyadic_radius (|x - z| / s) (by positivity)
    have hz₁ := (div_lt_iff₀ hs).1 hhi
    have hz₂ := abs_lt.mp hz₁
    have hz : z ∈ ball n := ⟨by dsimp [r]; linarith [hz₂.2],
      by dsimp [r]; linarith [hz₂.1]⟩
    have hw : ‖k (x - z)‖ₑ ≤ weight n := by
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      exact (hk (x - z)).trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_left₀ (by positivity) hlo _))
    calc
      ‖u z * k (x - z)‖ₑ = ‖u z‖ₑ * ‖k (x - z)‖ₑ := enorm_mul _ _
      _ ≤ term n z := by
        simp only [term, indicator_of_mem hz, mul_comm (weight n)]
        gcongr
      _ ≤ ∑' n, term n z := ENNReal.le_tsum (f := fun j => term j z) n
  have hterm (n : ℕ) :
      (∫⁻ z, term n z) ≤ (2⁻¹ : ℝ≥0∞) ^ n * (ENNReal.ofReal (4 * D) * M) := by
    have hr : s < r n := by
      have hp : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hm := mul_le_mul_of_nonneg_right hp hs.le
      dsimp [r]
      nlinarith
    have hy := abs_le.mp hxy
    have hy' : y ∈ ball n := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hab : x - r n < x + r n := by linarith
    have hvol : ENNReal.ofReal (x + r n - (x - r n)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    have hmass :
        (∫⁻ z in ball n, ‖u z‖ₑ) ≤ ENNReal.ofReal (x + r n - (x - r n)) * M := by
      have hA := intervalAverage_le_intervalMaximal (u : ℝ → ℂ) hy'
      exact ((ENNReal.div_le_iff hvol ENNReal.ofReal_ne_top).mp hA).trans_eq (mul_comm _ _)
    have hweight :
        weight n * ENNReal.ofReal (x + r n - (x - r n)) =
          (2⁻¹ : ℝ≥0∞) ^ n * ENNReal.ofReal (4 * D) := by
      have hp : 0 < (2 : ℝ) ^ n := by positivity
      have he : (D / s / ((2 : ℝ) ^ n)^2) * (x + r n - (x - r n)) =
          ((2 : ℝ)⁻¹)^n * (4 * D) := by
        dsimp [r]
        rw [inv_pow]
        field_simp [hs.ne', hp.ne']
        ring
      dsimp only [weight]
      rw [← ENNReal.ofReal_mul (by positivity), he,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    calc
      (∫⁻ z, term n z) = weight n * (∫⁻ z in ball n, ‖u z‖ₑ) := by
        have hb : MeasurableSet (ball n) := measurableSet_Ioo
        dsimp only [term]
        rw [lintegral_const_mul _ (u.continuous.enorm.measurable.indicator hb),
          lintegral_indicator hb]
      _ ≤ weight n * (ENNReal.ofReal (x + r n - (x - r n)) * M) := by gcongr
      _ = _ := by rw [← mul_assoc, hweight, mul_assoc]
  calc
    _ ≤ ∫⁻ z, ∑' n, term n z := lintegral_mono hpoint
    _ = ∑' n, ∫⁻ z, term n z := lintegral_tsum (fun n => (hMeas n).aemeasurable)
    _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n * (ENNReal.ofReal (4 * D) * M) := ENNReal.tsum_le_tsum hterm
    _ = _ := by
      change _ = ENNReal.ofReal (8 * D) * M
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, ← mul_assoc]
      have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf

private theorem cutoffKernel_decay :
    ∃ D : ℝ, 0 < D ∧ ∀ (I : DyadicInterval) (t : ℝ),
      ‖cutoffKernel I t‖ ≤ D / I.length⁻¹ / (1 + |t| / I.length⁻¹) ^ 2 := by
  obtain ⟨D, hD, hdecay⟩ := profile_decay (𝓕⁻ cutoffProfile) 2
  refine ⟨D, hD, fun I t => ?_⟩
  have hphase : ‖phase I.center t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h := hdecay (I.length * t)
  have hlen := I.length_pos
  rw [abs_mul, abs_of_pos I.length_pos, Real.rpow_neg (by positivity), Real.rpow_two] at h
  rw [cutoffKernel_apply, norm_mul, norm_mul, hphase, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos I.length_pos]
  simpa only [div_eq_mul_inv, inv_inv, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left h I.length_pos.le

private theorem cutoffConvolution_le_maximal (u : SchwartzMap ℝ ℂ) (I : DyadicInterval)
    {D x y : ℝ} (hD : 0 < D) (hxy : |y - x| ≤ I.length⁻¹)
    (hdecay : ∀ t : ℝ, ‖cutoffKernel I t‖ ≤ D / I.length⁻¹ /
      (1 + |t| / I.length⁻¹) ^ 2) :
    ‖cutoffConvolution I u x‖ₑ ≤ ENNReal.ofReal (8 * D) * intervalMaximal (u : ℝ → ℂ) y := by
  rw [cutoffConvolution, SchwartzMap.convolution_apply, convolution_def]
  change ‖∫ z, u z * cutoffKernel I (x - z)‖ₑ ≤ _
  exact (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_kernel_le_maximal u (cutoffKernel I) hD (inv_pos.mpr I.length_pos) hxy hdecay)

theorem upperTree_block_maximal : Specs.FourierAN06.TimeFrequency.UpperTreeBlockMaximal := by
  classical
  intro φ hφ
  obtain ⟨D, hD, hdecay⟩ := cutoffKernel_decay
  refine ⟨8 * D + 8 * D, by positivity, ?_⟩
  intro T Q hT b J N x y hx hy
  let U := synthesis φ T b
  let S := T.filter (fun P => 4 * J.length ≤ P.length ∧ N x ∈ P.frequency.right.carrier)
  have hU : (U : ℝ → ℂ) = fun z => ∑ P ∈ T, b P * packet φ P z :=
    funext (synthesis_apply φ T b)
  rw [← hU]
  change ‖∑ P ∈ S, b P * packet φ P x‖ₑ ≤ _
  by_cases hS : S.Nonempty
  · obtain ⟨A, hA, B, hB, hblock⟩ := selected_block_eq φ hφ T Q hT b J (N x) hS
    have hdist : |y - x| ≤ J.length := by
      change J.lower ≤ x ∧ x < J.upper at hx
      change J.lower ≤ y ∧ y < J.upper at hy
      exact abs_le.mpr ⟨by linarith [hx.2, hy.1, DyadicInterval.upper_sub_lower J],
        by linarith [hy.2, hx.1, DyadicInterval.upper_sub_lower J]⟩
    have hA' : |y - x| ≤ A.frequency.length⁻¹ := by
      rw [frequency_length_eq_inv, inv_inv]
      linarith only [hdist, (Finset.mem_filter.mp hA).2.1, DyadicInterval.length_pos J]
    have hB' : |y - x| ≤ B.frequency.right.length⁻¹ := by
      rw [DyadicInterval.right_length, div_eq_mul_inv, mul_inv, frequency_length_eq_inv, inv_inv,
        inv_inv]
      linarith only [hdist, (Finset.mem_filter.mp hB).2.1, DyadicInterval.length_pos J]
    rw [← synthesis_apply, hblock, sub_apply]
    have h₁ := cutoffConvolution_le_maximal U A.frequency hD hA' (hdecay A.frequency)
    have h₂ := cutoffConvolution_le_maximal U B.frequency.right hD hB' (hdecay B.frequency.right)
    calc
      _ ≤ ‖cutoffConvolution A.frequency U x‖ₑ +
          ‖cutoffConvolution B.frequency.right U x‖ₑ := by
        rw [sub_eq_add_neg]
        exact (enorm_add_le _ _).trans_eq (by rw [enorm_neg])
      _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)])
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

end

end FourierAN06.TimeFrequency
