import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SharpExamples
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineOscillation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.SharpSeparation
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Model
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory
open scoped BigOperators Topology fwdDiff

namespace ComplexShiftLimits

open SharpExamplesSpec AffineFactorsSpec AffineOscillationSpec ShiftSpec

noncomputable section

private def signedChoose (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  (-1 : ℝ) ^ (m - j.val) * (m.choose j.val : ℝ)

private theorem frequency_eq (m : ℕ) (ε : ℝ) (N : Positive) (j : Fin (m + 1)) :
    sharpFrequency m ε N j = (ε * signedChoose m j) * (N.val : ℝ) ^ m := by
  unfold sharpFrequency signedChoose
  ring

private theorem signedChoose_moment (m l : ℕ) (hl : l ≤ m) :
    ∑ j : Fin (m + 1), signedChoose m j * (j.val : ℝ) ^ l =
      if l = m then (m.factorial : ℝ) else 0 := by
  have hd := fwdDiff_iter_eq_sum_shift (1 : ℝ) (fun x : ℝ => x ^ l) m 0
  have hs : ((fwdDiff (1 : ℝ))^[m] (fun x : ℝ => x ^ l)) 0 =
      ∑ j : Fin (m + 1), signedChoose m j * (j.val : ℝ) ^ l := by
    rw [hd, ← Fin.sum_univ_eq_sum_range]
    simp [signedChoose, zsmul_eq_mul]
  rw [← hs]
  rcases hl.eq_or_lt with rfl | hlt
  · rw [fwdDiff_iter_eq_factorial]
    simp
  · rw [fwdDiff_iter_pow_eq_zero_of_lt hlt]
    simp [hlt.ne]

private theorem factor_moment (m l : ℕ) (ε : ℝ) (N : Positive) :
    ∑ j : Fin (m + 1), sharpFrequency m ε N j * (j.val : ℝ) ^ l =
      ε * (N.val : ℝ) ^ m *
        (∑ j : Fin (m + 1), signedChoose m j * (j.val : ℝ) ^ l) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [frequency_eq]; ring

theorem sharpMoments : sharpMomentsStatement := by
  intro m ε N l hl
  rw [factor_moment, signedChoose_moment m l hl]
  split <;> simp

private theorem sharpRatio_eq (m : ℕ) (j : Fin (m + 1)) :
    AffineDataSpec.affineRatio (sharpForms m) j = (j.val : ℝ) := by
  simp [AffineDataSpec.affineRatio, sharpForms]

private theorem tendsto_positive_val : Tendsto (fun N : Positive => N.val) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  exact eventually_atTop.2 ⟨⟨n + 1, Nat.succ_pos _⟩, fun N hN =>
    (Nat.le_succ n).trans hN⟩

private theorem combinationIntegral_continuous (K : ℕ) :
    Continuous (Specs.combinationIntegralValue K) := by
  rw [continuous_iff_continuousAt]
  intro L
  unfold ContinuousAt Specs.combinationIntegralValue
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · apply Eventually.of_forall
    intro A
    apply Measurable.aestronglyMeasurable
    unfold Specs.combinationPhaseValue
    fun_prop
  · exact Eventually.of_forall fun A => Eventually.of_forall fun x _ => by
      rw [Complex.norm_exp_I_mul_ofReal]
  · exact intervalIntegrable_const
  · apply Eventually.of_forall
    intro x _
    have h : Continuous (fun A : Fin (K + 1) → ℝ =>
        Complex.exp (Complex.I * (Specs.combinationPhaseValue K A x : ℂ))) := by
      unfold Specs.combinationPhaseValue
      fun_prop
    exact h.continuousAt

private def sharpCoefficients (m : ℕ) (ε : ℝ) (l : Fin (m + 2)) : ℝ :=
  if l.val = m then ε * (m.factorial : ℝ) else 0

private theorem tendsto_sharpCoefficients (m : ℕ) (ε : ℝ) :
    Tendsto (fun N : Positive => AffineFactorsSpec.affineCoefficients (sharpForms m) N (m + 1)
      (sharpFrequency m ε N)) atTop (𝓝 (sharpCoefficients m ε)) := by
  apply tendsto_pi_nhds.2
  intro l
  change Tendsto (fun N : Positive => AffineFactorsSpec.affineCoefficients (sharpForms m) N (m + 1)
    (sharpFrequency m ε N) l) atTop (𝓝 (sharpCoefficients m ε l))
  simp only [AffineFactorsSpec.affineCoefficients, sharpRatio_eq, sharpCoefficients]
  have hfloor : Tendsto (fun N : Positive => (N.val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_positive_val
  by_cases hl : l.val ≤ m
  · simp_rw [factor_moment, signedChoose_moment m l.val hl]
    split_ifs with heq
    · have h (N : Positive) : ε * (N.val : ℝ) ^ m * (m.factorial : ℝ) /
          (N.val : ℝ) ^ m = ε * (m.factorial : ℝ) := by
        have hN : (N.val : ℝ) ≠ 0 := by positivity
        field_simp
      simp_rw [heq, h]
      exact tendsto_const_nhds
    · simp
  · have heq : l.val = m + 1 := by have := l.isLt; omega
    let A : ℝ := ∑ j : Fin (m + 1), signedChoose m j * (j.val : ℝ) ^ (m + 1)
    have h (N : Positive) :
        (∑ j : Fin (m + 1), sharpFrequency m ε N j * (j.val : ℝ) ^ l.val) /
          (N.val : ℝ) ^ l.val = (ε * A) * (N.val : ℝ)⁻¹ := by
      rw [factor_moment, heq, pow_succ' (N.val : ℝ) m]
      change ε * (N.val : ℝ) ^ m * A / ((N.val : ℝ) * (N.val : ℝ) ^ m) = _
      have hN : (N.val : ℝ) ≠ 0 := by positivity
      field_simp
    simp only [heq, Nat.succ_ne_self, ite_false]
    have hinv : Tendsto (fun N : Positive => (N.val : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hfloor
    have hlim : Tendsto (fun N : Positive => (ε * A) * (N.val : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hinv
    exact hlim.congr fun N => by simpa only [heq] using (h N).symm

private theorem sharpIntegral_eq (m : ℕ) (hm : 0 < m) (ε : ℝ) :
    Specs.combinationIntegralValue (m + 1) (sharpCoefficients m ε) = sharpIntegral m ε := by
  unfold Specs.combinationIntegralValue sharpIntegral
  congr 1
  funext x
  congr 3
  let j₀ : Fin (m + 1) := ⟨m - 1, by omega⟩
  have hj₀ : j₀.val + 1 = m := by dsimp [j₀]; omega
  have hm' : (m : ℝ) ≠ 0 := by positivity
  unfold Specs.combinationPhaseValue
  rw [show sharpCoefficients m ε 0 = 0 by simp [sharpCoefficients, show (0 : ℕ) ≠ m by omega],
    zero_mul, zero_add, Finset.sum_eq_single j₀]
  · simp only [sharpCoefficients, Fin.val_succ, hj₀, ite_true]
    have hfact : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      conv_lhs => rw [← hj₀, Nat.factorial_succ, Nat.cast_mul, hj₀]
    rw [hfact, show j₀.val = m - 1 by rfl, ← mul_div_mul_left
      ((-1 : ℝ) ^ (m - 1) * ε * ((m - 1).factorial : ℝ)) (x ^ m) hm']
    congr 1
    ring
  · intro j _ hj
    have hj' : j.val + 1 ≠ m := by
      intro h
      exact hj (Fin.ext (by dsimp [j₀]; omega))
    simp [sharpCoefficients, hj']
  · simp

private theorem correlation_eq_twistMean (m : ℕ) (hm : 0 < m) (ε : ℝ) (N : Positive) :
    affineCorrelation (sharpForms m) (sharpRow m ε N) N =
      affineTwistMean (sharpForms m) 1 0 N (sharpFrequency m ε N) := by
  have hprod : ∏ j : Fin (m + 1),
      (twist (sharpFrequency m ε N j) (((sharpForms m).slope j).val * N.val) : ℂ) = 1 := by
    change (∏ j : Fin (m + 1), (Circle.exp
      (sharpFrequency m ε N j * Real.log ((1 * N.val : ℕ) : ℝ)) : ℂ)) = 1
    have hzero : ∑ j, sharpFrequency m ε N j = 0 := by
      simpa [show (0 : ℕ) ≠ m by omega] using sharpMoments m ε N 0 (Nat.zero_le m)
    simp only [one_mul, Circle.coe_exp]
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_mul, hzero]
    simp
  unfold affineCorrelation AffineDataSpec.affineCorrelation affineTwistMean
  rw [hprod, mul_one]
  congr 1
  have hindices : residueIndices 1 0 0 N.val = Finset.Ioc (0 : ℤ) (N.val : ℤ) := by
    simp [residueIndices]
  rw [hindices]
  simp only [PNat.val_ofNat, Nat.cast_one, one_mul, add_zero]
  refine Finset.sum_nbij (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_Ioc, Int.natCast_pos, Int.ofNat_le]
    omega
  · intro a _ b _ hab
    exact Int.ofNat.inj hab
  · intro n hn
    change n ∈ Finset.Ioc (0 : ℤ) (N.val : ℤ) at hn
    rw [Finset.mem_Ioc] at hn
    refine ⟨n.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact Int.toNat_of_nonneg hn.1.le
  · intro n _
    unfold AffineDataSpec.affineSummand
    split_ifs with h
    · simp [sharpRow]
    · rfl

theorem sharpCorrelationLimit : sharpCorrelationLimitStatement := by
  intro m hm ε
  let B : ℝ := ∑ j : Fin (m + 1), |ε * signedChoose m j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbnd (N : Positive) (j : Fin (m + 1)) :
      |sharpFrequency m ε N j| ≤ B * (N.val : ℝ) ^ (m + 1) := by
    have hN : 1 ≤ (N.val : ℝ) := by exact_mod_cast N.pos
    rw [frequency_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N.val : ℝ) ^ m)]
    exact mul_le_mul (Finset.single_le_sum (fun i _ => abs_nonneg (ε * signedChoose m i))
      (Finset.mem_univ j)) (pow_le_pow_right₀ hN (Nat.le_succ _)) (by positivity) hB
  have ha : Tendsto (fun N : Positive =>
      AffineFactorsSpec.affineOscillatoryIntegral (sharpForms m) N (m + 1) (sharpFrequency m ε N))
      atTop (𝓝 (sharpIntegral m ε)) := by
    rw [← sharpIntegral_eq m hm]
    exact (combinationIntegral_continuous (m + 1)).continuousAt.tendsto.comp
      (tendsto_sharpCoefficients m ε)
  have herr : Tendsto (fun N : Positive =>
      affineCorrelation (sharpForms m) (sharpRow m ε N) N -
        AffineFactorsSpec.affineOscillatoryIntegral (sharpForms m) N (m + 1) (sharpFrequency m ε N))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨N₀, h⟩ := affineTwistAsymptotic (sharpForms m) (m + 1) B 1 0 le_rfl hB η hη
    filter_upwards [tendsto_positive_val.eventually (eventually_ge_atTop N₀)] with N hN
    simpa [dist_eq_norm, correlation_eq_twistMean m hm] using
      h N hN (sharpFrequency m ε N) (hbnd N)
  simpa only [sub_add_cancel, zero_add] using herr.add ha

theorem sharpIntegralNonzero : sharpIntegralNonzeroStatement := by
  intro m hm
  have hc : Continuous (sharpIntegral m) := by
    change Continuous (fun ε => sharpIntegral m ε)
    simp_rw [← sharpIntegral_eq m hm]
    apply (combinationIntegral_continuous (m + 1)).comp
    apply continuous_pi
    intro l
    unfold sharpCoefficients
    split_ifs <;> fun_prop
  have h0 : sharpIntegral m 0 = 1 := by
    simp [sharpIntegral, intervalIntegral.integral_const]
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := (0 : ℝ))) 1 zero_lt_one
  refine ⟨δ, hδ, fun ε hε hεδ hz => ?_⟩
  have hh := hnear (by simpa [Real.dist_eq, abs_of_pos hε] using hεδ : dist ε 0 < δ)
  simp [hz, h0] at hh

private theorem delta_twist_sub (N : ℕ) (χ : ResidueSpec.ModelCharacter) (t s : ℝ) :
    delta N (twist (t - s)) (ResidueSpec.characterStar χ) =
      delta N (twist t) (ResidueSpec.characterStar χ * twist s) := by
  unfold ShiftSpec.delta ShiftLimits.Phase.delta
  apply Finset.sum_congr rfl
  intro p _
  have hmul : twist (t - s) p * twist s p = twist t p := by
    change Circle.exp ((t - s) * Real.log (p : ℝ)) * Circle.exp (s * Real.log (p : ℝ)) =
      Circle.exp (t * Real.log (p : ℝ))
    rw [← Circle.exp_add]
    congr 1
    ring
  have hn : ‖(twist (t - s) p : ℂ) - (ResidueSpec.characterStar χ p : ℂ)‖ =
      ‖(twist t p : ℂ) - ((ResidueSpec.characterStar χ * twist s) p : ℂ)‖ := by
    calc
      _ = ‖((twist (t - s) p : ℂ) - (ResidueSpec.characterStar χ p : ℂ)) *
          (twist s p : ℂ)‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
      _ = _ := by
        rw [sub_mul, ← Circle.coe_mul, hmul, ← Circle.coe_mul, ShiftLimits.Phase.mul_eval]
  rw [hn]

open private finite_characters from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.Model

theorem sharpNoLowerHeight : sharpNoLowerHeightStatement := by
  intro m hm ε hε j N χ s hN hs h
  obtain ⟨C, hC⟩ := h
  let M (i : ℕ) : ℝ := (N i).val
  let c : ℝ := ε * signedChoose m j
  let u (i : ℕ) : ℝ := sharpFrequency m ε (N i) j - s i
  have hM : Tendsto M atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hc : 0 < |c| := by
    refine abs_pos.mpr (mul_ne_zero hε.ne' ?_)
    unfold signedChoose
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (by exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne')
  have hu (i : ℕ) : u i = c * M i ^ m - s i := by
    unfold u
    rw [frequency_eq]
  obtain ⟨D, hD⟩ := exists_nat_ge (max (2 * C) (m + 1 : ℝ))
  have hDm : m + 1 ≤ D := by
    exact_mod_cast (le_max_right (2 * C) (m + 1 : ℝ)).trans hD
  have hupp : ∀ᶠ i in atTop, |u i| ≤ M i ^ (D : ℝ) := by
    filter_upwards [hs.bound zero_lt_one, hM.eventually (eventually_ge_atTop (|c| + 1))]
      with i hi hMi
    have h1 : 1 ≤ M i := by linarith [abs_nonneg c]
    have hp : 0 ≤ M i ^ m := by positivity
    have hi' : |s i| ≤ M i ^ m := by simpa [M, Real.norm_eq_abs, abs_of_nonneg hp] using hi
    rw [Real.rpow_natCast, hu]
    calc
      |c * M i ^ m - s i| ≤ |c * M i ^ m| + |s i| := abs_sub _ _
      _ ≤ (|c| + 1) * M i ^ m := by
        rw [add_mul, one_mul, abs_mul, abs_of_nonneg hp]
        gcongr
      _ ≤ M i ^ (m + 1) := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right hMi hp
      _ ≤ M i ^ D := pow_le_pow_right₀ h1 hDm
  have hlow : ∀ᶠ i in atTop, 2 ≤ |u i| := by
    have hpower : Tendsto (fun i => (|c| / 2) * M i ^ m) atTop atTop :=
      ((tendsto_pow_atTop hm.ne').comp hM).const_mul_atTop (by positivity)
    filter_upwards [hs.bound (half_pos hc), hpower.eventually (eventually_ge_atTop 2)]
      with i hi hpi
    have hp : 0 ≤ M i ^ m := by dsimp [M]; positivity
    have hi' : |s i| ≤ (|c| / 2) * M i ^ m := by
      simpa [M, Real.norm_eq_abs, abs_of_nonneg hp] using hi
    rw [hu]
    have ht := abs_sub_abs_le_abs_sub (c * M i ^ m) (s i)
    rw [abs_mul, abs_of_nonneg hp] at ht
    linarith
  have hfinite := finite_characters (max C 0) (le_max_right _ _)
  have hfreq : ∃ᶠ i in atTop, ∃ ψ ∈ ({χ : ResidueSpec.ModelCharacter |
      (χ.character.conductor : ℝ) ≤ max C 0} : Set ResidueSpec.ModelCharacter),
      χ i = ψ := by
    apply Eventually.frequently
    filter_upwards [hC] with i hi
    exact ⟨χ i, hi.1.trans (le_max_left _ _), rfl⟩
  obtain ⟨ψ, _, hψ⟩ := hfinite.frequently_exists.mp hfreq
  have he := hψ.and_eventually (hC.and (hupp.and hlow))
  obtain ⟨σ, hσ, hσprop⟩ := exists_seq_forall_of_frequently he
  have hd (i : ℕ) : delta ⌊M (σ i)⌋₊ (twist (u (σ i))) (ResidueSpec.characterStar ψ) ≤ (D : ℝ) := by
    obtain ⟨heq, hb, _, _⟩ := hσprop i
    rw [show ⌊M (σ i)⌋₊ = (N (σ i)).val by simp [M], ← heq]
    unfold u
    rw [delta_twist_sub, affineDistanceDelta]
    exact (mul_le_mul_of_nonneg_left hb.2 (by norm_num)).trans
      ((le_max_left _ _).trans hD)
  have hsep := (sharpFrequencySeparation ψ (M ∘ σ) (u ∘ σ) (D : ℝ)
    (hM.comp hσ) (fun i => (hσprop i).2.2.1) hd).2
  obtain ⟨A, hA⟩ := Asymptotics.isBigO_iff.mp hsep
  have hlog := (Real.tendsto_log_atTop.comp (hM.comp hσ)).eventually
    (eventually_ge_atTop (|A| + 1))
  have hbad : ∀ᶠ i : ℕ in atTop, False := by
    filter_upwards [hA, hlog] with i hi hli
    change ‖u (σ i)‖ ≤ A * ‖(Real.log (M (σ i)))⁻¹‖ at hi
    have hpos : 0 < Real.log (M (σ i)) := by
      change |A| + 1 ≤ Real.log (M (σ i)) at hli
      linarith [abs_nonneg A]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      ← div_eq_mul_inv, le_div_iff₀ hpos] at hi
    have hbig := (hσprop i).2.2.2
    have htwo := mul_le_mul_of_nonneg_right hbig hpos.le
    change |A| + 1 ≤ Real.log (M (σ i)) at hli
    linarith [le_abs_self A]
  exact hbad.exists.choose_spec

end
end ComplexShiftLimits
