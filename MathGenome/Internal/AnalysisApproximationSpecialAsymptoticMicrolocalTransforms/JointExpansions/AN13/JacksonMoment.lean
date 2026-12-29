import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Periodic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.JacksonMoment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open MeasureTheory
open scoped Real ComplexConjugate
namespace JointExpansions.AN13.Periodic

abbrev jacksonQ := Specs.JointExpansions.AN13.Periodic.jacksonQ
abbrev jacksonKernel := Specs.JointExpansions.AN13.Periodic.jacksonKernel

private def D (m : ℕ) (x : Circle) : ℂ :=
  ∑ k ∈ Finset.range m, mode k x

private lemma contD (m : ℕ) : Continuous (D m) :=
  continuous_finsetSum _ fun k _ => (mode k).continuous

private lemma contQ (s m : ℕ) : Continuous (jacksonQ s m) :=
  (contD m).norm.pow _

private lemma squareD (m : ℕ) (x : Circle) :
    (↑(‖D m x‖ ^ 2) : ℂ) =
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, mode i x * conj (mode j x) := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp only [D, map_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private lemma massD (m : ℕ) : (∫ x, ‖D m x‖ ^ 2 ∂haar) = m := by
  have hi (i j : ℕ) : Integrable (fun x => mode i x * conj (mode j x)) haar :=
    ((mode i).continuous.mul (Complex.continuous_conj.comp (mode j).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (i j : ℕ) : (∫ x, mode i x * conj (mode j x) ∂haar) =
      if j = i then (1 : ℂ) else 0 := by
    change P102.Periodic.coefficient (2 * π) (mode i) j = _
    rw [P102.Periodic.coefficient_eq_fourierCoeff]
    simp [mode, P102.Periodic.mode, fourierCoeff_fourier, Pi.single_apply]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [squareD]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), he]
  simp
  rw [Finset.filter_true_of_mem (fun i hi => Finset.mem_range.mp hi), Finset.card_range]

private lemma degreeAux (m s : ℕ) (a : ℤ) (n : ℕ)
    (hl : -(n : ℤ) ≤ a - (s : ℤ) * ↑(m - 1))
    (hu : a + (s : ℤ) * ↑(m - 1) ≤ n) :
    ∃ f ∈ complexTrigDegree n, ∀ x, f x = mode a x * (‖D m x‖ ^ (2 * s) : ℝ) := by
  induction s generalizing a with
  | zero =>
    simp at hl hu
    exact ⟨mode a, Submodule.subset_span ⟨a, ⟨hl, hu⟩, rfl⟩, by simp⟩
  | succ s ih =>
    push_cast at hl hu
    rw [add_mul, one_mul] at hl hu
    have h (i j : ℕ) (hi : i ∈ Finset.range m) (hj : j ∈ Finset.range m) :
        ∃ f ∈ complexTrigDegree n, ∀ x,
          f x = mode (a + (i : ℤ) + -(j : ℤ)) x * (‖D m x‖ ^ (2 * s) : ℝ) := by
      simp only [Finset.mem_range] at hi hj
      apply ih <;> omega
    classical
    choose f hf hx using h
    refine ⟨∑ i ∈ (Finset.range m).attach, ∑ j ∈ (Finset.range m).attach,
      f i j i.property j.property, Submodule.sum_mem _ fun i _ =>
        Submodule.sum_mem _ fun j _ => hf _ _ _ _, ?_⟩
    intro x
    rw [Nat.mul_succ, pow_add, Complex.ofReal_mul, squareD]
    simp only [ContinuousMap.sum_apply, hx, Finset.mul_sum, mode, P102.Periodic.mode,
      fourier_add, fourier_neg]
    rw [← Finset.sum_attach (Finset.range m)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_attach (Finset.range m)]
    apply Finset.sum_congr rfl
    intro j _
    ring

private lemma nearD {m : ℕ} (hm : 1 ≤ m) (t : ℝ) (ht : t ∈ Set.Icc 0 (1 / (m : ℝ))) :
    (m : ℝ) / 2 ≤ ‖D m (t : Circle)‖ := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hm
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [D, Complex.re_sum]
  calc
    _ = ∑ _i ∈ Finset.range m, (1 / 2 : ℝ) := by simp; ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : (i : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hi).le
      have ht' : (i : ℝ) * t ≤ 1 := by
        have := (le_div_iff₀ hm').mp ht.2
        nlinarith [ht.1]
      rw [mode_coe, Int.cast_natCast, mul_assoc, mul_comm Complex.I,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := i * t),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) i) ht.1]

private lemma lowerQ (s m : ℕ) (hm : 1 ≤ m) :
    (2 * π)⁻¹ * (1 / (m : ℝ) * ((m : ℝ) / 2) ^ (2 * s)) ≤
      ∫ x, jacksonQ s m x ∂haar := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m : ℝ) := by linarith
  have hb : 1 / (m : ℝ) ≤ 0 + 2 * π :=
    (div_le_self (by norm_num) hm').trans (by linarith [Real.two_le_pi])
  have hc : Continuous (fun t : ℝ => jacksonQ s m (t : Circle)) :=
    (contQ s m).comp (AddCircle.continuous_mk' _)
  rw [haar, P102.Periodic.haar, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage _ 0, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl (by positivity) hb
    (Filter.Eventually.of_forall fun t => pow_nonneg (norm_nonneg _) _)
    (hc.intervalIntegrable _ _))
  have h := intervalIntegral.integral_mono_on (a := 0) (b := 1 / (m : ℝ))
    (μ := volume) (by positivity)
    (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    (fun t ht => pow_le_pow_left₀ (by positivity) (nearD hm t ht) (2 * s))
  simpa [intervalIntegral.integral_const, smul_eq_mul] using h

private lemma chordD (m : ℕ) (t : ℝ) (ht : |t| ≤ π) :
    ‖D m (t : Circle)‖ * |t| ≤ π := by
  let z := Complex.exp (Complex.I * t)
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
  have hsum : D m (t : Circle) = ∑ i ∈ Finset.range m, z ^ i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mode_coe, Int.cast_natCast, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hprod : ‖D m (t : Circle)‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hsum, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by simp [norm_pow, hz]; norm_num)
  have hc : 2 * |t| ≤ π * ‖z - 1‖ := by
    have h := Real.mul_abs_le_abs_sin (x := t / 2) (by
      rw [abs_div, Nat.abs_ofNat]; linarith)
    rw [abs_div, Nat.abs_ofNat, div_mul_eq_mul_div] at h
    have h' := (div_le_iff₀ Real.pi_pos).mp h
    unfold z
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      abs_mul, Nat.abs_ofNat]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (D m (t : Circle))),
    mul_le_mul_of_nonneg_left hprod Real.pi_pos.le]

private lemma weightedD (m : ℕ) (x : Circle) :
    ‖D m x‖ * (1 + m * ‖x‖) ≤ (1 + π) * m := by
  have h₀ : ‖D m x‖ ≤ m := by
    refine (norm_sum_le _ _).trans ?_
    simp
  have h₁ : ‖D m x‖ * ‖x‖ ≤ π := by
    let t := AddCircle.equivIoc (2 * π) (-π) x
    have ht : |(t : ℝ)| ≤ π := abs_le.mpr ⟨t.property.1.le, by linarith [t.property.2]⟩
    have he : ((t : ℝ) : Circle) = x := AddCircle.coe_equivIoc
    rw [← he, (AddCircle.norm_coe_eq_abs_iff _ (by positivity : 2 * π ≠ 0)).mpr
      (by rw [abs_of_pos (by positivity : 0 < 2 * π)]; linarith)]
    exact chordD m t ht
  nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m)]

private lemma upperQ (s m r q : ℕ) (hq : 2 * s = q + 2) (hr : r ≤ q) :
    (∫ x, jacksonQ s m x * (1 + m * ‖x‖) ^ r ∂haar) ≤
      ((1 + π) * m) ^ q * m := by
  have hc : Continuous (fun x : Circle => jacksonQ s m x * (1 + m * ‖x‖) ^ r) :=
    (contQ s m).mul ((continuous_const.add (continuous_const.mul continuous_norm)).pow _)
  have hd : Continuous (fun x : Circle => ((1 + π) * m) ^ q * ‖D m x‖ ^ 2) :=
    continuous_const.mul ((contD m).norm.pow _)
  calc
    _ ≤ ∫ x, ((1 + π) * m) ^ q * ‖D m x‖ ^ 2 ∂haar := by
      apply integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      intro x
      change ‖D m x‖ ^ (2 * s) * (1 + m * ‖x‖) ^ r ≤ _
      rw [hq, pow_add, mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      refine le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by simp; positivity : 1 ≤ 1 + m * ‖x‖) hr)
        (pow_nonneg (norm_nonneg _) _)) ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (weightedD m x) _
    _ = _ := by rw [integral_const_mul, massD]

theorem jacksonMoment (r s : ℕ) (_hr : 1 ≤ r) (hs : r + 1 < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      0 < (∫ x, jacksonQ s m x ∂haar) ∧
      (∀ x, 0 ≤ jacksonKernel s m x) ∧
      (∫ x, jacksonKernel s m x ∂haar) = 1 ∧
      (∃ f ∈ complexTrigDegree (s * (m - 1)), ∀ x, f x = (jacksonKernel s m x : ℂ)) ∧
      (∫ x, jacksonKernel s m x * (1 + m * ‖x‖) ^ r ∂haar) ≤ C := by
  let q := 2 * s - 2
  have hq : 2 * s = q + 2 := by unfold q; omega
  let C := (1 + π) ^ q * (2 * π) * 2 ^ (2 * s)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro m hm
  have hp : 0 < (m : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hm
  let A := ∫ x, jacksonQ s m x ∂haar
  have ha : 0 < A := lt_of_lt_of_le (by positivity) (lowerQ s m hm)
  have hj (x : Circle) : jacksonKernel s m x = jacksonQ s m x / A := rfl
  refine ⟨ha, fun x => div_nonneg (pow_nonneg (norm_nonneg _) _) ha.le, ?_, ?_, ?_⟩
  · simp_rw [hj]
    rw [integral_div]
    exact div_self ha.ne'
  · obtain ⟨f, hf, hx⟩ := degreeAux m s 0 (s * (m - 1)) (by simp) (by simp)
    refine ⟨(A : ℂ)⁻¹ • f, Submodule.smul_mem _ _ hf, fun x => ?_⟩
    rw [ContinuousMap.smul_apply, smul_eq_mul, hx, hj, Complex.ofReal_div]
    have hz : mode 0 x = 1 := fourier_zero
    rw [hz, one_mul, div_eq_inv_mul]
    rfl
  · simp_rw [hj, div_mul_eq_mul_div]
    rw [integral_div, div_le_iff₀ ha]
    refine (upperQ s m r q hq (by omega)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (lowerQ s m hm) hC.le)
    unfold C
    rw [hq, div_pow, mul_pow, pow_add (m : ℝ)]
    field_simp
    <;> norm_num

end JointExpansions.AN13.Periodic
