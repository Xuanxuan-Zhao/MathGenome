import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdealInverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticInverseSeries
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealSizes
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticCoefficients
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The ideal Möbius inverse of the corrected Dirichlet series in Appendix B. -/

namespace OrdinaryV89.SexticIdealInverse

open LocalUniformity.Eisenstein
open scoped BigOperators NNReal ENNReal
open SexticSeriesSpec (HasFiniteCoeffNorm)

noncomputable section

private theorem ideal_norm_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun I : NonzeroIdeal => (idealNorm I : ℝ) ^ (-s)) := by
  have h := ZZeta.absolute_convergence (fun _ => 1) (s : ℂ)
    ⟨1, fun _ => by simp⟩ (by simpa using hs)
  convert h using 2
  rename_i I
  rw [ZZetaSpec.dirichletTerm, one_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast ZCount.ideal_norm_pos I)]
  simp

private theorem phase_norm (v : ℝ) (n : ℕ) : ‖LocalUniformity.archimedeanTwist v n‖ = 1 := by
  unfold LocalUniformity.archimedeanTwist
  rw [mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

private theorem mobius_norm_le (I : NonzeroIdeal) : ‖(idealMobius I : ℂ)‖ ≤ 1 := by
  unfold idealMobius
  split <;> simp [norm_pow]

private def exponentialTerm (n : ℕ) (a : ℂ) (k : ℕ) :=
  a * (Real.log (n : ℝ) : ℂ) ^ k / (n : ℂ) ^ 2 / (k.factorial : ℂ)

private theorem norm_exponentialTerm {n : ℕ} (hn : 0 < n) (a : ℂ) (k : ℕ) :
    ‖exponentialTerm n a k‖ =
      ‖a‖ * (Real.log (n : ℝ) ^ k / (k.factorial : ℝ) / (n : ℝ) ^ 2) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [exponentialTerm, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hn')]
  ring

private theorem hasSum_exp_weights {n : ℕ} (hn : 0 < n) (r : ℝ) :
    HasSum (fun k : ℕ => Real.log (n : ℝ) ^ k / (k.factorial : ℝ) / (n : ℝ) ^ 2 * r ^ k)
      ((n : ℝ) ^ (r - 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (NormedSpace.expSeries_div_hasSum_exp (Real.log (n : ℝ) * r)).div_const ((n : ℝ) ^ 2)
  rw [← Real.exp_eq_exp_ℝ, ← Real.rpow_def_of_pos hn',
    ← Real.rpow_sub_natCast hn'.ne'] at h
  simpa only [Nat.cast_ofNat, mul_pow, mul_div_assoc, mul_comm] using h

private theorem exponentialTerms_summable {ι : Type*} (n : ι → ℕ) (a : ι → ℂ)
    (hn : ∀ i, 0 < n i) (ha : ∀ i, ‖a i‖ ≤ 1) {r : ℝ} (hr : 0 < r)
    (h : Summable (fun i => (n i : ℝ) ^ (r - 2))) :
    Summable (fun p : ι × ℕ => ‖exponentialTerm (n p.1) (a p.1) p.2‖ * r ^ p.2) := by
  let f := fun (i : ι) (k : ℕ) => ‖exponentialTerm (n i) (a i) k‖ * r ^ k
  have hpos (i) (k) : 0 ≤ f i k := mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  have hinner (i) : HasSum (f i) (‖a i‖ * (n i : ℝ) ^ (r - 2)) := by
    apply ((hasSum_exp_weights (hn i) r).mul_left ‖a i‖).congr_fun
    intro k
    dsimp [f]
    rw [norm_exponentialTerm (hn i), mul_assoc]
  refine (summable_prod_of_nonneg (fun p : ι × ℕ => hpos p.1 p.2)).2
    ⟨fun i => (hinner i).summable, ?_⟩
  simp_rw [(hinner _).tsum_eq]
  exact h.of_nonneg_of_le (fun _ => by positivity)
    (fun i => by simpa using mul_le_mul_of_nonneg_right (ha i) (Real.rpow_nonneg (by positivity) _))

private theorem exponentialTerms_coeff_summable {ι : Type*} (n : ι → ℕ) (a : ι → ℂ)
    {r : ℝ} (hr : 0 < r)
    (h : Summable (fun p : ι × ℕ => ‖exponentialTerm (n p.1) (a p.1) p.2‖ * r ^ p.2))
    (k : ℕ) : Summable (fun i => ‖exponentialTerm (n i) (a i) k‖) := by
  have hk := h.comp_injective (show Function.Injective (fun i : ι => (i, k)) from
    fun _ _ hh => congrArg Prod.fst hh)
  exact (summable_mul_right_iff (pow_pos hr k).ne').mp hk

private theorem exponentialSeries_finite {ι : Type*} (n : ι → ℕ) (a : ι → ℂ)
    {r : ℝ} (hr : 0 < r)
    (h : Summable (fun p : ι × ℕ => ‖exponentialTerm (n p.1) (a p.1) p.2‖ * r ^ p.2)) :
    HasFiniteCoeffNorm r (PowerSeries.mk fun k => ∑' i, exponentialTerm (n i) (a i) k) := by
  refine ⟨hr, ?_⟩
  simp only [PowerSeries.coeff_mk]
  let f := fun (k : ℕ) (i : ι) => ‖exponentialTerm (n i) (a i) k‖ * r ^ k
  have hs : Summable (fun p : ℕ × ι => f p.1 p.2) := (Equiv.prodComm ℕ ι).summable_iff.mpr h
  refine ((summable_prod_of_nonneg fun p : ℕ × ι =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)).mp hs).2.of_nonneg_of_le
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)) (fun k => ?_)
  rw [show (∑' i, f k i) = (∑' i, ‖exponentialTerm (n i) (a i) k‖) * r ^ k from tsum_mul_right]
  exact mul_le_mul_of_nonneg_right
    (norm_tsum_le_tsum_norm (exponentialTerms_coeff_summable n a hr h k)) (pow_nonneg hr.le _)

private theorem character_finite {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    (v : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    HasFiniteCoeffNorm r (SexticSeriesSpec.characterSeries η v) := by
  let n := fun i : ℕ => i + 1
  let a := fun i : ℕ => η (n i : ZMod q) * LocalUniformity.archimedeanTwist v (n i)
  have hs : Summable (fun i => (n i : ℝ) ^ (r - 2)) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by linarith))
  have h := exponentialSeries_finite n a hr (exponentialTerms_summable n a
    (fun _ => Nat.succ_pos _) (fun i => by
      simpa [a, norm_mul, phase_norm] using η.norm_le_one (n i : ZMod q)) hr hs)
  convert h using 1
  ext k
  simp only [SexticSeriesSpec.characterSeries, PowerSeries.coeff_mk, exponentialTerm, tsum_div_const]
  rfl

private def StarIdeals {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :=
  {I : NonzeroIdeal // SexticIdeals.Spec.starValue (SexticInverseSeriesSpec.excludedIdeals ψ) I}

private def mobiusWeight {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (I : NonzeroIdeal) : ℂ :=
  (idealMobius I : ℂ) * characterSequence ψ (idealNorm I) *
    LocalUniformity.archimedeanTwist v (idealNorm I)

private theorem mobiusWeight_norm_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (I : NonzeroIdeal) : ‖mobiusWeight ψ v I‖ ≤ 1 := by
  rw [mobiusWeight, norm_mul, norm_mul, phase_norm, mul_one]
  exact (mul_le_mul_of_nonneg_right (mobius_norm_le I) (norm_nonneg _)).trans
    (by rw [one_mul]; change ‖ψ (idealNorm I : ZMod q)‖ ≤ 1; exact ψ.norm_le_one (idealNorm I : ZMod q))

private theorem mobius_terms_summable {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    Summable (fun p : StarIdeals ψ × ℕ =>
      ‖exponentialTerm (idealNorm p.1.val) (mobiusWeight ψ v p.1.val) p.2‖ * r ^ p.2) := by
  apply exponentialTerms_summable _ _ (fun _ => ZCount.ideal_norm_pos _)
    (fun _ => mobiusWeight_norm_le _ _ _) hr
  have hs := ideal_norm_summable (show 1 < 2 - r by linarith)
  rw [neg_sub] at hs
  exact hs.subtype _

private theorem mobius_finite {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    HasFiniteCoeffNorm r (SexticInverseSeriesSpec.mobiusSeries ψ v) := by
  have h := exponentialSeries_finite (fun I : StarIdeals ψ => idealNorm I.val)
    (fun I => mobiusWeight ψ v I.val) hr (mobius_terms_summable ψ v hr hr₁)
  convert h using 1
  ext k
  simp only [SexticInverseSeriesSpec.mobiusSeries, SexticInverseSeriesSpec.mobiusCoefficient,
    PowerSeries.coeff_mk, exponentialTerm, tsum_div_const, mobiusWeight]
  rfl

private theorem coeff_mul_pow (A B : PowerSeries ℂ) (z : ℂ) (k : ℕ) :
    PowerSeries.coeff k (A * B) * z ^ k =
      ∑ p ∈ Finset.antidiagonal k,
        (PowerSeries.coeff p.1 A * z ^ p.1) * (PowerSeries.coeff p.2 B * z ^ p.2) := by
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

private theorem coeff_norm_mul {r : ℝ} {A B : PowerSeries ℂ}
    (hA : HasFiniteCoeffNorm r A) (hB : HasFiniteCoeffNorm r B) :
    HasFiniteCoeffNorm r (A * B) := by
  refine ⟨hA.1, ?_⟩
  have ha : Summable (fun k : ℕ => ‖PowerSeries.coeff k A * (r : ℂ) ^ k‖) := by
    simpa [norm_mul, Real.norm_of_nonneg hA.1.le] using hA.2
  have hb : Summable (fun k : ℕ => ‖PowerSeries.coeff k B * (r : ℂ) ^ k‖) := by
    simpa [norm_mul, Real.norm_of_nonneg hA.1.le] using hB.2
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb
  simp_rw [← coeff_mul_pow, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hA.1.le] at hs
  exact hs

private theorem coeff_norm_sub {r : ℝ} {A B : PowerSeries ℂ}
    (hA : HasFiniteCoeffNorm r A) (hB : HasFiniteCoeffNorm r B) :
    HasFiniteCoeffNorm r (A - B) := by
  refine ⟨hA.1, (hA.2.add hB.2).of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hA.1.le k)) (fun k => ?_)⟩
  simp only [map_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hA.1.le _)

private theorem coeff_norm_finset_prod {ι : Type*} {r : ℝ} (hr : 0 < r)
    (s : Finset ι) (A : ι → PowerSeries ℂ)
    (hA : ∀ i ∈ s, HasFiniteCoeffNorm r (A i)) :
    HasFiniteCoeffNorm r (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [HasFiniteCoeffNorm, SexticSeries.HasFiniteCoeffNorm] using SexticSeries.hasFiniteCoeffNorm_polynomial hr (1 : Polynomial ℂ)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact coeff_norm_mul (hA _ (Finset.mem_insert_self _ _))
      (ih fun j hj => hA _ (Finset.mem_insert_of_mem hj))

private theorem coeff_rescaled_exp (a : ℂ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.rescale a (PowerSeries.exp ℂ)) =
      a ^ k / (k.factorial : ℂ) := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  change a ^ k * (((1 / (k.factorial : ℚ)) : ℚ) : ℂ) = _
  push_cast
  ring

private theorem euler_factor_finite {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    (v : ℝ) (p : ℕ) {r : ℝ} (hr : 0 < r) :
    HasFiniteCoeffNorm r (SexticInverseSeriesSpec.eulerFactor η v p) := by
  unfold SexticInverseSeriesSpec.eulerFactor
  apply coeff_norm_sub
  · simpa [HasFiniteCoeffNorm, SexticSeries.HasFiniteCoeffNorm] using SexticSeries.hasFiniteCoeffNorm_polynomial hr (1 : Polynomial ℂ)
  refine ⟨hr, ?_⟩
  simp only [PowerSeries.coeff_C_mul, coeff_rescaled_exp, norm_mul, norm_div, norm_pow,
    Complex.norm_real, Complex.norm_natCast]
  simp_rw [mul_assoc]
  apply Summable.mul_left
  simpa only [mul_pow, mul_div_assoc, mul_comm] using
    (NormedSpace.expSeries_div_hasSum_exp (‖Real.log (p : ℝ)‖ * r)).summable

/-- The three series in the inverse identity converge absolutely on the open unit disk. -/
theorem absolute_convergence : SexticIdealInverseSpec.absoluteConvergence := by
  intro q hq ψ v r hr hr₁
  refine ⟨character_finite ψ v hr hr₁, ?_, mobius_finite ψ v hr hr₁⟩
  unfold SexticInverseSeriesSpec.correctionSeries
  let : NeZero (q.lcm 3) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (by decide)⟩
  exact coeff_norm_mul (character_finite _ v hr hr₁)
    (coeff_norm_finset_prod hr _ _ fun p _ =>
      coeff_norm_mul (euler_factor_finite ψ v p hr) (euler_factor_finite _ v p hr))

open MeasureTheory Set

private def gammaDensity (k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) * x ^ k / (k.factorial : ℝ)

private theorem gamma_density_integral (k : ℕ) :
    IntegrableOn (gammaDensity k) (Ioi 0) ∧ (∫ x in Ioi 0, gammaDensity k x) = 1 := by
  have hs : 0 < (k : ℝ) + 1 := by positivity
  have he : ∀ x : ℝ, x ^ ((k : ℝ) + 1 - 1) = x ^ k := by
    intro x
    rw [add_sub_cancel_right, Real.rpow_natCast]
  constructor
  · have hi : Integrable (fun x : ℝ => Real.exp (-x) * x ^ ((k : ℝ) + 1 - 1))
        (volume.restrict (Ioi 0)) := Real.GammaIntegral_convergent hs
    have hi' : Integrable (fun x : ℝ => Real.exp (-x) * x ^ k)
        (volume.restrict (Ioi 0)) := by simpa only [he] using hi
    exact hi'.div_const (k.factorial : ℝ)
  · rw [show (∫ x in Ioi 0, gammaDensity k x) =
        (∫ x in Ioi 0, Real.exp (-x) * x ^ ((k : ℝ) + 1 - 1)) / (k.factorial : ℝ) by
      simp only [gammaDensity, he, integral_div]]
    rw [← Real.Gamma_eq_integral hs, Real.Gamma_nat_eq_factorial, div_self (by positivity)]

private def shellWeight (k j : ℕ) : ℝ :=
  Real.exp (-(j : ℝ)) * ((j : ℝ) + 1) ^ k / (k.factorial : ℝ)

private theorem shell_weights_bound (k : ℕ) :
    Summable (shellWeight k) ∧ ∑' j, shellWeight k j ≤ Real.exp 2 := by
  obtain ⟨hgi, hg⟩ := gamma_density_integral k
  have hc : Continuous (fun x => Real.exp 2 * gammaDensity k x) := by
    unfold gammaDensity
    fun_prop
  have hnn (j : ℕ) : 0 ≤ shellWeight k j := by unfold shellWeight; positivity
  have hloc (j : ℕ) :
      shellWeight k j ≤ ∫ x in (j : ℝ) + 1..(j : ℝ) + 2, Real.exp 2 * gammaDensity k x := by
    have hab : (j : ℝ) + 1 ≤ (j : ℝ) + 2 := by linarith
    have hs := intervalIntegral.integral_mono_on (μ := volume) hab
      (intervalIntegrable_const (c := shellWeight k j)) (hc.intervalIntegrable _ _) (fun x hx => ?_)
    · simpa only [intervalIntegral.integral_const, show (j : ℝ) + 2 - ((j : ℝ) + 1) = 1 by ring,
        one_smul] using hs
    · have h₁ : 0 ≤ (j : ℝ) + 1 := by positivity
      have h₂ : -(j : ℝ) ≤ 2 + -x := by linarith [hx.2]
      dsimp [shellWeight, gammaDensity]
      rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (Real.exp_le_exp.mpr h₂) (pow_le_pow_left₀ h₁ hx.1 k)
          (pow_nonneg h₁ _) (Real.exp_nonneg _)) (by positivity)
  have hpartial (N : ℕ) : (∑ j ∈ Finset.range N, shellWeight k j) ≤ Real.exp 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range N,
          ∫ x in ((j : ℝ) + 1)..(((j + 1 : ℕ) : ℝ) + 1),
            Real.exp 2 * gammaDensity k x := by
              apply Finset.sum_le_sum
              intro j _
              simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hloc j
      _ = ∫ x in (1 : ℝ)..((N : ℝ) + 1), Real.exp 2 * gammaDensity k x := by
        simpa only [Nat.cast_zero, zero_add] using
          (intervalIntegral.sum_integral_adjacent_intervals (a := fun j => (j : ℝ) + 1)
            (n := N) (fun _ _ => hc.intervalIntegrable _ _))
      _ ≤ Real.exp 2 := by
        rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N]),
          integral_const_mul]
        have hi := setIntegral_mono_set hgi
          ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun x (hx : x ∈ Ioi (0 : ℝ)) => by
            have hx' : 0 < x := hx
            unfold gammaDensity
            positivity)))
          (show Ioc (1 : ℝ) ((N : ℝ) + 1) ⊆ Ioi 0 from fun x hx => zero_lt_one.trans hx.1).eventuallySubset
        rw [hg] at hi
        simpa using mul_le_mul_of_nonneg_left hi (Real.exp_nonneg 2)
  exact ⟨summable_of_sum_range_le hnn hpartial, Real.tsum_le_of_sum_range_le hnn hpartial⟩

private theorem tsum_le_of_fiber_bounds {ι : Type*} (j : ι → ℕ) {d : ι → ℝ}
    (hd : Summable d) {b : ℕ → ℝ} (hb : Summable b)
    (hf : ∀ m, (∑' x : {x : ι // j x = m}, d x.val) ≤ b m) :
    (∑' x, d x) ≤ ∑' m, b m := by
  let e := Equiv.sigmaFiberEquiv j
  have hs : Summable (fun x : Σ m, {x : ι // j x = m} => d x.2.val) :=
    e.summable_iff.mpr hd
  have hi (m : ℕ) : Summable (fun x : {x : ι // j x = m} => d x.val) :=
    hd.subtype {x | j x = m}
  calc
    (∑' x, d x) = ∑' x : Σ m, {x : ι // j x = m}, d x.2.val := (e.tsum_eq d).symm
    _ = ∑' m, ∑' x : {x : ι // j x = m}, d x.val := hs.tsum_sigma' hi
    _ ≤ _ := (hs.sigma' hi).tsum_le_tsum hf hb

set_option maxHeartbeats 500000 in
/-- The reciprocal ideal count on logarithmic bands and the gamma integral give
a constant uniform in the coefficient degree and both character parameters. -/
theorem uniform_coefficient_bound : SexticIdealInverseSpec.uniformCoefficientBound := by
  classical
  obtain ⟨B, hB, hb⟩ := SexticIdealSizes.band_reciprocal 1 (Real.exp 1) zero_lt_one
    (by simp)
  refine ⟨B * Real.exp 2, by positivity, ?_⟩
  intro q hq ψ v k
  let d (I : StarIdeals ψ) := ‖exponentialTerm (idealNorm I.val) (mobiusWeight ψ v I.val) k‖
  let j (I : StarIdeals ψ) := ⌊Real.log (idealNorm I.val : ℝ)⌋₊
  have hd : Summable d := exponentialTerms_coeff_summable
    (fun I : StarIdeals ψ => idealNorm I.val) (fun I => mobiusWeight ψ v I.val)
    (r := 1 / 2) (by norm_num) (mobius_terms_summable ψ v (r := 1 / 2) (by norm_num) (by norm_num)) k
  have hfiber (m : ℕ) : (∑' I : {I : StarIdeals ψ // j I = m}, d I.val) ≤ B * shellWeight k m := by
    let J := {I : StarIdeals ψ // j I = m}
    let T := SexticIdealSizes.Spec.idealBand 1 (Real.exp 1) (Real.exp m)
    have hlog (I : J) :
        (m : ℝ) ≤ Real.log (idealNorm I.val.val : ℝ) ∧
          Real.log (idealNorm I.val.val : ℝ) ≤ (m : ℝ) + 1 := by
      have h₁ : (1 : ℝ) ≤ idealNorm I.val.val := by
        exact_mod_cast ZCount.ideal_norm_pos I.val.val
      have h₂ := Nat.floor_le (Real.log_nonneg h₁)
      have h₃ := (Nat.lt_floor_add_one (Real.log (idealNorm I.val.val : ℝ))).le
      have he := I.property
      dsimp [j] at he
      simpa only [he] using And.intro h₂ h₃
    have hband (I : J) : I.val.val ∈ T := by
      have hn : (0 : ℝ) < idealNorm I.val.val := by exact_mod_cast ZCount.ideal_norm_pos I.val.val
      obtain ⟨hl, hu⟩ := hlog I
      change _ * _ ≤ _ ∧ _ ≤ _ * _
      rw [one_mul, ← Real.exp_add, add_comm (1 : ℝ)]
      constructor
      · simpa only [Real.exp_log hn] using Real.exp_le_exp.mpr hl
      · simpa only [Real.exp_log hn] using Real.exp_le_exp.mpr hu
    let inc : J ↪ T := ⟨fun I => ⟨I.val.val, hband I⟩,
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : T => x.val) h))⟩
    let : Fintype T := ((ZCount.ideals_up_to_finite (Real.exp 1 * Real.exp m)).subset
      (show T ⊆ idealsUpTo _ from fun _ hi => hi.2)).fintype
    let : Fintype J := Fintype.ofInjective inc inc.injective
    have hterm (I : J) : d I.val ≤ (idealNorm I.val.val : ℝ)⁻¹ * shellWeight k m := by
      let n := idealNorm I.val.val
      have hn : (0 : ℝ) < n := by dsimp [n]; exact_mod_cast ZCount.ideal_norm_pos I.val.val
      obtain ⟨hl, hu⟩ := hlog I
      change (m : ℝ) ≤ Real.log (n : ℝ) at hl
      change Real.log (n : ℝ) ≤ _ at hu
      have hlog0 : 0 ≤ Real.log (n : ℝ) := (Nat.cast_nonneg m).trans hl
      have hinv : (n : ℝ)⁻¹ ≤ Real.exp (-(m : ℝ)) := by
        rw [Real.exp_neg]
        apply inv_anti₀ (Real.exp_pos _)
        simpa only [Real.exp_log hn] using Real.exp_le_exp.mpr hl
      have hh : (Real.log (n : ℝ) ^ k / (k.factorial : ℝ)) * (n : ℝ)⁻¹ ≤ shellWeight k m := by
        unfold shellWeight
        calc
          _ ≤ (((m : ℝ) + 1) ^ k / (k.factorial : ℝ)) * Real.exp (-(m : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hlog0 hu _) (by positivity))
              hinv (inv_nonneg.mpr hn.le) (by positivity)
          _ = _ := by ring
      change ‖exponentialTerm n (mobiusWeight ψ v I.val.val) k‖ ≤ _
      rw [norm_exponentialTerm (ZCount.ideal_norm_pos I.val.val)]
      calc
        _ ≤ Real.log (n : ℝ) ^ k / (k.factorial : ℝ) / (n : ℝ) ^ 2 := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (mobiusWeight_norm_le ψ v I.val.val) (by positivity :
              0 ≤ Real.log (n : ℝ) ^ k / (k.factorial : ℝ) / (n : ℝ) ^ 2)
        _ = (n : ℝ)⁻¹ * (Real.log (n : ℝ) ^ k / (k.factorial : ℝ) * (n : ℝ)⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hn.le)
    rw [tsum_fintype]
    calc
      _ ≤ ∑ I : J, (idealNorm I.val.val : ℝ)⁻¹ * shellWeight k m :=
        Finset.sum_le_sum fun I _ => hterm I
      _ ≤ ∑ I : T, (idealNorm I.val : ℝ)⁻¹ * shellWeight k m := by
        calc
          _ = ∑ I ∈ (Finset.univ : Finset J).map inc,
              (idealNorm I.val : ℝ)⁻¹ * shellWeight k m :=
            (Finset.sum_map Finset.univ inc (fun I => (idealNorm I.val : ℝ)⁻¹ * shellWeight k m)).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by
            unfold shellWeight
            positivity)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        have he := hb (Real.exp m) (Real.exp_pos _)
        change (∑ᶠ I : T, (idealNorm I.val : ℝ)⁻¹) ≤ B at he
        rw [finsum_eq_sum_of_fintype] at he
        exact mul_le_mul_of_nonneg_right he (by unfold shellWeight; positivity)
  have hsum : (∑' I, d I) ≤ B * Real.exp 2 := by
    have hm := (shell_weights_bound k).1.mul_left B
    refine (tsum_le_of_fiber_bounds j hd hm hfiber).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (shell_weights_bound k).2 hB.le
  have he : SexticInverseSeriesSpec.mobiusCoefficient ψ v k =
      ∑' I : StarIdeals ψ, exponentialTerm (idealNorm I.val) (mobiusWeight ψ v I.val) k := by
    simp only [SexticInverseSeriesSpec.mobiusCoefficient, mobiusWeight, exponentialTerm, tsum_div_const]
    rfl
  rw [he]
  exact (norm_tsum_le_tsum_norm hd).trans hsum

private def evaluate (A : PowerSeries ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, PowerSeries.coeff k A * z ^ k

private theorem evaluate_summable {A : PowerSeries ℂ} {r : ℝ} (hA : HasFiniteCoeffNorm r A)
    {z : ℂ} (hz : ‖z‖ ≤ r) : Summable (fun k : ℕ => ‖PowerSeries.coeff k A * z ^ k‖) := by
  refine hA.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)

private theorem evaluate_mul {A B : PowerSeries ℂ} {r : ℝ}
    (hA : HasFiniteCoeffNorm r A) (hB : HasFiniteCoeffNorm r B)
    {z : ℂ} (hz : ‖z‖ ≤ r) : evaluate (A * B) z = evaluate A z * evaluate B z := by
  unfold evaluate
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (evaluate_summable hA hz) (evaluate_summable hB hz)]
  exact tsum_congr (coeff_mul_pow A B z)

private theorem evaluate_one (z : ℂ) : evaluate 1 z = 1 := by
  unfold evaluate
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [PowerSeries.coeff_one, hk]

open scoped Topology in
private theorem eq_one_of_evaluate_eq_one {A : PowerSeries ℂ} {r : ℝ}
    (hA : HasFiniteCoeffNorm r A) (h : ∀ z : ℂ, ‖z‖ < r → evaluate A z = 1) : A = 1 := by
  let R : ℝ≥0 := ⟨r, hA.1.le⟩
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => PowerSeries.coeff k A)
  let p₁ := FormalMultilinearSeries.ofScalars ℂ (fun k => PowerSeries.coeff k (1 : PowerSeries ℂ))
  have ha : (R : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable (r := R)
    simp only [p, FormalMultilinearSeries.ofScalars_norm]
    exact hA.2
  have h₁ : (R : ℝ≥0∞) ≤ p₁.radius := by
    have hpoly : HasFiniteCoeffNorm r (1 : PowerSeries ℂ) := by
      simpa [HasFiniteCoeffNorm, SexticSeries.HasFiniteCoeffNorm] using
        SexticSeries.hasFiniteCoeffNorm_polynomial hA.1 (1 : Polynomial ℂ)
    apply p₁.le_radius_of_summable (r := R)
    simp only [p₁, FormalMultilinearSeries.ofScalars_norm]
    exact hpoly.2
  have hr : (0 : ℝ≥0∞) < R := by exact_mod_cast hA.1
  have he : p.sum =ᶠ[𝓝 (0 : ℂ)] p₁.sum := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hA.1] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    change FormalMultilinearSeries.ofScalarsSum _ z = FormalMultilinearSeries.ofScalarsSum _ z
    simp only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul]
    exact (h z hz).trans (evaluate_one z).symm
  have hp := (p.hasFPowerSeriesOnBall (hr.trans_le ha)).hasFPowerSeriesAt
  have hp₁ := (p₁.hasFPowerSeriesOnBall (hr.trans_le h₁)).hasFPowerSeriesAt
  have hh := hp.eq_formalMultilinearSeries_of_eventually hp₁ he
  ext k
  have hk := congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P k (fun _ => 1)) hh
  simpa [p, p₁, FormalMultilinearSeries.ofScalars_apply_eq] using hk

set_option maxHeartbeats 650000 in
private theorem evaluate_exponentialSeries {ι : Type*} (n : ι → ℕ) (a : ι → ℂ)
    {r : ℝ}
    (h : Summable (fun p : ι × ℕ => ‖exponentialTerm (n p.1) (a p.1) p.2‖ * r ^ p.2))
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    evaluate (PowerSeries.mk fun k => ∑' i, exponentialTerm (n i) (a i) k) z =
      ∑' i, a i * Complex.exp ((Real.log (n i : ℝ) : ℂ) * z) / (n i : ℂ) ^ 2 := by
  let f (i : ι) (k : ℕ) := exponentialTerm (n i) (a i) k * z ^ k
  have hsum : Summable (fun p : ι × ℕ => f p.1 p.2) := by
    apply Summable.of_norm
    refine h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)
  have hs (i : ι) : HasSum (f i)
      (a i * Complex.exp ((Real.log (n i : ℝ) : ℂ) * z) / (n i : ℂ) ^ 2) := by
    rw [Complex.exp_eq_exp_ℂ]
    apply (((NormedSpace.expSeries_div_hasSum_exp ((Real.log (n i : ℝ) : ℂ) * z)).mul_left
      (a i)).div_const ((n i : ℂ) ^ 2)).congr_fun
    intro k
    unfold f exponentialTerm
    rw [mul_pow]
    ring
  calc
    _ = ∑' k, ∑' i, f i k := by
      apply tsum_congr
      intro k
      rw [PowerSeries.coeff_mk]
      exact (tsum_mul_right (f := fun i => exponentialTerm (n i) (a i) k)).symm
    _ = ∑' i, ∑' k, f i k := Summable.tsum_comm (f := f) hsum
    _ = _ := tsum_congr fun i => (hs i).tsum_eq

private def parameter (v : ℝ) (z : ℂ) : ℂ := 2 - (v : ℂ) * Complex.I - z

private theorem term_eq_cpow {n : ℕ} (hn : 0 < n) (a : ℂ) (v : ℝ) (z : ℂ) :
    (a * LocalUniformity.archimedeanTwist v n) *
        Complex.exp ((Real.log (n : ℝ) : ℂ) * z) / (n : ℂ) ^ 2 =
      a * (n : ℂ) ^ (-parameter v z) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [parameter, show -(2 - (v : ℂ) * Complex.I - z) = ((v : ℂ) * Complex.I +
    z) - (2 : ℕ) by norm_num; ring,
    Complex.cpow_sub _ _ hn', Complex.cpow_natCast, Complex.cpow_def_of_ne_zero hn',
    ← Complex.natCast_log, mul_add, Complex.exp_add, LocalUniformity.archimedeanTwist]
  rw [mul_comm ((Real.log (n : ℝ) : ℂ)) ((v : ℂ) * Complex.I)]
  ring

open private idealNorm_mul idealMul normCard_one
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

private noncomputable def goodWeight {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (I : NonzeroIdeal) : ℂ := by
  classical
  exact if IsGood (SexticInverseSeriesSpec.excludedIdeals ψ) I.val
    then characterSequence ψ (idealNorm I) else 0

private theorem goodWeight_complete {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ZZetaSpec.IsCompleteWeight (goodWeight ψ) := by
  classical
  refine ⟨?_, ?_, ⟨1, ?_⟩⟩
  · intro I hI
    have hg : IsGood (SexticInverseSeriesSpec.excludedIdeals ψ) I.val := by
      intro P hP hle
      exact hP.2.1.ne_top (top_le_iff.mp (hI ▸ hle))
    have hn : idealNorm I = 1 := by
      change (Nat.card (Integer ⧸ I.val)) = 1
      rw [hI, ← Ideal.one_eq_top]
      exact normCard_one
    simp [goodWeight, hg, hn, LocalUniformity.characterSequence]
  · intro I J K hK
    have hn : idealNorm K = idealNorm I * idealNorm J := by
      rw [← idealNorm_mul (I, J)]
      exact congrArg idealNorm (Subtype.ext hK)
    have hg : IsGood (SexticInverseSeriesSpec.excludedIdeals ψ) K.val ↔
        IsGood (SexticInverseSeriesSpec.excludedIdeals ψ) I.val ∧
        IsGood (SexticInverseSeriesSpec.excludedIdeals ψ) J.val := by
      unfold IsGood
      constructor
      · intro h
        exact ⟨fun P hp hi => h P hp (hK ▸ hp.2.1.mul_le.mpr (.inl hi)),
          fun P hp hj => h P hp (hK ▸ hp.2.1.mul_le.mpr (.inr hj))⟩
      · intro h P hp hle
        rcases hp.2.1.mul_le.mp (hK ▸ hle) with hi | hj
        · exact h.1 P hp hi
        · exact h.2 P hp hj
    simp only [goodWeight, hg, hn, LocalUniformity.characterSequence, Nat.cast_mul, map_mul]
    split_ifs <;> simp_all
  · intro I
    rw [goodWeight]
    split_ifs
    · exact ψ.norm_le_one _
    · simp

private theorem good_prime_iff {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (P : ZZetaSpec.PrimeIdeal) :
    IsGood (SexticInverseSeriesSpec.excludedIdeals ψ) P.val.val ↔
      P.val.val ∉ SexticInverseSeriesSpec.excludedIdeals ψ := by
  constructor
  · exact fun h hp => h _ hp le_rfl
  · intro h Q hQ hle
    have he := (Residue.prime_residue P.val P.property).1.eq_of_le hQ.2.1.ne_top hle
    exact h (he ▸ hQ)

private noncomputable def below (P : ZZetaSpec.PrimeIdeal) : Nat.Primes :=
  ⟨(SexticIdealSizes.rational_prime_below P.val P.property).exists.choose,
    (SexticIdealSizes.rational_prime_below P.val P.property).exists.choose_spec.1⟩

private theorem below_eq (P : ZZetaSpec.PrimeIdeal) (p : Nat.Primes) :
    below P = p ↔ (p.val : Integer) ∈ P.val.val := by
  have hh := (SexticIdealSizes.rational_prime_below P.val P.property)
  constructor
  · intro h
    rw [← h]
    exact hh.exists.choose_spec.2
  · intro h
    apply Subtype.ext
    exact hh.unique hh.exists.choose_spec ⟨p.property, h⟩

private theorem below_excluded {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (P : ZZetaSpec.PrimeIdeal) :
    P.val.val ∈ SexticInverseSeriesSpec.excludedIdeals ψ ↔
      (below P).val ∈ SexticInverseSeriesSpec.excludedPrimes ψ := by
  change P.val.val ∈ SexticInverseSeries.excludedIdeals ψ ↔
    (below P).val ∈ SexticInverseSeries.excludedPrimes ψ
  rw [SexticInverseSeries.mem_excludedIdeals]
  constructor
  · rintro ⟨_, _, p, hp, hP⟩
    have hp' := (SexticInverseSeries.mem_excludedPrimes ψ).mp hp
    have he := (below_eq P ⟨p, hp'.1⟩).mpr hP
    exact he.symm ▸ hp
  · intro h
    exact ⟨P.val.property, P.property, (below P).val, h, (below_eq P _).mp rfl⟩

private theorem quotient_character_values {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    [NeZero (q.lcm 3)] (n : ℕ) :
    characterSequence (ψ.mul epsilonThree) n =
      characterSequence ψ n * characterSequence epsilonThree n := by
  change (ψ.mul epsilonThree) (n : ZMod (q.lcm 3)) = ψ (n : ZMod q) * epsilonThree (n : ZMod 3)
  rw [DirichletCharacter.mul, MulChar.mul_apply]
  by_cases hq : n.Coprime q
  · by_cases h₃ : n.Coprime 3
    · have hc := Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul q 3) (hq.mul_right h₃)
      have hi : IsCoprime (n : ℤ) (q.lcm 3 : ℕ) := Nat.isCoprime_iff_coprime.mpr hc
      exact_mod_cast congrArg₂ (· * ·)
        (ψ.changeLevel_eq_cast_of_dvd' (Nat.dvd_lcm_left q 3) hi)
        (epsilonThree.changeLevel_eq_cast_of_dvd' (Nat.dvd_lcm_right q 3) hi)
    · have hc : ¬ n.Coprime (q.lcm 3) :=
        fun h => h₃ (Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_right q 3) h)
      rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hc),
        MulChar.map_nonunit epsilonThree (mt (ZMod.isUnit_iff_coprime _ _).mp h₃), zero_mul, mul_zero]
  · have hc : ¬ n.Coprime (q.lcm 3) :=
      fun h => hq (Nat.Coprime.coprime_dvd_right (Nat.dvd_lcm_left q 3) h)
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hc),
      MulChar.map_nonunit ψ (mt (ZMod.isUnit_iff_coprime _ _).mp hq), zero_mul, zero_mul]

private def rationalFactor {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :=
  1 - characterSequence ψ n * (n : ℂ) ^ (-s)

private theorem rational_factor_ne_zero {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (p : Nat.Primes) :
    rationalFactor ψ s p.val ≠ 0 := by
  have hlarge : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hpow : ‖(p.val : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hlarge (by linarith)
  have hnorm : ‖characterSequence ψ p.val * (p.val : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans_lt hpow
  intro hz
  have hterm := sub_eq_zero.mp hz
  rw [← hterm, norm_one] at hnorm
  exact (lt_irrefl _ hnorm)

private def idealFactor {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (s : ℂ) (P : ZZetaSpec.PrimeIdeal) :=
  (1 - ZZetaSpec.dirichletTerm (goodWeight ψ) s P.val)⁻¹

private theorem ideal_factor_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (s : ℂ) (P : ZZetaSpec.PrimeIdeal) :
    idealFactor ψ s P = if (below P).val ∈ SexticInverseSeries.excludedPrimes ψ then 1
      else (rationalFactor ψ s (idealNorm P.val))⁻¹ := by
  classical
  unfold idealFactor ZZetaSpec.dirichletTerm goodWeight rationalFactor
  rw [good_prime_iff, below_excluded]
  by_cases h : (below P).val ∈ SexticInverseSeries.excludedPrimes ψ
  · have h' : ¬ (below P).val ∉ SexticInverseSeriesSpec.excludedPrimes ψ := fun hn => hn h
    rw [ite_eq_right h', ite_eq_left h, zero_mul, sub_zero, inv_one]
  · have h' : (below P).val ∉ SexticInverseSeriesSpec.excludedPrimes ψ := h
    rw [ite_eq_left h', ite_eq_right h]

private def PrimeFiber (p : Nat.Primes) := {P : ZZetaSpec.PrimeIdeal // below P = p}

/-- The split fiber contributes two equal factors. The inert fiber contributes
one factor at norm `p²`, using the product of the two factors at `p`. -/
private theorem local_factor_product {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    [NeZero (q.lcm 3)] (s : ℂ) (p : Nat.Primes)
    (hp : p.val ∉ SexticInverseSeries.excludedPrimes ψ) :
    (∏' P : PrimeFiber p, idealFactor ψ s P.val) =
      (rationalFactor ψ s p.val)⁻¹ * (rationalFactor (ψ.mul epsilonThree) s p.val)⁻¹ := by
  classical
  have he (P : PrimeFiber p) : idealFactor ψ s P.val =
      (rationalFactor ψ s (idealNorm P.val.val))⁻¹ := by
    rw [ideal_factor_eq, ite_eq_right (by simpa only [P.property] using hp)]
  rcases SexticIdealSizes.rational_prime_cases p.val p.property with h₃ | h₁ | h₂
  · have hm : p.val ∣ 6 * ψ.conductor := by rw [h₃]; exact dvd_mul_of_dvd_left (by decide) _
    exact (hp ((SexticInverseSeries.mem_excludedPrimes ψ).mpr ⟨p.property, hm⟩)).elim
  · obtain ⟨_, _, _, _, _, _, P, Q, hPQ, hP, hQ, hprod, hNP, hNQ, hcases, _⟩ :=
      SexticIdealSizes.split_primes p.val p.property h₁
    have hPm : (p.val : Integer) ∈ P.val := by
      have hpq : principal (p.val : Integer) ≤ P.val := by
        rw [hprod]
        exact Ideal.mul_le_left
      exact hpq (Ideal.mem_span_singleton_self _)
    have hQm : (p.val : Integer) ∈ Q.val := by
      have hpq : principal (p.val : Integer) ≤ Q.val := by
        rw [hprod]
        exact Ideal.mul_le_right
      exact hpq (Ideal.mem_span_singleton_self _)
    let a : PrimeFiber p := ⟨⟨P, hP.isPrime⟩, (below_eq _ p).mpr hPm⟩
    let b : PrimeFiber p := ⟨⟨Q, hQ.isPrime⟩, (below_eq _ p).mpr hQm⟩
    have hab : a ≠ b := fun h => hPQ (congrArg (fun x : PrimeFiber p => x.val.val) h)
    let e : Bool ≃ PrimeFiber p := Equiv.ofBijective (fun x => if x then b else a) ⟨by
      intro x y hxy
      cases x <;> cases y <;> simp_all, by
      intro R
      have hmem := (below_eq R.val p).mp R.property
      rcases hcases R.val.val.val R.val.property hmem with hR | hR
      · exact ⟨false, Subtype.ext (Subtype.ext (Subtype.ext hR.symm))⟩
      · exact ⟨true, Subtype.ext (Subtype.ext (Subtype.ext hR.symm))⟩⟩
    rw [← e.tprod_eq (fun R => idealFactor ψ s R.val), tprod_fintype, Fintype.prod_bool]
    change idealFactor ψ s b.val * idealFactor ψ s a.val = _
    rw [he a, he b, show idealNorm a.val.val = p.val from hNP,
      show idealNorm b.val.val = p.val from hNQ]
    have heps : characterSequence epsilonThree p.val = 1 := by
      norm_num [epsilonThree_values, h₁]
    simp only [rationalFactor, quotient_character_values, heps, mul_one]
  · obtain ⟨_, P, hPprincipal, hP, hNP, hcases, _⟩ :=
      SexticIdealSizes.inert_primes p.val p.property h₂
    have hPm : (p.val : Integer) ∈ P.val := by
      rw [hPprincipal]
      exact Ideal.mem_span_singleton_self _
    let a : PrimeFiber p := ⟨⟨P, hP.isPrime⟩, (below_eq _ p).mpr hPm⟩
    have hu (R : PrimeFiber p) : R = a := Subtype.ext (Subtype.ext (Subtype.ext
      (hcases _ R.val.property ((below_eq _ p).mp R.property))))
    rw [tprod_eq_mulSingle a (fun R hR => (hR (hu R)).elim), he a]
    have heps : characterSequence epsilonThree p.val = -1 := by
      norm_num [epsilonThree_values, h₂]
    rw [show idealNorm a.val.val = p.val ^ 2 from hNP, ← mul_inv]
    congr 1
    simp only [rationalFactor, quotient_character_values, heps]
    change 1 - ψ ((p.val ^ 2 : ℕ) : ZMod q) * ((p.val ^ 2 : ℕ) : ℂ) ^ (-s) =
      (1 - ψ (p.val : ZMod q) * (p.val : ℂ) ^ (-s)) *
        (1 - (ψ (p.val : ZMod q) * -1) * (p.val : ℂ) ^ (-s))
    rw [pow_two p.val, Nat.cast_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

open scoped LSeries.notation

private theorem prime_fiber_finite (p : Nat.Primes) : Finite (PrimeFiber p) := by
  have hnorm (P : PrimeFiber p) : idealNorm P.val.val ≤ p.val ^ 2 := by
    have hm := (below_eq P.val p).mp P.property
    rcases SexticIdealSizes.rational_prime_cases p.val p.property with h₃ | h₁ | h₂
    · obtain ⟨Q, _, _, _, hN, _, hQ⟩ := SexticIdealSizes.primes_over_three
      have hm₃ : (3 : Integer) ∈ P.val.val.val := by
        rw [h₃] at hm
        exact hm
      have he : P.val.val = Q := Subtype.ext (hQ _ P.val.property hm₃)
      rw [he, hN, h₃]
      decide
    · obtain ⟨_, _, _, _, _, _, Q, R, _, _, _, _, hNQ, hNR, hcases, _⟩ :=
        SexticIdealSizes.split_primes p.val p.property h₁
      rcases hcases _ P.val.property hm with hQ | hR
      · rw [show P.val.val = Q from Subtype.ext hQ, hNQ]
        exact Nat.le_self_pow (by decide) p.val
      · rw [show P.val.val = R from Subtype.ext hR, hNR]
        exact Nat.le_self_pow (by decide) p.val
    · obtain ⟨_, Q, _, _, hN, hQ, _⟩ := SexticIdealSizes.inert_primes p.val p.property h₂
      rw [show P.val.val = Q from Subtype.ext (hQ _ P.val.property hm), hN]
  let : Finite (idealsUpTo (p.val ^ 2 : ℝ)) := (ZCount.ideals_up_to_finite _).to_subtype
  let e (P : PrimeFiber p) : idealsUpTo (p.val ^ 2 : ℝ) := ⟨P.val.val, by
    change (idealNorm P.val.val : ℝ) ≤ (p.val : ℝ) ^ 2
    exact_mod_cast hnorm P⟩
  exact Finite.of_injective e (fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun I : idealsUpTo (p.val ^ 2 : ℝ) => I.val) h)))

private theorem hasProd_over_finite_fibers {ι κ : Type*} (j : ι → κ)
    (hfin : ∀ m : κ, Finite {a : ι // j a = m}) {f : ι → ℂ} {x : ℂ}
    (h : HasProd f x) : HasProd (fun p => ∏' P : {a : ι // j a = p}, f P.val) x := by
  have hs : HasProd (fun p : Σ m, {a : ι // j a = m} => f p.2.val) x :=
    (Equiv.sigmaFiberEquiv j).hasProd_iff.mpr h
  apply hs.sigma
  intro m
  let : Finite {a : ι // j a = m} := hfin m
  let : Fintype {a : ι // j a = m} := Fintype.ofFinite _
  rw [tprod_fintype]
  exact hasProd_fintype _

set_option maxHeartbeats 500000 in
private theorem idealSeries_factorization {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    [NeZero (q.lcm 3)] (s : ℂ) (hs : 1 < s.re) :
    ZZetaSpec.idealSeries (goodWeight ψ) s =
      L ↗ψ s * L ↗(ψ.mul epsilonThree) s *
        ∏ p ∈ SexticInverseSeries.excludedPrimes ψ,
          rationalFactor ψ s p * rationalFactor (ψ.mul epsilonThree) s p := by
  classical
  let η := ψ.mul epsilonThree
  let S := SexticInverseSeries.excludedPrimes ψ
  let T : Finset Nat.Primes := S.subtype Nat.Prime
  let f (p : Nat.Primes) := rationalFactor ψ s p.val * rationalFactor η s p.val
  let d (p : Nat.Primes) := if p.val ∈ S then f p else 1
  have hD : HasProd d (∏ p ∈ S, rationalFactor ψ s p * rationalFactor η s p) := by
    have hprod : HasProd d (∏ p ∈ T, d p) := by
      apply hasProd_prod_of_ne_finset_one
      intro p hp
      have hm : p.val ∉ S := fun hh => hp (Finset.mem_subtype.mpr hh)
      exact ite_eq_right hm
    have hd : (∏ p ∈ T, d p) = ∏ p ∈ S, rationalFactor ψ s p * rationalFactor η s p := by
      calc
        _ = ∏ p ∈ T, f p := Finset.prod_congr rfl (fun p hp => ite_eq_left (Finset.mem_subtype.mp hp))
        _ = _ := Finset.prod_subtype_of_mem (s := S)
          (fun p => rationalFactor ψ s p * rationalFactor η s p)
          (fun p hp => ((SexticInverseSeries.mem_excludedPrimes ψ).mp hp).1)
    exact hd ▸ hprod
  let F (p : Nat.Primes) := ∏' P : PrimeFiber p, idealFactor ψ s P.val
  let G (p : Nat.Primes) := ((rationalFactor ψ s p.val)⁻¹ * (rationalFactor η s p.val)⁻¹) * d p
  have heq (p : Nat.Primes) : F p = G p := by
    by_cases hm : p.val ∈ S
    · have he (P : PrimeFiber p) : idealFactor ψ s P.val = 1 := by
        rw [ideal_factor_eq, ite_eq_left (by simpa only [P.property] using hm)]
      have hFp : F p = 1 := (tprod_congr he).trans tprod_one
      rw [hFp]
      dsimp [G, d, f]
      rw [ite_eq_left hm, mul_mul_mul_comm, inv_mul_cancel₀ (rational_factor_ne_zero ψ hs p),
        inv_mul_cancel₀ (rational_factor_ne_zero η hs p), one_mul]
    · change F p = _ * d p
      rw [show d p = 1 from ite_eq_right hm, mul_one]
      exact local_factor_product ψ s p hm
  have hp : HasProd (fun p : Nat.Primes => (rationalFactor ψ s p.val)⁻¹) (L ↗ψ s) :=
    DirichletCharacter.LSeries_eulerProduct_hasProd ψ hs
  have hη : HasProd (fun p : Nat.Primes => (rationalFactor η s p.val)⁻¹) (L ↗η s) :=
    DirichletCharacter.LSeries_eulerProduct_hasProd η hs
  have hI : HasProd (idealFactor ψ s) (ZZetaSpec.idealSeries (goodWeight ψ) s) :=
    (ZZeta.euler_product (goodWeight ψ) s (goodWeight_complete ψ) hs).1
  have hF : HasProd F (ZZetaSpec.idealSeries (goodWeight ψ) s) :=
    hasProd_over_finite_fibers below prime_fiber_finite (f := idealFactor ψ s) hI
  have hG : HasProd G (L ↗ψ s * L ↗η s *
      ∏ p ∈ S, rationalFactor ψ s p * rationalFactor η s p) := (hp.mul hη).mul hD
  exact hF.unique (hG.congr_fun heq)

set_option maxHeartbeats 500000 in
private theorem evaluate_mobius_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    evaluate (SexticInverseSeriesSpec.mobiusSeries ψ v) z =
      ZZetaSpec.idealSeries (fun I => (idealMobius I : ℂ) * goodWeight ψ I) (parameter v z) := by
  classical
  have he : SexticInverseSeriesSpec.mobiusSeries ψ v =
      PowerSeries.mk (fun k => ∑' I : StarIdeals ψ,
        exponentialTerm (idealNorm I.val) (mobiusWeight ψ v I.val) k) := by
    ext k
    simp only [SexticInverseSeriesSpec.mobiusSeries, SexticInverseSeriesSpec.mobiusCoefficient,
      PowerSeries.coeff_mk, exponentialTerm, tsum_div_const, mobiusWeight]
    rfl
  rw [he, evaluate_exponentialSeries (fun I : StarIdeals ψ => idealNorm I.val)
    (fun I => mobiusWeight ψ v I.val) (mobius_terms_summable ψ v hr hr₁) hz]
  have ht (I : StarIdeals ψ) :
      mobiusWeight ψ v I.val * Complex.exp ((Real.log (idealNorm I.val : ℝ) : ℂ) * z) /
        (idealNorm I.val : ℂ) ^ 2 =
      ((idealMobius I.val : ℂ) * characterSequence ψ (idealNorm I.val)) *
        (idealNorm I.val : ℂ) ^ (-parameter v z) :=
    term_eq_cpow (ZCount.ideal_norm_pos I.val) _ v z
  simp_rw [ht]
  unfold ZZetaSpec.idealSeries
  let T : Set NonzeroIdeal := {I | SexticIdeals.Spec.starValue (SexticInverseSeriesSpec.excludedIdeals ψ) I}
  let F (I : NonzeroIdeal) := ((idealMobius I : ℂ) * characterSequence ψ (idealNorm I)) *
    (idealNorm I : ℂ) ^ (-parameter v z)
  change (∑' I : T, F I.val) = _
  rw [tsum_subtype T F]
  apply tsum_congr
  intro I
  by_cases hg : IsGood (SexticInverseSeriesSpec.excludedIdeals ψ) I.val
  · by_cases hsq : CoeffSpec.Squarefree I
    · have hmem : I ∈ T := ⟨hg, hsq⟩
      simp [Set.indicator_of_mem hmem, ZZetaSpec.dirichletTerm, goodWeight, hg, F]
    · have hmem : I ∉ T := fun h => hsq h.2
      have hm : idealMobius I = 0 := ite_eq_right hsq
      simp [Set.indicator_of_notMem hmem, ZZetaSpec.dirichletTerm, hm]
  · have hmem : I ∉ T := fun h => hg h.1
    simp [Set.indicator_of_notMem hmem, ZZetaSpec.dirichletTerm, goodWeight, hg]

private theorem parameter_re_gt_one (v : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    1 < (parameter v z).re := by
  simp [parameter, Complex.sub_re, Complex.mul_re]
  linarith [Complex.re_le_norm z]

private theorem evaluate_character_eq {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    (v : ℝ) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    evaluate (SexticSeriesSpec.characterSeries η v) z = L ↗η (parameter v z) := by
  let n := fun i : ℕ => i + 1
  let a := fun i : ℕ => η (n i : ZMod q) * LocalUniformity.archimedeanTwist v (n i)
  have hs : Summable (fun i => (n i : ℝ) ^ (r - 2)) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by linarith))
  have he : SexticSeriesSpec.characterSeries η v =
      PowerSeries.mk (fun k => ∑' i, exponentialTerm (n i) (a i) k) := by
    ext k
    simp only [SexticSeriesSpec.characterSeries, PowerSeries.coeff_mk, exponentialTerm, tsum_div_const]
    rfl
  rw [he, evaluate_exponentialSeries _ _ (exponentialTerms_summable n a
    (fun _ => Nat.succ_pos _) (fun i => by
      simpa [a, norm_mul, phase_norm] using η.norm_le_one (n i : ZMod q)) hr hs) hz]
  have hparam := parameter_re_gt_one v (hz.trans_lt hr₁)
  rw [← tsum_dirichletSummand η hparam,
    (summable_dirichletSummand η hparam).of_norm.tsum_eq_zero_add]
  simp only [map_zero, zero_add]
  apply tsum_congr
  intro i
  unfold a
  rw [term_eq_cpow (Nat.succ_pos _)]
  rfl

private theorem evaluate_eulerFactor_eq {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    (v : ℝ) {p : ℕ} (hp : 0 < p) (z : ℂ) :
    evaluate (SexticInverseSeriesSpec.eulerFactor η v p) z = rationalFactor η (parameter v z) p := by
  let a := characterSequence η p * LocalUniformity.archimedeanTwist v p / (p : ℂ) ^ 2
  let b := (Real.log (p : ℝ) : ℂ)
  let f (k : ℕ) := PowerSeries.coeff k (1 : PowerSeries ℂ) * z ^ k
  let g (k : ℕ) := a * (b ^ k / (k.factorial : ℂ)) * z ^ k
  have hf : Summable f := by
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    have hk' : k ≠ 0 := by simpa using hk
    simp [f, PowerSeries.coeff_one, hk']
  have hg : HasSum g (a * Complex.exp (b * z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    apply ((NormedSpace.expSeries_div_hasSum_exp (b * z)).mul_left a).congr_fun
    intro k
    simp only [g, mul_pow]
    ring
  calc
    _ = ∑' k, (f k - g k) := by
      unfold evaluate
      apply tsum_congr
      intro k
      simp only [SexticInverseSeriesSpec.eulerFactor, map_sub, PowerSeries.coeff_C_mul,
        coeff_rescaled_exp, sub_mul, f, g, a, b]
    _ = 1 - a * Complex.exp (b * z) := by
      rw [hf.tsum_sub hg.summable, hg.tsum_eq]
      exact congrArg (fun u => u - a * Complex.exp (b * z)) (evaluate_one z)
    _ = _ := by
      unfold rationalFactor a b
      rw [div_mul_eq_mul_div, term_eq_cpow hp]

private theorem evaluate_prod {ι : Type*} {r : ℝ} (hr : 0 < r)
    (S : Finset ι) (A : ι → PowerSeries ℂ)
    (hA : ∀ i ∈ S, HasFiniteCoeffNorm r (A i)) {z : ℂ} (hz : ‖z‖ ≤ r) :
    evaluate (∏ i ∈ S, A i) z = ∏ i ∈ S, evaluate (A i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [evaluate_one]
  | insert i S hi ih =>
    have hs (j) (hj : j ∈ S) := hA j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      evaluate_mul (hA i (Finset.mem_insert_self _ _)) (coeff_norm_finset_prod hr S A hs) hz, ih hs]

/-- Removing the two rational Euler factors at each excluded prime yields the
reciprocal of the starred ideal Möbius series. -/
theorem inverse_identity : SexticIdealInverseSpec.inverseIdentity := by
  intro q hq ψ v
  let : NeZero (q.lcm 3) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (by decide)⟩
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  obtain ⟨hA, hC, hU⟩ := absolute_convergence ψ v r hr hr₁
  apply eq_one_of_evaluate_eq_one (coeff_norm_mul (coeff_norm_mul hA hC) hU)
  intro z hz
  rw [evaluate_mul (coeff_norm_mul hA hC) hU hz.le, evaluate_mul hA hC hz.le,
    evaluate_mobius_eq ψ v hr hr₁ hz.le, evaluate_character_eq ψ v hr hr₁ hz.le]
  let s := parameter v z
  have hs : 1 < s.re := parameter_re_gt_one v (hz.trans hr₁)
  have hC' : evaluate (SexticInverseSeriesSpec.correctionSeries ψ v) z =
      L ↗(ψ.mul epsilonThree) s *
        ∏ p ∈ SexticInverseSeries.excludedPrimes ψ,
          rationalFactor ψ s p * rationalFactor (ψ.mul epsilonThree) s p := by
    unfold SexticInverseSeriesSpec.correctionSeries
    let η := ψ.mul epsilonThree
    let A := fun p => SexticInverseSeriesSpec.eulerFactor ψ v p *
      SexticInverseSeriesSpec.eulerFactor η v p
    have hh (p : ℕ) : HasFiniteCoeffNorm r (A p) :=
      coeff_norm_mul (euler_factor_finite ψ v p hr) (euler_factor_finite η v p hr)
    rw [evaluate_mul (character_finite η v hr hr₁)
      (coeff_norm_finset_prod hr _ A (fun p _ => hh p)) hz.le,
      evaluate_character_eq η v hr hr₁ hz.le, evaluate_prod hr _ A (fun p _ => hh p) hz.le]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : 0 < p := ((SexticInverseSeries.mem_excludedPrimes ψ).mp hp).1.pos
    exact (evaluate_mul (euler_factor_finite ψ v p hr) (euler_factor_finite η v p hr) hz.le).trans
      (congrArg₂ (· * ·) (evaluate_eulerFactor_eq ψ v hp' z) (evaluate_eulerFactor_eq η v hp' z))
  rw [hC', ← mul_assoc, ← idealSeries_factorization ψ s hs,
    ZZeta.reciprocal (goodWeight ψ) s (goodWeight_complete ψ) hs]
  exact mul_inv_cancel₀ (ZZeta.euler_product (goodWeight ψ) s (goodWeight_complete ψ) hs).2

end

end OrdinaryV89.SexticIdealInverse
