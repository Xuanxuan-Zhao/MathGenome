import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountModel
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PoissonMoments
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Independence.Integration
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Combinatorics.Enumerative.Stirling

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

namespace ArithmeticShiftLaws.PoissonMoments

noncomputable section

abbrev bandPrimes := PoissonMomentsSpec.bandPrimes
abbrev shiftedBandPolynomial := PoissonMomentsSpec.shiftedBandPolynomial

private theorem band_eq_interval (θ : ℝ) (N : ℕ) :
    CountRowsSpec.poissonPrimeBand θ N =
      LocalUniformity.primesUpTo (BitDataSpec.bitBase N ^ Real.exp θ) \
        LocalUniformity.primesUpTo (BitDataSpec.bitBase N) := by
  classical
  ext p
  simp only [CountRowsSpec.poissonPrimeBand, BitDataSpec.primeBand, Finset.mem_filter,
    Finset.mem_range, Nat.lt_succ_iff, Finset.mem_sdiff]
  rw [LocalUniformity.mem_primesUpTo, LocalUniformity.mem_primesUpTo]
  by_cases hp : p.Prime
  · simp [hp, Nat.le_floor_iff' hp.ne_zero]
  · simp [hp]

private theorem mem_band {θ : ℝ} {N : ℕ} {p : Nat.Primes} (hp : p ∈ bandPrimes θ N) :
    BitDataSpec.bitBase N < (p.val : ℝ) := by
  have h := Finset.mem_subtype.mp hp
  rw [band_eq_interval, Finset.mem_sdiff, LocalUniformity.mem_primesUpTo,
    LocalUniformity.mem_primesUpTo] at h
  exact lt_of_not_ge fun hle => h.2 ⟨p.prop, hle⟩

private theorem base_ge_three (N : ℕ) : (3 : ℝ) ≤ BitDataSpec.bitBase N :=
  le_max_left _ _

private theorem base_tendsto : Tendsto BitDataSpec.bitBase atTop atTop := by
  refine tendsto_atTop_mono (fun N => le_max_right _ _) ?_
  exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem bandSumLimits : PoissonMomentsSpec.bandSumLimitsStatement := by
  intro θ hθ
  have hrec : Tendsto (fun N => ∑ p ∈ bandPrimes θ N, (1 : ℝ) / p.val) atTop (𝓝 θ) := by
    obtain ⟨C, _, hC⟩ := PrimeEstimates.reciprocalInterval
    have herr : Tendsto (fun N => C / Real.log (BitDataSpec.bitBase N)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp base_tendsto)
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm (fun N => ?_) herr
    let x := BitDataSpec.bitBase N
    have hx : 3 ≤ x := base_ge_three N
    have hxpos : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hxy : x ≤ x ^ Real.exp θ := by
      calc
        x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ Real.exp θ := Real.rpow_le_rpow_of_exponent_le (by linarith)
          (Real.one_le_exp_iff.mpr hθ.le)
    have hh := hC x (x ^ Real.exp θ) hx hxy
    rw [Real.log_rpow hxpos, mul_div_cancel_right₀ _ hlog.ne', Real.log_exp] at hh
    have hs : (∑ p ∈ bandPrimes θ N, (1 : ℝ) / p.val) =
        ∑ p ∈ CountRowsSpec.poissonPrimeBand θ N, (1 : ℝ) / p := by
      classical
      unfold bandPrimes PoissonMomentsSpec.bandPrimes
      change (∑ p ∈ (CountRowsSpec.poissonPrimeBand θ N).subtype Nat.Prime,
        (fun n : ℕ => (1 : ℝ) / n) p.val) = _
      rw [Finset.sum_subtype_eq_sum_filter (fun n : ℕ => (1 : ℝ) / n)]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      exact Finset.filter_eq_self.mpr (fun p hp => by
        rw [band_eq_interval, Finset.mem_sdiff, LocalUniformity.mem_primesUpTo] at hp
        exact hp.1.1)
    rw [Real.norm_eq_abs, hs, band_eq_interval]
    exact hh
  refine ⟨hrec, ?_⟩
  have hinv : Tendsto (fun N => (BitDataSpec.bitBase N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp base_tendsto
  refine squeeze_zero (fun N => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (fun N => ?_) (by simpa only [zero_mul] using hinv.mul hrec)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hx : 0 < BitDataSpec.bitBase N := by linarith [base_ge_three N]
  have hpx := mem_band hp
  rw [pow_two, one_div]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hx hpx.le) (by positivity)

theorem bandIndependent : PoissonMomentsSpec.bandIndependentStatement := by
  intro θ N q S v
  classical
  let B := bandPrimes θ N
  let T := retainedCountPrimes N q S (some θ)
  have hdis : Disjoint B T := by
    rw [Finset.disjoint_left]
    intro p hp ht
    exact (mem_retainedCountPrimes.mp ht).2.2 (Finset.mem_subtype.mp hp)
  let f (r : (p : B) → ZMod p.val.val) (s : S) : ℕ :=
    ∑ p : B, if (p.val.val : ℤ) ∣ ScaleReadingsSpec.primitiveArgument s.val (r p).val
      then 1 else 0
  let g (r : (p : T) → ZMod p.val.val) : ℝ :=
    (∑ p : T, countPrimeContribution S v p.val (r p).val) /
      Real.sqrt (CountRowsSpec.countPrimeReciprocalSum N)
  have h := independentPrimeResidues_independent.indepFun_finset B T hdis
    (fun p => measurable_pi_apply p)
  have hf : Measurable f := .of_discrete
  have hg : Measurable g := .of_discrete
  convert h.comp hf hg using 1 <;>
    simp only [f, g, Function.comp_apply, funext_iff, CountModelSpec.modelPoissonPrimeCount,
      CountModelSpec.modelTruncatedCountSum, CountModelSpec.modelPrimeContribution,
      B, T, bandPrimes, PoissonMomentsSpec.bandPrimes] <;>
    intros <;> (rw [← Finset.sum_coe_sort] <;> rfl)

theorem bandPgfLimit : PoissonMomentsSpec.bandPgfLimitStatement := by
  intro θ hθ S z
  classical
  let A : ℂ := ∑ s : S, (z s - 1)
  let u (p : Nat.Primes) : ℂ := A / p.val
  have hsmall : ∀ᶠ N in atTop, ∀ p ∈ bandPrimes θ N, ‖u p‖ ≤ 1 / 2 := by
    filter_upwards [base_tendsto.eventually_ge_atTop (2 * ‖A‖)] with N hN p hp
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
    have h := hN.trans (mem_band hp).le
    rw [show u p = A / p.val from rfl, norm_div, Complex.norm_natCast, div_le_iff₀ hp0]
    linarith
  obtain ⟨hs, hs₂⟩ := bandSumLimits θ hθ
  have hlin : Tendsto (fun N => ∑ p ∈ bandPrimes θ N, u p) atTop (𝓝 (A * θ)) := by
    have hc := (Complex.continuous_ofReal.tendsto θ).comp hs
    refine (hc.const_mul A).congr (fun N => ?_)
    simp [u, Finset.mul_sum, div_eq_mul_inv]
  have herr : Tendsto (fun N => ∑ p ∈ bandPrimes θ N, (Complex.log (1 + u p) - u p))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N =>
      ‖A‖ ^ 2 * ∑ p ∈ bandPrimes θ N, ((1 : ℝ) / p.val) ^ 2) ?_
      (by simpa only [mul_zero] using hs₂.const_mul (‖A‖ ^ 2))
    filter_upwards [hsmall] with N hN
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hu := hN p hp
    calc
      _ ≤ ‖u p‖ ^ 2 * (1 - ‖u p‖)⁻¹ / 2 :=
        Complex.norm_log_one_add_sub_self_le (by linarith)
      _ ≤ ‖u p‖ ^ 2 := by
        have hi : (1 - ‖u p‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖u p‖)]
      _ = _ := by rw [show u p = A / p.val from rfl, norm_div, Complex.norm_natCast, div_pow, one_div_pow]
                  simp only [div_eq_mul_inv, one_mul]
  have hlog : Tendsto (fun N => ∑ p ∈ bandPrimes θ N, Complex.log (1 + u p))
      atTop (𝓝 (A * θ)) := by
    rw [← zero_add (A * (θ : ℂ))]
    refine (herr.add hlin).congr (fun N => ?_)
    rw [← Finset.sum_add_distrib]
    simp
  have hexp := (Complex.continuous_exp.tendsto (A * θ)).comp hlog
  have hlimit : Complex.exp (A * θ) = ∏ s : S, Complex.exp ((θ : ℂ) * (z s - 1)) := by
    change Complex.exp ((∑ s : S, (z s - 1)) * θ) = _
    rw [mul_comm, Finset.mul_sum, Complex.exp_sum]
  rw [← hlimit]
  refine hexp.congr' ?_
  filter_upwards [hsmall] with N hN
  change Complex.exp (∑ p ∈ bandPrimes θ N, Complex.log (1 + u p)) = _
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro p hp
  apply Complex.exp_log
  have hu := hN p hp
  intro he
  have : u p = -1 := by linear_combination he
  rw [this, norm_neg, norm_one] at hu
  norm_num at hu

private theorem eventually_band_good (θ : ℝ) (S : Finset ℚ) (q : ℕ+) :
    ∀ᶠ N in atTop, ∀ p ∈ bandPrimes θ N, IsGoodCountPrime S q p := by
  classical
  have large (m : ℕ) : ∀ᶠ N in atTop, ∀ p ∈ bandPrimes θ N, m < p.val := by
    filter_upwards [base_tendsto.eventually_ge_atTop (m : ℝ)] with N hN p hp
    exact_mod_cast hN.trans_lt (mem_band hp)
  have hs := S.eventually_all.mpr (fun s _ => large (ScaleReadingsSpec.primitiveSlope s).val)
  have hd := S.eventually_all.mpr (fun s _ => S.eventually_all.mpr
    (fun t _ => large (primitiveDeterminant s t).natAbs))
  filter_upwards [large q.val, hs, hd] with N hq hS hD p hp
  refine ⟨fun h => (hq p hp).not_ge (Nat.le_of_dvd q.pos h), ?_, ?_⟩
  · intro s hs h
    exact (hS s hs p hp).not_ge (Nat.le_of_dvd (ScaleReadingsSpec.primitiveSlope s).pos h)
  · intro s hs t ht hne hdvd
    exact (hD s hs t ht p hp).not_ge (by
      simpa using Int.natAbs_le_of_dvd_ne_zero hdvd hne)

private theorem determinant_ne {s t : ℚ} (hst : s ≠ t) : primitiveDeterminant s t ≠ 0 := by
  intro h
  apply hst
  change CountModelSpec.primitiveDeterminant s t = 0 at h
  unfold CountModelSpec.primitiveDeterminant
    ScaleReadingsSpec.primitiveSlope ScaleReadingsSpec.primitiveIntercept at h
  have h' : (s.den : ℚ) * t.num - (t.den : ℚ) * s.num = 0 := by exact_mod_cast h
  rw [← Rat.num_div_den s, ← Rat.num_div_den t]
  apply (div_eq_div_iff (by exact_mod_cast s.den_ne_zero) (by exact_mod_cast t.den_ne_zero)).2
  linarith

private def root (p : Nat.Primes) (s : ℚ) : ZMod p.val :=
  -(ScaleReadingsSpec.primitiveIntercept s : ZMod p.val) /
    (↑(ScaleReadingsSpec.primitiveSlope s : ℕ) : ZMod p.val)

private theorem slope_ne {S : Finset ℚ} {q : ℕ+} {p : Nat.Primes}
    (h : IsGoodCountPrime S q p) (s : S) :
    (↑(ScaleReadingsSpec.primitiveSlope s.val : ℕ) : ZMod p.val) ≠ 0 := by
  intro hz
  apply h.2.1 s.val s.prop
  exact Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd
    (ScaleReadingsSpec.primitiveSlope s.val : ℕ) p.val).mp (by simpa using hz))

private theorem root_injective {S : Finset ℚ} {q : ℕ+} {p : Nat.Primes}
    (h : IsGoodCountPrime S q p) : Function.Injective (fun s : S => root p s.val) := by
  let : Fact p.val.Prime := ⟨p.prop⟩
  intro s t he
  by_contra hne
  have hdet := determinant_ne (fun he => hne (Subtype.ext he))
  apply h.2.2 s.val s.prop t.val t.prop hdet
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have he' := (div_eq_div_iff (slope_ne h s) (slope_ne h t)).mp he
  unfold CountModelSpec.primitiveDeterminant
  push_cast
  linear_combination he'

private theorem hit_iff_root {S : Finset ℚ} {q : ℕ+} {p : Nat.Primes}
    (h : IsGoodCountPrime S q p) (s : S) (R : PrimeResidues) :
    (p.val : ℤ) ∣ ScaleReadingsSpec.primitiveArgument s.val (R p).val ↔ R p = root p s.val := by
  let : Fact p.val.Prime := ⟨p.prop⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [ScaleReadingsSpec.primitiveArgument, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_zmod_val, root]
  rw [eq_div_iff (slope_ne h s)]
  constructor <;> intro he
  · linear_combination he
  · linear_combination he

private theorem integral_prime_factor {S : Finset ℚ} (p : Nat.Primes) (z : S → ℂ) :
    (∫ r : ZMod p.val, (1 + ∑ s : S, if r = root p s.val then z s - 1 else 0)
      ∂(uniformPrimeResidue p).toMeasure) = 1 + (∑ s : S, (z s - 1)) / p.val := by
  classical
  let : NeZero p.val := ⟨p.prop.ne_zero⟩
  have hi (s : S) : Integrable (fun r : ZMod p.val =>
      if r = root p s.val then z s - 1 else 0) (uniformPrimeResidue p).toMeasure := by
    exact Integrable.of_finite
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun s _ => hi s)),
    integral_const, integral_finsetSum _ (fun s _ => hi s)]
  simp only [probReal_univ, one_smul, add_right_inj, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  have hf : (fun r : ZMod p.val => if r = root p s.val then z s - 1 else 0) =
      ({root p s.val} : Set (ZMod p.val)).indicator (fun _ => z s - 1) := by
    ext r
    simp [Set.indicator]
  rw [hf, integral_indicator (measurableSet_singleton _), integral_singleton,
    measureReal_def, uniformPrimeResidue_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul]
  simp [div_eq_mul_inv, mul_comm]

theorem bandPgf : PoissonMomentsSpec.bandPgfStatement := by
  intro θ _ S
  classical
  filter_upwards [eventually_band_good θ S 1] with N hN z
  let B := bandPrimes θ N
  let F (p : B) (r : ZMod p.val.val) : ℂ :=
    1 + ∑ s : S, if r = root p.val s.val then z s - 1 else 0
  have hpoint (R : PrimeResidues) :
      (∏ s : S, z s ^ modelPoissonPrimeCount θ N s.val R) =
      ∏ p : B, F p (R p.val) := by
    have hcount (s : S) : modelPoissonPrimeCount θ N s.val R =
        ∑ p : B, if (p.val.val : ℤ) ∣ ScaleReadingsSpec.primitiveArgument s.val (R p.val).val
          then 1 else 0 := (Finset.sum_coe_sort B _).symm
    simp_rw [hcount]
    simp only [← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro p _
    have hg := hN p.val p.prop
    simp_rw [hit_iff_root hg]
    change (∏ s : S, z s ^ (if R p.val = root p.val s.val then 1 else 0)) = _
    by_cases hex : ∃ s : S, R p.val = root p.val s.val
    · obtain ⟨s, hs⟩ := hex
      have hother (t : S) (ht : t ≠ s) : R p.val ≠ root p.val t.val := by
        intro he
        exact ht (root_injective hg (he.symm.trans hs))
      dsimp only [F]
      rw [Finset.prod_eq_single s, Finset.sum_eq_single s]
      · simp [hs]
      · intro t _ ht
        simp [hother t ht]
      · simp
      · intro t _ ht
        simp [hother t ht]
      · simp
    · push Not at hex
      simp [F, hex]
  simp_rw [hpoint]
  have hind := iIndepFun.precomp (g := fun p : B => p.val) Subtype.val_injective
    (show iIndepFun (fun (p : Nat.Primes) (R : PrimeResidues) => R p)
      independentPrimeResidues.toMeasure from independentPrimeResidues_independent)
  rw [hind.integral_fun_prod_comp (fun p => (measurable_pi_apply p.val).aemeasurable)
    (fun p => (Measurable.of_discrete : Measurable (F p)).aestronglyMeasurable)]
  refine Eq.trans ?_ (Finset.prod_coe_sort B _)
  apply Finset.prod_congr rfl
  intro p _
  rw [← integral_map (measurable_pi_apply p.val).aemeasurable
    (Measurable.of_discrete : Measurable (F p)).aestronglyMeasurable,
    independentPrimeResidues_eval]
  exact integral_prime_factor p.val z

/-- The elementary symmetric sums of the real reciprocal prime weights. -/
private def bandEsymm (θ : ℝ) (N k : ℕ) : ℝ :=
  ∑ t ∈ (bandPrimes θ N).powersetCard k, ∏ p ∈ t, (1 : ℝ) / p.val

private def bandPowerSum (θ : ℝ) (N j : ℕ) : ℝ :=
  ∑ p ∈ bandPrimes θ N, ((1 : ℝ) / p.val) ^ j

-- Evaluating Newton's identity rewrites each symmetric sum using lower degrees.
private theorem bandNewton (θ : ℝ) (N k : ℕ) :
    (k : ℝ) * bandEsymm θ N k = (-1) ^ (k + 1) *
      ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k),
        (-1) ^ a.1 * bandEsymm θ N a.1 * bandPowerSum θ N a.2 := by
  classical
  let B := bandPrimes θ N
  let ev := MvPolynomial.eval (fun p : B => (1 : ℝ) / p.val.val)
  have hE (j : ℕ) : ev (MvPolynomial.esymm B ℝ j) = bandEsymm θ N j := by
    have hm : (Finset.univ : Finset B).map ⟨Subtype.val, Subtype.val_injective⟩ = B := by
      ext p
      simp
    unfold bandEsymm
    change _ = ∑ t ∈ B.powersetCard j, _
    conv_rhs => rw [← hm, Finset.powersetCard_map, Finset.sum_map]
    simp [ev, MvPolynomial.esymm, Finset.prod_map]
  have hP (j : ℕ) : ev (MvPolynomial.psum B ℝ j) = bandPowerSum θ N j := by
    simp only [ev, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X]
    exact Finset.sum_coe_sort B (fun p : Nat.Primes => ((1 : ℝ) / p.val) ^ j)
  simpa only [map_mul, map_sum, map_pow, map_natCast, map_neg, map_one, hE, hP] using
    congrArg ev (MvPolynomial.mul_esymm_eq_sum B ℝ k)

private theorem bandPowerSumLimit {θ : ℝ} (hθ : 0 < θ) {j : ℕ} (hj : 2 ≤ j) :
    Tendsto (fun N => bandPowerSum θ N j) atTop (𝓝 0) := by
  refine squeeze_zero (fun N => Finset.sum_nonneg fun p _ => by positivity)
    (fun N => Finset.sum_le_sum fun p _ => ?_) (bandSumLimits θ hθ).2
  have hp : (1 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.prop.one_lt.le
  exact pow_le_pow_of_le_one (by positivity) (by simpa [one_div] using inv_le_one_of_one_le₀ hp) hj

private theorem bandEsymmLimit {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    Tendsto (fun N => bandEsymm θ N k) atTop (𝓝 (θ ^ k / k.factorial)) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      simp [bandEsymm]
    let T := (Finset.antidiagonal k).filter (fun a => a.1 < k)
    let L (a : ℕ × ℕ) : ℝ := if a.2 = 1 then θ else 0
    have hs : Tendsto (fun N => ∑ a ∈ T,
        (-1 : ℝ) ^ a.1 * bandEsymm θ N a.1 * bandPowerSum θ N a.2) atTop
        (𝓝 (∑ a ∈ T, (-1 : ℝ) ^ a.1 * (θ ^ a.1 / a.1.factorial) * L a)) := by
      apply tendsto_finsetSum
      intro a ha
      obtain ⟨ha₁, ha₂⟩ := Finset.mem_filter.mp ha
      apply ((ih a.1 ha₂).const_mul _).mul
      by_cases hj : a.2 = 1
      · simpa [L, bandPowerSum, hj] using (bandSumLimits θ hθ).1
      · simpa [L, hj] using
          bandPowerSumLimit hθ (j := a.2) (by have := Finset.mem_antidiagonal.mp ha₁; omega)
    have hsum : (∑ a ∈ T, (-1 : ℝ) ^ a.1 * (θ ^ a.1 / a.1.factorial) * L a) =
        (-1 : ℝ) ^ (k - 1) * (θ ^ (k - 1) / (k - 1).factorial) * θ := by
      rw [Finset.sum_eq_single (k - 1, 1)]
      · simp [L]
      · intro a ha hne
        have h := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
        have hj : a.2 ≠ 1 := by
          intro he
          exact hne (Prod.ext (by omega) he)
        simp [L, hj]
      · intro ha
        exact False.elim (ha (Finset.mem_filter.mpr
          ⟨Finset.mem_antidiagonal.mpr (by omega), by omega⟩))
    have hsign : (-1 : ℝ) ^ (k + 1) * (-1) ^ (k - 1) = 1 := by
      rw [← pow_add, show k + 1 + (k - 1) = 2 * k by omega, pow_mul]
      norm_num
    have hlim : (-1 : ℝ) ^ (k + 1) *
        ((-1) ^ (k - 1) * (θ ^ (k - 1) / (k - 1).factorial) * θ) / k =
        θ ^ k / k.factorial := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [Nat.succ_sub_one] at hsign ⊢
      rw [← mul_assoc, ← mul_assoc, hsign, one_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field
    rw [hsum] at hs
    rw [← hlim]
    refine ((hs.const_mul ((-1 : ℝ) ^ (k + 1))).div_const (k : ℝ)).congr (fun N => ?_)
    rw [← bandNewton, mul_comm (k : ℝ), mul_div_cancel_right₀ _ (by exact_mod_cast hk)]

theorem bandCoefficientLimit : PoissonMomentsSpec.bandCoefficientLimitStatement := by
  classical
  intro θ hθ S k
  let d := k.sum (fun _ n => n)
  have hc (N : ℕ) : (shiftedBandPolynomial θ N S).coeff k =
      (bandEsymm θ N d : ℂ) * k.multinomial := by
    unfold shiftedBandPolynomial PoissonMomentsSpec.shiftedBandPolynomial
    rw [Finset.prod_one_add, MvPolynomial.coeff_sum]
    have ht (t : Finset Nat.Primes) :
        (∏ p ∈ t, MvPolynomial.C ((1 : ℂ) / p.val) * ∑ s : S, MvPolynomial.X s).coeff k =
        if t.card = d then (∏ p ∈ t, (1 : ℂ) / p.val) * k.multinomial else 0 := by
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_sum_X_pow_of_fintype]
      by_cases h : t.card = d <;> simp [d] at h ⊢ <;> simp [h, eq_comm]
    simp_rw [ht]
    rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
    simp only [bandEsymm, Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast, Finset.sum_mul]
  have hd : (∑ s : S, k s) = d :=
    (Finsupp.sum_of_support_subset k (Finset.subset_univ _) (fun _ n => n) (by simp)).symm
  have hm' := Nat.multinomial_spec Finset.univ k
  rw [hd, ← k.multinomial_eq_of_support_subset (Finset.subset_univ _)] at hm'
  have hm : (k.multinomial : ℂ) * (∏ s : S, ((k s).factorial : ℂ)) = (d.factorial : ℂ) := by
    exact_mod_cast (mul_comm _ _).trans hm'
  have hmulti : (k.multinomial : ℂ) ≠ 0 := by
    intro he
    rw [he, zero_mul] at hm
    exact (by exact_mod_cast Nat.factorial_ne_zero d : (d.factorial : ℂ) ≠ 0) hm.symm
  have he : (θ : ℂ) ^ d / (d.factorial : ℂ) * k.multinomial =
      ∏ s : S, (θ : ℂ) ^ k s / (k s).factorial := by
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hd, ← hm]
    have hn (i : ℕ) : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    field_simp [Finset.prod_ne_zero_iff.mpr (fun s _ => hn (k s)), hn]
  rw [← he]
  have h := ((Complex.continuous_ofReal.tendsto _).comp (bandEsymmLimit hθ d)).mul_const
    (k.multinomial : ℂ)
  push_cast at h
  exact h.congr (fun N => (hc N).symm)

-- Push the counts to a finite space before averaging their generating polynomials.
private def boundedCounts (θ : ℝ) (N : ℕ) (S : Finset ℚ) (R : PrimeResidues) :
    S → Fin ((bandPrimes θ N).card + 1) :=
  fun s => ⟨modelPoissonPrimeCount θ N s.val R, Nat.lt_succ_of_le (by
    change (∑ p ∈ bandPrimes θ N,
      if (p.val : ℤ) ∣ ScaleReadingsSpec.primitiveArgument s.val (R p).val then 1 else 0) ≤ _
    calc
      _ ≤ ∑ _p ∈ bandPrimes θ N, (1 : ℕ) :=
        Finset.sum_le_sum fun p _ => by split <;> omega
      _ = _ := by simp)⟩

private theorem measurable_boundedCounts (θ : ℝ) (N : ℕ) (S : Finset ℚ) :
    Measurable (boundedCounts θ N S) := by
  classical
  let B := bandPrimes θ N
  let G (r : (p : B) → ZMod p.val.val) (s : S) : Fin (B.card + 1) :=
    ⟨∑ p : B, if (p.val.val : ℤ) ∣ ScaleReadingsSpec.primitiveArgument s.val (r p).val then 1 else 0,
      Nat.lt_succ_of_le (calc
        _ ≤ ∑ _p : B, (1 : ℕ) := Finset.sum_le_sum fun p _ => by split <;> omega
        _ = _ := by simp)⟩
  have hG : Measurable G := .of_discrete
  have hm : Measurable (fun (R : PrimeResidues) (p : B) => R p.val) :=
    Measurable.of_eval (fun p => measurable_pi_apply p.val)
  convert hG.comp hm using 1
  ext R s
  exact (Finset.sum_coe_sort B _).symm

private theorem coeff_binomial_product {ι : Type*} [Fintype ι] (n : ι → ℕ) (k : ι →₀ ℕ) :
    (∏ s : ι, (1 + MvPolynomial.X s : MvPolynomial ι ℂ) ^ n s).coeff k =
    ∏ s : ι, ((n s).choose (k s) : ℂ) := by
  classical
  let T := Fintype.piFinset (fun s => Finset.range (n s + 1))
  have hbin (s : ι) :
      (1 + MvPolynomial.X s : MvPolynomial ι ℂ) ^ n s =
        ∑ j ∈ Finset.range (n s + 1),
          MvPolynomial.C ((n s).choose j : ℂ) * MvPolynomial.X s ^ j := by
    rw [add_comm, add_pow]
    simp [mul_comm]
  simp_rw [hbin]
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  have heval (x : ι → ℕ) :
      (∏ s : ι, MvPolynomial.C ((n s).choose (x s) : ℂ) * MvPolynomial.X s ^ x s).coeff k =
        if x = (k : ι → ℕ) then ∏ s : ι, ((n s).choose (k s) : ℂ) else 0 := by
    rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_prod_X_pow]
    have hh : k = Finsupp.indicator Finset.univ (fun i _ => x i) ↔ x = (k : ι → ℕ) := by
      rw [Finsupp.ext_iff, funext_iff]
      simp [eq_comm]
    by_cases he : x = (k : ι → ℕ)
    · rw [ite_eq_left (hh.mpr he), ite_eq_left he, mul_one]
      exact congrArg (fun y : ι → ℕ => ∏ s, ((n s).choose (y s) : ℂ)) he
    · have hn := mt hh.mp he
      rw [ite_eq_right hn, ite_eq_right he, mul_zero]
  simp_rw [heval]
  rw [Finset.sum_eq_single (k : ι → ℕ)]
  · simp
  · intro x _ hx
    simp [hx]
  · intro hk
    have h : ∃ s, n s < k s := by
      change (k : ι → ℕ) ∉ Fintype.piFinset (fun s => Finset.range (n s + 1)) at hk
      simp only [Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff] at hk
      push Not at hk
      exact hk
    obtain ⟨s, hs⟩ := h
    simp only [ite_true]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Nat.choose_eq_zero_of_lt hs])

private theorem factorial_expectation_from_pgf {θ : ℝ} {N : ℕ} {S : Finset ℚ}
    (hN : ∀ z : S → ℂ,
      (∫ R, ∏ s : S, z s ^ modelPoissonPrimeCount θ N s.val R
          ∂independentPrimeResidues.toMeasure) =
        ∏ p ∈ bandPrimes θ N, (1 + (∑ s : S, (z s - 1)) / p.val))
    (k : S →₀ ℕ) :
    (↑(∫ R, ∏ s : S, ((modelPoissonPrimeCount θ N s.val R).descFactorial (k s) : ℝ)
      ∂independentPrimeResidues.toMeasure) : ℂ) =
      (∏ s : S, ((k s).factorial : ℂ)) * (shiftedBandPolynomial θ N S).coeff k := by
  classical
  let B := bandPrimes θ N
  let M := S → Fin (B.card + 1)
  let μ := independentPrimeResidues.toMeasure
  let X := boundedCounts θ N S
  let ν := μ.map X
  have hX : Measurable X := measurable_boundedCounts θ N S
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have expect (f : M → ℂ) :
      ∫ R, f (X R) ∂μ = ∑ x : M, ν.real {x} • f x := by
    rw [← integral_map hX.aemeasurable (Measurable.of_discrete : Measurable f).aestronglyMeasurable]
    exact integral_fintype Integrable.of_finite
  let P (x : M) : MvPolynomial S ℂ := ∏ s : S, (1 + MvPolynomial.X s) ^ (x s).val
  have heq : (∑ x : M, MvPolynomial.C (ν.real {x} : ℂ) * P x) =
      shiftedBandPolynomial θ N S := by
    apply MvPolynomial.funext
    intro w
    have h := hN (fun s => 1 + w s)
    have he := expect (fun x => ∏ s : S, (1 + w s) ^ (x s).val)
    change (∫ R, ∏ s : S, (1 + w s) ^ (modelPoissonPrimeCount θ N s.val R) ∂μ) = _ at he
    rw [he] at h
    simpa [P, shiftedBandPolynomial, PoissonMomentsSpec.shiftedBandPolynomial,
      Complex.real_smul, div_eq_mul_inv, mul_left_comm, mul_comm] using h
  have hc := congrArg (fun f : MvPolynomial S ℂ => f.coeff k) heq
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, P, coeff_binomial_product] at hc
  rw [← hc, ← integral_complex_ofReal]
  have he := expect (fun x => ∏ s : S, ((x s).val.descFactorial (k s) : ℂ))
  change (∫ R, ∏ s : S, ((modelPoissonPrimeCount θ N s.val R).descFactorial (k s) : ℂ)
    ∂μ) = _ at he
  push_cast
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Finset.prod_mul_distrib,
    Complex.real_smul]
  ring

theorem bandFactorialMoments : PoissonMomentsSpec.bandFactorialMomentsStatement := by
  classical
  intro θ hθ S k
  let j : S →₀ ℕ := Finsupp.ofSupportFinite k (Set.toFinite _)
  have hj : ∀ s, j s = k s := fun _ => rfl
  have hc := (bandCoefficientLimit θ hθ S j).const_mul (∏ s : S, ((k s).factorial : ℂ))
  have hprod : (∏ s : S, ((k s).factorial : ℂ)) *
      (∏ s : S, (θ : ℂ) ^ j s / (j s).factorial) = ∏ s : S, (θ : ℂ) ^ k s := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro s _
    rw [hj]
    have hn : ((k s).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k s)
    field
  rw [hprod] at hc
  have hreal := (Complex.continuous_re.tendsto _).comp hc
  have ht : (∏ s : S, (θ : ℂ) ^ k s).re = ∏ s : S, θ ^ k s := by
    have he : (∏ s : S, (θ : ℂ) ^ k s) = ((∏ s : S, θ ^ k s : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.ofReal_re]
  rw [ht] at hreal
  refine hreal.congr' ?_
  filter_upwards [bandPgf θ hθ S] with N hN
  change ((∏ s : S, ((k s).factorial : ℂ)) *
    (shiftedBandPolynomial θ N S).coeff j).re = _
  rw [← show (∏ s : S, ((j s).factorial : ℂ)) = ∏ s : S, ((k s).factorial : ℂ) by simp [hj],
    ← factorial_expectation_from_pgf hN j]
  simp [hj]

private theorem poisson_factorial (r : ℝ≥0) (k : ℕ) :
    Integrable (fun n : ℕ => (n.descFactorial k : ℝ)) (poissonMeasure r) ∧
      (∫ n : ℕ, (n.descFactorial k : ℝ) ∂poissonMeasure r) = (r : ℝ) ^ k := by
  let f (n : ℕ) := Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial * (n.descFactorial k : ℝ)
  have hshift (n : ℕ) :
      f (n + k) = (r : ℝ) ^ k * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial) := by
    have hfac : (n.factorial : ℝ) * ((n + k).descFactorial k : ℝ) = ((n + k).factorial : ℝ) := by
      exact_mod_cast (by simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left k n) :
        n.factorial * (n + k).descFactorial k = (n + k).factorial)
    dsimp only [f]
    rw [pow_add, ← hfac]
    have hn (m : ℕ) : (m.factorial : ℝ) ≠ 0 := by positivity
    have hd : ((n + k).descFactorial k : ℝ) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hfac
      exact hn _ hfac.symm
    field
  have hs := (hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ k)
  have hh : HasSum (fun n => f (n + k)) ((r : ℝ) ^ k) := by
    simpa only [hshift, mul_one] using hs
  have hfs : Summable f := (summable_nat_add_iff k).mp hh.summable
  refine ⟨integrable_poissonMeasure_iff.mpr ?_, ?_⟩
  · simp_rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact hfs
  · rw [integral_poissonMeasure]
    change ∑' n, f n = _
    rw [← hfs.sum_add_tsum_nat_add k, hh.tsum_eq]
    have hz : ∑ n ∈ Finset.range k, f n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp [f, Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn)]
    simp [hz]

private theorem integral_power_expansion {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ι → ℕ) (k : ι → ℕ)
    (h : ∀ j : (s : ι) → Fin (k s + 1), Integrable
      (fun x => ∏ s : ι, ((X x s).descFactorial (j s).val : ℝ)) μ) :
    (∫ x, ∏ s : ι, (X x s : ℝ) ^ k s ∂μ) =
      ∑ j : (s : ι) → Fin (k s + 1), (∏ s : ι, (Nat.stirlingSecond (k s) (j s).val : ℝ)) *
        ∫ x, ∏ s : ι, ((X x s).descFactorial (j s).val : ℝ) ∂μ := by
  classical
  have hpow (x : Ω) (s : ι) : (X x s : ℝ) ^ k s =
      ∑ j : Fin (k s + 1), (Nat.stirlingSecond (k s) j.val : ℝ) *
        ((X x s).descFactorial j.val : ℝ) := by
    rw [Finset.sum_fin_eq_sum_range]
    have hex : (X x s : ℝ) ^ k s = ∑ j ∈ Finset.range (k s + 1),
        (Nat.stirlingSecond (k s) j : ℝ) * ((X x s).descFactorial j : ℝ) := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (X x s) (k s)
    rw [hex]
    apply Finset.sum_congr rfl
    intro j hj
    rw [dite_eq_left (Finset.mem_range.mp hj)]
  simp_rw [hpow, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [integral_finsetSum Finset.univ (fun j _ => (h j).const_mul _)]
  simp only [integral_const_mul]

theorem bandOrdinaryMoments : PoissonMomentsSpec.bandOrdinaryMomentsStatement := by
  intro θ hθ S k
  classical
  let r : ℝ≥0 := ⟨θ, hθ.le⟩
  let μ := independentPrimeResidues.toMeasure
  let ν := Measure.pi (fun _ : S => poissonMeasure r)
  have hmodel (N : ℕ) : ∀ j : (s : S) → Fin (k s + 1), Integrable (fun R =>
      ∏ s : S, ((modelPoissonPrimeCount θ N s.val R).descFactorial (j s).val : ℝ)) μ := by
    intro j
    let f (x : S → Fin ((bandPrimes θ N).card + 1)) :=
      ∏ s : S, ((x s).val.descFactorial (j s).val : ℝ)
    let X := boundedCounts θ N S
    have hX := (measurable_boundedCounts θ N S).aemeasurable (μ := μ)
    let : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
    exact (integrable_map_measure (Measurable.of_discrete : Measurable f).aestronglyMeasurable
      hX).mp Integrable.of_finite
  have hpoisson (j : (s : S) → Fin (k s + 1)) : Integrable
      (fun x : S → ℕ => ∏ s : S, ((x s).descFactorial (j s).val : ℝ)) ν :=
    Integrable.fintype_prod (fun s => (poisson_factorial r (j s).val).1)
  have htarget (j : (s : S) → Fin (k s + 1)) :
      (∫ x : S → ℕ, ∏ s : S, ((x s).descFactorial (j s).val : ℝ) ∂ν) =
        ∏ s : S, θ ^ (j s).val := by
    change (∫ x : S → ℕ, ∏ s : S, ((x s).descFactorial (j s).val : ℝ)
      ∂Measure.pi (fun _ : S => poissonMeasure r)) = _
    rw [integral_fintype_prod_eq_prod (fun (s : S) (n : ℕ) => (n.descFactorial (j s).val : ℝ))]
    apply Finset.prod_congr rfl
    intro s _
    exact (poisson_factorial r (j s).val).2
  have hlimit (j : (s : S) → Fin (k s + 1)) :=
    bandFactorialMoments θ hθ S (fun s => (j s).val)
  have h := tendsto_finsetSum Finset.univ (fun j _ =>
    (hlimit j).const_mul (∏ s : S, (Nat.stirlingSecond (k s) (j s).val : ℝ)))
  have htarget' : (∑ j : (s : S) → Fin (k s + 1),
      (∏ s : S, (Nat.stirlingSecond (k s) (j s).val : ℝ)) * (∏ s : S, θ ^ (j s).val)) =
      ∫ x : S → ℕ, ∏ s : S, (x s : ℝ) ^ k s ∂ν := by
    rw [show (∫ x : S → ℕ, ∏ s : S, (x s : ℝ) ^ k s ∂ν) = _ from
      integral_power_expansion ν id k hpoisson]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun y : ℝ => _ * y) (htarget j).symm
  rw [htarget'] at h
  exact h.congr (fun N => (integral_power_expansion μ
    (fun R (s : S) => modelPoissonPrimeCount θ N s.val R) k (hmodel N)).symm)

end
end ArithmeticShiftLaws.PoissonMoments
