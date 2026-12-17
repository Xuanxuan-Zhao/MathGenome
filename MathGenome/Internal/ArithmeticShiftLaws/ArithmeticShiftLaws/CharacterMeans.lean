import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterMeans
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ConvolutionRules
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Fourier

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws.CharacterMeans

open ShiftLimits.FiniteFourierSpec

noncomputable section

abbrev oneSiteLaw := @CharacterMeansSpec.oneSiteLaw
abbrev characterValue := @CharacterMeansSpec.characterValue
abbrev divisorMean := @CharacterMeansSpec.divisorMean

private theorem integral_uniformPrefix (N : ℕ) (hN : 0 < N) (f : ℕ → ℂ) :
    (∫ n, f n ∂(uniformPrefix N hN : Measure ℕ)) = prefixAverage N f := by
  let s := Finset.Icc 1 N
  have hs : (s : Set ℕ) = Set.Icc 1 N := by simp [s]
  have hcard : s.card = N := by simp [s]
  have hf : IntegrableOn f (s : Set ℕ) Measure.count := by
    refine Measure.integrableOn_of_bounded (by simp)
      (measurable_of_countable f).aestronglyMeasurable (M := ∑ i ∈ s, ‖f i‖) ?_
    rw [ae_restrict_iff' s.measurableSet]
    exact Eventually.of_forall fun i hi =>
      Finset.single_le_sum (fun j _ => norm_nonneg (f j)) hi
  change (∫ n, f n ∂ProbabilityTheory.uniformOn (Set.Icc 1 N)) = _
  rw [← hs, ProbabilityTheory.uniformOn, ProbabilityTheory.cond, integral_smul_measure,
    setIntegral_finset s hf, Measure.count_apply_finset, hcard]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, CoreSpec.prefixAverage, div_eq_inv_mul, s]

private theorem sum_divisor_sums (N : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d =
      ∑ d ∈ Finset.Icc 1 N, f d * (N / d : ℕ) := by
  have hdiv (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      n.divisors = (Finset.Icc 1 N).filter (· ∣ n) := by
    obtain ⟨hn₁, hnN⟩ := Finset.mem_Icc.mp hn
    ext d
    constructor
    · intro hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, ?_⟩,
        Nat.dvd_of_mem_divisors hd⟩
      exact (Nat.le_of_dvd (Nat.succ_le_iff.mp hn₁) (Nat.dvd_of_mem_divisors hd)).trans hnN
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, by omega⟩
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ n then f d else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hdiv n hn, Finset.sum_filter]
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, if d ∣ n then f d else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hmultiples :
          (Finset.Icc 1 N).filter (d ∣ ·) =
            (Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        omega
      rw [hmultiples, Nat.card_multiples', mul_comm]

private theorem sum_moebius_convolution (N : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, f n) =
      ∑ d ∈ Finset.Icc 1 N, dirichletConvolution moebius f d * (N / d : ℕ) := by
  rw [← sum_divisor_sums]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [← constantOne_convolution_apply _ n hn',
    ← dirichletConvolution_assoc constantOne moebius f n hn']
  exact ((dirichletConvolution_congr moebius_inverse.2
    (fun _ _ => rfl) n hn').trans ((pointMass_one_unit f).1 n hn')).symm

theorem moment_eq_divisorMean : CharacterMeansSpec.moment_eq_divisorMean := by
  intro m g u N hN
  let sample : ℕ → Fin m → Circle := fun n i => g i n
  have hm : Measurable sample := measurable_of_countable _
  change (∫ x, monomial u x ∂((uniformPrefix N hN).map sample : Measure (Fin m → Circle))) = _
  rw [ProbabilityMeasure.toMeasure_map _,
    integral_map hm.aemeasurable (monomial u).continuous.aestronglyMeasurable]
  change (∫ n, characterValue g u n ∂(uniformPrefix N hN : Measure ℕ)) = _
  rw [integral_uniformPrefix]
  change (∑ n ∈ Finset.Icc 1 N, characterValue g u n) / (N : ℂ) =
    (∑ d ∈ Finset.Icc 1 N, dirichletConvolution moebius (characterValue g u) d * (N / d : ℕ)) /
      (N : ℂ)
  rw [sum_moebius_convolution]

private theorem characterValue_completelyMultiplicative {m : ℕ} (g : Fin m → Phase)
    (u : Fin m → ℤ) (hg : ∀ i, IsCompletelyMultiplicative (g i)) :
    IsCompletelyMultiplicative (characterValue g u) := by
  change _ ∧ _
  constructor
  · simp [CharacterMeansSpec.characterValue, monomial, ShiftLimits.MomentsSpec.circleMonomial,
      fun i => (hg i).1]
  · intro a b ha hb
    change (∏ i, (g i (a * b) : ℂ) ^ u i) =
      (∏ i, (g i a : ℂ) ^ u i) * ∏ i, (g i b : ℂ) ^ u i
    simp only [fun i => (hg i).2 a b ha hb, Circle.coe_mul, mul_zpow, Finset.prod_mul_distrib]

private theorem completelyMultiplicative_pow (f : ℕ → ℂ) (hf : IsCompletelyMultiplicative f)
    {p : ℕ} (hp : 0 < p) (k : ℕ) : f (p ^ k) = f p ^ k := by
  induction k with
  | zero => simpa using hf.1
  | succ k ih =>
    rw [pow_succ p, hf.2 _ _ (pow_pos hp _) hp, ih, pow_succ]

private theorem moebius_convolution_prime_pow (f : ℕ → ℂ)
    (hf : IsCompletelyMultiplicative f) {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    dirichletConvolution moebius f (p ^ k) = f p ^ k - f p ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  change (∑ d ∈ (p ^ (j + 1)).divisors, moebius d * f (p ^ (j + 1) / d)) = _
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : (∑ x ∈ Finset.range j, moebius (p ^ (x + 1 + 1)) *
      f (p ^ (j + 1) / p ^ (x + 1 + 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [moebius_prime_coeff p hp]
    simp
  rw [hzero, zero_add]
  have hdiv : p ^ (j + 1) / p = p ^ j := by
    rw [pow_succ', Nat.mul_div_cancel_left _ hp.pos]
  have h₀ : moebius 1 = 1 := by simpa using moebius_prime_coeff p hp 0
  have h₁ : moebius p = -1 := by simpa using moebius_prime_coeff p hp 1
  simp [h₀, h₁, hdiv, completelyMultiplicative_pow f hf hp.pos, sub_eq_add_neg, add_comm]

theorem convolution_eq_primeProduct : CharacterMeansSpec.convolution_eq_primeProduct := by
  intro m g u hg d hd
  let f := characterValue g u
  have hf := characterValue_completelyMultiplicative g u hg
  have hc := dirichletConvolution_isMultiplicative moebius_isMultiplicative
    (f := moebius) (g := f) ⟨hf.1, fun a b ha hb _ => hf.2 a b ha hb⟩
  let b := dirichletConvolution moebius f
  have hb := (toArithmeticFunction_isMultiplicative b).2 hc
  change b d = _
  rw [← toArithmeticFunction_apply b hd, hb.multiplicative_factorization _ hd.ne']
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hexp : 0 < d.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  change toArithmeticFunction b (p ^ d.factorization p) = _
  rw [toArithmeticFunction_apply b (pow_pos hprime.pos _)]
  exact moebius_convolution_prime_pow f hf hprime hexp

theorem weakConverges_iff_divisorMeans :
    CharacterMeansSpec.weakConverges_iff_divisorMeans := by
  intro m g N hN ν
  rw [Fourier.finiteLawWeakConvergesIffMoments atTop _ ν]
  simp only [fun j u => moment_eq_divisorMean (g j) u (N j) (hN.1 j)]

theorem law_eq_of_common_divisorLimits :
    CharacterMeansSpec.law_eq_of_common_divisorLimits := by
  intro m g g' N N' hN hN' ν ν' a h h' ha ha'
  apply (Fourier.finiteLawEqIffMoments ν ν').mpr
  intro u
  exact (tendsto_nhds_unique
    ((weakConverges_iff_divisorMeans g N hN ν).mp h u) (ha u)).trans
    (tendsto_nhds_unique (ha' u)
      ((weakConverges_iff_divisorMeans g' N' hN' ν').mp h' u))

end

end ArithmeticShiftLaws.CharacterMeans
