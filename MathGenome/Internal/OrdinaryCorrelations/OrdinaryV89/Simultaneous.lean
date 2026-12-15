import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Simultaneous
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LongRemainder
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelGowers
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RoughDensity
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ScalarDistance
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dual
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimePowers
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LongRemainder
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ModelGowers
namespace OrdinaryV89.Simultaneous

open Filter MeasureTheory Set LocalUniformity
open scoped BigOperators

open private card_div_length_le_two from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dual
open private gowers_measurable gowers_nonneg gowers_le_one gowers_mul
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse
open private correlation_integrable positive_polynomials from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimePowers

universe u v

private theorem coefficientSize (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
      ‖ModelSpec.coefficient f X a‖ ≤ 1 + ε := by
  filter_upwards [RoughDensity.coefficient_size ε hε] with X hX
  intro f a hf hm ha
  exact hX f a hf ((OrdinaryV89.multiplicative_dichotomy f).mp hm) ha

private theorem remainderBound (f : ArithmeticSequence) (X : ℝ) (a : ModelPair)
    (hf : OneBounded f) (hc : ‖ModelSpec.coefficient f X a‖ ≤ 2) :
    ∀ n : ℤ, ‖zeroExtend (ModelSpec.remainder f X a) n‖ ≤ 3 := by
  intro n
  by_cases hn : 0 < n
  · rw [OrdinaryV89.zeroExtend_positive _ _ hn]
    have hn' := Int.pos_iff_toNat_pos.mp hn
    have hg := (ModelDefs.model_one_bounded f X a hf).1 n.toNat hn'
    calc
      _ ≤ ‖f n.toNat‖ + ‖ModelSpec.coefficient f X a‖ * ‖ModelSpec.model f X a n.toNat‖ := by
        simpa only [ModelSpec.remainder, norm_mul] using
          norm_sub_le (f n.toNat) (ModelSpec.coefficient f X a * ModelSpec.model f X a n.toNat)
      _ ≤ 1 + 2 * 1 :=
        add_le_add (hf n.toNat hn') (mul_le_mul hc hg (norm_nonneg _) (by norm_num))
      _ = 3 := by norm_num
  · simp [LocalUniformity.zeroExtend, hn]

private theorem fixedTestBounds {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable B F) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ g : M.AdaptedPolynomial,
      ControlledSpec.HasTestBounds.{u,v} k d R R (AtomSpec.nilsequence F g) := by
  classical
  choose q hq using Basis.rationalBrackets B
  let height (ijk : Fin d × Fin d × Fin d) : ℕ :=
    rationalHeight (q ijk.1 ijk.2.1 ijk.2.2)
  let R : ℝ := max 1 (max (Finset.univ.sup height : ℕ) (B.lipschitzNorm F))
  refine ⟨R, le_max_left _ _, fun g => ⟨N, k, le_rfl, M, d, B, F, le_rfl, ?_,
    (le_max_right _ _).trans (le_max_right _ _), hF.2.1, hF.2.2, g, rfl⟩⟩
  intro i j l
  refine ⟨q i j l, hq i j l, ?_⟩
  have hh : height (i, j, l) ≤ Finset.univ.sup height :=
    Finset.le_sup (f := height) (Finset.mem_univ (i, j, l))
  exact (show (rationalHeight (q i j l) : ℝ) ≤ (Finset.univ.sup height : ℕ) by
    exact_mod_cast hh).trans ((le_max_left _ _).trans (le_max_right _ _))

private theorem gowersIntegrable (j : ℕ) (hj : 0 < j) (X H : ℝ)
    (b : ArithmeticSequence) (hb : ∀ n : ℤ, ‖zeroExtend b n‖ ≤ 3) :
    IntegrableOn (fun x => CubeSpec.intervalGowers j ⟨x, H⟩ (zeroExtend b)) (Icc X (2 * X)) := by
  let a : IntegerSequence := fun n => (↑(1 / 3 : ℝ) : ℂ) * zeroExtend b n
  have ha (n : ℤ) : ‖a n‖ ≤ 1 := by
    simpa [a, norm_mul] using
      (mul_le_mul_of_nonneg_left (hb n) (by norm_num : (0 : ℝ) ≤ 1 / 3))
  have heq (x : ℝ) :
      CubeSpec.intervalGowers j ⟨x, H⟩ a =
        (1 / 3 : ℝ) * CubeSpec.intervalGowers j ⟨x, H⟩ (zeroExtend b) :=
    gowers_mul j hj _ _ (by norm_num)
  apply IntegrableOn.of_bound (C := 3) measure_Icc_lt_top
    (gowers_measurable j H (zeroExtend b)).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (gowers_nonneg j hj _ _)]
  have h := gowers_le_one j hj ⟨x, H⟩ a ha
  rw [heq] at h
  linarith

private theorem correlationBound {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    {ζ Q : ℝ} (hζ : 0 ≤ ζ)
    (hdual : ∀ g : M.AdaptedPolynomial,
      DualSpec.RealLengthEstimate (max 2 (k + 1)) ζ Q (AtomSpec.nilsequence F g))
    (b : ArithmeticSequence) (hb : ∀ n : ℤ, ‖zeroExtend b n‖ ≤ 3)
    (x H : ℝ) (hH : 2 ≤ H) :
    AtomSpec.localCorrelation F b x H / H ≤
      6 * ζ + Q * CubeSpec.intervalGowers (max 2 (k + 1)) ⟨x, H⟩ (zeroExtend b) := by
  let I : ShortInterval := ⟨x, H⟩
  have hHpos : 0 < H := by linarith
  have hsum : (∑ n ∈ I.integers, ‖zeroExtend b n‖) / H ≤ 6 := by
    calc
      _ ≤ (∑ _n ∈ I.integers, (3 : ℝ)) / H :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun n _ => hb n)) hHpos.le
      _ = 3 * ((I.integers.card : ℝ) / H) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 3 * 2 := mul_le_mul_of_nonneg_left (card_div_length_le_two I hH) (by norm_num)
      _ = 6 := by norm_num
  apply (div_le_iff₀ hHpos).mpr
  unfold AtomSpec.localCorrelation
  let := positive_polynomials B
  apply ciSup_le
  intro g
  apply (div_le_iff₀ hHpos).mp
  have h := hdual g I (zeroExtend b) hH
  simp only [ShortInterval.average, Complex.ofReal_one, one_mul, norm_div, Complex.norm_real,
    show I.length = H from rfl, Real.norm_of_nonneg hHpos.le] at h
  exact h.trans (add_le_add
    ((mul_le_mul_of_nonneg_left hsum hζ).trans_eq (mul_comm ζ 6)) le_rfl)

theorem localCorrelations_conditional
    (hmean : ModelGowersSpec.meanGowersStatement) :
    SimultaneousSpec.localCorrelationsStatement.{u,v} := by
  intro N k d M B F hF ε hε
  let ζ := min (ε / 24) (1 / 2)
  have hζ : 0 < ζ := lt_min (by positivity) (by norm_num)
  have hζ₁ : ζ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨R, hR, htest⟩ := fixedTestBounds B F hF
  obtain ⟨_, _, hquant⟩ := Dual.quantitative.{u,v} k
  obtain ⟨Q, hQ, _, hdual⟩ := hquant d R ζ (Nat.cast_nonneg _) hR hζ hζ₁
  let j := max 2 (k + 1)
  have hj : 2 ≤ j := le_max_left _ _
  obtain ⟨X₀, H₀, hsmall⟩ := hmean j hj (ε / (2 * Q)) (by positivity)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (coefficientSize 1 one_pos)
  refine ⟨max X₀ S, max H₀ 2, ?_⟩
  intro X H f a hX hH hadm hf hm ha
  let b := ModelSpec.remainder f X a
  have hb := remainderBound f X a hf (by
    simpa only [one_add_one_eq_two] using hS X ((le_max_right _ _).trans hX) f a hf hm ha)
  have hG := hsmall X H f a ((le_max_left _ _).trans hX) ((le_max_left _ _).trans hH)
    hadm hf hm ha
  have hXpos := hadm.1.trans_le hadm.2
  let μ := volume.restrict (Icc X (2 * X))
  let U (x : ℝ) := CubeSpec.intervalGowers j ⟨x, H⟩ (zeroExtend b)
  have hU : Integrable U μ := gowersIntegrable j (by omega) X H b hb
  have hP : Integrable (fun x => AtomSpec.localCorrelation F b x H) μ :=
    correlation_integrable B F hF b hadm.1 hadm.2
  have hvol : μ.real univ = X := by
    dsimp [μ, Measure.real]
    rw [Measure.restrict_apply_univ]
    change volume.real (Icc X (2 * X)) = X
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hcmp := integral_mono (hP.div_const H) ((integrable_const (6 * ζ)).add (hU.const_mul Q))
    (fun x => correlationBound B F hζ.le (fun g => (hdual _ (htest g)).1)
      b hb x H ((le_max_right _ _).trans hH))
  change (∫ x, AtomSpec.localCorrelation F b x H / H ∂μ) ≤
    (∫ x, 6 * ζ + Q * U x ∂μ) at hcmp
  rw [integral_div, integral_add (integrable_const _) (hU.const_mul Q),
    integral_const_mul Q U, integral_const, hvol, smul_eq_mul] at hcmp
  have hnorm : 0 ≤ AtomSpec.localUniformity F b X H :=
    integral_nonneg (fun _ => Real.iSup_nonneg (fun _ => norm_nonneg _))
  change |AtomSpec.localUniformity F b X H / (X * H)| < ε
  rw [abs_of_nonneg (div_nonneg hnorm (mul_pos hXpos hadm.1).le)]
  calc
    _ = (∫ x, AtomSpec.localCorrelation F b x H ∂μ) / H / X := by
      unfold AtomSpec.localUniformity
      change (∫ x, AtomSpec.localCorrelation F b x H ∂μ) / (X * H) = _
      ring
    _ ≤ 6 * ζ + Q * ((∫ x, U x ∂μ) / X) := (div_le_iff₀ hXpos).2 (by
      convert hcmp using 1
      field_simp)
    _ < ε := by
      have hζε : ζ ≤ ε / 24 := min_le_left _ _
      change |(∫ x, U x ∂μ) / X| < ε / (2 * Q) at hG
      have h := mul_lt_mul_of_pos_left ((le_abs_self _).trans_lt hG) hQ
      rw [show Q * (ε / (2 * Q)) = ε / 2 by field_simp] at h
      linarith

theorem simultaneousApproximation_conditional
    (hlong : LongRemainderSpec.remainderLongSumsStatement)
    (hmean : ModelGowersSpec.meanGowersStatement) :
    SimultaneousSpec.simultaneousApproximationStatement := by
  refine ⟨coefficientSize, hmean, hlong, ?_⟩
  intro δ hδ
  obtain ⟨K, hK, hbound⟩ := ScalarDistance.distanceBoundOfCoefficient δ hδ
  refine ⟨K, hK, ?_⟩
  filter_upwards [hbound] with X hX
  intro f a hf hm ha hc
  exact hX f a hf ((OrdinaryV89.multiplicative_dichotomy f).mp hm) ha hc

end OrdinaryV89.Simultaneous

universe v8_closure_1f19ed7166cf7a08_u0 v8_closure_1f19ed7166cf7a08_u1
theorem _root_.«OrdinaryV89».«Simultaneous».«localCorrelations» : _root_.«OrdinaryV89».«SimultaneousSpec».«localCorrelationsStatement».{v8_closure_1f19ed7166cf7a08_u0, v8_closure_1f19ed7166cf7a08_u1} :=
  @_root_.«OrdinaryV89».«Simultaneous».«localCorrelations_conditional».{v8_closure_1f19ed7166cf7a08_u0, v8_closure_1f19ed7166cf7a08_u1} (@_root_.«OrdinaryV89».«ModelGowers».«meanGowers»)
theorem _root_.«OrdinaryV89».«Simultaneous».«simultaneousApproximation» : _root_.«OrdinaryV89».«SimultaneousSpec».«simultaneousApproximationStatement» :=
  @_root_.«OrdinaryV89».«Simultaneous».«simultaneousApproximation_conditional» (@_root_.«OrdinaryV89».«LongRemainder».«remainderLongSums») (@_root_.«OrdinaryV89».«ModelGowers».«meanGowers»)
