import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.ModelError
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeIntervals
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Simultaneous
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.ModelError

open LocalUniformity
open LocalUniformity.CubeSpec (intervalGowers)
open ModelErrorSpec (TieRule IsTieRule integerMean)

open private remainderBound
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Simultaneous
open private gowers_nonneg gowers_le_one gowers_mul
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse

noncomputable section

def delta : ModelErrorSpec.deltaType := ModelErrorSpec.delta

private theorem phase_coprimeMultiplicative (f : Phase) :
    CoprimeMultiplicative f.toArithmeticSequence := by
  intro a b ha hb _
  exact (Phase.arithmeticSequence_properties f).1.2 a b ha hb

theorem tieRule_exists : ModelErrorSpec.tieRuleExists := by
  obtain ⟨select, hselect⟩ := Model.choice_rule
  exact ⟨fun f X ↦ select f.toArithmeticSequence X, fun f X hX ↦
    hselect f.toArithmeticSequence X (Phase.arithmeticSequence_properties f).2.1
      (phase_coprimeMultiplicative f) hX⟩

private theorem scale_zeroExtend (t : ℝ) (b : ArithmeticSequence) (n : ℤ) :
    zeroExtend (fun k ↦ (t : ℂ) * b k) n = (t : ℂ) * zeroExtend b n := by
  by_cases hn : 0 < n <;> simp [zeroExtend, hn]

private theorem scale_word (s m : ℕ) (hs : 0 < s) (b : ArithmeticSequence)
    (u : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    OrdinaryV89.A s m (fun k ↦ (t : ℂ) * b k) u = t * OrdinaryV89.A s m b u := by
  simp only [OrdinaryV89.A, OrdinaryV89.blockGowers, scale_zeroExtend]
  exact gowers_mul s hs _ _ ht

private theorem scaled_oneBounded (b : ArithmeticSequence)
    (hb : ∀ n : ℤ, ‖zeroExtend b n‖ ≤ 3) :
    OneBounded (fun n ↦ ((1 / 3 : ℝ) : ℂ) * b n) := by
  intro n hn
  have h := hb (n : ℤ)
  change ‖OrdinaryV89.zeroExtend b (n : ℤ)‖ ≤ 3 at h
  rw [OrdinaryV89.zeroExtend_positive _ _ (by exact_mod_cast hn)] at h
  simp only [Int.toNat_natCast] at h
  calc
    _ = (1 / 3 : ℝ) * ‖b n‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    _ ≤ 1 := by linarith

private theorem integerIntegral_of_bound (s m : ℕ) (hs : 2 ≤ s) (hm : 0 < m)
    (b : ArithmeticSequence) (hb : ∀ n : ℤ, ‖zeroExtend b n‖ ≤ 3)
    (X : ℕ) (hX : 0 < X) :
    (∫ x in (X : ℝ)..(2 * (X : ℝ)), intervalGowers s ⟨x, m⟩ (zeroExtend b)) =
      ∑ u ∈ Finset.Ioc X (2 * X), OrdinaryV89.A s m b u := by
  have h := OrdinaryV89.CubeIntervals.integerIntegral s m _ hs hm (scaled_oneBounded b hb) X hX
  have hscale (x : ℝ) :
      intervalGowers s ⟨x, m⟩ (zeroExtend (fun k ↦ ((1 / 3 : ℝ) : ℂ) * b k)) =
        (1 / 3 : ℝ) * intervalGowers s ⟨x, m⟩ (zeroExtend b) := by
    have he : zeroExtend (fun k ↦ ((1 / 3 : ℝ) : ℂ) * b k) =
        fun n ↦ ((1 / 3 : ℝ) : ℂ) * zeroExtend b n :=
      funext (scale_zeroExtend (1 / 3) b)
    rw [he]
    exact gowers_mul s (by omega) _ _ (by norm_num)
  simp only [hscale, scale_word s m (by omega : 0 < s) b _ (by norm_num : (0 : ℝ) ≤ 1 / 3),
    intervalIntegral.integral_const_mul, ← Finset.mul_sum] at h
  exact mul_left_cancel₀ (by norm_num : (1 / 3 : ℝ) ≠ 0) h

private theorem mean_eq_integral (select : TieRule) (s m X : ℕ) (hs : 2 ≤ s)
    (hm : 0 < m) (hX : 0 < X) (f : Phase)
    (hb : ∀ n : ℤ, ‖zeroExtend
      (ModelSpec.remainder f.toArithmeticSequence (X : ℝ) (select f X)) n‖ ≤ 3) :
    integerMean select s m X f = SimultaneousModelSpec.meanLocalGowers s
      (ModelSpec.remainder f.toArithmeticSequence (X : ℝ) (select f X)) X m := by
  unfold integerMean SimultaneousModelSpec.meanLocalGowers
  have hx : (X : ℝ) ≤ 2 * (X : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) X]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
    integerIntegral_of_bound s m hs hm _ hb X hX]

private theorem integerMean_nonneg (select : TieRule) (s m X : ℕ)
    (hs : 2 ≤ s) (f : Phase) : 0 ≤ integerMean select s m X f := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ gowers_nonneg s (by omega) _ _)
    (Nat.cast_nonneg X)

private theorem integerMean_le_three (select : TieRule) (s m X : ℕ)
    (hs : 2 ≤ s) (f : Phase)
    (hb : ∀ n : ℤ, ‖zeroExtend
      (ModelSpec.remainder f.toArithmeticSequence (X : ℝ) (select f X)) n‖ ≤ 3) :
    integerMean select s m X f ≤ 3 := by
  let b := ModelSpec.remainder f.toArithmeticSequence (X : ℝ) (select f X)
  have hword (u : ℕ) : OrdinaryV89.A s m b u ≤ 3 := by
    change intervalGowers s (OrdinaryV89.blockInterval m)
      (fun i ↦ zeroExtend b ((u : ℤ) + i)) ≤ 3
    have hle := gowers_le_one s (by omega) (OrdinaryV89.blockInterval m)
      (fun i ↦ ((1 / 3 : ℝ) : ℂ) * zeroExtend b ((u : ℤ) + i)) (fun i ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        linarith [hb ((u : ℤ) + i)])
    rw [gowers_mul s (by omega) _ _ (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hle
    linarith
  obtain rfl | hX := X.eq_zero_or_pos
  · simp [integerMean]
  change (∑ u ∈ Finset.Ioc X (2 * X), OrdinaryV89.A s m b u) / (X : ℝ) ≤ 3
  apply (div_le_iff₀ (by exact_mod_cast hX)).2
  calc
    _ ≤ ∑ _u ∈ Finset.Ioc X (2 * X), (3 : ℝ) :=
      Finset.sum_le_sum (fun u _ ↦ hword u)
    _ = 3 * (X : ℝ) := by
      have hcard : (Finset.Ioc X (2 * X)).card = X := by rw [Nat.card_Ioc]; omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]

private theorem eventually_remainder_le_three (select : TieRule) (hselect : IsTieRule select) :
    ∀ᶠ X : ℕ in atTop, ∀ (f : Phase) (n : ℤ),
      ‖zeroExtend (ModelSpec.remainder f.toArithmeticSequence (X : ℝ) (select f X)) n‖ ≤ 3 := by
  have hcoef := OrdinaryV89.Simultaneous.simultaneousApproximation.1 1 one_pos
  have hlarge : ∀ᶠ X : ℝ in atTop, ModelSpec.LargeScale X :=
    eventually_ge_atTop (Real.exp 1)
  have hcast : Tendsto (fun X : ℕ ↦ (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually hcoef, hcast.eventually hlarge] with X hX hL
  intro f
  have hf := (Phase.arithmeticSequence_properties f).2.1
  refine remainderBound f.toArithmeticSequence X (select f X) hf ?_
  simpa only [one_add_one_eq_two] using
    hX f.toArithmeticSequence (select f X) hf (phase_coprimeMultiplicative f)
      (hselect f X hL)

private theorem eventually_sup_bounds (select : TieRule) (hselect : IsTieRule select)
    (s m : ℕ) (hs : 2 ≤ s) :
    ∀ᶠ X : ℕ in atTop, (⨆ f : Phase, integerMean select s m X f) ∈ Set.Icc 0 3 := by
  filter_upwards [eventually_remainder_le_three select hselect] with X hX
  have hle (f : Phase) := integerMean_le_three select s m X hs f (hX f)
  have hB : BddAbove (Set.range (integerMean select s m X)) :=
    ⟨3, by rintro _ ⟨f, rfl⟩; exact hle f⟩
  exact ⟨le_ciSup_of_le hB (1 : Phase) (integerMean_nonneg select s m X hs 1),
    ciSup_le hle⟩

theorem delta_finite_nonnegative : ModelErrorSpec.finiteNonnegative := by
  intro select hselect s m hs _
  have h := eventually_sup_bounds select hselect s m hs
  have hB := isBoundedUnder_of_eventually_le (h.mono fun _ hx ↦ hx.2)
  refine ⟨hB, le_limsup_of_le hB ?_⟩
  intro c hc
  obtain ⟨X, hx, hcx⟩ := (h.and hc).exists
  exact hx.1.trans hcx

theorem delta_tendsto_zero : ModelErrorSpec.tendsToZero := by
  intro select hselect s hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨X₀, H₀, hsmall⟩ :=
    OrdinaryV89.Simultaneous.simultaneousApproximation.2.1 s hs (ε / 2) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge H₀
  filter_upwards [eventually_ge_atTop (max 1 m₀)] with m hm
  have hmpos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hm)
  have hH : H₀ ≤ (m : ℝ) := hm₀.trans (by exact_mod_cast (le_max_right 1 m₀).trans hm)
  have h := eventually_sup_bounds select hselect s m hs
  have hCobdd : IsCoboundedUnder (· ≤ ·) atTop (fun X : ℕ ↦ ⨆ f : Phase, integerMean select s m X f) :=
    IsCoboundedUnder.of_frequently_ge ((h.mono fun _ hx ↦ hx.1).frequently)
  have hδ : delta select s m ≤ ε / 2 := by
    apply limsup_le_of_le hCobdd
    have hX₀ : ∀ᶠ X : ℕ in atTop, X₀ ≤ (X : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X₀)
    have hL : ∀ᶠ X : ℕ in atTop, ModelSpec.LargeScale (X : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1))
    filter_upwards [hX₀, hL, eventually_ge_atTop m, eventually_remainder_le_three select hselect]
      with X hX hlarge hmX hb
    apply ciSup_le
    intro f
    rw [mean_eq_integral select s m X hs hmpos (hmpos.trans_le hmX) f (hb f)]
    exact (le_abs_self _).trans (hsmall X m f.toArithmeticSequence (select f X) hX hH
      ⟨by exact_mod_cast hmpos, by exact_mod_cast hmX⟩
      (Phase.arithmeticSequence_properties f).2.1 (phase_coprimeMultiplicative f)
      (hselect f X hlarge)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (delta_finite_nonnegative select hselect s m hs hmpos).2]
  exact hδ.trans_lt (by linarith)

end

end ShiftLimits.ModelError
