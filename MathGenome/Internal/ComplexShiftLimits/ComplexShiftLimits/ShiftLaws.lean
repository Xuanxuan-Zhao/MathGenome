import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ShiftLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Shift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WindowConvergence
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ComplexShiftLimits.ShiftLaws

open ShiftLimits (continuous_shift measurable_shiftedRow)
open ShiftLimits.ProcessSpec (shiftedRow WeakConverges)
open private integral_uniformPrefix_eq_sum from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits

theorem finiteWindowTests : ShiftLawsSpec.finiteWindowTests := by
  intro E _ _ _ _ rows N μ
  change (_ ∧ Tendsto (fun j => empiricalLaw (rows j) (N j)) atTop (𝓝 μ)) ↔ _
  rw [WindowConvergence.weakConverges_path_iff (fun j => empiricalLaw (rows j) (N j)) μ]
  exact and_congr_right fun _ =>
    forall_congr' fun _ => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto

theorem stationary : ShiftLawsSpec.stationary :=
  ShiftLimits.stationary_of_isShiftLimitAlong

private theorem integral_empirical {E : Type*} [MeasurableSpace E]
    (a : Path E) (N : Positive) {f : Path E → ℝ}
    (hf : AEStronglyMeasurable f (empiricalLaw a N : Measure (Path E))) :
    (∫ x, f x ∂(empiricalLaw a N : Measure (Path E))) =
      ∫ n : ℕ, f (shiftedRow a n) ∂(uniformPrefix N : Measure ℕ) :=
  integral_map (measurable_shiftedRow a).aemeasurable hf

theorem shiftTestBound : ShiftLawsSpec.shiftTestBound := by
  intro E _ _ _ _ a N g
  have hg : Continuous (fun x => g (shift x)) := g.continuous.comp continuous_shift
  rw [integral_empirical a N hg.aestronglyMeasurable,
    integral_empirical a N g.continuous.aestronglyMeasurable]
  let f (n : ℤ) := g (fun h => a (n + h))
  have hb := ShiftLimits.uniformPrefix_translation_bound N 1 f ‖g‖
    (fun _ => g.norm_coe_le_norm _)
  change ‖(∫ n : ℕ, g (fun h => a ((n : ℤ) + (h + 1)))
       ∂(uniformPrefix N : Measure ℕ)) -
    (∫ n : ℕ, g (fun h => a ((n : ℤ) + h)) ∂(uniformPrefix N : Measure ℕ))‖ ≤ _
  simpa only [f, Int.natAbs_one, Nat.cast_one, mul_one, add_assoc, add_comm (1 : ℤ)]
    using hb

theorem nonpositiveConvention : ShiftLawsSpec.nonpositiveConvention := by
  intro E _ _ _ _ rows rows' N μ h
  exact ShiftLimits.isShiftLimitAlong_iff_agree_on_prefix rows rows' N μ
    (fun j i hi => h j i (lt_of_lt_of_le Int.zero_lt_one hi.1))

theorem productConventionBound : ShiftLawsSpec.productConventionBound := by
  intro H N v w hv hw
  let C := H.sup fun h => (-h).toNat
  let s := Finset.Icc 1 (N : ℕ)
  let F (c : ℂ) (n : ℕ) := w n * ∏ h ∈ H,
    (if hp : 0 < (n : ℤ) + h then v h ⟨((n : ℤ) + h).toNat, by omega⟩ else c)
  change ‖(∑ n ∈ s, F 0 n) / ((N : ℕ) : ℂ) -
    (∑ n ∈ s, F 1 n) / ((N : ℕ) : ℂ)‖ ≤ 2 * (C : ℝ) / (N : ℕ)
  have hF (c : ℂ) (hc : ‖c‖ ≤ 1) (n : ℕ) (hn : n ∈ s) : ‖F c n‖ ≤ 1 := by
    dsimp only [F]
    rw [norm_mul]
    have hp : ‖∏ h ∈ H, (if ht : 0 < (n : ℤ) + h then
        v h ⟨((n : ℤ) + h).toNat, by omega⟩ else c)‖ ≤ 1 := by
      refine (Finset.norm_prod_le _ _).trans ?_
      apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      intro h hh
      split
      · exact hv h hh _
      · exact hc
    calc
      _ ≤ ‖w n‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ 1 := by simpa using hw n hn
  have heq (n : ℕ) (hn : ¬ n ≤ C) : F 0 n = F 1 n := by
    unfold F
    congr 1
    apply Finset.prod_congr rfl
    intro h hh
    have hC : (-h).toNat ≤ C := Finset.le_sup (f := fun h => (-h).toNat) hh
    have hp : 0 < (n : ℤ) + h := by omega
    simp [hp]
  rw [← sub_div, norm_div, Complex.norm_natCast, ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsum : (∑ n ∈ s.filter (fun n => n ≤ C), (F 0 n - F 1 n)) =
      ∑ n ∈ s, (F 0 n - F 1 n) :=
    Finset.sum_filter_of_ne fun n _ hn => by
      by_contra hc
      exact hn (sub_eq_zero.mpr (heq n hc))
  rw [← hsum]
  have hcard : (s.filter (fun n => n ≤ C)).card ≤ C := by
    calc
      _ ≤ (Finset.Icc 1 C).card := Finset.card_le_card (by
        intro n hn
        obtain ⟨hn, hc⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hc⟩)
      _ = C := by simp
  calc
    _ ≤ ∑ n ∈ s.filter (fun n => n ≤ C), ‖F 0 n - F 1 n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ s.filter (fun n => n ≤ C), (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hs := (Finset.mem_filter.mp hn).1
      exact (norm_sub_le _ _).trans (by
        linarith [hF 0 (by simp) n hs, hF 1 (by simp) n hs])
    _ ≤ 2 * (C : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)

theorem circlePowerConventionBound : ShiftLawsSpec.circlePowerConventionBound := by
  intro H N a k w hw
  exact productConventionBound H N (fun h n => ((a h n ^ k h : Circle) : ℂ)) w
    (fun h _ n => (Circle.norm_coe (a h n ^ k h)).le) hw

theorem natCastCompletelyMultiplicative : ShiftLawsSpec.natCastCompletelyMultiplicative := by
  intro m n
  exact Nat.cast_mul _ _

private noncomputable def escapeTest : BoundedContinuousFunction (Path ℂ) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (1 + ‖x 0‖)⁻¹)
    ((continuous_const.add (continuous_apply (0 : ℤ)).norm).inv₀ fun x => ne_of_gt (by positivity : 0 < (1 : ℝ) + ‖x 0‖))
    1
    (fun x => by
      have h : 1 ≤ (1 : ℝ) + ‖x 0‖ := by linarith [norm_nonneg (x 0)]
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
      exact inv_le_one_of_one_le₀ h)

private theorem escapeTest_pos (x : Path ℂ) : 0 < escapeTest x := by
  change 0 < (1 + ‖x 0‖)⁻¹
  positivity

theorem natCastNoShiftLimit : ShiftLawsSpec.natCastNoShiftLimit := by
  intro N μ h
  let a := extend (fun n : Positive => ((n : ℕ) : ℂ))
  have hlim : Tendsto (fun j => empiricalLaw a (N j)) atTop (𝓝 μ) := h.2
  have htests := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) escapeTest
  have hs (n : ℕ) : escapeTest (shiftedRow a (n + 1)) = ((n : ℝ) + 2)⁻¹ := by
    change (1 + ‖a (((n + 1 : ℕ) : ℤ) + 0)‖)⁻¹ = _
    have hn : 0 < ((n + 1 : ℕ) : ℤ) := by positivity
    simp only [add_zero, a, ShiftSpec.extend, dite_eq_left hn, Int.toNat_natCast]
    change (1 + ‖((n + 1 : ℕ) : ℂ)‖)⁻¹ = _
    rw [Complex.norm_natCast]
    push_cast
    congr 1
    ring
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have hmean := (tendsto_inv_atTop_zero.comp htop).cesaro.comp h.1
  have hzero : Tendsto (fun j => ∫ x, escapeTest x
        ∂(empiricalLaw a (N j) : Measure (Path ℂ))) atTop (𝓝 0) := by
    refine hmean.congr fun j => ?_
    rw [integral_empirical a (N j) escapeTest.continuous.aestronglyMeasurable,
      integral_uniformPrefix_eq_sum]
    simp only [hs, div_eq_inv_mul, Function.comp_apply]
  have hpos : 0 < ∫ x, escapeTest x ∂(μ : Measure (Path ℂ)) := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (escapeTest_pos x).le)
      (escapeTest.integrable (μ := (μ : Measure (Path ℂ))))]
    have hsupp : Function.support (⇑escapeTest) = Set.univ := by
      ext x
      simp [ne_of_gt (escapeTest_pos x)]
    simp [hsupp]
  exact hpos.ne' (tendsto_nhds_unique htests hzero)

end ComplexShiftLimits.ShiftLaws
