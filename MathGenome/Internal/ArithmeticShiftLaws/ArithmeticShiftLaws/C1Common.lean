import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.C1Common
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CommonPrediction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMessage

open Filter MeasureTheory OrdinaryV89
open scoped Topology

namespace ArithmeticShiftLaws.C1Common

open C1CommonSpecs

universe u

private def projectPrediction {Ω : Type u} [MeasurableSpace Ω]
    {M : CodingModelSpec.PrefixModel Ω} {κ : ℝ} {N : ℕ+}
    {D : CodingCodeSpec.Block M N} {V : CodingObservableSpec.Observable M} {B : ℕ}
    {a : CodingTableSpec.Table κ N.val} {hκ : 0 < κ}
    (g : CodingCommonSpec.Prediction D V B a hκ) : Predictor D V B a hκ where
  G := g.G
  auxiliary_probability := g.auxiliary_probability
  contains_prior := g.contains_prior
  phase_law := g.phase_law
  message_measurable := g.message_measurable
  message_mem := g.message_mem
  readable := g.readable
  bounded := g.bounded

theorem common : commonStatement.{u} := by
  intro κ hκ hκ₁ B hB E hE Ω mΩ M V
  obtain ⟨K, hK, hcard⟩ := CodingMessage.alphabetLogBound V κ hκ hκ₁
  refine ⟨K, hK, ?_⟩
  intro length D hcode
  obtain ⟨n₀, a, g, c, C, _, hc, hC, _, hscale, herr, hsmall⟩ :=
    ComplexShiftLimits.Companion.CommonPrediction.common κ hκ hκ₁ B hB E hE V D hcode
  have hn : Tendsto (fun n => (length n).val) atTop atTop := hcode.2.2.1.1
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hn.eventually hcard)
  let threshold := max n₀ m
  let oldIndex : ∀ n, threshold ≤ n → n₀ ≤ n :=
    fun _ h => (le_max_left n₀ m).trans h
  refine ⟨threshold, fun n h => a n (oldIndex n h), fun n h => projectPrediction (g n (oldIndex n h)),
    c, C, hc, hC, ?_, ?_, ?_⟩
  · intro n h
    obtain ⟨hdyadic, hlo, hhi, _, _⟩ := hscale n (oldIndex n h)
    have hstrong := hm n ((le_max_right n₀ m).trans h) (a n (oldIndex n h))
    refine ⟨hdyadic, hlo, hhi, hstrong, hstrong.trans ?_⟩
    have hN : (1 : ℝ) ≤ (length n).val := by exact_mod_cast (length n).property
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) (by positivity)
  · refine herr.congr' ?_
    filter_upwards [eventually_ge_atTop threshold] with n h
    simp only [dite_eq_left h, dite_eq_left (oldIndex n h)]
    rfl
  · refine hsmall.congr' ?_
    filter_upwards [eventually_ge_atTop threshold] with n h
    simp only [dite_eq_left h, dite_eq_left (oldIndex n h)]
    rfl

end ArithmeticShiftLaws.C1Common
