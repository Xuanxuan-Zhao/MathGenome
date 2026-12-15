import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ScalarDistance
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RoughMean
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FarTwists
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.ScalarDistance

open Filter ScalarDistanceSpec
open LocalUniformity (modelLogLog modelHeight modelCutoff roughDistanceSq completeExtension)
open LocalUniformity.ModelSpec (coefficient)
open LocalUniformity.RoughSpec (minimumDistance)

open private window standardScales logLog_atTop height_growth distance_bound distance_extension
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.FarTwists

private theorem normalized_nonzero {f : ArithmeticSequence} (hf : Multiplicative f) :
    ¬ LocalUniformity.ModelSpec.ZeroOnPositive f := by
  intro hz
  have h := hz 1 Nat.one_pos
  rw [hf.1] at h
  exact one_ne_zero h

theorem minimumDistanceLowerBound : minimumDistanceLowerBoundStatement := by
  obtain ⟨B, X₀, hB, hcompare⟩ := distance_bound RoughMean.roughLog
  refine ⟨2 * B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, standardScales,
    logLog_atTop.eventually_ge_atTop 2] with X hX₀ hscale hl
  rcases hscale with ⟨hX, _, _, hT₁, hT₂, _⟩
  intro f a hf hm ha hcentral
  have hmax := ha.2 (normalized_nonzero hm)
  obtain ⟨hTX, hHeight⟩ := height_growth hX (le_rfl : (1 : ℝ) ≤ 1) (by linarith : (1 : ℝ) + 1 ≤ modelLogLog X) hT₂
  have hT : window X ≤ modelHeight X / 2 := by linarith
  obtain ⟨β, hβ, hmin, _⟩ := RoughMean.minimumDistanceAttained X (modelCutoff X)
    (completeExtension f) a.xi.character a.tau (window X) (by linarith)
  change _ ≤ minimumDistance X (modelCutoff X) (completeExtension f)
    a.xi.character a.tau (window X)
  rw [hmin, distance_extension]
  apply sub_le_iff_le_add.mpr
  apply hcompare X hX₀ f a hf hmax a.xi (a.tau + β)
  exact ⟨hmax.1.1, (abs_add_le _ _).trans (by linarith [abs_le.mpr hβ])⟩

theorem coefficientBound : coefficientBoundStatement := by
  obtain ⟨K, hK, hbound⟩ := LocalUniformity.FarTwists.coefficient_bound_conditional
    RoughMean.roughHalasz RoughMean.roughLog
  refine ⟨K, hK, fun ε hε => ?_⟩
  filter_upwards [hbound ε hε] with X hX
  intro f a hf hm ha
  rcases hm with hm | hz
  · have hn := normalized_nonzero hm
    exact hX f a hf hm.2 hn (ha.2 hn)
  · have hzero : coefficient f X a = 0 := by
      have hz' : LocalUniformity.ModelSpec.ZeroOnPositive f := hz
      simp [coefficient, hz']
    rw [hzero, norm_zero]
    positivity

theorem distanceBoundOfCoefficient : distanceBoundOfCoefficientStatement := by
  obtain ⟨C, hC, hbound⟩ := coefficientBound
  intro δ hδ
  refine ⟨max 1 (-2 * Real.log (δ / 2 / C)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [hbound (δ / 2) (by positivity)] with X hX
  intro f a hf hm ha hcoeff
  let D := roughDistanceSq X (modelCutoff X) f a.xi.character a.tau
  have hExp : δ / 2 / C ≤ Real.exp (-D / 2) := by
    apply (div_le_iff₀ hC).mpr
    rw [mul_comm]
    linarith [hX f a hf hm ha]
  have hlog := Real.log_le_log (by positivity) hExp
  rw [Real.log_exp] at hlog
  exact (show D ≤ -2 * Real.log (δ / 2 / C) by linarith).trans (le_max_right _ _)

end OrdinaryV89.ScalarDistance
