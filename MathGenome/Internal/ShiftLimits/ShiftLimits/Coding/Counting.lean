import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Counting
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineGates

open Filter MeasureTheory

namespace ShiftLimits.Coding.Counting

open OrdinaryV89 OrdinaryV89.AffineCentreSpec OrdinaryV89.AffineGatesSpec
open ShiftLimits.Coding.CountingSpec

theorem centreData : centreDataStatement := by
  classical
  intro P K b T₀ hm
  obtain ⟨hsupport, hprimes, hmass, htotal, hweight, hintegral⟩ :=
    AffineMass.weightIntegral P K b T₀ hm
  obtain ⟨hmeas, hvaluation⟩ := AffineMass.eligibility P K b T₀
  refine ⟨hsupport, hmass, htotal, hprimes, fun _ => rfl, ?_, hmeas, hvaluation,
    hweight, hintegral, le_max_left _ _, AffineMass.centreCap P K b T₀⟩
  intro e z
  by_cases hb : divisibilityCount P (CodingWeightSpec.quotient e z) ≤ b <;>
    simp [eligibleDivisors, cutoff, hb]

theorem tailBounds : tailBoundsStatement :=
  ⟨AffineGates.upperTail, AffineGates.relativeTail⟩

theorem centreCounting : centreCountingStatement := by
  intro η hη hηsmall
  obtain ⟨L₁, hL₁, htails⟩ := AffineMass.twoTails η hη hηsmall
  obtain ⟨L₂, _, hcounting⟩ := AffineGates.countingEstimates η hη hηsmall
  refine ⟨max L₁ L₂, hL₁.trans_le (le_max_left _ _), ?_⟩
  intro lam hlam
  have hlam₁ := (le_max_left L₁ L₂).trans hlam
  have hlam₂ := (le_max_right L₁ L₂).trans hlam
  have hlam' := hL₁.trans_le hlam₁
  refine ⟨AffineMass.reciprocalLimit lam (lt_trans (by norm_num) hlam'), ?_, ?_⟩
  · obtain ⟨c, hc, hinterval⟩ := AffineMass.intervalMass lam hlam'
    refine ⟨c, hc, ?_⟩
    filter_upwards [hinterval, htails lam hlam₁] with Y hinterval ht
    obtain ⟨T₀, hT, hm, hmass⟩ := hinterval
    obtain ⟨htail, hcutoff⟩ := ht
    obtain ⟨_, _, _, _, _, hintegral⟩ := AffineMass.weightIntegral (primeWindow lam Y)
      (productLength Y) (cutoffCount lam) T₀ hm
    exact ⟨htail, hcutoff, T₀, ⟨hT, hm, hmass⟩, hintegral.symm ▸ hcutoff⟩
  · intro c hc ε hε
    filter_upwards [hcounting lam hlam₂ c hc ε hε, eventually_gt_atTop (0 : ℝ)] with Y hcount hY
    intro T₀ hT
    obtain ⟨hcost, hhigh, hlow⟩ := hcount T₀ hT
    have hcap := AffineMass.centreCap (primeWindow lam Y) (productLength Y) (cutoffCount lam) T₀
    refine ⟨⟨mul_nonneg ?_ measureReal_nonneg, hcost⟩, ⟨?_, hhigh⟩, hlow,
      AffineGates.lowCountMass lam Y T₀ hY hT.2.1⟩
    · exact zero_le_one.trans (le_max_left _ _)
    · exact integral_nonneg fun z =>
        div_nonneg (hcap z).2.2.1 (Nat.cast_nonneg _)

end ShiftLimits.Coding.Counting
