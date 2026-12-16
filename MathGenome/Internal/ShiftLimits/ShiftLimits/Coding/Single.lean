import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Single
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingScale
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMove
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory

namespace ShiftLimits.Coding.Single

open OrdinaryV89
open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingScaleSpec
  CodingRiskSpec CodingRecenterSpec CodingDrawsSpec CodingRiskCopiesSpec

open private normalizedPrefix windowSeed windowSeed_entropy from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMove

universe v

private theorem factorThroughValuations {H : ℕ} {C : ℝ} {Q : ProfiniteInt → ℝ}
    (hQ : ∀ z, Q z ∈ Set.Icc (0 : ℝ) 1)
    (hval : ∀ z z', (∀ p ∈ pool H C, CodingWeightSpec.valuation p z =
      CodingWeightSpec.valuation p z') → Q z = Q z') :
    ∃ q : (pool H C → WithTop ℤ) → Set.Icc (0 : ℝ) 1, residueTest H C q = Q := by
  classical
  let q (v : pool H C → WithTop ℤ) : Set.Icc (0 : ℝ) 1 :=
    if h : ∃ z : ProfiniteInt, ∀ p : pool H C, CodingWeightSpec.valuation p.val z = v p
    then ⟨Q h.choose, hQ h.choose⟩ else ⟨0, le_rfl, zero_le_one⟩
  refine ⟨q, funext fun z => ?_⟩
  let v : pool H C → WithTop ℤ := fun p => CodingWeightSpec.valuation p.val z
  have h : ∃ y : ProfiniteInt, ∀ p : pool H C, CodingWeightSpec.valuation p.val y = v p :=
    ⟨z, fun _ => rfl⟩
  change (q v : ℝ) = Q z
  dsimp only [q]
  rw [dite_eq_left h]
  exact hval h.choose z (fun p hp => h.choose_spec ⟨p, hp⟩)

theorem single : SingleSpec.SingleStatement.{v} := by
  intro Ω mΩ P O η seed
  obtain ⟨P', R, _⟩ := CodingScale.rescale P seed.T₀.val seed.T₀.property
  obtain ⟨O', hV, hχ, hl, _⟩ := R.observable O
  have hprefix : P'.M unitCutoff = P.M seed.T₀ := normalizedPrefix seed R
  refine ⟨P', O', R, hprefix, hV, hχ, ?_⟩
  let a := windowSeed seed R hl
  have hrate := windowSeed_entropy seed R hl
  intro C D hD hCD ε hε
  filter_upwards [OrdinaryV89.CodingSingle.single a hrate C D hD hCD ε hε] with H hH
  intro b d w s Q hb hd hQ hval
  obtain ⟨q, hq⟩ := factorThroughValuations hQ hval
  have h := hH b d w s q hb hd
  rw [hq] at h
  simp only [integralRisk, coefficient, Nat.cast_zero, add_zero, R.residue, R.dilation] at h
  rw [hprefix] at h
  exact h

end ShiftLimits.Coding.Single
