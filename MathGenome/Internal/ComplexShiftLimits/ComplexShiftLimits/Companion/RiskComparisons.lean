import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RiskComparisons
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.RiskData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ScoreDraws
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Risk
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory OrdinaryV89

namespace ComplexShiftLimits.Companion.RiskComparisons

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec CodingVersionsSpec
  ShiftLimits.Coding.RiskSpec

universe u

open private logHeight_atTop from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
open private tableMean_bound from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
open private drop_sums from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMarkChange

theorem heightConditions : RiskComparisonsSpec.heightConditions := by
  intro C₀ D₀ h
  have hlog := logHeight_atTop.eventually_ge_atTop 1
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlog,
    ScoreDraws.separatedPrimes C₀ D₀ h.1 h.2 ∅] with H hH hL hp
  refine ⟨hH, ?_, ShiftLimits.Coding.Risk.markProbabilityRange H D₀ hL h.1⟩
  intro p hp'
  exact_mod_cast hp.2.2 p (Finset.mem_union_left _ hp')

private theorem tableMeansBounded {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ) :
    ∀ᵐ y ∂P.toPrefixData.reference,
      ∀ (j : ℤ) (A : Finset ℤ) (b : Pattern O A), |tableMean O H j A b y| ≤ 1 := by
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro A
  exact tableMean_bound O H j A

private theorem risk_eq_remaining_drops {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (H : ℕ) (C₀ : ℝ) (w : Marks H C₀) (y : Ω) (ξ t : ℝ)
    (hzero : finiteRisk O H 0 (window P H y ξ) y = 0) :
    risk O H C₀ w y ξ t =
      ∑ s ∈ (scoreLevels P H C₀ w y ξ).filter (· < t), riskDrop O H C₀ w 0 y ξ s := by
  have h := (drop_sums (window P H y ξ) (fun A => finiteRisk O H 0 A y)
    (positionScore P H C₀ w y)).2 t
  change (∑ s ∈ (scoreLevels P H C₀ w y ξ).filter (· < t),
      riskDrop O H C₀ w 0 y ξ s) =
    risk O H C₀ w y ξ t - finiteRisk O H 0 (window P H y ξ) y at h
  simpa only [hzero, sub_zero] using h.symm

theorem windowEstimates : RiskComparisonsSpec.windowEstimates.{u} := by
  obtain ⟨hVersions, hProperties, _, hTies, hPrescribed⟩ :=
    ShiftLimits.Coding.Risk.codingRisk.{u}
  refine ⟨hVersions, ?_⟩
  intro C₀ D₀ h
  filter_upwards [heightConditions C₀ D₀ h, ScoreDraws.markSupport C₀ D₀ h.1 h.2] with H hH hw
  obtain ⟨hpos, hpool, hθ⟩ := hH
  refine ⟨hpos, hpool, hθ, hw, fun P => hTies P H C₀ D₀ ⟨hθ.1.le, hθ.2⟩, ?_⟩
  intro Ω _ P O
  filter_upwards [(RiskData.tableVersions O H).2.1, tableMeansBounded O H,
    hProperties O H hpos, hPrescribed O H hpos] with y htable hbound hprop hmark
  refine ⟨hprop.1, ?_, ?_⟩
  · intro j A
    obtain ⟨hnonneg, hmass, hpred, hrisk⟩ := htable j A
    exact ⟨hnonneg, hmass, hpred, hrisk, hbound j A⟩
  · intro ξ hξ
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨hrange, hmono, hzero, hmarks, hdrop, hsum, harea, hdilate⟩ :=
        hprop.2.2 C₀ ξ hξ w hw
      have hread := RiskData.zero_mem_window P H y ξ hpos hprop.1 hξ
      have hfull := hprop.2.1.2.1 _ hread
      exact ⟨hrange, hmono, hzero, hmarks, hdrop, hsum,
        fun t => risk_eq_remaining_drops O H C₀ w y ξ t hfull, harea, hdilate hpool⟩
    · intro p t
      exact ⟨(hmark C₀ D₀ p ξ hξ t).1, (hmark C₀ D₀ p ξ hξ t).2 hθ⟩

end ComplexShiftLimits.Companion.RiskComparisons
