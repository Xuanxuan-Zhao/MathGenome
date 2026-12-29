import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D11.U161.Main
import MathGenome.Internal.RealAnalysis.D11.Ch14.NormalizedMeasureFunctionBridge

open Set MeasureTheory
open D11.Ch12.ScalarStieltjesCorrespondence D11.Ch14.ScalarIntegration

namespace NotesR057.D11.U161

/-- R057-D11-161, the common unit jump counterexample. -/
theorem commonJump : Specs.NotesR057.D11.U161.commonJump := by
  unfold Specs.NotesR057.D11.U161.commonJump
  intro F G δ
  have hc : F = cumulative δ := by
    funext x
    unfold cumulative
    dsimp only [δ, F]
    rw [Measure.toSignedMeasure_apply_measurable measurableSet_Iic, Measure.real,
      Measure.dirac_apply]
    by_cases h : 0 ≤ x <;> simp [Set.indicator, h]
  have hd := D11.Ch14.NormalizedMeasureFunctionBridge.signed_distribution δ
  have hn : NBV F := hc.symm ▸ (show NBV (cumulative δ) from hd.1)
  have hm : stieltjesMeasure F = δ := by
    rw [hc]
    exact hd.2.2.1
  have hneg (x : ℝ) (hx : x < 0) : F x = 0 :=
    indicator_of_notMem (not_le.mpr hx : x ∉ Ici 0) _
  have hpos (x : ℝ) (hx : 0 ≤ x) : F x = 1 :=
    indicator_of_mem (show x ∈ Ici 0 from hx) _
  have hj : ¬ ContinuousAt F 0 := by
    intro h
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp h 1 zero_lt_one
    have hdist : dist (-(r / 2)) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hlt := hball hdist
    rw [hneg _ (neg_lt_zero.mpr (half_pos hr)), hpos _ le_rfl] at hlt
    norm_num [Real.dist_eq] at hlt
  refine ⟨hn, hn, hj, hj, hm, hm, ?_⟩
  intro a b ha hb
  let E := Ioc a b ∩ Ici (0 : ℝ)
  have hE : MeasurableSet E := measurableSet_Ioc.inter measurableSet_Ici
  have hzero : (0 : ℝ) ∈ E := ⟨⟨ha, hb.le⟩, mem_Ici.mpr le_rfl⟩
  have he : (Ioc a b).indicator F = E.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ Ioc a b
    · by_cases hy : x ∈ Ici (0 : ℝ)
      · exact (indicator_of_mem hx F).trans ((indicator_of_mem hy _).trans
          (indicator_of_mem (show x ∈ E from ⟨hx, hy⟩) (fun _ => (1 : ℝ))).symm)
      · exact (indicator_of_mem hx F).trans ((indicator_of_notMem hy _).trans
          (indicator_of_notMem (show x ∉ E from fun h => hy h.2) _).symm)
    · exact (indicator_of_notMem hx F).trans
        (indicator_of_notMem (show x ∉ E from fun h => hx h.1) _).symm
  have hi : signedIntegrable (stieltjesMeasure F) ((Ioc a b).indicator F) := by
    rw [he]
    exact signedIntegrable_indicator _ E hE 1
  have hv : signedIntegral (stieltjesMeasure F) ((Ioc a b).indicator F) hi = 1 := by
    revert hi
    rw [he, hm]
    intro hi
    rw [signedIntegral_indicator _ E hE hi]
    dsimp only [δ]
    rw [Measure.toSignedMeasure_apply_measurable hE, Measure.real,
      Measure.dirac_apply_of_mem hzero, ENNReal.toReal_one]
  refine ⟨hi, hi, hv, hv, ?_⟩
  dsimp only [G]
  rw [hv, hpos b hb.le, hneg a ha]
  norm_num

end NotesR057.D11.U161
