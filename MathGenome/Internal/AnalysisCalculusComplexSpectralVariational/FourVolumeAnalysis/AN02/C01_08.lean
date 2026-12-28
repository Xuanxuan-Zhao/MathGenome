import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.TaggedInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set

namespace FourVolumeAnalysis.AN02

universe u

/-- AN02-C01-08. Functions on the segment are represented by arbitrary
extensions to ℝ. The tagged limit identifies the integral used throughout. -/
theorem segmentFundamentalTheorem :
  (∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} (_hab : a < b) (v : ℝ → F) (_hv : ContinuousOn v (Icc a b))
    (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (p tag : ℕ → ℝ), p 0 = a → p n = b → MonotoneOn p (Set.Iic n) →
      (∀ i < n, p (i+1) - p i < δ) →
      (∀ i < n, tag i ∈ Icc (p i) (p (i+1))) →
      ‖(∑ i ∈ Finset.range n, (p (i+1) - p i) • v (tag i)) - (∫ x in a..b, v x)‖ < ε ∧
      (∑ i ∈ Finset.range n, ‖∫ x in p i..p (i+1), v (tag i) - v x‖) < ε) ∧
  ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ}, a < b → ∀ v : ℝ → F, ContinuousOn v (Icc a b) →
    (∀ w : ℝ → F, ContinuousOn w (Icc a b) →
      (∫ x in a..b, v x + w x) = (∫ x in a..b, v x) + (∫ x in a..b, w x)) ∧
    (∀ r : ℝ, (∫ x in a..b, r • v x) = r • (∫ x in a..b, v x)) ∧
    (∀ c ∈ Icc a b, (∫ x in a..c, v x) + (∫ x in c..b, v x) = (∫ x in a..b, v x)) ∧
    ‖∫ x in a..b, v x‖ ≤ (∫ x in a..b, ‖v x‖) ∧
    (∀ t ∈ Ioo a b, HasDerivAt (fun y => ∫ x in a..y, v x) (v t) t) ∧
    HasDerivWithinAt (fun y => ∫ x in a..y, v x) (v a) (Ici a) a ∧
    HasDerivWithinAt (fun y => ∫ x in a..y, v x) (v b) (Iic b) b ∧
    (∀ g : ℝ → F, ContinuousOn g (Icc a b) →
      (∀ t ∈ Ioo a b, HasDerivAt g (v t) t) → g b - g a = (∫ x in a..b, v x)) := by
  refine ⟨taggedIntervalLimit, ?_⟩
  intro F _ _ _ a b hab v hv
  have hint := hv.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab.le
  have leftInt (t : ℝ) (ht : t ∈ Icc a b) :
      IntervalIntegrable v MeasureTheory.volume a t :=
    (hv.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun y => ∫ x in a..y, v x) (v t) (Icc a b) t := by
    have := Fact.mk ht
    exact intervalIntegral.integral_hasDerivWithinAt_right (leftInt t ht)
      (hv.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hv t ht)
  refine ⟨fun w hw => intervalIntegral.integral_add hint (hw.intervalIntegrable_of_Icc hab.le),
    fun r => intervalIntegral.integral_smul r v, ?_,
    intervalIntegral.norm_integral_le_integral_norm hab.le, ?_,
    (hd a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab),
    (hd b ⟨hab.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hab), ?_⟩
  · intro c hc
    exact intervalIntegral.integral_add_adjacent_intervals (leftInt c hc)
      ((hv.mono (Icc_subset_Icc hc.1 le_rfl)).intervalIntegrable_of_Icc hc.2)
  · intro t ht
    exact (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · intro g hg hg'
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hg hg' hint).symm

end FourVolumeAnalysis.AN02
