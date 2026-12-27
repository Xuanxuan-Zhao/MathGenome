import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_05
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory
universe u
namespace JointAnalysis.AN08.Summing

/-- Passage to equivalence classes for any Borel probability on a compact space. -/
theorem toLp_summing (𝕜 : Type) [RCLike 𝕜] [SecondCountableTopology 𝕜]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    let j := ContinuousMap.toLp (E := 𝕜) (ENNReal.ofReal p) μ 𝕜
    AbsolutelySumming p j ∧ piNorm p j ≤ 1 := by
  intro j
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hmem (g : C(K, 𝕜)) : MemLp g (ENNReal.ofReal p) μ :=
    ContinuousMap.memLp μ 𝕜 g
  have hnorm (g : C(K, 𝕜)) : ‖j g‖ ^ p = ∫ t, ‖g t‖ ^ p ∂μ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := 𝕜)
      (p := ENNReal.ofReal p) μ g), toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal hne ENNReal.ofReal_ne_top
        (hmem g).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    exact Real.rpow_inv_rpow (integral_nonneg fun t =>
      Real.rpow_nonneg (norm_nonneg _) _) hp0.ne'
  have hone : 1 ∈ constants p j := by
    refine ⟨zero_le_one, fun m f => ?_⟩
    obtain ⟨_, _, hlub, hw, _⟩ := weakNorm_bounds 𝕜 hp f
    have hint (i : Fin m) (_ : i ∈ Finset.univ) :
        Integrable (fun t => ‖f i t‖ ^ p) μ := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        (hmem (f i)).integrable_norm_rpow hne ENNReal.ofReal_ne_top
    have hpoint (t : K) : ∑ i, ‖f i t‖ ^ p ≤ weakNorm 𝕜 p f ^ p := by
      let ev : C(K, 𝕜) →L[𝕜] 𝕜 := ContinuousMap.evalCLM 𝕜 t
      have hev : ‖ev‖ ≤ 1 := by
        apply ev.opNorm_le_bound zero_le_one
        intro g
        rw [one_mul]
        exact g.norm_coe_le_norm t
      have h : listNorm p (ev ∘ f) ≤ weakNorm 𝕜 p f := hlub.1 ⟨ev, hev, rfl⟩
      change (∑ i, ‖f i t‖ ^ p) ^ (1 / p) ≤ weakNorm 𝕜 p f at h
      have hn : 0 ≤ ∑ i, ‖f i t‖ ^ p :=
        Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
      rw [one_div] at h
      have hb := Real.rpow_le_rpow (Real.rpow_nonneg hn _) h hp0.le
      rwa [Real.rpow_inv_rpow hn hp0.ne'] at hb
    have hsum : ∑ i, ‖j (f i)‖ ^ p ≤ weakNorm 𝕜 p f ^ p := by
      simp_rw [hnorm]
      rw [← integral_finsetSum _ hint]
      exact (integral_mono (integrable_finsetSum _ hint)
        (integrable_const (weakNorm 𝕜 p f ^ p)) hpoint).trans_eq (by simp)
    rw [one_mul, listNorm, one_div]
    exact (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (norm_nonneg _) _) hsum (inv_nonneg.mpr hp0.le)).trans_eq
        (Real.rpow_rpow_inv hw hp0.ne')
  exact ⟨⟨1, hone⟩, (isLeast_piNorm p j ⟨1, hone⟩).2 hone⟩

end JointAnalysis.AN08.Summing
