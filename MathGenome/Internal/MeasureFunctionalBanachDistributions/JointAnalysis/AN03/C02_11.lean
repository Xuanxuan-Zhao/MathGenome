import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C02_11
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.RCLike.Lemmas

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
universe u
namespace JointAnalysis.AN03.C02_11
open Specs.JointAnalysis.AN03.C02_11

private theorem tail_iff_uniform {X : Type u} [MeasurableSpace X] {𝕜 : Type} [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → 𝕜} (hm : ∀ n, Measurable (f n)) :
    tail μ f ↔ UniformIntegrable f 1 μ := by
  have cut (C : ℝ≥0) (n : ℕ) :
      eLpNorm ({x | C ≤ ‖f n x‖₊}.indicator (f n)) 1 μ =
        ∫⁻ x in {x | C ≤ ‖f n x‖₊}, ‖f n x‖ₑ ∂μ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict
      (measurableSet_le measurable_const (hm n).nnnorm).nullMeasurableSet,
      eLpNorm_one_eq_lintegral_enorm (hm n).aestronglyMeasurable]
  rw [tail, ENNReal.tendsto_atTop_zero, uniformIntegrable_iff le_rfl ENNReal.one_ne_top]
  constructor
  · intro h
    refine ⟨fun n => (hm n).aestronglyMeasurable, fun ε hε => ?_⟩
    obtain ⟨R, hR⟩ := h ε hε
    refine ⟨R.toNNReal + 1, fun n => ?_⟩
    rw [cut]
    apply le_trans _ (iSup_le_iff.mp (hR R le_rfl) n)
    apply lintegral_mono_set
    intro x hx
    exact lt_of_lt_of_le ((Real.le_coe_toNNReal R).trans_lt
      (show (R.toNNReal : ℝ) < ((R.toNNReal + 1 : ℝ≥0) : ℝ) by simp)) (NNReal.coe_le_coe.mpr hx)
  · rintro ⟨_, h⟩ ε hε
    obtain ⟨C, hC⟩ := h ε hε
    refine ⟨C, fun R hR => iSup_le fun n => ?_⟩
    specialize hC n
    rw [cut] at hC
    apply le_trans _ hC
    apply lintegral_mono_set
    intro x hx
    exact NNReal.coe_le_coe.mp (hR.trans (show R < ‖f n x‖ from hx).le)

theorem characterization : Specs.JointAnalysis.AN03.C02_11.characterization.{u} := by
  intro X _ K _ _ _ μ _ f hm hf
  rw [tail_iff_uniform hm, UniformIntegrable, unifIntegrable_iff']
  constructor
  · rintro ⟨hs, C, hC⟩
    refine ⟨lt_of_le_of_lt (iSup_le hC) ENNReal.coe_lt_top, fun ε hε => ?_⟩
    obtain ⟨δ, hd, h⟩ := hs ε hε
    refine ⟨δ, hd, fun A hA ha => iSup_le fun n => ?_⟩
    simpa only [eLpNorm_one_eq_lintegral_enorm (hm n).aestronglyMeasurable] using h n A hA ha
  · rintro ⟨hb, hs⟩
    constructor
    · intro ε hε
      obtain ⟨δ, hd, h⟩ := hs ε hε
      refine ⟨δ, hd, fun n A hA ha => ?_⟩
      rw [eLpNorm_one_eq_lintegral_enorm (hm n).aestronglyMeasurable]
      exact iSup_le_iff.mp (h A hA ha) n
    · refine ⟨(⨆ n, eLpNorm (f n) 1 μ).toNNReal, fun n => ?_⟩
      rw [ENNReal.coe_toNNReal hb.ne]
      exact le_iSup (fun i => eLpNorm (f i) 1 μ) n

theorem vitali : Specs.JointAnalysis.AN03.C02_11.vitali.{u} := by
  intro X _ K _ _ _ μ _ f g hm hf hg
  rw [tail_iff_uniform hm]
  have criterion (h : MemLp g 1 μ) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fi := atTop) f hf g h).trans
      (tendstoInMeasure_iff_tendsto_Lp_finite le_rfl ENNReal.one_ne_top hf h).symm
  constructor
  · rintro ⟨h, ht⟩
    obtain ⟨hc, hs⟩ := (criterion h).mp ht
    obtain ⟨C, hC⟩ := ht.nnnorm.bddAbove_range
    refine ⟨hc, hs, C, fun n => ?_⟩
    rw [← Lp.enorm_toLp (hf n)]
    exact ENNReal.coe_le_coe.mpr (hC (Set.mem_range_self n))
  · rintro ⟨hc, hu⟩
    have h := hu.memLp_of_tendstoInMeasure hc
    exact ⟨h, (criterion h).mpr ⟨hc, hu.1⟩⟩

end JointAnalysis.AN03.C02_11
