import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D01_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C01_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.VectorRadonNikodym

open MeasureTheory Filter
open scoped ENNReal Topology
universe u v
namespace JointAnalysis.AN03.BochnerCompletion

private theorem approx_iff {X : Type u} {E : Type v} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) (f : X → E) :
    D01_01.BochnerIntegrable μ f ↔ MemLp f 1 μ := by
  constructor
  · rintro ⟨_, s, hs, ht⟩
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have h := memLp_one_iff_integrable.mpr (hs n)
    have hd : MemLp (f - ⇑(s n)) 1 μ := hn
    simpa only [sub_add_cancel] using hd.add h
  · intro hf
    choose s he hs using fun n : ℕ =>
      hf.exists_simpleFunc_eLpNorm_sub_lt (by simp) (ε := (n : ℝ≥0∞)⁻¹) (by simp)
    exact ⟨hf.aestronglyMeasurable, s, fun n => memLp_one_iff_integrable.mp (hs n),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) (fun n => (he n).le)⟩

theorem classes :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E),
    (AEStronglyMeasurable f μ ↔
      AEStronglyMeasurable[inferInstanceAs (MeasurableSpace (NullMeasurableSpace X μ))] f μ.completion) ∧
    (∀ g : X → E, f =ᵐ[μ] g ↔ f =ᵐ[μ.completion] g) ∧
    (∀ p : ℝ≥0∞, eLpNorm f p μ = eLpNorm f p μ.completion) ∧
    (Integrable f μ ↔ Integrable (f : NullMeasurableSpace X μ → E) μ.completion) ∧
    (D01_01.BochnerIntegrable μ f ↔ D01_01.BochnerIntegrable μ.completion f) := by
  intro X E m inst μ f
  obtain ⟨hm, hn, hp, he⟩ :=
    ExpandedFA.PartIV.VectorRadonNikodym.completion_invariant μ f
  exact ⟨hm, he, hn, memLp_one_iff_integrable.symm.trans
    ((hp 1).trans memLp_one_iff_integrable),
    (approx_iff μ f).trans ((hp 1).trans (approx_iff μ.completion f).symm)⟩

theorem setIntegral_eq :
  ∀ {X : Type u} {E : Type v} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ : Measure X) (f : X → E),
    AEStronglyMeasurable f μ → ∀ A : Set X, MeasurableSet A →
      (∫ x in A, f x ∂μ) = ∫ x in (A : Set (NullMeasurableSpace X μ)), f x ∂μ.completion := by
  intro X E m inst realE complete μ f hf A hA
  have hle : m ≤ inferInstanceAs (MeasurableSpace (NullMeasurableSpace X μ)) :=
    (C01_05.complete_extension μ).2.1
  have ht : μ.completion.trim hle = μ := by
    apply @Measure.ext X m
    intro B hB
    erw [trim_measurableSet_eq _ hB]
    rfl
  have hi : AEStronglyMeasurable[m] (A.indicator f) (μ.completion.trim hle) := by
    rw [ht]
    exact hf.indicator hA
  have h := integral_trim_ae hle hi
  erw [ht, integral_indicator hA, integral_indicator (hle A hA)] at h
  exact h.symm

end JointAnalysis.AN03.BochnerCompletion
