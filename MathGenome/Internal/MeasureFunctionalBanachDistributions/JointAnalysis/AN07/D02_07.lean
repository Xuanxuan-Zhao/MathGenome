import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D02_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestStages
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BoundedSets
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Distributions.TestFunctionBoundedSets

open TopologicalSpace Topology Filter ExpandedFA.Distributions
namespace JointAnalysis.AN07.D02_07
open D02_07Spec

theorem boundedCriterion : BoundedCriterion := by
  intro d 𝕜 _ Ω B
  rw [BoundedSets.bounded_iff_isVonNBounded ℝ]
  constructor
  · intro hB
    let T := (testEquiv 𝕜 Ω).toContinuousLinearMap.restrictScalars ℝ
    have hT := hB.image T
    obtain ⟨e⟩ := exists_exhaustion d (coordOpen Ω)
    obtain ⟨N, hN⟩ := bounded_common_support e hT
    let K : Compacts (Space d) :=
      ⟨coordinates d ⁻¹' (e.compact N : Set (Domain d)),
        (coordinates d).toHomeomorph.isCompact_preimage.mpr (e.compact N).isCompact⟩
    have hK : (K : Set (Space d)) ⊆ Ω := fun _ hx => e.inside N hx
    refine ⟨K, hK, stageInclusion 𝕜 hK ⁻¹' B, Set.Subset.antisymm ?_
      (Set.image_preimage_subset _ _), ?_⟩
    · intro f hf
      have hr : f ∈ Set.range (stageInclusion 𝕜 hK) := by
        rw [(TestStages.images d 𝕜 Ω K hK).2]
        intro x hx
        by_contra hn
        exact hx (hN (T f) ⟨f, hf, rfl⟩ (subset_closure
          (show coordinates d x ∈ Function.support (T f) from hn)))
      obtain ⟨g, rfl⟩ := hr
      exact ⟨g, hf, rfl⟩
    · intro m
      apply (bounded_step_seminorms (coordCompact K) (coordSubset hK) hT m).mono
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨stepEquiv 𝕜 K f, ⟨stageInclusion 𝕜 hK f, hf, rfl⟩,
        (seminormComparison 𝕜 K f m).symm⟩
  · rintro ⟨K, hK, S, rfl, hS⟩
    have hs : Bornology.IsVonNBounded 𝕜 S :=
      (TestStages.stages d 𝕜 K).2.2.isVonNBounded_iff_seminorm_bddAbove.mpr hS
    exact (hs.image (stageInclusion 𝕜 hK)).restrict_scalars ℝ

theorem sequenceCriterion : SequenceCriterion := by
  intro d 𝕜 _ Ω u
  constructor
  · intro hu
    have hb := BoundedSets.convergent_sequence_bounded ℝ _ u 0 hu
    obtain ⟨K, hK, S, he, _⟩ := (boundedCriterion d 𝕜 Ω _).mp hb
    have hl (n : ℕ) : ∃ f, stageInclusion 𝕜 hK f = u n := by
      have hn := Set.mem_range_self (f := u) n
      rw [he] at hn
      exact Set.image_subset_range _ _ hn
    choose v hv using hl
    have eq : u = stageInclusion 𝕜 hK ∘ v := (funext hv).symm
    refine ⟨K, hK, v, eq, fun m => ?_⟩
    have ht : Tendsto v atTop (𝓝 0) := by
      apply (TestStages.images d 𝕜 Ω K hK).1.isInducing.tendsto_nhds_iff.mpr
      rwa [map_zero, ← eq]
    simpa only [map_zero, Function.comp_def] using
      ((TestStages.stages d 𝕜 K).2.2.continuous_seminorm m).continuousAt.tendsto.comp ht
  · rintro ⟨K, hK, v, rfl, hv⟩
    have ht : Tendsto v atTop (𝓝 0) := by
      apply ((TestStages.stages d 𝕜 K).2.2.tendsto_nhds v 0).mpr
      intro m ε hε
      simp only [sub_zero]
      exact (hv m).eventually_lt_const hε
    simpa only [map_zero] using (stageInclusion 𝕜 hK).continuous.continuousAt.tendsto.comp ht

theorem testFunctionLimit : TestFunctionLimit :=
  ⟨TestStages.formula, TestStages.stages, TestStages.exhaustions, TestStages.strict,
    boundedCriterion, sequenceCriterion⟩

end JointAnalysis.AN07.D02_07
