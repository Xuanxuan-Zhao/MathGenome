import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C01_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_08

open TopologicalSpace Topology Filter JointAnalysis.AN07

namespace JointAnalysis.AN11.C01_01

theorem testTopology : C01_01Spec.TestTopology := by
  intro d U
  refine ⟨D02_08.completeness d ℂ U, ?_, ?_⟩
  · intro K h
    obtain ⟨hF, _, hp⟩ := TestStages.stages d ℂ K
    exact ⟨hF, hp, TestStages.formula d ℂ U K h⟩
  intro e
  obtain ⟨hs, ht⟩ := TestStages.strict d ℂ U e
  refine ⟨hs, ht, fun e' => ht.symm.trans (TestStages.strict d ℂ U e').2, ?_, ?_⟩
  · intro K h
    obtain ⟨n, hn⟩ := TestStages.exhaustions.2 d U e K h
    exact ⟨n + 1, Set.Subset.trans hn (e.subset_interior_succ n)⟩
  · exact (D02_05.closedStepsAndBoundedSets _ hs).2.2

theorem convergence : C01_01Spec.Convergence := by
  intro d U u f
  constructor
  · intro hu
    have hb := BoundedSets.convergent_sequence_bounded ℝ _ u f hu
    obtain ⟨K, h, S, he, _⟩ := (D02_07.boundedCriterion d ℂ U _).mp hb
    have hr (n : ℕ) : u n ∈ Set.range (P102.U4.stageInclusion ℂ h) := by
      have hn := Set.mem_range_self (f := u) n
      rw [he] at hn
      exact Set.image_subset_range _ _ hn
    have hi := (TestStages.images d ℂ U K h).1
    obtain ⟨g, hg⟩ := hi.isClosed_range.mem_of_tendsto hu (Eventually.of_forall hr)
    choose v hv using hr
    have eq : u = P102.U4.stageInclusion ℂ h ∘ v := (funext hv).symm
    refine ⟨K, h, v, g, eq, hg, fun m => ?_⟩
    have ht : Tendsto v atTop (𝓝 g) := by
      apply hi.isInducing.tendsto_nhds_iff.mpr
      rwa [hg, ← eq]
    have hd : Tendsto (fun n => v n - g) atTop (𝓝 0) := by
      simpa only [sub_self] using ht.sub (tendsto_const_nhds (x := g))
    simpa only [map_zero, Function.comp_def] using
      ((TestStages.stages d ℂ K).2.2.continuous_seminorm m).continuousAt.tendsto.comp hd
  · rintro ⟨K, h, v, g, rfl, rfl, hv⟩
    have ht : Tendsto v atTop (𝓝 g) := by
      apply ((TestStages.stages d ℂ K).2.2.tendsto_nhds v g).mpr
      exact fun m _ hε => (hv m).eventually_lt_const hε
    exact (P102.U4.stageInclusion ℂ h).continuous.continuousAt.tendsto.comp ht

end JointAnalysis.AN11.C01_01
