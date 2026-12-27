import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestStages
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.StrictSystem
import MathGenome.Internal.FourierSobolev.P102.U4.StrictLF

open P102.U4 TopologicalSpace Topology ExpandedFA.P1
namespace JointAnalysis.AN07.TestStages
open TestStagesSpec

theorem exhaustions : Exhaustions := ⟨existsTestExhaustion, exhaustionCofinality⟩

theorem stages : Stages := by
  intro d 𝕜 _ K
  obtain ⟨hT, hm, hl, hc, hp⟩ := fixedSupportFrechet d 𝕜 K
  refine ⟨⟨⟨inferInstance, hp.continuousSMul, hm, ?_⟩, hl⟩, hT, hp⟩
  unfold TranslationComplete
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  exact hc

theorem images : Images := by
  intro d 𝕜 _ Ω K h
  exact ⟨stageClosedEmbedding d 𝕜 Ω K h, range_stageInclusion 𝕜 h⟩

theorem formula : Formula := by
  intro d 𝕜 _ Ω K hK m f C hC
  rw [multiIndexSeminormFormula d 𝕜 K m f C hC]
  refine ⟨fun h α ha x _ => ?_, fun h α ha x hx => h α ha x (hK hx)⟩
  by_cases hx : x ∈ K
  · exact h α ha x hx
  let l := α.sort (· ≤ ·)
  have he := partialWord_ofFn f.contDiff l.get x
  rw [List.ofFn_get, f.iteratedFDeriv_zero_on_compl hx] at he
  change ‖partialWord f l x‖ ≤ C
  simpa [he] using hC

private theorem scalarContinuous {d : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)) :
    ContinuousSMul 𝕜 (TestSpace 𝕜 Ω) := by
  have hI : Continuous (fun f : TestSpace 𝕜 Ω => (RCLike.I : 𝕜) • f) := by
    convert (TestFunction.postcompCLM ((RCLike.I : 𝕜) • ContinuousLinearMap.id 𝕜 𝕜)
      (Ω := Ω) (n := ⊤)).continuous using 1
    funext f
    ext x
    rfl
  constructor
  have heq : (fun p : 𝕜 × TestSpace 𝕜 Ω => p.1 • p.2) =
      fun p => RCLike.re p.1 • p.2 + RCLike.im p.1 • ((RCLike.I : 𝕜) • p.2) := by
    funext p
    conv_lhs => rw [← RCLike.re_add_im p.1, add_smul, mul_smul]
    simp only [RCLike.ofReal_alg, smul_one_smul]
  rw [heq]
  exact ((RCLike.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((RCLike.continuous_im.comp continuous_fst).smul (hI.comp continuous_snd))

theorem strict : Strict := by
  intro d 𝕜 _ Ω e
  let j := fun n => (stageInclusion 𝕜 (e.subset_open n)).toLinearMap
  refine ⟨(StrictSystem.characterization j).mpr ⟨?_, ?_⟩, exhaustionTopology_eq d 𝕜 Ω e⟩
  · constructor
    · intro n
      have h := stages d 𝕜 (e.compact n)
      exact ⟨⟨inferInstance, h.2.2.continuousSMul⟩, h.1.2⟩
    · exact fun n => (stages d 𝕜 (e.compact n)).2.1
    · exact fun n => (stageClosedEmbedding d 𝕜 Ω _ (e.subset_open n)).injective
    · intro n
      have hn := e.monotone (Nat.le_succ n)
      let i : FixedSupport d 𝕜 (e.compact n) →L[𝕜] FixedSupport d 𝕜 (e.compact (n+1)) :=
        ContDiffMapSupportedIn.monoCLM 𝕜
      refine ⟨i.toLinearMap, fixedStageClosedEmbedding d 𝕜 _ _ hn, ?_⟩
      apply LinearMap.ext
      intro f
      have hi : (i f : Space d → 𝕜) = f := by
        simp [i, ContDiffMapSupportedIn.monoCLM_apply, hn]
      ext x
      exact congrFun hi x
    · intro f
      obtain ⟨n, g, hg⟩ := exhaustionStageCoverage d 𝕜 Ω e f
      exact ⟨n, g, hg⟩
  · apply le_antisymm
    · have hp : @WithSeminorms 𝕜 (TestSpace 𝕜 Ω) _ _ _ _
          (fun p : StepSeminorms j => p.val) (strictLimitTopology j) :=
        @WithSeminorms.mk _ _ _ _ _ _ _ (strictLimitTopology j) rfl
      apply continuous_id_iff_le.mp
      apply @WithSeminorms.continuous_of_continuous_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (strictLimitTopology j) hp (LinearMap.id : TestSpace 𝕜 Ω →ₗ[𝕜] _)
      intro p
      exact (exhaustionSeminormContinuity d 𝕜 Ω e p.val).mpr p.property
    · exact (D02_03.inductiveLimit.{0,0,0,0,0} j).2.2.2.1 _
        ⟨⟨inferInstance, scalarContinuous 𝕜 Ω⟩, inferInstance⟩
        (fun n => (stageInclusion 𝕜 (e.subset_open n)).continuous)

end JointAnalysis.AN07.TestStages
