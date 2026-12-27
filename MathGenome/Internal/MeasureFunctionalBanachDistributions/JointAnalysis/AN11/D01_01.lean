import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D01_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VectorTesting

open TopologicalSpace P102.U4 Filter Bornology Set
open scoped Topology Uniformity
namespace JointAnalysis.AN11.D01_01

theorem testing : D01_01Spec.testingType :=
  ⟨VectorTesting.test, VectorTesting.schwartz⟩

/-- In the complete space of functions with bounded convergence, linearity
is closed pointwise and continuity on each bounded set is closed uniformly. -/
theorem complete_of_continuousOn_bounded
    {A E : Type*} [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
    [ContinuousSMul ℂ A] [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E] [CompleteSpace E]
    (h : ∀ T : A →ₗ[ℂ] E, (∀ s : Set A, IsVonNBounded ℂ s → ContinuousOn T s) →
      Continuous T) : CompleteSpace (A →L[ℂ] E) := by
  let B := {s : Set A | IsVonNBounded ℂ s}
  have hi : IsUniformInducing (fun T : A →L[ℂ] E => UniformOnFun.ofFun B (⇑T)) :=
    UniformConvergenceCLM.isUniformInducing_coeFn (RingHom.id ℂ) E B
  apply (completeSpace_iff_isComplete_range hi).mpr
  apply IsClosed.isComplete
  refine isClosed_iff_forall_filter.mpr fun f l _ hl hlf => ?_
  have hu : Continuous (UniformOnFun.toFun B (β := E)) :=
    (UniformOnFun.uniformContinuous_toFun (𝔖 := B) sUnion_isVonNBounded_eq_univ).continuous
  have hp := (LinearMap.isClosed_range_coe A E (RingHom.id ℂ)).mem_of_tendsto
    (hu.continuousAt.tendsto.mono_left hlf) (by
      filter_upwards [le_principal_iff.mp hl] with g hg
      obtain ⟨T, rfl⟩ := hg
      exact ⟨T.toLinearMap, rfl⟩)
  obtain ⟨T, hT⟩ := hp
  have hc : Continuous T := by
    apply h T
    intro s hs
    rw [hT]
    rw [← tendsto_id', UniformOnFun.tendsto_iff_tendstoUniformlyOn] at hlf
    apply (hlf s hs).continuousOn
    apply Eventually.frequently
    filter_upwards [le_principal_iff.mp hl] with g hg
    obtain ⟨S, rfl⟩ := hg
    exact S.continuous.continuousOn
  exact ⟨⟨T, hc⟩, (UniformOnFun.toFun B).injective hT⟩

theorem complete : D01_01Spec.completeType := by
  intro E _ _ _ _ _ _ _ _ _ _ d
  constructor
  · intro U
    have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
    apply complete_of_continuousOn_bounded
    intro T hT
    apply (finalTopology d ℂ U E T).mpr
    intro K hK
    have := (fixedSupportFrechet d ℂ K).2.1
    have hs : Topology.IsCoherentWith {s : Set (FixedSupport d ℂ K) | IsVonNBounded ℂ s} :=
      .of_seq fun _ _ hu => (hu.isVonNBounded_range ℂ).insert _
    apply hs.continuous_iff.mpr
    intro s h
    exact (hT _ (IsVonNBounded.image h (stageInclusion ℂ hK))).comp
      (stageInclusion ℂ hK).continuous.continuousOn (mapsTo_image _ _)
  · have := (Schwartz.frechet d).2.2.2.1
    infer_instance

end JointAnalysis.AN11.D01_01
