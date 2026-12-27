import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D02_03
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

open ExpandedFA.P1
open scoped ComplexOrder

namespace JointAnalysis.AN07.D02_03

open D02_03Spec

theorem continuous_of_steps {𝕜 I : Type*} [RCLike 𝕜] {X : I → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module 𝕜 (X i)]
    [∀ i, TopologicalSpace (X i)]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    (j : ∀ i, X i →ₗ[𝕜] E)
    {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [t : TopologicalSpace F] (h : LCS 𝕜 F) (T : E →ₗ[𝕜] F)
    (hT : ∀ i, Continuous (T.comp (j i))) :
    @Continuous E F (limitTopology j) t T := by
  let := limitTopology j
  have hp : WithSeminorms (family j) := ⟨rfl⟩
  have := hp.isTopologicalAddGroup
  have := h.1.1
  have := h.1.2
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 F := by
    apply (locallyConvexSpace_iff_exists_convex_subset 𝕜 F).mpr
    intro x U hU
    obtain ⟨s, hs, hc, hsub⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset ℝ F).mp h.2 x U hU
    exact ⟨s, hs, convex_of_nonneg_surjective_algebraMap 𝕜
      (fun _ => RCLike.nonneg_iff_exists_ofReal.mp) hc, hsub⟩
  have hq : WithSeminorms (gaugeSeminormFamily 𝕜 F) := with_gaugeSeminormFamily
  apply (hq.continuous_iff_continuous_comp T).mpr
  intro s
  exact hp.continuous_seminorm ⟨(gaugeSeminormFamily 𝕜 F s).comp T,
    fun i => (hq.continuous_seminorm s).comp (hT i)⟩

theorem inductiveLimit : InductiveLimit := by
  intro 𝕜 I _ X _ _ _ _ E _ _ _ _ j
  let := limitTopology j
  have hp : WithSeminorms (family j) := ⟨rfl⟩
  have := hp.isTopologicalAddGroup
  have hj : ∀ i, Continuous (j i) :=
    fun i => (hp.continuous_iff_continuous_comp (j i)).mpr fun p => p.property i
  refine ⟨⟨⟨hp.isTopologicalAddGroup, hp.continuousSMul⟩, hp.toLocallyConvexSpace⟩,
    hj, ?_, ?_, ?_⟩
  · constructor
    · intro h
      exact hp.separating_of_T1
    · intro h
      have := hp.T1_of_separating h
      infer_instance
  · intro t ht htj
    exact continuous_id_iff_le.mp
      (continuous_of_steps j (t := t) ht LinearMap.id htj)
  · intro F _ _ _ _ _ hF
    refine ⟨fun T => ⟨fun hT i => hT.comp (hj i), continuous_of_steps j hF T⟩, ?_⟩
    intro _ _ a ha g hg hcompat
    obtain ⟨T, hT, hu⟩ := ha.2 F g hcompat
    refine ⟨T, ⟨continuous_of_steps j hF T ?_, hT⟩, fun S hS => hu S hS.2⟩
    intro i
    rw [hT i]
    exact hg i

end JointAnalysis.AN07.D02_03
