import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.ProductTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestOrder
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrongKernel

noncomputable section
open TopologicalSpace P102.U4 Bornology
namespace JointAnalysis.AN07

theorem operatorSeparate : Expected.OperatorSeparate := by
  intro a b U V A
  exact ⟨fun g => (StrongDual.evaluation ℂ (TestSpace ℂ V) g).comp A.continuous,
    fun f => (A f).continuous⟩

variable {a b : ℕ} {U : Opens (Space a)} {V : Opens (Space b)}
  (K : DistributionSpace ℂ (productOpen U V))

private theorem rectangleBound
    {I : Compacts (Space a)} {J : Compacts (Space b)}
    (hI : (I : Set (Space a)) ⊆ U) (hJ : (J : Set (Space b)) ⊆ V) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FixedSupport a ℂ I, ∀ g : FixedSupport b ℂ J,
      ‖K (productTest (stageInclusion ℂ hI f) (stageInclusion ℂ hJ g))‖ ≤
        C * (coordinateSupSeminorm ℂ I m f * coordinateSupSeminorm ℂ J m g) := by
  have h : (productCompact I J : Set (Space (a+b))) ⊆ productOpen U V :=
    fun _ hz => ⟨hI hz.1, hJ hz.2⟩
  obtain ⟨m,C,hC,H⟩ := (JointAnalysis.AN07.localOrder _ ℂ _ K.toLinearMap).mp
    K.continuous (productCompact I J) h
  exact ⟨m,C,hC,fun f g => (H (productStage f g)).trans
    (mul_le_mul_of_nonneg_left (productStage_bound f g m) hC)⟩


private def kernelLinear : TestSpace ℂ U →ₗ[ℂ] DistributionSpace ℂ V where
  toFun f := {
    toLinearMap := K.toLinearMap.comp (productTestLinear ℂ U V f)
    cont := by
      apply (JointAnalysis.AN07.localOrder b ℂ V _).mpr
      intro J hJ
      let I : Compacts (Space a) := ⟨tsupport f, f.hasCompactSupport⟩
      have hI : (I : Set (Space a)) ⊆ U := f.tsupport_subset
      let u : FixedSupport a ℂ I :=
        ⟨f, f.contDiff, fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
      obtain ⟨m,C,hC,H⟩ := rectangleBound K hI hJ
      refine ⟨m,C * coordinateSupSeminorm ℂ I m u,
        mul_nonneg hC (apply_nonneg _ _), fun g => ?_⟩
      rw [mul_assoc]
      exact H u g }
  map_add' f g := by
    ext x
    change K (productTestLinear ℂ U V (f + g) x) =
      K (productTestLinear ℂ U V f x) + K (productTestLinear ℂ U V g x)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' c f := by
    ext x
    change K (productTestLinear ℂ U V (c • f) x) = c • K (productTestLinear ℂ U V f x)
    rw [map_smul, LinearMap.smul_apply, map_smul]

private theorem uniformBound (M : Set (TestSpace ℂ V)) (hM : IsVonNBounded ℂ M)
    (I : Compacts (Space a)) (hI : (I : Set (Space a)) ⊆ U) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FixedSupport a ℂ I,
      StrongDualSpec.qValue ℂ _ M (kernelLinear K (stageInclusion ℂ hI f)) ≤
        C * coordinateSupSeminorm ℂ I m f := by
  obtain ⟨J,hJ,S,e,hS⟩ := (D02_07.boundedCriterion b ℂ V M).mp
    ((BoundedSets.bounded_iff_isVonNBounded ℂ M).mpr hM)
  obtain ⟨m,C,hC,H⟩ := rectangleBound K hI hJ
  obtain ⟨D,hD⟩ := hS m
  have hCD := mul_nonneg hC (le_max_left (0 : ℝ) D)
  refine ⟨m,C * max 0 D,hCD,fun f => ?_⟩
  rw [(StrongDual.formula ℂ _ M hM _).2]
  refine Real.iSup_le ?_ (mul_nonneg hCD (apply_nonneg _ _))
  intro g
  have hg := (Set.ext_iff.mp e g.val).mp g.property
  obtain ⟨v,hv,he⟩ := hg
  rw [← he, mul_assoc, mul_comm (max 0 D)]
  exact (H f v).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((hD (Set.mem_image_of_mem _ hv)).trans (le_max_right _ _))
      (apply_nonneg _ _)) hC)

private theorem kernelLinear_continuous : Continuous (kernelLinear K) := by
  let : ContinuousSMul ℝ (DistributionSpace ℂ V) := IsScalarTower.continuousSMul ℂ
  apply (TestFunction.continuous_iff_continuous_comp (kernelLinear K)).mpr
  intro I hI
  have hq : WithSeminorms (fun M : StrongDualSpec.Tests ℂ (TestSpace ℂ V) =>
      StrongDualSpec.qValue ℂ _ M.val) := StrongDual.generates ℂ _
  apply WithSeminorms.continuous_of_isBounded (TestStages.stages a ℂ I).2.2 hq
    ((kernelLinear K).comp (stageInclusion ℂ hI).toLinearMap)
  intro M
  obtain ⟨m,C,hC,H⟩ := uniformBound K M.val M.property.1 I hI
  refine ⟨{m}, ⟨C,hC⟩, ?_⟩
  rw [Finset.sup_singleton]
  exact H

def kernelOperator : TestSpace ℂ U →L[ℂ] DistributionSpace ℂ V :=
  ⟨kernelLinear K, kernelLinear_continuous K⟩

theorem kernelOperator_apply (f : TestSpace ℂ U) (g : TestSpace ℂ V) :
    kernelOperator K f g = K (productTest f g) := rfl

theorem strongKernel : Expected.StrongKernel := by
  intro a b U V K
  obtain ⟨h₁,h₂⟩ := operatorSeparate a b U V (kernelOperator K)
  exact ⟨productTestLinear ℂ U V, fun _ _ _ => rfl, h₁,h₂,
    kernelOperator K, kernelOperator_apply K, uniformBound K⟩

end JointAnalysis.AN07
