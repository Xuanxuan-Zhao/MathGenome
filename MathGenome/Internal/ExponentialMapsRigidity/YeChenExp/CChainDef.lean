import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChainDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Geometry
import Mathlib.Probability.Kernel.MeasurableIntegral

noncomputable section

open Set MeasureTheory

namespace YeChenExp

abbrev IsChainDomain : Specs.YeChenExp.CChainDef.IsChainDomain_type :=
  @Specs.YeChenExp.CChainDef.IsChainDomain

abbrev IsFiniteDomainChain : Specs.YeChenExp.CChainDef.IsFiniteDomainChain_type :=
  @Specs.YeChenExp.CChainDef.IsFiniteDomainChain

abbrev chainInitialRadius : Specs.YeChenExp.CChainDef.chainInitialRadius_type :=
  @Specs.YeChenExp.CChainDef.chainInitialRadius

abbrev chainTime : Specs.YeChenExp.CChainDef.chainTime_type :=
  @Specs.YeChenExp.CChainDef.chainTime

abbrev chainEndTime : Specs.YeChenExp.CChainDef.chainEndTime_type :=
  @Specs.YeChenExp.CChainDef.chainEndTime

abbrev IsChainInterpolation : Specs.YeChenExp.CChainDef.IsChainInterpolation_type :=
  @Specs.YeChenExp.CChainDef.IsChainInterpolation

abbrev chainChart : Specs.YeChenExp.CChainDef.chainMap_type :=
  @Specs.YeChenExp.CChainDef.chainChart

abbrev chainInverseChart : Specs.YeChenExp.CChainDef.chainMap_type :=
  @Specs.YeChenExp.CChainDef.chainInverseChart

abbrev chainTransition : Specs.YeChenExp.CChainDef.chainTransition_type :=
  @Specs.YeChenExp.CChainDef.chainTransition

abbrev chainInitialTransition : Specs.YeChenExp.CChainDef.chainMap_type :=
  @Specs.YeChenExp.CChainDef.chainInitialTransition

abbrev chainPoissonKernel : Specs.YeChenExp.CChainDef.chainPoissonKernel_type :=
  @Specs.YeChenExp.CChainDef.chainPoissonKernel

abbrev ChainDrivingKernel : Specs.YeChenExp.CChainDef.ChainDrivingKernel_type :=
  @Specs.YeChenExp.CChainDef.ChainDrivingKernel

abbrev IsChainDrivingProbability : Specs.YeChenExp.CChainDef.IsChainDrivingProbability_type :=
  @Specs.YeChenExp.CChainDef.IsChainDrivingProbability

abbrev chainTimeMeasure : Specs.YeChenExp.CChainDef.chainTimeMeasure_type :=
  @Specs.YeChenExp.CChainDef.chainTimeMeasure

abbrev chainDrivingMeasure : Specs.YeChenExp.CChainDef.chainDrivingMeasure_type :=
  @Specs.YeChenExp.CChainDef.chainDrivingMeasure

abbrev ChainInverseLipschitz : Specs.YeChenExp.CChainDef.ChainInverseLipschitz_type :=
  @Specs.YeChenExp.CChainDef.ChainInverseLipschitz

abbrev ChainMarkedLipschitz : Specs.YeChenExp.CChainDef.ChainMarkedLipschitz_type :=
  @Specs.YeChenExp.CChainDef.ChainMarkedLipschitz

abbrev ChainVariationFormulas : Specs.YeChenExp.CChainDef.ChainVariationFormulas_type :=
  @Specs.YeChenExp.CChainDef.ChainVariationFormulas

abbrev HasChainVariation : Specs.YeChenExp.CChainDef.HasChainVariation_type :=
  @Specs.YeChenExp.CChainDef.HasChainVariation

theorem chainDrivingKernel_weaklyMeasurable :
    Specs.YeChenExp.CChainDef.chainDrivingKernel_weaklyMeasurable_type := by
  intro ν f hf
  exact hf.measurable.stronglyMeasurable.integral_kernel.measurable

@[simp]
theorem chainPoissonKernel_zero : Specs.YeChenExp.CChainDef.chainPoissonKernel_zero_type := by
  intro ξ
  have hξ : ‖ξ.val‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.property
  simp [Specs.YeChenExp.CChainDef.chainPoissonKernel, hξ]

@[simp]
theorem chainChart_zero (U : ℝ → Set ℂ) (K : ℝ) : chainChart U K 0 = 0 := by
  classical
  change (Specs.YeChenExp.Geometry.normalizedRiemannPair (U K) 0).2 0 = 0
  unfold Specs.YeChenExp.Geometry.normalizedRiemannPair
  split
  next h =>
    obtain ⟨_, hpair, hforward, _⟩ := Classical.choose_spec h
    obtain ⟨_, _, _, _, hleft, _⟩ := hpair
    have hzero : (0 : ℂ) ∈ 𝔻 := Metric.mem_ball_self zero_lt_one
    simpa only [hforward] using hleft hzero
  next _ => rfl

end YeChenExp
