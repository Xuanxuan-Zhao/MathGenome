import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.SeminormMetric

open Filter Topology TopologicalSpace ExpandedFA.P1
namespace JointAnalysis.AN07.C03_01Spec

/-- Countable families are indexed by ℕ, allowing repetitions and zero seminorms. -/
def Criterion : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    LCS 𝕜 E →
    (MetrizableSpace E ↔ ∃ p : ℕ → Seminorm 𝕜 E, WithSeminorms p) ∧
    (MetrizableSpace E → ∃ p : ℕ → Seminorm 𝕜 E, WithSeminorms p ∧ Monotone p)

def Metric.{u,v} : Prop := SeminormMetricSpec.MetricResult.{u,v}
def Nets.{u,v,w} : Prop := SeminormMetricSpec.NetTests.{u,v,w}

def Completeness : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [T2Space E] (p : ℕ → Seminorm 𝕜 E) (hp : WithSeminorms p),
    letI := hp.isTopologicalAddGroup
    (∀ u : ℕ → E, (∀ n ε, 0 < ε → ∃ i, ∀ j ≥ i, ∀ k ≥ i, p n (u j - u k) < ε) →
      ∃ x, Tendsto u atTop (𝓝 x)) → TranslationComplete E

end JointAnalysis.AN07.C03_01Spec
