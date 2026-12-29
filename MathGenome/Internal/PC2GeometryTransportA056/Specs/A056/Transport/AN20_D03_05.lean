import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_02

open MeasureTheory
namespace A056.OT.Spec

/-- AN-20, Theorem 3.4.5. The moment witnesses put arbitrary laws on
the compact space into the domain of the Wasserstein distance. -/
def transportEntropy : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : ℝ} (m : ProbabilityMeasure X), 0 < K → WeakCDInfinity K m →
    ∀ μ : ProbabilityMeasure X, ∃ (hμ : HasFiniteMoment 2 μ) (hm : HasFiniteMoment 2 m),
      ((Wp (p := 2) (hp := by norm_num) ⟨μ, hμ⟩ ⟨m, hm⟩ ^ 2 : ℝ) : EReal) ≤
        ((2 / K : ℝ) : EReal) * relativeEntropy μ m

end A056.OT.Spec
