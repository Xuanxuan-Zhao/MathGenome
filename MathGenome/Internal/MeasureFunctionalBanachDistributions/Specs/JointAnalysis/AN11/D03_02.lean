import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ConeDecay

namespace JointAnalysis.AN11.Expected
open TopologicalSpace P102.U4

def cutoffDecay : Prop :=
  ∀ {d : ℕ} (w : DistributionSpace ℂ (Ambient d)) (h : IsCompact (relativeSupport w))
    (Γ Γ' : Set (Space d)), IsOpenConeValue Γ →
    RapidDecayOnValue (compactFourierValue w h) Γ →
    (∀ ξ ∈ Γ', ∀ t : ℝ, 0 < t → t • ξ ∈ Γ') →
    IsClosed (Γ' ∩ Metric.sphere 0 1) → Γ' ∩ Metric.sphere 0 1 ⊆ Γ →
    ∀ a : WholeTests d ℂ, RapidDecayOnValue (localizedFourierValue w a) Γ'

/-- The cone consists of all positive multiples of directions in L.
Closedness in the unit sphere is equivalent to ambient closedness here. -/
def wavefrontCutoffDecay : Prop :=
  ∀ {d : ℕ} {Ω : Opens (Space d)} (u : DistributionSpace ℂ Ω)
    (K L : Set (Space d)), IsCompact K → K ⊆ Ω →
    IsClosed L → L ⊆ Metric.sphere 0 1 →
    Disjoint (K ×ˢ L) (wavefrontSetValue u) →
    ∀ a : TestSpace ℂ Ω, tsupport a ⊆ K →
      RapidDecayOnValue (localizedFourierValue u a)
        {ξ | ∃ v ∈ L, ∃ t : ℝ, 0 < t ∧ ξ = t • v}

end JointAnalysis.AN11.Expected
