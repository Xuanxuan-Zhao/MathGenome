import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch01.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open D12Complex

/-- AN04-C04-03. Uniqueness concerns the restriction to the plane domain. -/
def Specs.FourVolumeAnalysis.AN04.normalizedRiemannMapping : Prop :=
  ∀ Ω : Set ℂ, IsDomain Ω → IsSimplyConnected Ω → Ω ≠ Set.univ →
    ∀ a ∈ Ω, ∃ F : ℂ → ℂ,
      (IsBiholomorphism Ω (Metric.ball 0 1) F ∧ F a = 0 ∧
        ∃ t : ℝ, 0 < t ∧ deriv F a = (t : ℂ)) ∧
      ∀ G : ℂ → ℂ,
        (IsBiholomorphism Ω (Metric.ball 0 1) G ∧ G a = 0 ∧
          ∃ t : ℝ, 0 < t ∧ deriv G a = (t : ℂ)) →
        Set.EqOn G F Ω
