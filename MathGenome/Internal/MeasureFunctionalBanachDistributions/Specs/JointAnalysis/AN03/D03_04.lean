import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Radon
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

open Set MeasureTheory Filter
open scoped ENNReal Topology CompactlySupported
universe u
namespace Specs.JointAnalysis.AN03.D03_04

local instance {S : Type u} [TopologicalSpace S] : MeasurableSpace S := borel S
def vague_mass_iff : Prop :=
  ∀ {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    (ν : ℕ → Measure S) (μ : Measure S) [∀ n, IsFiniteMeasure (ν n)] [IsFiniteMeasure μ],
    (∀ n, D11.Ch18.isRadon (ν n)) → D11.Ch18.isRadon μ →
    ((∀ h : BoundedContinuousFunction S ℝ,
      Tendsto (fun n => ∫ x, h x ∂ν n) atTop (𝓝 (∫ x, h x ∂μ))) ↔
     (∀ g : C_c(S, ℝ), Tendsto (fun n => ∫ x, g x ∂ν n) atTop (𝓝 (∫ x, g x ∂μ))) ∧
     Tendsto (fun n => ν n univ) atTop (𝓝 (μ univ)))
end Specs.JointAnalysis.AN03.D03_04
