import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GaussianCrossing

noncomputable section
open MeasureTheory Set Real Filter Topology
namespace AN15.Gaussian

def NegativeMass : Prop := ∀ β : ℝ, β < 0 →
  Tendsto (fun L => mass L β / √(2 * π / L)) atTop (𝓝 1)

def NegativeTail : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ f : ℝ → E, Regular 2 f → ∀ β : ℝ, β < 0 →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
    ‖tail L β f - √(2 * π / L) • f 0‖ ≤ C / (L * √L)

def endpointFactor (L β : ℝ) :=
  ∫ v in Ioi (0 : ℝ), exp (-v - v^2 / (2 * L * β^2))

def PositiveMass : Prop := ∀ β : ℝ, 0 < β →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
    mass L β = weight L β / (L * β) * endpointFactor L β ∧
    |endpointFactor L β - 1| ≤ C / L

def PositiveTail : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
  ∀ f : ℝ → E, Regular 2 f → ∀ β : ℝ, 0 < β →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
    ‖tail L β f - (weight L β / (L * β)) • f β‖ ≤ weight L β * (C / L^2)

end AN15.Gaussian
