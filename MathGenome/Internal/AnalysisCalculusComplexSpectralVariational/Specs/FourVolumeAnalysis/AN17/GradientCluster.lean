import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_04
import Mathlib.Analysis.Calculus.Gradient.Basic

open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section
namespace FourVolumeAnalysis.AN17
local notation "V" n:arg => EuclideanSpace ℝ (Fin n)

def gradientLimitsType : Type :=
  ∀ {n : ℕ}, Set (V n) → (V n → ℝ) → V n → Set (V n)

def gradientLimits : gradientLimitsType :=
  fun U f x => {p | ∃ y : ℕ → _, (∀ j, y j ∈ U ∧ DifferentiableAt ℝ f (y j)) ∧
    Tendsto y atTop (𝓝 x) ∧ Tendsto (fun j => gradient f (y j)) atTop (𝓝 p)}

def gradientClusterStatement : Prop :=
  ∀ {n : ℕ} (U : Set (V n)) (hU : IsOpen U) (f : V n → ℝ)
    (hf : LocallyLipschitzOn U f) (x : V n) (hx : x ∈ U),
    (gradientLimits U f x).Nonempty ∧ IsCompact (gradientLimits U f x) ∧
    ∀ d : V n, ∃ m : ℝ, IsGreatest ((fun p => ⟪p, d⟫) '' gradientLimits U f x) m ∧
      Tendsto (fun r => sSup ((fun y => ⟪gradient f y, d⟫) ''
        {y | y ∈ U ∧ DifferentiableAt ℝ f y ∧ y ∈ ball x r})) (𝓝[>] 0) (𝓝 m) ∧
      m ≤ clarkeDerivative U hU f hf x hx d

end FourVolumeAnalysis.AN17
