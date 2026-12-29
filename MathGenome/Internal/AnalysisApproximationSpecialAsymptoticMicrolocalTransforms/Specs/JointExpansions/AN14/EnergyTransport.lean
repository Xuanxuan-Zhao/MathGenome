import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.Energies
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GermChains
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Exp

open Filter Set Topology
namespace JointExpansions.AN14
open Painleve

def Expected.energyDerivative : Prop :=
  ∀ (e : EnergyRow) (p : Parameters) (P : ℂ → ℂ → ℂ) (y : ℂ → ℂ) (x : ℂ),
    RegularAt e.equation p x y → e.regular x (y x) →
    deriv (e.m x) (y x) + 2 * A e.equation x (y x) * e.m x (y x) = 0 →
    DifferentiableAt ℂ (Function.uncurry P) (x, y x) →
    e.PrimitiveAt p P x (y x) → e.CorrectedEquationAt p P y x

/-- The chain can stop short of its endpoint. Values at removable singularities
are those of the continued germs, independently of representative choices. -/
def Expected.energyTransport : Prop :=
  ∀ {s : Set ℝ} {γ : ℝ → ℂ} {U L J : ℝ → ℂ → ℂ} {M : ℝ},
    MerChain s γ U → HolChain s γ L → HolChain s γ J →
    (∀ t ∈ s, ‖L t (γ t)‖ ≤ M ∧ ‖J t (γ t)‖ ≤ M ∧
      ∀ᶠ z in 𝓝[≠] (γ t), deriv (U t) z = L t z * U t z + J t z) →
    ∃ v : ℝ → ℂ, (∀ t ∈ s, sphericalValue (U t) (γ t) = some (v t)) ∧
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ s → BoundedVariationOn γ (Icc a b) →
        let ℓ := (eVariationOn γ (Icc a b)).toReal
        ‖v b‖ ≤ (‖v a‖ + M * ℓ) * Real.exp (M * ℓ)

end JointExpansions.AN14
