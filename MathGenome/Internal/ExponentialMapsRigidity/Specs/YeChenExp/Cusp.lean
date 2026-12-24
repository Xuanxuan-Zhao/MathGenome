import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Specs.YeChenExp.Cusp

open Set Geometry

/-- Comparison with the cusp density at an isolated finite puncture. -/
def hyperbolicDensity_finite_cusp_type : Prop :=
  ∀ {U : Set ℂ} {p q : ℂ}, IsOpen U → p ≠ q → p ∉ U → q ∉ U →
    (∃ R : ℝ, 0 < R ∧ {z : ℂ | 0 < ‖z - p‖ ∧ ‖z - p‖ < R} ⊆ U) →
    ∃ ε c C : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ z : ℂ, 0 < ‖z - p‖ → ‖z - p‖ < ε →
        z ∈ U ∧
        c / (‖z - p‖ * Real.log (1 / ‖z - p‖)) ≤ hyperbolicDensity U z ∧
        hyperbolicDensity U z ≤ C / (‖z - p‖ * Real.log (1 / ‖z - p‖))

/-- Comparison with the cusp density at infinity in a finitely punctured plane. -/
def hyperbolicDensity_infinite_cusp_type : Prop :=
  ∀ {Z : Set ℂ}, Z.Finite → (∃ p ∈ Z, ∃ q ∈ Z, p ≠ q) →
    ∃ R c C : ℝ, 1 < R ∧ 0 < c ∧ 0 < C ∧
      ∀ z : ℂ, R < ‖z‖ →
        z ∈ Zᶜ ∧
        c / (‖z‖ * Real.log ‖z‖) ≤ hyperbolicDensity Zᶜ z ∧
        hyperbolicDensity Zᶜ z ≤ C / (‖z‖ * Real.log ‖z‖)

/-- Uniform positive lower bound on bounded parts of the twice-punctured plane. -/
def hyperbolicDensity_two_punctures_bounded_type : Prop :=
  ∀ {p q : ℂ}, p ≠ q → ∀ R : ℝ,
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ ({p, q} : Set ℂ)ᶜ,
      ‖z‖ ≤ R → c ≤ hyperbolicDensity ({p, q} : Set ℂ)ᶜ z

end Specs.YeChenExp.Cusp
