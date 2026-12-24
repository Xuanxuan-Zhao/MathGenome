import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open Set Filter MeasureTheory
open scoped ENNReal

namespace Specs.YeChenExp.AreaDefect

open Base Geometry

/-- Increasing finite invariant puncture sets with dense union. -/
def dense_forward_invariant_punctures_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → Julia.J c = univ →
    ∃ Z : ℕ → Finset ℂ, Monotone Z ∧
      (∀ n, 2 ≤ (Z n).card ∧ 0 ∉ Z n ∧ MapsTo (Exp.f c) (↑(Z n)) (↑(Z n))) ∧
      Dense (⋃ n, (↑(Z n) : Set ℂ))

/-- The pullback comparison holds almost everywhere. Inserting the omitted value
increases the density throughout the smaller domain and adds total area 2π. -/
def puncture_density_comparison_type : Prop := by
  classical
  exact ∀ {c : ℂ}, c ≠ 0 → ∀ Z : Finset ℂ, 2 ≤ Z.card → 0 ∉ Z →
    MapsTo (Exp.f c) (↑Z) (↑Z) →
    let U : Set ℂ := (↑Z)ᶜ
    let V : Set ℂ := (↑(insert 0 Z : Finset ℂ))ᶜ
    (∀ᵐ z ∂planeArea,
      hyperbolicDensity U z ≤ hyperbolicDensity V (Exp.f c z) * ‖deriv (Exp.f c) z‖) ∧
    (∀ z ∈ V, hyperbolicDensity U z ≤ hyperbolicDensity V z) ∧
    (∫⁻ z, (hyperbolicAreaDensity V z - hyperbolicAreaDensity U z) ∂planeArea) =
      ENNReal.ofReal (2 * Real.pi)

/-- A bound in the metric associated to any one puncture set. -/
def puncture_area_defect_bound_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ Z : Finset ℂ, 2 ≤ Z.card → 0 ∉ Z →
    MapsTo (Exp.f c) (↑Z) (↑Z) →
    ∀ Y : Set ℂ, MeasurableSet Y → MapsTo (Exp.f c) Y Y → InjOn (Exp.f c) Y →
      (∫⁻ z in Y \ Exp.f c '' Y, hyperbolicAreaDensity (↑Z : Set ℂ)ᶜ z ∂planeArea) ≤
        ENNReal.ofReal (2 * Real.pi)

/-- Increasing finite puncture sets with dense union force divergence of the
curvature minus one densities at every point of the common domain. -/
def dense_punctures_density_tendsto_type : Prop :=
  ∀ Z : ℕ → Finset ℂ, Monotone Z → (∀ n, 2 ≤ (Z n).card) →
    Dense (⋃ n, (↑(Z n) : Set ℂ)) →
    ∀ z ∉ ⋃ n, (↑(Z n) : Set ℂ),
      Tendsto (fun n => hyperbolicDensity (↑(Z n) : Set ℂ)ᶜ z) atTop atTop

/-- An injective forward invariant Borel set is covered by its image modulo a null set. -/
def injective_forward_invariant_diff_null_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → Julia.J c = univ →
    ∀ Y : Set ℂ, MeasurableSet Y → MapsTo (Exp.f c) Y Y → InjOn (Exp.f c) Y →
      planeArea (Y \ Exp.f c '' Y) = 0

end Specs.YeChenExp.AreaDefect
