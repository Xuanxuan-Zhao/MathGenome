import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

open Filter MeasureTheory
open Specs.YeChenExp.Base (planeArea T)
open Specs.YeChenExp.Field
open scoped ENNReal

namespace Specs.YeChenExp.LineEquivalence

/-- A geometric field gives an invariant coefficient with exact modulus on
the same support. Squaring a unit tangent vector gives its value there. -/
def coefficient_of_geometric_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (E : Set ℂ) (L : ℂ → LineDirection),
    InvariantGeometricLineFieldOn (Exp.f c) (Julia.J c) E L →
    ∃ μ : ℂ → ℂ, InvariantLineFieldOn (Exp.f c) (Julia.J c) μ ∧
      (∀ z, ‖μ z‖ = E.indicator (fun _ => (1 : ℝ)) z) ∧
      ∀ z ∈ E, ∃ u : T, lineDirection u = L z ∧ μ z = (u : ℂ) ^ 2

/-- An invariant coefficient with an almost-everywhere modulus condition
has an invariant geometric field and an exact representative on the same support. -/
def geometric_of_coefficient_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (E : Set ℂ) (μ : ℂ → ℂ),
    E ⊆ Julia.J c → NullMeasurableSet E planeArea → 0 < planeArea E →
    AEMeasurable μ planeArea →
    (fun z => ‖μ z‖) =ᵐ[planeArea] E.indicator (fun _ => (1 : ℝ)) →
    InvariantCoefficient (Exp.f c) μ →
    ∃ (ν : ℂ → ℂ) (L : ℂ → LineDirection),
      ν =ᵐ[planeArea] μ ∧ AEMeasurable ν planeArea ∧ InvariantCoefficient (Exp.f c) ν ∧
      (∀ z, ‖ν z‖ = E.indicator (fun _ => (1 : ℝ)) z) ∧
      InvariantGeometricLineFieldOn (Exp.f c) (Julia.J c) E L ∧
      ∀ z ∈ E, ∃ u : T, lineDirection u = L z ∧ ν z = (u : ℂ) ^ 2

/-- The two formulations of existence of an invariant line field on the Julia set. -/
def invariant_line_field_iff_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 →
    ((∃ (E : Set ℂ) (L : ℂ → LineDirection),
      InvariantGeometricLineFieldOn (Exp.f c) (Julia.J c) E L) ↔
    (∃ μ : ℂ → ℂ, InvariantLineFieldOn (Exp.f c) (Julia.J c) μ))

end Specs.YeChenExp.LineEquivalence
