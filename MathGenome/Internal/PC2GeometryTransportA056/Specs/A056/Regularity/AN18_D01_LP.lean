import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_RADIAL
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace A056.Varifold.CurvatureSpec

def localRepresentation {N m : ℕ} {U : Set (E N)} (V : Varifold U m)
    (a : E N) (R : ℝ) (lam : LocalVectorMeasure U (E N)) (H : U → E N) : Prop :=
  ∀ (W : RCOpen U) (s : Set U), MeasurableSet s →
    s ⊆ {x : U | ‖x.val - a‖ < R} → s ⊆ W.val →
    lam.val W s = ∫ x in s, H x ∂V.weight

def finiteP : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (a : E N) (R : ℝ),
  V.admissibleRadius a R →
  ∀ lam : LocalVectorMeasure U (E N), V.HasNegativeFirstVariation lam →
  ∀ H : U → E N, localRepresentation V a R lam H →
  ∀ p : ℝ, (m : ℝ) < p →
  let μ := V.weight.restrict {x : U | ‖x.val - a‖ < R}
  MemLp H (ENNReal.ofReal p) μ →
  let L := (eLpNorm H (ENNReal.ofReal p) μ).toReal
  let α := 1 - (m : ℝ) / p
  MonotoneOn (fun t : ℝ => (V.massRatio a t).toReal ^ (1/p) + L / (p*α) * t^α)
    (Ioo 0 R) ∧ V.HasTheta a (V.theta a) ∧ V.theta a < ∞

def bounded : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (a : E N) (R : ℝ),
  V.admissibleRadius a R →
  ∀ lam : LocalVectorMeasure U (E N), V.HasNegativeFirstVariation lam →
  ∀ H : U → E N, localRepresentation V a R lam H →
  ∀ A : ℝ, AEStronglyMeasurable H (V.weight.restrict {x : U | ‖x.val - a‖ < R}) →
  (∀ᵐ x ∂V.weight.restrict {x : U | ‖x.val - a‖ < R}, ‖H x‖ ≤ A) →
  MonotoneOn (fun t => Real.exp (A*t) * (V.massRatio a t).toReal) (Ioo 0 R) ∧
    V.HasTheta a (V.theta a) ∧ V.theta a < ∞

end A056.Varifold.CurvatureSpec
