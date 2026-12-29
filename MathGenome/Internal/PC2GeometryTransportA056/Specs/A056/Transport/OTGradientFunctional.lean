import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTContinuityEquation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTACData
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ContDiff
namespace A056.OT.Dynamic
open A056.Transport

abbrev Law₂ (n : ℕ) := Pp (E n) 2 one_le_two
variable {n : ℕ}

def moment (K : Kernel ℝ (E n)) (φ : E n → ℝ) (t : ℝ) := ∫ x, φ x ∂K t

def rms {X V : Type} [MeasurableSpace X] [NormedAddCommGroup V]
    (ν : Measure X) (f : X → V) := Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂ν)

/-- The algebraic span records both the field and the proposed integrand.
No uniqueness on equivalence classes is built into the definition. -/
def gradientPairs (K : Kernel ℝ (E n)) :
    Submodule ℝ (Velocity n × (ℝ → ℝ)) :=
  Submodule.span ℝ {p | ∃ (φ : E n → ℝ) (c : ℝ → ℝ),
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ Measurable c ∧
    (∃ B, ∀ t, ‖c t‖ ≤ B) ∧
    p = ((fun z => c z.1 • gradient φ z.2), fun t => c t * deriv (moment K φ) t)}

def Spec.gradientFunctional : Prop :=
  ∀ {n : ℕ} {a b : ℝ}, a ≤ b →
  ∀ (μ : Curve n a b) (K : Kernel ℝ (E n)), Represents μ K →
  ∀ [m : MetricSpace (Law₂ n)], m.dist = Wp →
  ∀ f : ℝ → Law₂ n, (∀ t : Icc a b, f t = μ t) → AC2 f a b →
  let dt := volume.restrict (Icc a b)
  let M := Measure.compProd dt K
  let v := metricSpeed f (Icc a b)
  (∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    AbsolutelyContinuousOnInterval (moment K φ) a b ∧
    ∀ᵐ t ∂dt, |deriv (moment K φ) t| ≤ v t * rms (K t) (gradient φ)) ∧
  (∀ p ∈ gradientPairs K,
    MemLp p.1 2 M ∧ Integrable p.2 dt ∧
    (∀ᵐ t ∂dt, |p.2 t| ≤ v t * rms (K t) (fun x => p.1 (t,x))) ∧
    |∫ t, p.2 t ∂dt| ≤ rms dt v * rms M p.1) ∧
  (∀ p ∈ gradientPairs K, ∀ q ∈ gradientPairs K,
    p.1 =ᵐ[M] q.1 → (∫ t, p.2 t ∂dt) = ∫ t, q.2 t ∂dt)
end A056.OT.Dynamic
