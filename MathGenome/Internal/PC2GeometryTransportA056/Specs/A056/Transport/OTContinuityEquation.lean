import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTimeKernel
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData
import Mathlib.Analysis.Calculus.ContDiff.Defs

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace A056.OT.Dynamic

abbrev Curve (n : ℕ) (a b : ℝ) := Icc a b → Pp (E n) 2 one_le_two
abbrev Velocity (n : ℕ) := ℝ × E n → E n

variable {n : ℕ} {a b : ℝ}

/-- Narrow continuity is tested on the underlying probabilities. -/
def Represents (μ : Curve n a b) (K : Kernel ℝ (E n)) : Prop :=
  Continuous (fun t => (μ t).law) ∧ IsMarkovKernel K ∧
    ∀ t : Icc a b, K t = ((μ t).law : Measure (E n))

def energy (K : Kernel ℝ (E n)) (v : Velocity n) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖v (t,x)‖ ^ 2) ∂K t

def action (a b : ℝ) (K : Kernel ℝ (E n)) (v : Velocity n) : ℝ≥0∞ :=
  ∫⁻ t, energy K v t ∂volume.restrict (Icc a b)

/-- The joint differential on (1,v) is the time derivative plus the
spatial differential applied to v. Integrability is explicit so a
default Bochner value cannot satisfy the equation. -/
def ContinuityEquation (a b : ℝ) (K : Kernel ℝ (E n)) (v : Velocity n) : Prop :=
  ∀ φ : ℝ × E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo a b ×ˢ univ →
    let M := Measure.compProd (volume.restrict (Icc a b)) K
    let f := fun z => fderiv ℝ φ z (1, v z)
    Integrable f M ∧ (∫ z, f z ∂M) = 0

def AdmissibleVelocity (μ : Curve n a b) (K : Kernel ℝ (E n)) (v : Velocity n) : Prop :=
  Represents μ K ∧ Measurable v ∧ action a b K v < ⊤ ∧ ContinuityEquation a b K v

namespace Spec
def representsType := ∀ {n : ℕ} {a b : ℝ}, Curve n a b → Kernel ℝ (E n) → Prop
def energyType := ∀ {n : ℕ}, Kernel ℝ (E n) → Velocity n → ℝ → ℝ≥0∞
def actionType := ∀ {n : ℕ}, ℝ → ℝ → Kernel ℝ (E n) → Velocity n → ℝ≥0∞
def equationType := ∀ {n : ℕ}, ℝ → ℝ → Kernel ℝ (E n) → Velocity n → Prop
def admissibleType := ∀ {n : ℕ} {a b : ℝ}, Curve n a b → Kernel ℝ (E n) → Velocity n → Prop

def finiteEnergy : Prop :=
  ∀ {n : ℕ} {a b : ℝ} (K : Kernel ℝ (E n)) [IsMarkovKernel K] (v : Velocity n),
    Measurable v → action a b K v < ⊤ →
    let dt := volume.restrict (Icc a b)
    Measurable (energy K v) ∧
    (∀ᵐ t ∂dt, energy K v t < ⊤ ∧ ENNReal.ofReal (energy K v t).toReal = energy K v t) ∧
    Integrable (fun t => (energy K v t).toReal) dt
end Spec
end A056.OT.Dynamic
