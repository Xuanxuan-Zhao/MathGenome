import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPotential
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open scoped RealInnerProductSpace
namespace A056.DualModulus
open OTPotential

variable {n : ℕ}

/-- The potential is represented by its extension by positive infinity. -/
structure Data (K : Set (E n)) (v : E n → EReal) (q c : ℝ) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  outside : ∀ y ∉ K, v y = ⊤
  noBot : ∀ y, v y ≠ ⊥
  proper : (finiteDomain v).Nonempty
  lsc : LowerSemicontinuousOn v K
  degree : 2 ≤ q
  pos : 0 < c
  chord : ∀ y ∈ finiteDomain v, ∀ z ∈ finiteDomain v, ∀ t : ℝ, 0 < t → t < 1 →
    v ((1-t) • y + t • z) ≤
      (((1-t) * realPart v y + t * realPart v z - c*t*(1-t)*‖y-z‖^q : ℝ) : EReal)

def Minimizes (v : E n → EReal) (x y : E n) : Prop :=
  y ∈ finiteDomain v ∧ ∀ z ∈ finiteDomain v,
    realPart v y - ⟪x,y⟫ ≤ realPart v z - ⟪x,z⟫

def Bound (u : E n → EReal) (q c : ℝ) (x w : E n) : Prop :=
  ‖OTPotential.gradient u x - OTPotential.gradient u w‖ ≤
    (2*c)^(-(1/(q-1))) * ‖x-w‖^(1/(q-1))

def dualCriterionSpec : Prop :=
  ∀ {n : ℕ} {K : Set (E n)} {v : E n → EReal} {q c : ℝ}, Data K v q c →
    (∀ x, ∃! y, Minimizes v x y) ∧
    (∀ x y, Minimizes v x y →
      conjugate v x = ((⟪x,y⟫ - realPart v y : ℝ) : EReal) ∧
      (∀ z ∈ finiteDomain v, realPart v y + ⟪x,z-y⟫ + c*‖z-y‖^q ≤ realPart v z) ∧
      OTPotential.HasGradientAt (conjugate v) y x ∧ OTPotential.gradient (conjugate v) x = y) ∧
    (∀ x, OTPotential.DifferentiableAt (conjugate v) x) ∧
    (∀ x w, Bound (conjugate v) q c x w) ∧
    (∀ Ω : Set (E n), ∀ x ∈ closure Ω, ∀ w ∈ closure Ω, Bound (conjugate v) q c x w)

end A056.DualModulus
