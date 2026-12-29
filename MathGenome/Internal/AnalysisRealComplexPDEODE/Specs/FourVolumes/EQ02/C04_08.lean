import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.FrameReduction
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch09.ReductionOrder

open D13Unified D13Unified.Ch09.ReductionOrder
namespace Specs.FourVolumes.EQ02.C04_08

def systems : Prop := Specs.FourVolumes.EQ02.FrameReduction.reduction

def realScalar : Prop := Specs.D13Unified.Ch09.ReductionOrder.RealReduction

/-- Real time with complex values. The derivative witnesses use one-sided
derivatives at included endpoints. -/
def complexScalar : Prop :=
  ∀ (I : TimeInterval) (s : ℝ) (p q y dy : ℝ → ℂ),
    I.carrier.Nontrivial → s ∈ I.carrier →
    ContinuousOn p I.carrier → ContinuousOn q I.carrier →
    (∀ t ∈ I.carrier, HasDerivWithinAt y (dy t) I.carrier t) →
    (∀ t ∈ I.carrier, HasDerivWithinAt dy (-p t * dy t - q t * y t) I.carrier t) →
    (∀ t ∈ I.carrier, y t ≠ 0) →
    let e := fun t => Complex.exp (-(∫ u in s..t, p u))
    let z := fun t => y t * ∫ r in s..t, e r / y r ^ 2
    ∃ dz : ℝ → ℂ,
      (∀ t ∈ I.carrier, HasDerivWithinAt z (dz t) I.carrier t) ∧
      (∀ t ∈ I.carrier, HasDerivWithinAt dz (-p t * dz t - q t * z t) I.carrier t) ∧
      (∀ t ∈ I.carrier, y t * dz t - dy t * z t = e t ∧ e t ≠ 0) ∧
      ∀ a b : ℂ, (∀ t ∈ I.carrier, a * y t + b * z t = 0) → a = 0 ∧ b = 0

def primitives : Prop :=
  ∀ (D : Set ℂ) (p q y P V : ℂ → ℂ),
    IsOpen D → D.Nonempty →
    DifferentiableOn ℂ p D → DifferentiableOn ℂ q D →
    DifferentiableOn ℂ y D → (∀ z ∈ D, y z ≠ 0) →
    (∀ z ∈ D, deriv (deriv y) z + p z * deriv y z + q z * y z = 0) →
    (∀ z ∈ D, HasDerivAt P (p z) z) →
    (∀ z ∈ D, HasDerivAt V (Complex.exp (-P z) / y z ^ 2) z) →
    let w := fun z => y z * V z
    DifferentiableOn ℂ w D ∧
    (∀ z ∈ D, deriv (deriv w) z + p z * deriv w z + q z * w z = 0) ∧
    (∀ z ∈ D, y z * deriv w z - deriv y z * w z = Complex.exp (-P z)) ∧
    IndependentOn D y w

def simplyConnected : Prop := Specs.D13Unified.Ch09.ReductionOrder.HolomorphicReduction

end Specs.FourVolumes.EQ02.C04_08
