import MathGenome.Internal.FourierSobolev.Specs.P102.Approximation.Runge

namespace Specs.JointExpansions.AN13
open _root_.D12Complex

/-- The prescribed-pole statement uses the filled quotient on the sphere.
The real supremum of the empty set of errors is zero. -/
def runge_type : Prop :=
  Specs.P102.Approximation.Runge.runge_spherical_poles_type

/-- The connected-complement case has no prescribed set of poles. -/
def rungePolynomial_type : Prop :=
  ∀ (K V : Set ℂ) (f : ℂ → ℂ),
    IsCompact K → IsOpen V → K ⊆ V → DifferentiableOn ℂ f V →
    IsConnected (sphereFinite '' K)ᶜ →
    ∀ ε : ℝ, 0 < ε → ∃ P : Polynomial ℂ,
      sSup ((fun z => ‖f z - P.eval z‖) '' K) < ε

end Specs.JointExpansions.AN13
