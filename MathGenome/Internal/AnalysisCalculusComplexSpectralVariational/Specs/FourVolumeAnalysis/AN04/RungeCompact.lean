import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch15.RungeAllowedPoles

open D12Complex
open Specs.D12Complex.Ch07.RationalInfinity.Objects

namespace Specs.FourVolumeAnalysis.AN04.RungeCompact

def allowedPoles : Prop :=
  Specs.D12Complex.Ch15.RungeAllowedPoles.runge_allowed_poles_type

def connectedComplement : Prop :=
  ∀ K : Set ℂ, IsCompact K → IsConnected Kᶜ → IsConnected (sphereFinite '' K)ᶜ

def polynomialOfNoFinitePole : Prop :=
  ∀ P Q : Polynomial ℂ, Q ≠ 0 →
    (∀ z : ℂ, extension P Q (sphereFinite z) ≠ sphereInfty) →
    ∃ R : Polynomial ℂ, ∀ z : ℂ, extension P Q (sphereFinite z) = sphereFinite (R.eval z)

def polynomialApproximation : Prop :=
  ∀ (K U : Set ℂ) (f : ℂ → ℂ), IsCompact K → IsOpen U → K ⊆ U →
    HolomorphicOn U f → IsConnected Kᶜ → ∀ ε : ℝ, 0 < ε →
    ∃ R : Polynomial ℂ, (∀ z ∈ K, ‖f z - R.eval z‖ < ε) ∧
      sSup ((fun z => ‖f z - R.eval z‖) '' K) < ε

end Specs.FourVolumeAnalysis.AN04.RungeCompact
