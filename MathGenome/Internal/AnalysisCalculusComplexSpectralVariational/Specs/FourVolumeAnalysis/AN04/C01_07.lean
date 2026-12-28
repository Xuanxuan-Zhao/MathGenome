import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch01.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.LocalExtr

open Filter Set D12Complex
open scoped Topology

namespace Specs.FourVolumeAnalysis.AN04.C01_07

def constant_of_local_maximum : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ) (a : ℂ), IsDomain Ω → HolomorphicOn Ω f →
    a ∈ Ω → IsLocalMaxOn (fun z => ‖f z‖) Ω a → ∀ z ∈ Ω, f z = f a

def constant_of_local_minimum : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ) (a : ℂ), IsDomain Ω → HolomorphicOn Ω f →
    (∀ z ∈ Ω, f z ≠ 0) → a ∈ Ω → IsLocalMinOn (fun z => ‖f z‖) Ω a →
    ∀ z ∈ Ω, f z = f a

def norm_le_of_boundary_limsup : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ) (M : ℝ), IsDomain Ω → Bornology.IsBounded Ω →
    HolomorphicOn Ω f → 0 ≤ M →
    (∀ ξ ∈ frontier Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[Ω] ξ, ‖f z‖ ≤ M + ε) →
    ∀ z ∈ Ω, ‖f z‖ ≤ M

/-- Here f represents the continuous extension, with holomorphy only on Ω. -/
def boundary_maximum : Prop :=
  ∀ (Ω : Set ℂ) (f : ℂ → ℂ), IsDomain Ω → Bornology.IsBounded Ω →
    HolomorphicOn Ω f → ContinuousOn f (closure Ω) →
    (∃ ξ ∈ frontier Ω, IsMaxOn (fun z => ‖f z‖) (closure Ω) ξ) ∧
    sSup ((fun z => ‖f z‖) '' closure Ω) = sSup ((fun z => ‖f z‖) '' frontier Ω)

end Specs.FourVolumeAnalysis.AN04.C01_07
