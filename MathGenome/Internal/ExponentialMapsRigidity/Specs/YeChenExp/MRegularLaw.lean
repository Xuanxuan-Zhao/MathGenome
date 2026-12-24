import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegular
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Scales

open Set

namespace Specs.YeChenExp.MRegularLaw

open MRegular
open Limits (FreeUltrafilter freeFilter HolomorphicConvergesOn)
open Specs.YeChenExp.Field (InvariantCoefficient InvariantLineFieldOn pullback)
open Scales (IsScale rescaledIterate)

/-- The regular chart neighborhoods form an open locus. -/
def isOpen_regularLocus_type : Prop :=
  ∀ (U : FreeUltrafilter) (r : ℕ → ℝ) (μ : ℂ → ℂ), IsOpen (regularLocus U r μ)

/-- Continuous representatives of local limits agree on their overlap. -/
def regularFieldChart_eqOn_type : Prop :=
  ∀ (U : FreeUltrafilter) (r : ℕ → ℝ) (μ : ℂ → ℂ) (V W : Set ℂ)
    (φ ψ : ℂ → ℂ) (ω η : ℂ),
    IsRegularFieldChart U r μ V φ ω → IsRegularFieldChart U r μ W ψ η →
    EqOn (pullback φ (fun _ => ω)) (pullback ψ (fun _ => η)) (V ∩ W)

/-- The field agrees with each chart representative and is continuous and unit on the locus. -/
def regularField_properties_type : Prop :=
  ∀ (U : FreeUltrafilter) (r : ℕ → ℝ) (μ : ℂ → ℂ),
    (∀ (V : Set ℂ) (φ : ℂ → ℂ) (ω : ℂ), IsRegularFieldChart U r μ V φ ω →
      EqOn (regularField U r μ) (pullback φ (fun _ => ω)) V) ∧
    ContinuousOn (regularField U r μ) (regularLocus U r μ) ∧
    ∀ z ∈ regularLocus U r μ, ‖regularField U r μ z‖ = 1

/-- Every rescaled iterate, including time zero, preserves the rescaled coefficient a.e. -/
def invariant_rescaledIterate_type : Prop :=
  ∀ (c : ℂ) (r : ℕ → ℝ) (i : ℕ → ℕ) (μ : ℂ → ℂ),
    c ≠ 0 → (∀ n, 0 < r n) → InvariantCoefficient (Exp.f c) μ →
    ∀ n, InvariantCoefficient (rescaledIterate c r i n) (rescaledCoefficient μ r n)

/-- A nonconstant limit of rescaled iterates is locally conformal, transports regularity
in both directions, and preserves the limiting regular field. -/
def rescaledIterate_preserves_regularField_type : Prop :=
  ∀ (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (i : ℕ → ℕ) (S D : Set ℂ)
    (μ H : ℂ → ℂ),
    c ≠ 0 → IsScale U r → InvariantLineFieldOn (Exp.f c) S μ →
    D12Complex.IsDomain D → (∃ x ∈ D, ∃ y ∈ D, H x ≠ H y) →
    HolomorphicConvergesOn (freeFilter U) (fun _ => univ) D (rescaledIterate c r i) H →
    (∀ z ∈ D, deriv H z ≠ 0) ∧
    (∀ z ∈ D, z ∈ regularLocus U r μ ↔ H z ∈ regularLocus U r μ) ∧
    EqOn (pullback H (regularField U r μ)) (regularField U r μ) (D ∩ regularLocus U r μ)

end Specs.YeChenExp.MRegularLaw
