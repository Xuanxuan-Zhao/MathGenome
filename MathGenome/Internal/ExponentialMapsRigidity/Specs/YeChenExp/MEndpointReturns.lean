import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEndpoint
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAwayWidth

open Filter Function Set
open scoped Topology

namespace Specs.YeChenExp.MEndpointReturns

open Base CPuzzleDef CInverse CWidthDef Exp Julia MEndpoint MInverseRadius

/-- The lower-limit condition on the minimum modulus of a sequence of segments. -/
noncomputable def segmentModulus (lam : ℂ) (z : ℕ → ℂ) (n : ℕ → ℕ) (k : ℕ) : ℝ :=
  (Finset.Iic (n k)).inf' Finset.nonempty_Iic (fun j => ‖(f lam)^[j] (z k)‖)

/-- Closedness and exclusion of the open disk of radius `c`. -/
def endpointLimitSet_closed_type : Prop :=
  ∀ (lam : ℂ) (c : ℝ), lam ≠ 0 → 0 < c → c < 1 / 4 →
    IsClosed (endpointLimitSet lam c) ∧ endpointLimitSet lam c ⊆ (disk 0 c)ᶜ

/-- Returns at any positive scale tending to zero, with the cut and the
rescaled disks fixed before choosing the scale, filter, and approximating segments.
The same filter is used throughout, including for scales converging only along
a fixed free ultrafilter. -/
def endpointLimitSet_returns_type : Prop :=
  ∀ (lam : ℂ) (c : ℝ), lam ≠ 0 → J lam = univ →
    (∀ p w, PeriodicPoint lam p w → Repelling lam p w) →
    0 < c → c < 1 / 4 → ∀ w ∈ endpointLimitSet lam c,
    ∃ (Γ : Set ℂ) (R r : ℝ), PuzzleBoundary lam Γ ∧ CentralOrbitAvoids lam Γ ∧
      w ∉ Γ ∧ 0 < r ∧ r < R ∧
      ∀ (F : Filter ℕ) [NeBot F], F ≤ atTop →
      ∀ e : ℕ → ℝ, (∀ k, 0 < e k) → Tendsto e F (𝓝 0) →
        ∃ (z : ℕ → ℂ) (n d : ℕ → ℕ) (h : ℕ → ℂ → ℂ),
          let ξ := fun k => (f lam)^[n k] (z k)
          Tendsto n F atTop ∧
          c ≤ liminf (segmentModulus lam z n) F ∧
          Tendsto (fun k => (ξ k - w) / (e k : ℂ)) F (𝓝 0) ∧
          Tendsto (fun k => (truncatedInverseRadius lam (n k) (z k)).toReal / e k)
            F (𝓝 0) ∧
          (∀ᶠ k in F, ξ k ∉ Γ ∧ 1 ≤ d k ∧ d k ≤ n k ∧
            IsLagInverse lam (lagPiece lam Γ (z k) (n k) 0 (d k)) (d k)
              ((f lam)^[n k - d k] (z k)) (additiveTerminal (ξ k)) (R * e k) (h k)) ∧
          Tendsto (fun k => (d k : ℝ) / (n k : ℝ)) F (𝓝 0) ∧
          TendstoLocallyUniformlyOn
            (fun k v => ((f lam)^[d k] (w + (e k : ℂ) * v) - w) / (e k : ℂ))
            id F (disk 0 r) ∧
          TendstoLocallyUniformlyOn
            (fun k v => (h k (w - ξ k + (e k : ℂ) * v) - w) / (e k : ℂ))
            id F (disk 0 r) ∧
          Tendsto (fun k => ((f lam)^[d k] w - w) / (e k : ℂ)) F (𝓝 0) ∧
          Tendsto (fun k => deriv ((f lam)^[d k]) w) F (𝓝 1) ∧
          Tendsto (fun k => (f lam)^[n k - d k] (z k)) F (𝓝 w) ∧
          Tendsto d F atTop

def endpointLimitSet_forward_type : Prop :=
  ∀ (lam : ℂ) (c : ℝ), lam ≠ 0 → J lam = univ →
    (∀ p w, PeriodicPoint lam p w → Repelling lam p w) →
    0 < c → c < 1 / 4 → MapsTo (f lam) (endpointLimitSet lam c) (endpointLimitSet lam c)

def endpointLimitSet_aperiodic_recurrent_type : Prop :=
  ∀ (lam : ℂ) (c : ℝ), lam ≠ 0 → J lam = univ →
    (∀ p w, PeriodicPoint lam p w → Repelling lam p w) →
    0 < c → c < 1 / 4 → ∀ w ∈ endpointLimitSet lam c,
    (∀ p, ¬ PeriodicPoint lam p w) ∧
      ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
        Tendsto (fun k => (f lam)^[d k] w) atTop (𝓝 w)

end Specs.YeChenExp.MEndpointReturns
