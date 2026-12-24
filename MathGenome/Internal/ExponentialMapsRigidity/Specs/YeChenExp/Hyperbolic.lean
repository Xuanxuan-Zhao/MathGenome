import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.DiskAut
import Mathlib.Analysis.SpecialFunctions.Artanh

open Set Filter
open scoped ENNReal Topology

namespace Specs.YeChenExp.Hyperbolic

open Base Geometry
local notation "𝔻" => unitDisk

def hyperbolicLength_contract_type : Prop :=
  ∀ {U V : Set ℂ} {f : ℂ → ℂ} {x y : ℂ} {γ : Path x y},
    D12Complex.HolomorphicOn U f → MapsTo f U V →
    (∀ z ∈ U, IsHyperbolicComponent U z) → (∀ z ∈ V, IsHyperbolicComponent V z) →
    PiecewiseC1 γ → ∀ _hγ : range γ ⊆ U, ∀ hc : ContinuousOn f (range γ),
    PiecewiseC1 (γ.map' hc) ∧ hyperbolicLength V (γ.map' hc) ≤ hyperbolicLength U γ

def hyperbolicDistance_contract_type : Prop :=
  ∀ {U V : Set ℂ} {f : ℂ → ℂ} {x y : ℂ},
    D12Complex.HolomorphicOn U f → MapsTo f U V →
    (∀ z ∈ U, IsHyperbolicComponent U z) → (∀ z ∈ V, IsHyperbolicComponent V z) →
    hyperbolicDistance V (f x) (f y) ≤ hyperbolicDistance U x y

def hyperbolicLength_cover_type : Prop :=
  ∀ {U V : Set ℂ} {p : ℂ → ℂ} {x y : ℂ} {γ : Path x y},
    PlaneHolomorphicCover U V p → IsConnected U → IsConnected V →
    (∀ z ∈ U, IsHyperbolicComponent U z) →
    PiecewiseC1 γ → ∀ _hγ : range γ ⊆ U, ∀ hc : ContinuousOn p (range γ),
    PiecewiseC1 (γ.map' hc) ∧ hyperbolicLength V (γ.map' hc) = hyperbolicLength U γ

def hyperbolicDistance_unitDisk_type : Prop :=
  ∀ {a z : ℂ}, a ∈ 𝔻 → z ∈ 𝔻 →
    hyperbolicDistance 𝔻 a z =
      ENNReal.ofReal (2 * Real.artanh ‖D12Complex.DiskPhi a z‖)

def hyperbolicPath_lift_type : Prop :=
  ∀ {U V : Set ℂ} {p : ℂ → ℂ} {e x y : ℂ} (γ : Path x y),
    PlaneHolomorphicCover U V p → IsConnected U → IsConnected V →
    (∀ z ∈ U, IsHyperbolicComponent U z) →
    e ∈ U → p e = x → PiecewiseC1 γ → range γ ⊆ V →
    ∃ w, ∃ Γ : Path e w, range Γ ⊆ U ∧ (∀ t, p (Γ t) = γ t) ∧
      PiecewiseC1 Γ ∧ hyperbolicLength U Γ = hyperbolicLength V γ ∧
      ∀ w' (Γ' : Path e w'), range Γ' ⊆ U → (∀ t, p (Γ' t) = γ t) →
        ∀ t, Γ' t = Γ t

def hyperbolicBall_image_type : Prop :=
  ∀ {U : Set ℂ} {p : ℂ → ℂ} {x : ℂ}, IsOpen U →
    PointedDiskCover planeCharts (connectedComponentIn U x) x p →
    ∀ r : ℝ≥0∞, hyperbolicBall U x r = p '' hyperbolicBall 𝔻 0 r

def hyperbolicClosedBall_compact_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, IsHyperbolicComponent U x →
    ∀ {r : ℝ≥0∞}, r < ⊤ →
    IsCompact {z | hyperbolicDistance U x z ≤ r} ∧
      {z | hyperbolicDistance U x z ≤ r} ⊆ connectedComponentIn U x

def hyperbolic_complete_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, IsHyperbolicComponent U x →
    ∀ u : ℕ → ℂ, (∀ n, u n ∈ connectedComponentIn U x) →
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
        hyperbolicDistance U (u m) (u n) < ε) →
      ∃ y ∈ connectedComponentIn U x,
        Tendsto (fun n => hyperbolicDistance U (u n) y) atTop (𝓝 0)

def hyperbolicDensity_halfPlane_type : Prop :=
  ∀ (h : ℝ),
    (∀ z : ℂ, z.re < h →
      hyperbolicDensity {w : ℂ | w.re < h} z = 1 / (h - z.re)) ∧
    (∀ z : ℂ, h < z.re →
      hyperbolicDensity {w : ℂ | h < w.re} z = 1 / (z.re - h))

def hyperbolicBall_halfPlane_type : Prop :=
  ∀ (h : ℝ) (z : ℂ) (s : ℝ), 0 ≤ s →
    (z.re < h →
      hyperbolicBall {w : ℂ | w.re < h} z (ENNReal.ofReal s) =
        disk (⟨h - (h - z.re) * Real.cosh s, z.im⟩ : ℂ) ((h - z.re) * Real.sinh s)) ∧
    (h < z.re →
      hyperbolicBall {w : ℂ | h < w.re} z (ENNReal.ofReal s) =
        disk (⟨h + (z.re - h) * Real.cosh s, z.im⟩ : ℂ) ((z.re - h) * Real.sinh s))

def hyperbolicDensity_puncturedDisk_type : Prop :=
  ∀ {R : ℝ} {z : ℂ}, 0 < ‖z‖ → ‖z‖ < R →
    hyperbolicDensity {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < R} z =
      1 / (‖z‖ * Real.log (R / ‖z‖))

end Specs.YeChenExp.Hyperbolic
