import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import Mathlib.Analysis.InnerProductSpace.Laplacian

open Set InnerProductSpace Laplacian

namespace Specs.YeChenExp.MetricLaws

open Base Geometry

local notation "𝔻" => unitDisk

def coveringRadius_eq_norm_deriv_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ} {p : ℂ → ℂ}, IsOpen U →
    PointedDiskCover planeCharts (connectedComponentIn U x) x p →
    coveringRadius U x = ‖deriv p 0‖

def hyperbolicDensity_eq_of_pointed_cover_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ} {p : ℂ → ℂ}, IsOpen U →
    PointedDiskCover planeCharts (connectedComponentIn U x) x p →
    hyperbolicDensity U x = 2 / ‖deriv p 0‖

def hyperbolicDensity_pos_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, IsHyperbolicComponent U x → 0 < hyperbolicDensity U x

def hyperbolicDensity_pullback_disk_type : Prop :=
  ∀ {U : Set ℂ} {p : ℂ → ℂ} {x z : ℂ}, IsOpen U →
    PlaneHolomorphicCover 𝔻 (connectedComponentIn U x) p →
    z ∈ 𝔻 → IsHyperbolicComponent U (p z) →
    hyperbolicDensity U (p z) * ‖deriv p z‖ = 2 / (1 - ‖z‖ ^ 2)

def hyperbolicDensity_contDiffOn_type : Prop :=
  ∀ {U : Set ℂ}, IsOpen U → (∀ x ∈ U, IsHyperbolicComponent U x) →
    ContDiffOn ℝ (⊤ : ℕ∞) (hyperbolicDensity U) U

def hyperbolicDensity_contract_type : Prop :=
  ∀ {U V : Set ℂ} {f : ℂ → ℂ} {x : ℂ}, IsHyperbolicComponent U x →
    IsHyperbolicComponent V (f x) →
    D12Complex.HolomorphicOn (connectedComponentIn U x) f →
    MapsTo f (connectedComponentIn U x) (connectedComponentIn V (f x)) →
    hyperbolicDensity V (f x) * ‖deriv f x‖ ≤ hyperbolicDensity U x

def hyperbolicDensity_pullback_cover_type : Prop :=
  ∀ {U V : Set ℂ} {f : ℂ → ℂ} {x : ℂ}, IsOpen V → IsHyperbolicComponent U x →
    PlaneHolomorphicCover (connectedComponentIn U x) (connectedComponentIn V (f x)) f →
    hyperbolicDensity V (f x) * ‖deriv f x‖ = hyperbolicDensity U x

def hyperbolicDensity_mono_type : Prop :=
  ∀ {U V : Set ℂ} {x : ℂ}, U ⊆ V →
    IsHyperbolicComponent U x → IsHyperbolicComponent V x →
    hyperbolicDensity V x ≤ hyperbolicDensity U x

def coveringRadius_eq_conformalRadius_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, IsRiemannComponent U x →
    coveringRadius U x = conformalRadius U x ∧
    hyperbolicDensity U x = 2 / conformalRadius U x

def laplacian_log_hyperbolicDensity_type : Prop :=
  ∀ {U : Set ℂ}, IsOpen U → (∀ x ∈ U, IsHyperbolicComponent U x) → ∀ x ∈ U,
    laplacian (fun z => Real.log (hyperbolicDensity U z)) x = hyperbolicDensity U x ^ 2

end Specs.YeChenExp.MetricLaws
