import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry

noncomputable section

namespace Specs.YeChenExp.Disk

open Set
open Base (unitDisk)
open Geometry (IsRiemannComponent IsNormalizedRiemannPair normalizedRiemannPair conformalRadius)

def isRiemannComponent_of_domain_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, IsOpen U → IsSimplyConnected U → U ≠ univ →
    x ∈ U → IsRiemannComponent U x

def normalized_riemann_pair_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, IsRiemannComponent U x →
    IsNormalizedRiemannPair U x (normalizedRiemannPair U x).1 (normalizedRiemannPair U x).2

def riemann_pair_rotation_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ} {ψ₁ φ₁ ψ₂ φ₂ : ℂ → ℂ},
    D12Complex.BiholomorphicPair unitDisk U ψ₁ φ₁ →
    D12Complex.BiholomorphicPair unitDisk U ψ₂ φ₂ →
    ψ₁ 0 = x → ψ₂ 0 = x →
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn ψ₂ (fun z => ψ₁ (c * z)) unitDisk ∧
      EqOn φ₁ (fun y => c * φ₂ y) U

def conformalRadius_eq_norm_deriv_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ} {ψ φ : ℂ → ℂ},
    IsRiemannComponent U x →
    D12Complex.BiholomorphicPair unitDisk (connectedComponentIn U x) ψ φ →
    ψ 0 = x → conformalRadius U x = ‖deriv ψ 0‖

def conformalRadius_pos_type : Prop :=
  ∀ {U : Set ℂ} {x : ℂ}, IsRiemannComponent U x → 0 < conformalRadius U x

def conformalRadius_unitDisk_type : Prop :=
  ∀ {z : ℂ}, z ∈ unitDisk → conformalRadius unitDisk z = 1 - ‖z‖ ^ 2

def conformalRadius_comp_le_type : Prop :=
  ∀ {U V : Set ℂ} {x : ℂ} {f : ℂ → ℂ},
    IsRiemannComponent U x → IsRiemannComponent V (f x) →
    D12Complex.HolomorphicOn (connectedComponentIn U x) f →
    MapsTo f (connectedComponentIn U x) (connectedComponentIn V (f x)) →
    ‖deriv f x‖ * conformalRadius U x ≤ conformalRadius V (f x)

def conformalRadius_comp_eq_iff_type : Prop :=
  ∀ {U V : Set ℂ} {x : ℂ} {f : ℂ → ℂ},
    IsRiemannComponent U x → IsRiemannComponent V (f x) →
    D12Complex.HolomorphicOn (connectedComponentIn U x) f →
    MapsTo f (connectedComponentIn U x) (connectedComponentIn V (f x)) →
    (‖deriv f x‖ * conformalRadius U x = conformalRadius V (f x) ↔
      D12Complex.IsBiholomorphism (connectedComponentIn U x) (connectedComponentIn V (f x)) f)

def conformalRadius_covariance_type : Prop :=
  ∀ {U V : Set ℂ} {x : ℂ} {f : ℂ → ℂ},
    IsRiemannComponent U x → IsRiemannComponent V (f x) →
    D12Complex.IsBiholomorphism (connectedComponentIn U x) (connectedComponentIn V (f x)) f →
    conformalRadius V (f x) = ‖deriv f x‖ * conformalRadius U x

def conformalRadius_lt_of_ssubset_type : Prop :=
  ∀ {U V : Set ℂ} {x : ℂ}, IsRiemannComponent U x → IsRiemannComponent V x →
    connectedComponentIn U x ⊂ connectedComponentIn V x →
    conformalRadius U x < conformalRadius V x

end Specs.YeChenExp.Disk
