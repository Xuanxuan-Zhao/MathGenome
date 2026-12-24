import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NormalUltra
import Mathlib.Topology.ContinuousMap.Basic

open Set Filter D12Complex
open scoped Topology

namespace Specs.YeChenExp.KoebeLimit

open Base (UnivalentOn)
open Limits (FreeUltrafilter freeFilter HolomorphicConvergesOn)

/-- Exhaustion requires eventual containment of each compact subset. The
constants compare every map and its derivative to its data at its own mark. -/
def koebe_compact_bounds_type : Prop :=
  ∀ (l : Filter ℕ) (O : ℕ → Set ℂ) (V : Set ℂ) (f : ℕ → ℂ → ℂ)
    (a : ℕ → ℂ) (x : ℂ),
    IsDomain V → x ∈ V → Tendsto a l (𝓝 x) →
    (∀ᶠ n in l, UnivalentOn (O n) (f n)) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ᶠ n in l, K ⊆ O n) →
    ∀ K : Set ℂ, IsCompact K → K ⊆ V →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ᶠ n in l, ∀ z ∈ K,
          ‖f n z - f n (a n)‖ ≤ C * ‖deriv (f n) (a n)‖ ∧
          c * ‖deriv (f n) (a n)‖ ≤ ‖deriv (f n) z‖ ∧
          ‖deriv (f n) z‖ ≤ C * ‖deriv (f n) (a n)‖

/-- Closed bounded sets of marked values and slopes allow compactness before
exact normalization, provided the allowed slopes exclude zero. -/
def koebe_marked_ultralimit_type : Prop :=
  ∀ (U : FreeUltrafilter) (O : ℕ → Set ℂ) (V : Set ℂ) (f : ℕ → ℂ → ℂ)
    (a : ℕ → ℂ) (x : ℂ) (B A : Set ℂ),
    IsDomain V → x ∈ V → Tendsto a (freeFilter U) (𝓝 x) →
    IsCompact B → IsCompact A → (0 : ℂ) ∉ A →
    (∀ᶠ n in freeFilter U, UnivalentOn (O n) (f n) ∧
      f n (a n) ∈ B ∧ deriv (f n) (a n) ∈ A) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ᶠ n in freeFilter U, K ⊆ O n) →
    ∃ g : ℂ → ℂ, UnivalentOn V g ∧ g x ∈ B ∧ deriv g x ∈ A ∧
      HolomorphicConvergesOn (freeFilter U) O V f g

/-- Compactness in the compact-open topology on the domain. A total extension
serves only to express holomorphy and the derivative in plane coordinates. -/
def koebe_marked_family_compact_type : Prop :=
  ∀ (V : Set ℂ) (x : ℂ) (B A : Set ℂ),
    IsDomain V → x ∈ V → IsCompact B → IsCompact A → (0 : ℂ) ∉ A →
    IsCompact {u : ContinuousMap V ℂ | ∃ g : ℂ → ℂ,
      (∀ z : V, g z = u z) ∧ UnivalentOn V g ∧ g x ∈ B ∧ deriv g x ∈ A}

def koebe_normalized_ultralimit_type : Prop :=
  ∀ (U : FreeUltrafilter) (O : ℕ → Set ℂ) (V : Set ℂ) (f : ℕ → ℂ → ℂ)
    (a : ℕ → ℂ) (x : ℂ),
    IsDomain V → x ∈ V → Tendsto a (freeFilter U) (𝓝 x) →
    (∀ᶠ n in freeFilter U, UnivalentOn (O n) (f n) ∧
      f n (a n) = 0 ∧ deriv (f n) (a n) = 1) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ᶠ n in freeFilter U, K ⊆ O n) →
    ∃ g : ℂ → ℂ, UnivalentOn V g ∧ g x = 0 ∧ deriv g x = 1 ∧
      HolomorphicConvergesOn (freeFilter U) O V f g

def koebe_normalized_subsequence_type : Prop :=
  ∀ (O : ℕ → Set ℂ) (V : Set ℂ) (f : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (x : ℂ),
    IsDomain V → x ∈ V → Tendsto a atTop (𝓝 x) →
    (∀ᶠ n in atTop, UnivalentOn (O n) (f n) ∧
      f n (a n) = 0 ∧ deriv (f n) (a n) = 1) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ V → ∀ᶠ n in atTop, K ⊆ O n) →
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧
      UnivalentOn V g ∧ g x = 0 ∧ deriv g x = 1 ∧
      HolomorphicConvergesOn atTop (O ∘ φ) V (f ∘ φ) g

def entire_univalent_affine_type : Prop :=
  ∀ g : ℂ → ℂ, UnivalentOn univ g →
    ∃ b d : ℂ, d ≠ 0 ∧ ∀ z, g z = b + d * z

end Specs.YeChenExp.KoebeLimit
