import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

namespace Specs.JointExpansions.AN13

universe u v

def c0_iff_compact_superlevels : Prop :=
  ∀ {X : Type u} {𝕜 : Type v} [TopologicalSpace X] [RCLike 𝕜] (f : X → 𝕜),
    (Continuous f ∧ ∀ δ : ℝ, 0 < δ → IsCompact {x | δ ≤ ‖f x‖}) ↔
      ∃ g : ZeroAtInftyContinuousMap X 𝕜, (g : X → 𝕜) = f

def stone_weierstrass_c0_real_dense : Prop :=
  ∀ {X : Type u} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X]
    (A : NonUnitalSubalgebra ℝ (ZeroAtInftyContinuousMap X ℝ))
    (_hsep : ∀ x y : X, x ≠ y → ∃ a ∈ A, a x ≠ a y)
    (_hnv : ∀ x : X, ∃ a ∈ A, a x ≠ 0),
    Dense (A : Set (ZeroAtInftyContinuousMap X ℝ))

def stone_weierstrass_c0_complex_dense : Prop :=
  ∀ {X : Type u} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [T2Space X]
    (A : NonUnitalSubalgebra ℂ (ZeroAtInftyContinuousMap X ℂ))
    (_hsep : ∀ x y : X, x ≠ y → ∃ a ∈ A, a x ≠ a y)
    (_hnv : ∀ x : X, ∃ a ∈ A, a x ≠ 0)
    (_hstar : ∀ a ∈ A, star a ∈ A),
    Dense (A : Set (ZeroAtInftyContinuousMap X ℂ))

end Specs.JointExpansions.AN13
