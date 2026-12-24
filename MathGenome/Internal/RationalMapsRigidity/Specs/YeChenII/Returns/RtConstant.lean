import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTwo

open Set
open scoped NNReal

namespace YeChenII.RtConstantSpec

open DiskSpec (HolomorphicOn sphereFinite)
open RtTwoSpec (AffineReturnMap ReturnTimes)

abbrev graphStrip_type := (ℝ → ℝ) → ℝ → Set ℂ

/-- The open strip with horizontal half-width `w` about the graph of `X`. -/
def graphStrip : graphStrip_type := fun X w => {z | |z.re - X z.im| < w}

/-- The constant-displacement obstruction on the two-return cylinder at a fixed
index. Each strict prefix has a finite holomorphic representative near `K`,
and both return identities are identities in the finite chart. -/
def constantDisplacementReturn_type : Prop :=
  ∀ (f : AffineReturnMap) (h k : ℕ), ReturnTimes h k →
  ∀ (K : Set ℂ), IsCompact K →
    (∀ a < h, ∃ (U : Set ℂ) (g : ℂ → ℂ), K ⊆ U ∧ HolomorphicOn U g ∧
      ∀ z ∈ U, (f.map.val^[a]) (sphereFinite z) = sphereFinite (g z)) →
  ∀ (X : ℝ → ℝ), LipschitzWith (1 / 10 : ℝ≥0) X →
  ∀ (A : ℂ) (τ : ℝ), ‖A‖ ≤ 2 * τ → 2 * τ < 1 / 50 →
  ∀ (V : ℂ → ℂ), HolomorphicOn (graphStrip X 3) V → MapsTo V (graphStrip X 3) K →
    (∀ z ∈ graphStrip X (3 / 2),
      (f.map.val^[k]) (sphereFinite (V z)) = sphereFinite (V (z + 1)) ∧
      (f.map.val^[h]) (sphereFinite (V z)) = sphereFinite (V (z + A))) →
    ∃ c : ℂ, EqOn V (fun _ => c) (graphStrip X 3)

end YeChenII.RtConstantSpec
