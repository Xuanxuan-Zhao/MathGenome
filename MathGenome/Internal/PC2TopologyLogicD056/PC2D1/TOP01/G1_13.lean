import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_13
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Cube
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Simplex
import MathGenome.Internal.PointSetTopology.D10Topology.Ch17.BrouwerConvex

namespace PC2D1.TOP01
open D10Topology.Ch17

theorem simplexFixedPoint (n : ℕ) :
    ∀ f : delta n → delta n, Continuous f → ∃ x, f x = x := by
  change ∀ f : simplexHull (standardAffineSimplex n) → simplexHull (standardAffineSimplex n),
    Continuous f → ∃ x, f x = x
  rw [standardAffineSimplex_hull]
  exact brouwer_simplex n

theorem cubeFixedPoint (n : ℕ) (f : Cube n → Cube n) (hf : Continuous f) :
    ∃ x, f x = x := by
  cases n with
  | zero =>
    obtain ⟨x, hx⟩ := cube_zero_singleton
    exact ⟨x, hx (f x)⟩
  | succ m =>
    let K : Set (Ambient (m + 1)) := {x | ∀ j, 0 ≤ x j ∧ x j ≤ 1}
    let B := Set.Icc (0 : Fin (m + 1) → ℝ) 1
    have hK : K = ambientHomeomorph (m + 1) ⁻¹' B := by
      ext x
      exact ⟨fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩,
        fun h j => ⟨h.1 j, h.2 j⟩⟩
    have hc : IsCompact K := by
      rw [hK]
      exact (ambientHomeomorph _).isCompact_preimage.mpr isCompact_Icc
    have hv : Convex ℝ K := by
      rw [hK]
      exact (convex_Icc (𝕜 := ℝ) (0 : Fin (m + 1) → ℝ) 1).linear_preimage
        (coordinateEquiv (m + 1)).toLinearMap
    have hn : K.Nonempty := ⟨0, fun _ => ⟨le_refl 0, zero_le_one⟩⟩
    exact brouwer_euclidean (m + 1) K hn hc hv f hf

end PC2D1.TOP01
