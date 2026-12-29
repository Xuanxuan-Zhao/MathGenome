import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C05_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GLatticeCell
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

open MeasureTheory
open scoped Pointwise
namespace A056.GLattice

variable {n : ℕ}

private theorem neg_closed {K : Set (E n)} (hs : K = -K) :
    ∀ x ∈ K, -x ∈ K := by
  intro x hx
  rw [hs] at hx
  exact hx

theorem minkowski_first (_hn : 1 ≤ n) (B : E n ≃ₗ[ℝ] E n) {K : Set (E n)}
    (_hm : NullMeasurableSet K (euclideanVolume n)) (hc : Convex ℝ K) (hs : K = -K)
    (hv : 2 ^ n * covolume B < euclideanVolume n K) :
    ∃ x ∈ lattice B, x ≠ 0 ∧ x ∈ K := by
  let : Countable (lattice B).toAddSubgroup := lattice_countable B
  rw [mul_comm] at hv
  obtain ⟨x, hx, hxK⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (cell_isAddFundamentalDomain B) (neg_closed hs) hc (by
      rw [finrank_euclideanSpace_fin]
      exact hv)
  exact ⟨x, x.property, fun h => hx (Subtype.ext h), hxK⟩

theorem minkowski_first_compact (hn : 1 ≤ n) (B : E n ≃ₗ[ℝ] E n) {K : Set (E n)}
    (hk : IsCompact K) (hc : Convex ℝ K) (hs : K = -K)
    (hv : 2 ^ n * covolume B ≤ euclideanVolume n K) :
    ∃ x ∈ lattice B, x ≠ 0 ∧ x ∈ K := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let : Countable (lattice B).toAddSubgroup := lattice_countable B
  let : DiscreteTopology (lattice B).toAddSubgroup := lattice_discrete B
  rw [mul_comm] at hv
  obtain ⟨x, hx, hxK⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (cell_isAddFundamentalDomain B) (neg_closed hs) hc hk (by
      rw [finrank_euclideanSpace_fin]
      exact hv)
  exact ⟨x, x.property, fun h => hx (Subtype.ext h), hxK⟩

end A056.GLattice
