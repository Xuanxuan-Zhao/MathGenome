import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D03_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPlanarBound
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSampleDrawing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

universe u
namespace A056.PlaneDrawing

private theorem sampledBound {V : Type u} [Fintype V] {G : SimpleGraph V}
    (D : PlaneDrawing G) (h : D.Good) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    p^2 * Nat.card G.edgeSet ≤ p^4 * D.crossingCount + 3 * (p * Nat.card V) := by
  classical
  obtain ⟨hw, _, _, hv, he, hc⟩ := D.sampling h p hp hp'
  rw [← he, ← hc, ← hv, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  have bound := Nat.sub_le_iff_le_add.mp
    (GPlanarBound.crossingBound _ (D.good_restrict h (retained r)))
  have realBound : (Nat.card (G.induce (retained r)).edgeSet : ℝ) ≤
      ((D.restrict (retained r)).crossingCount : ℝ) + 3 * Nat.card ↥(retained r) := by
    exact_mod_cast bound
  refine (mul_le_mul_of_nonneg_left realBound (hw r)).trans_eq ?_
  ring

/-- GEO-04 D03.02. Count all crossing locations of a good drawing. -/
theorem crossingLemma {V : Type u} [Finite V] {G : SimpleGraph V}
    (D : PlaneDrawing G) (h : D.Good) (hv : 1 ≤ Nat.card V)
    (he : 4 * Nat.card V ≤ Nat.card G.edgeSet) :
    (Nat.card G.edgeSet : ℝ)^3 / (64 * (Nat.card V : ℝ)^2) ≤ (D.crossingCount : ℝ) := by
  let _ := Fintype.ofFinite V
  let v : ℝ := Nat.card V
  let e : ℝ := Nat.card G.edgeSet
  have vpos : 0 < v := by unfold v; exact_mod_cast (show 0 < Nat.card V from hv)
  have dense : 4 * v ≤ e := by unfold v e; exact_mod_cast he
  have epos : 0 < e := lt_of_lt_of_le (by positivity) dense
  let p := 4 * v / e
  have ppos : 0 < p := by unfold p; positivity
  have ple : p ≤ 1 := (div_le_one epos).mpr dense
  apply le_of_mul_le_mul_left _ (pow_pos ppos 4)
  change p^4 * (e^3 / (64 * v^2)) ≤ p^4 * D.crossingCount
  calc
    _ = p^2 * e - 3 * (p * v) := by
      unfold p
      field_simp
      <;> ring
    _ ≤ _ := sub_le_iff_le_add.mpr (sampledBound D h p ppos.le ple)

end A056.PlaneDrawing
