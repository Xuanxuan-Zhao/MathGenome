import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_01_Order
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C04_01_Metric
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum

namespace JointGeometry.CoordinateOrder

open CoordinateMetric (Plane affineLine Nondegenerate)

private theorem mem_affineLine_iff (F : Type*) [Field F] (X a v : Plane F) :
    X ∈ affineLine a v ↔ ∃ t : F, X = linePoint a v t :=
  Iff.rfl

private theorem nondegenerate_of_triangle {F : Type*} [Field F] {A B C : Plane F}
    (h : (incidence F).Triangle A B C) : Nondegenerate A B C := by
  refine ⟨h.1, fun hC => h.2.2.2 ?_⟩
  have hv : B - A ≠ (0, 0) := fun hz => h.1 (sub_eq_zero.mp hz).symm
  obtain ⟨l, hl, _⟩ := parametrizationIsLine F A (B - A) hv
  refine ⟨l, (hl A).mpr ?_, (hl B).mpr ?_, (hl C).mpr ((mem_affineLine_iff F C A _).mp hC)⟩
  · exact (mem_affineLine_iff F A A _).mp ⟨0, by simp⟩
  · exact (mem_affineLine_iff F B A _).mp ⟨1, by simp⟩

theorem incidence_order_congruence : Spec.incidenceOrderCongruence := by
  intro F _ _ _
  obtain ⟨hj, hp, ht⟩ := affineAxioms F
  refine ⟨hj, hp, ht, strictParameterTest F, betweennessOnLine F,
    betweennessInLineCoordinates F, betweennessReversal F, pasch F, ?_⟩
  intro hF
  refine ⟨CoordinateMetric.segment_transport hF, ?_, ?_⟩
  · intro A B C A' B' C' h h'
    exact CoordinateMetric.sas hF A B C A' B' C'
      (nondegenerate_of_triangle h) (nondegenerate_of_triangle h')
  · intro C r l P hr hP hinside
    obtain ⟨a, v, hv, hl⟩ := lineHasParametrization F l
    have hline (X : Plane F) : (incidence F).Incident X l ↔ X ∈ affineLine a v :=
      (hl X).trans (mem_affineLine_iff F X a v).symm
    obtain ⟨X, Y, hXY, hsecant⟩ := CoordinateMetric.line_circle_of_mem hF hr hv
      ((hline P).mp hP) hinside
    exact ⟨X, Y, hXY, fun Z => ((hline Z).and Iff.rfl).trans (hsecant Z)⟩

end JointGeometry.CoordinateOrder

namespace JointGeometry.CoordinateMetric

private theorem two_not_square_rat : ¬ IsSquare (2 : ℚ) := by
  intro h
  have hnat : IsSquare (2 : ℕ) := Rat.isSquare_ofNat_iff.mp h
  obtain ⟨n, hn⟩ := hnat
  have hlt : n < 2 := by
    by_contra! hle
    have hmul : 2 * 2 ≤ n * n := Nat.mul_le_mul hle hle
    omega
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl <;> norm_num at hn

theorem rational_diagonal_unit_circle : Spec.rationalDiagonalUnitCircle := by
  dsimp only [Spec.rationalDiagonalUnitCircle]
  have hdiag (X : Plane ℚ) : X ∈ affineLine (0, 0) (1, 1) ↔ X.1 = X.2 := by
    change (∃ t : ℚ, X = (0 + t * 1, 0 + t * 1)) ↔ _
    simp only [mul_one, zero_add]
    exact ⟨by rintro ⟨t, rfl⟩; rfl, fun h => ⟨X.1, Prod.ext rfl h.symm⟩⟩
  refine ⟨by norm_num, ?_, ?_, (hdiag _).mpr rfl, ?_, ?_⟩
  · intro h
    exact (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg Prod.fst h)
  · intro X
    refine ⟨hdiag X, (hdiag X).trans ?_⟩
    rw [CoordinateOrder.incident_graph, one_mul, add_zero, eq_comm]
  · change ((0 : ℚ) - 0) ^ 2 + (0 - 0) ^ 2 < 1 ^ 2
    norm_num
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro X hX
    have hxy := (hdiag X).mp hX.1
    have hcircle := hX.2
    change (X.1 - 0) ^ 2 + (X.2 - 0) ^ 2 = (1 : ℚ) ^ 2 at hcircle
    simp only [sub_zero, ← hxy, one_pow] at hcircle
    have hsq : (2 * X.1) ^ 2 = 2 := by
      linear_combination 2 * hcircle
    exact two_not_square_rat ⟨2 * X.1, by simpa only [pow_two] using hsq.symm⟩

end JointGeometry.CoordinateMetric
