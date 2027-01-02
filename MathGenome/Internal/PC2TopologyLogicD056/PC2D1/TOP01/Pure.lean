import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Pure
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.Simplex
import MathGenome.Internal.PointSetTopology.D10Topology.Ch17.Sperner

open D10Topology.Ch17
namespace PC2D1.TOP01

theorem pure_delta : Specs.PC2D1.TOP01.pure_delta := by
  intro n K h
  exact geometricComplex_pure_of_support K (standardAffineSimplex n) h.1

theorem pure_face : Specs.PC2D1.TOP01.pure_face := by
  classical
  intro n K I h
  cases hcard : I.card with
  | zero =>
    have hI := Finset.card_eq_zero.mp hcard
    subst I
    intro s hs
    have hsub := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    have hx' := hsub hx
    change x ∈ convexHull ℝ ((standardAffineSimplex n).points ''
      (↑(∅ : Finset (Fin (n + 1))) : Set (Fin (n + 1)))) at hx'
    simp at hx'
  | succ k =>
    -- The face has its own dimension k in the same ambient Euclidean space.
    apply geometricComplex_pure_of_support _ ((standardAffineSimplex n).face hcard)
    rw [simplexHull_face]
    exact h.1

theorem exists_compatible_triangulation :
    Specs.PC2D1.TOP01.exists_compatible_triangulation := by
  intro n K h
  let T : Triangulation (standardAffineSimplex n) := ⟨K, h.1.1, pure_delta K h.1⟩
  refine ⟨T, rfl, ?_, fun _ => rfl, rfl, rfl, rfl⟩
  intro I
  exact ⟨(h.2 I).1, pure_face K I (h.2 I)⟩

end PC2D1.TOP01
