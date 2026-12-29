import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U135.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D12.U135.Defect
import Mathlib.Algebra.BigOperators.Fin

open D12Complex.SchwarzChristoffel

namespace NotesR057.D12.U135

/-- R057-D12-135. Infinity maps to an interior side point. -/
theorem sideAngleDefect : Specs.NotesR057.D12.U135.sideAngleDefect := by
  intro n P v α F G a hP hp e he ha hav hinfty
  obtain ⟨h⟩ := finite_boundary_data n P v α F G a hP hp e he ha hav hinfty
  simpa only [one_add_one_eq_two] using (angleDefect n a α 1 P F G h).1

/-- R057-D12-135. Infinity maps to the last of the n + 1 vertices. -/
theorem lastVertexAngleDefect : Specs.NotesR057.D12.U135.lastVertexAngleDefect := by
  intro n P v α F G a hP hp e he ha hav hinfty
  obtain ⟨h⟩ := infinity_boundary_data n P v α F G a hP hp e he ha hav hinfty
  obtain ⟨hfin, htotal⟩ := angleDefect n a (fun j => α j.castSucc) (α (Fin.last n)) P F G h
  refine ⟨hfin, ?_⟩
  rw [Fin.sum_univ_castSucc]
  exact htotal

end NotesR057.D12.U135
