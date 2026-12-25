import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Pure
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C04_01
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13

open JointGeometry.OrderedRing
open Specs.JointGeometry
open GEO13_OMin GEO13_Cells GEO13_Cylinders GEO13_C04_01 Set
open JointGeometry.GEO13_Pure
  (definableIffSemialgebraic definableMapIffSemialgebraicMap pureIsOMinimal)

open private compatible_cell_subset from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellStep

universe u

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

private theorem definableLevels_pure_iff {n : ℕ} {cells : Set (Cell F n)}
    (levels : CylindricalLevels F cells) :
    DefinableLevels (pureExpansion F) levels ↔ SemialgebraicLevels levels := by
  induction levels with
  | zero => rfl
  | succ previous stack ih =>
      change (_ ∧ _) ↔ (_ ∧ _)
      exact and_congr ih (forall_congr' fun c => forall_congr' fun i =>
        definableIffSemialgebraic (sectionCell (stack c) i).carrier)

/-- Finite families of semialgebraic sets admit compatible semialgebraic
cylindrical decompositions over any real closed field. -/
theorem semialgebraic_cell_decomposition : semialgebraicCellDecompositionStatement.{u} := by
  intro F _ _ _ _ n marked hfinite hsemi
  obtain ⟨d, hd, hcompat⟩ :=
    cell_decomposition (pureExpansion F) (pureIsOMinimal F) n marked hfinite
      (fun s hs => (definableIffSemialgebraic s).mpr (hsemi s hs))
  exact ⟨d, (definableLevels_pure_iff d.2).mp hd, hcompat⟩

private def signLocus {n : ℕ} (p : MvPolynomial (Fin n) F) (s : Sign) :
    Set (Fin n → F) :=
  {x | s.holds (MvPolynomial.eval x p)}

omit [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem signLocus_semialgebraic {n : ℕ} (p : MvPolynomial (Fin n) F) (s : Sign) :
    IsSemialgebraic (signLocus p s) := by
  obtain ⟨t, rfl⟩ := Term.toPolynomial_surjective p
  refine ⟨.atom s t, rfl, fun x => ?_⟩
  change s.holds (MvPolynomial.eval₂ (RingHom.id F) x t.toPolynomial) ↔
    s.holds (t.eval (RingHom.id F) x)
  rw [Term.eval_toPolynomial (RingHom.id F) x t]

/-- All polynomials in a finite family have constant sign on the cells
of a single semialgebraic cylindrical decomposition. -/
theorem sign_invariant_cell_decomposition : signInvariantCellDecompositionStatement.{u} := by
  classical
  intro F _ _ _ _ n polynomials hfinite
  let signs : Finset Sign := {.negative, .zero, .positive}
  have hsigns (s : Sign) : s ∈ (signs : Set Sign) := by cases s <;> simp [signs]
  let marked := Set.image2 signLocus polynomials (signs : Set Sign)
  have hmarked : marked.Finite := hfinite.image2 signLocus signs.finite_toSet
  obtain ⟨d, hd, hcompat⟩ := semialgebraic_cell_decomposition n marked hmarked (by
    rintro _ ⟨p, _, s, _, rfl⟩
    exact signLocus_semialgebraic p s)
  refine ⟨d, hd, fun p hp c => ?_⟩
  by_cases h : c.val.carrier.Nonempty
  · obtain ⟨x, hx⟩ := h
    have hsign : ∃ s : Sign, x ∈ signLocus p s := by
      rcases lt_trichotomy (MvPolynomial.eval x p) 0 with hlt | heq | hgt
      · exact ⟨.negative, hlt⟩
      · exact ⟨.zero, heq⟩
      · exact ⟨.positive, hgt⟩
    obtain ⟨s, hs⟩ := hsign
    have hmem : signLocus p s ∈ marked := mem_image2_of_mem hp (hsigns s)
    exact ⟨s, fun _ hy => compatible_cell_subset hcompat hmem c hx hs hy⟩
  · exact ⟨.zero, fun x hx => (h ⟨x, hx⟩).elim⟩

/-- Each cell is semialgebraically homeomorphic to the open cube with
one coordinate for each band step in the cell's construction. -/
theorem semialgebraic_cell_cube : semialgebraicCellCubeStatement.{u} := by
  intro F _ _ _ _ n d hd c
  obtain ⟨e, he, hinv⟩ := cell_cube (pureExpansion F) d
    ((definableLevels_pure_iff d.2).mpr hd) c
  exact ⟨e, (definableMapIffSemialgebraicMap _).mp he,
    (definableMapIffSemialgebraicMap _).mp hinv⟩

end JointGeometry.GEO13
