import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_OMin
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Complexes
import Mathlib.Analysis.Convex.Combination

namespace JointGeometry.GEO13

open Set
open scoped BigOperators

noncomputable section

abbrev FiniteSimplicialComplex := Specs.JointGeometry.GEO13_Complexes.FiniteSimplicialComplex
abbrev FiniteSimplicialComplex.HasRationalVertices {F : Type*} [Field F] [LinearOrder F]
    {n : ℕ} (K : FiniteSimplicialComplex F n) :=
  Specs.JointGeometry.GEO13_Complexes.FiniteSimplicialComplex.HasRationalVertices K
abbrev FiniteSimplicialComplex.realization {F : Type*} [Field F] [LinearOrder F]
    {n : ℕ} (K : FiniteSimplicialComplex F n) :=
  Specs.JointGeometry.GEO13_Complexes.FiniteSimplicialComplex.realization K
abbrev FiniteSimplicialComplex.empty :=
  Specs.JointGeometry.GEO13_Complexes.FiniteSimplicialComplex.empty
abbrev openSimplex := @Specs.JointGeometry.GEO13_Complexes.openSimplex
abbrev openFaceUnion := @Specs.JointGeometry.GEO13_Complexes.openFaceUnion
abbrev CoordinateHomeomorph := @Specs.JointGeometry.GEO13_Complexes.CoordinateHomeomorph

set_option linter.checkUnivs false in
abbrev IsCompatibleFaceHomeomorph := @Specs.JointGeometry.GEO13_Complexes.IsCompatibleFaceHomeomorph
set_option linter.checkUnivs false in
abbrev CompatibleTriangulation := @Specs.JointGeometry.GEO13_Complexes.CompatibleTriangulation
set_option linter.checkUnivs false in
abbrev CompatibleTriangulationOn := @Specs.JointGeometry.GEO13_Complexes.CompatibleTriangulationOn

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

/-- In a closed simplex, the vertices with nonzero barycentric weight form a nonempty face.
Consequently all the open faces together cover the realization. -/
theorem FiniteSimplicialComplex.openFaceUnion_faces (K : FiniteSimplicialComplex F n) :
    openFaceUnion K.faces = K.realization := by
  classical
  ext x
  change (x ∈ ⋃ s ∈ K.faces, openSimplex s) ↔ x ∈ K.toSimplicialComplex.space
  rw [Set.mem_iUnion₂, Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, w, hw_pos, hw_sum, hw_point⟩
    exact ⟨s, hs, Finset.mem_convexHull'.2
      ⟨w, fun y hy => (hw_pos y hy).le, hw_sum, hw_point⟩⟩
  · rintro ⟨s, hs, hx⟩
    obtain ⟨w, hw_nonneg, hw_sum, hw_point⟩ := Finset.mem_convexHull'.1 hx
    let t := s.filter fun y => 0 < w y
    have hts : t ⊆ s := Finset.filter_subset _ _
    have hw_zero : ∀ y ∈ s, y ∉ t → w y = 0 := by
      intro y hy hyt
      exact le_antisymm
        (le_of_not_gt fun h => hyt (Finset.mem_filter.mpr ⟨hy, h⟩)) (hw_nonneg y hy)
    have ht_sum : (∑ y ∈ t, w y) = 1 :=
      (Finset.sum_subset hts hw_zero).trans hw_sum
    have ht_nonempty : t.Nonempty := by
      by_contra ht
      have ht_empty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      simp [ht_empty] at ht_sum
    refine ⟨t, K.toSimplicialComplex.down_closed hs hts ht_nonempty, w, ?_, ht_sum, ?_⟩
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · exact (Finset.sum_subset hts (fun y hy hyt => by rw [hw_zero y hy hyt, zero_smul])).trans
        hw_point

end

end JointGeometry.GEO13
