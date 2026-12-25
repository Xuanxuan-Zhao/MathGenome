import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_ModuleDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_ResolutionDefs

namespace JointGeometry.GEO02.ResolutionDefs

open ModuleDefs

noncomputable section

abbrev freeDegreePiece := @Specs.JointGeometry.GEO02.ResolutionDefs.freeDegreePiece
abbrev quotientDegreePiece := @Specs.JointGeometry.GEO02.ResolutionDefs.quotientDegreePiece
abbrev freeHilbertFunction := @Specs.JointGeometry.GEO02.ResolutionDefs.freeHilbertFunction
abbrev hilbertFunction := @Specs.JointGeometry.GEO02.ResolutionDefs.hilbertFunction
abbrev freeHilbertSeries := @Specs.JointGeometry.GEO02.ResolutionDefs.freeHilbertSeries
abbrev hilbertSeries := @Specs.JointGeometry.GEO02.ResolutionDefs.hilbertSeries
abbrev isDegreeZeroMatrix := @Specs.JointGeometry.GEO02.ResolutionDefs.isDegreeZeroMatrix
abbrev homogeneousMaximalIdeal :=
  @Specs.JointGeometry.GEO02.ResolutionDefs.homogeneousMaximalIdeal
abbrev FiniteGradedFreeResolution :=
  @Specs.JointGeometry.GEO02.ResolutionDefs.FiniteGradedFreeResolution
abbrev isMinimal := @Specs.JointGeometry.GEO02.ResolutionDefs.isMinimal
abbrev bettiNumber := @Specs.JointGeometry.GEO02.ResolutionDefs.bettiNumber

variable {k : Type*} [Field k] {n r s : ℕ}

/-- A degree-zero matrix carries each source degree piece into the same target degree. -/
theorem mapsTo_degreePiece_of_isDegreeZeroMatrix {source : Fin s → ℤ} {target : Fin r → ℤ}
    {A : Matrix (Fin r) (Fin s) (Polynomial k n)} (hA : isDegreeZeroMatrix source target A)
    {d : ℤ} {f : FreeModule k n s} (hf : f ∈ freeDegreePiece source d) :
    A.mulVecLin f ∈ freeDegreePiece target d := by
  intro t ht
  obtain ⟨a, i⟩ := t
  by_contra hd
  apply (mem_support _ _).mp ht
  change (∑ j : Fin s, A i j * f j).coeff a = 0
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro b hb
  by_contra h
  have ha := Finset.mem_antidiagonal.mp hb
  have hA' := hA j (b.1, i) <| (mem_support _ _).mpr (left_ne_zero_of_mul h)
  have hf' : termDegree source (b.2, j) = d :=
    hf (b.2, j) <| (mem_support _ _).mpr (right_ne_zero_of_mul h)
  apply hd
  simp only [termDegree, Specs.JointGeometry.GEO02.ModuleDefs.termDegree] at hA' hf' ⊢
  rw [← ha]
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, Nat.cast_add]
  omega

namespace FiniteGradedFreeResolution

variable {target : Fin r → ℤ} {N : Submodule (Polynomial k n) (FreeModule k n r)}
    (R : FiniteGradedFreeResolution target N)

theorem range_differential_eq_bot {i : ℕ} (hi : R.length ≤ i) :
    LinearMap.range (R.differential i).mulVecLin = ⊥ := by
  have : IsEmpty (Fin (R.rank (i + 1))) := by
    rw [R.rank_eq_zero _ (Nat.lt_succ_of_le hi)]
    infer_instance
  apply (Submodule.eq_bot_iff _).mpr
  intro y hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  rw [Subsingleton.elim x 0, map_zero]

/-- At positive top degree `i + 1` the differential out is injective. -/
theorem differential_injective_at_top {i : ℕ} (hi : R.length ≤ i + 1) :
    Function.Injective (R.differential i).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, ← R.exact_differential i]
  exact R.range_differential_eq_bot hi

/-- A resolution with top degree zero has injective augmentation. -/
theorem augmentation_injective_of_length_eq_zero (h : R.length = 0) :
    Function.Injective R.augmentation := by
  rw [← LinearMap.ker_eq_bot, ← R.exact_augmentation]
  exact R.range_differential_eq_bot h.le

end FiniteGradedFreeResolution

end

end JointGeometry.GEO02.ResolutionDefs
