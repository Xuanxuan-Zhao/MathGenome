import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.FiniteInertia

namespace Geo0702.Index.FiniteInertia

open Specs.Geo0702.Index.FiniteInertia
open Specs.Geo0702.Index.FormIndex (index nullity radical)
open Module (finrank)
open QuadraticMap (weightedSumSquares)

universe u v w

noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (NeZero.ne _)

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

private theorem negative_iff {B : LinearMap.BilinForm ℝ V} {U : Submodule ℝ V} :
    ((-B.toQuadraticMap).restrict U).PosDef ↔ ∀ x ∈ U, x ≠ 0 → B x x < 0 := by
  constructor
  · intro h x hx hn
    simpa [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply] using
      h ⟨x, hx⟩ (by simpa using hn)
  · intro h x hx
    simpa [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply] using
      h x x.property (by simpa using hx)

variable [FiniteDimensional ℝ V]

private theorem index_eq_sigNeg (B : LinearMap.BilinForm ℝ V) :
    index B = (sigNeg B.toQuadraticMap : ℕ∞) := by
  obtain ⟨U, hU, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef B.toQuadraticMap
  unfold index
  refine le_antisymm (iSup_le fun W => ?_) ?_
  · exact ENat.natCast_le_natCast.mpr (le_sigNeg_of_negDef B.toQuadraticMap
      (negative_iff.mpr W.property.2))
  · rw [← hU]
    let W : {W : Submodule ℝ V // FiniteDimensional ℝ W ∧
        ∀ x ∈ W, x ≠ 0 → B x x < 0} := ⟨U, inferInstance, negative_iff.mp hneg⟩
    exact le_iSup (fun W => (finrank ℝ W.val : ℕ∞)) W

omit [FiniteDimensional ℝ V] in
private theorem radical_eq (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) :
    B.toQuadraticMap.radical = radical B := by
  rw [QuadraticMap.radical_eq_ker_associated, QuadraticMap.associated_left_inverse ℝ hB.eq]
  rfl

private theorem nullity_eq_finrank (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm) :
    nullity B = (finrank ℝ B.toQuadraticMap.radical : Cardinal.{u}) := by
  rw [radical_eq B hB, Module.finrank_eq_rank]
  rfl

theorem diagonalization_conditional : DiagonalizationType.{u} := by
  intro V _ _ _ B _
  exact QuadraticForm.equivalent_weightedSumSquares B.toQuadraticMap

theorem diagonalCounts_conditional : DiagonalCountsType.{u, w} := by
  intro V _ _ _ ι _ B d hB e
  rw [index_eq_sigNeg, index_eq_sigNeg, LinearMap.BilinMap.toQuadraticMap_neg,
    sigNeg_neg, QuadraticForm.sigPos_of_equiv_weightedSumSquares e,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares e, nullity_eq_finrank B hB,
    QuadraticForm.finrank_radical_of_equiv_weightedSumSquares e]
  exact ⟨rfl, rfl, rfl⟩

theorem attainment_conditional : AttainmentType.{u} := by
  intro V _ _ _ B _
  obtain ⟨U, hU, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef B.toQuadraticMap
  exact ⟨U, negative_iff.mp hneg, by rw [index_eq_sigNeg, hU]⟩

theorem congruence_conditional : CongruenceType.{u, v} := by
  intro V W _ _ _ _ _ _ B C e hB hC he
  have h : QuadraticMap.Equivalent B.toQuadraticMap C.toQuadraticMap :=
    ⟨⟨e, fun x => he x x⟩⟩
  simp only [index_eq_sigNeg, h.sigNeg_eq, nullity_eq_finrank B hB, nullity_eq_finrank C hC,
    h.rank_radical_eq, Cardinal.lift_natCast, and_self]

private theorem ncard_sum_cases {ι κ : Type*} [Finite ι] [Finite κ]
    (p : ι → Prop) (q : κ → Prop) :
    {i | Sum.elim p q i}.ncard = {i | p i}.ncard + {j | q j}.ncard := by
  change Nat.card {i // Sum.elim p q i} = Nat.card {i // p i} + Nat.card {j // q j}
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  rfl

theorem orthogonalSum_add_conditional : OrthogonalSumType.{u, v} := by
  intro V W _ _ _ _ _ _ B C hB hC
  obtain ⟨d, ⟨e⟩⟩ := diagonalization_conditional B hB
  obtain ⟨f, ⟨g⟩⟩ := diagonalization_conditional C hC
  let h := Sum.elim d f
  let eSum := (e.toLinearEquiv.prodCongr g.toLinearEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm
  have hSum : QuadraticMap.Equivalent (orthogonalSum B C).toQuadraticMap
      (weightedSumSquares ℝ h) := by
    refine ⟨⟨eSum, fun x => ?_⟩⟩
    change weightedSumSquares ℝ h (eSum x) = B x.1 x.1 + C x.2 x.2
    rw [← LinearMap.BilinMap.toQuadraticMap_apply B x.1,
      ← LinearMap.BilinMap.toQuadraticMap_apply C x.2, ← e.map_app x.1, ← g.map_app x.2]
    simp [QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type, eSum, h, -QuadraticMap.IsometryEquiv.map_app]
  have hSymm : (orthogonalSum B C).IsSymm :=
    ⟨fun x y => congrArg₂ (· + ·) (hB.eq x.1 y.1) (hC.eq x.2 y.2)⟩
  obtain ⟨_, iB, nB⟩ := diagonalCounts_conditional B d hB ⟨e⟩
  obtain ⟨_, iC, nC⟩ := diagonalCounts_conditional C f hC ⟨g⟩
  obtain ⟨_, iSum, nSum⟩ := diagonalCounts_conditional (orthogonalSum B C) h hSymm hSum
  have count (p : ℝ → Prop) :
      {i | p (h i)}.ncard = {i | p (d i)}.ncard + {j | p (f j)}.ncard := by
    rw [← ncard_sum_cases]
    congr 1
    ext i
    cases i <;> rfl
  rw [iB, iC, iSum, nB, nC, nSum, count (· < 0), count (· = 0)]
  simp only [Nat.cast_add, Cardinal.lift_natCast, and_self]

theorem zeroDimension_conditional : ZeroDimensionType.{u} := by
  intro V _ _ _ B hB hdim
  obtain ⟨d, e⟩ := diagonalization_conditional B hB
  obtain ⟨_, hi, hn⟩ := diagonalCounts_conditional B d hB e
  have : IsEmpty (Fin (finrank ℝ V)) := hdim ▸ inferInstanceAs (IsEmpty (Fin 0))
  have empty_set (s : Set (Fin (finrank ℝ V))) : s = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun i => isEmptyElim i
  simp only [hi, hn, empty_set, Set.ncard_empty, Nat.cast_zero, and_self]

end Geo0702.Index.FiniteInertia

universe v8_closure_7d9162a58b8f975d_u0 v8_closure_7d9162a58b8f975d_u1
theorem _root_.«Geo0702».«Index».«FiniteInertia».«attainment» : _root_.«Specs».«Geo0702».«Index».«FiniteInertia».«AttainmentType».{v8_closure_7d9162a58b8f975d_u0} :=
  @_root_.«Geo0702».«Index».«FiniteInertia».«attainment_conditional».{v8_closure_7d9162a58b8f975d_u0}
theorem _root_.«Geo0702».«Index».«FiniteInertia».«congruence» : _root_.«Specs».«Geo0702».«Index».«FiniteInertia».«CongruenceType».{v8_closure_7d9162a58b8f975d_u0, v8_closure_7d9162a58b8f975d_u1} :=
  @_root_.«Geo0702».«Index».«FiniteInertia».«congruence_conditional».{v8_closure_7d9162a58b8f975d_u0, v8_closure_7d9162a58b8f975d_u1}
theorem _root_.«Geo0702».«Index».«FiniteInertia».«diagonalCounts» : _root_.«Specs».«Geo0702».«Index».«FiniteInertia».«DiagonalCountsType».{v8_closure_7d9162a58b8f975d_u0, v8_closure_7d9162a58b8f975d_u1} :=
  @_root_.«Geo0702».«Index».«FiniteInertia».«diagonalCounts_conditional».{v8_closure_7d9162a58b8f975d_u0, v8_closure_7d9162a58b8f975d_u1}
theorem _root_.«Geo0702».«Index».«FiniteInertia».«diagonalization» : _root_.«Specs».«Geo0702».«Index».«FiniteInertia».«DiagonalizationType».{v8_closure_7d9162a58b8f975d_u0} :=
  @_root_.«Geo0702».«Index».«FiniteInertia».«diagonalization_conditional».{v8_closure_7d9162a58b8f975d_u0}
theorem _root_.«Geo0702».«Index».«FiniteInertia».«orthogonalSum_add» : _root_.«Specs».«Geo0702».«Index».«FiniteInertia».«OrthogonalSumType».{v8_closure_7d9162a58b8f975d_u0, v8_closure_7d9162a58b8f975d_u1} :=
  @_root_.«Geo0702».«Index».«FiniteInertia».«orthogonalSum_add_conditional».{v8_closure_7d9162a58b8f975d_u0, v8_closure_7d9162a58b8f975d_u1}
theorem _root_.«Geo0702».«Index».«FiniteInertia».«zeroDimension» : _root_.«Specs».«Geo0702».«Index».«FiniteInertia».«ZeroDimensionType».{v8_closure_7d9162a58b8f975d_u0} :=
  @_root_.«Geo0702».«Index».«FiniteInertia».«zeroDimension_conditional».{v8_closure_7d9162a58b8f975d_u0}
