import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.NilpotentProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.BCHCubic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TangentLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.NilpotentBCH
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Group.MinimalAxioms

open scoped BigOperators ContDiff Manifold

noncomputable section

namespace GeoEleven.C02.NilpotentBCH

open Specs.GeoEleven.C02.NilpotentBCH
open BCHPolynomials (B)
open LieAlgebrasAndRepresentations
open LieAlgebrasAndRepresentations.NilpotentBCH (Word inputMap)

universe u
variable {L : Type u} [LieRing L] [LieAlgebra ℝ L]

/-- The group law on the vector space for any valid cutoff. -/
@[instance_reducible] def group (c : ℕ) (hc : LieModule.lowerCentralSeries ℝ L L c = ⊥) :
    Group (Carrier L c) := by
  obtain ⟨ha, he, hi⟩ := NilpotentProduct.group_laws c hc
  letI : Mul (Carrier L c) := ⟨NilpotentProduct.product (L := L) c⟩
  letI : One (Carrier L c) := ⟨(0 : L)⟩
  letI : Inv (Carrier L c) := ⟨fun x => -(show L from x)⟩
  exact Group.ofLeftAxioms ha (fun x => (he x).1) (fun x => (hi x).1)

section Normed

variable [FiniteDimensional ℝ L]
local instance : NormedAddCommGroup L := vectorNormedGroup
local instance : NormedSpace ℝ L := vectorNormedSpace

attribute [local instance 100] LieRing.ofAssociativeRing in
private def bracketCLM : L →L[ℝ] L →L[ℝ] L :=
  (LieAlgebra.ad ℝ L).toLinearMap.toContinuousBilinearMap

@[simp] private theorem bracketCLM_apply (U V : L) : bracketCLM U V = ⁅U, V⁆ := rfl

private theorem contDiff_word (w : Word (FormalBCH.Two ℝ)) :
    ContDiff ℝ ∞ (fun xy : L × L => w.eval (k := ℝ) (inputMap xy.1 xy.2)) := by
  induction w with
  | letter a =>
    exact (contDiff_fst.const_smul (a 0)).add (contDiff_snd.const_smul (a 1))
  | bracket r s hr hs =>
    exact (bracketCLM.contDiff.comp hr).clm_apply hs

private theorem contDiff_B (n : ℕ) :
    ContDiff ℝ ∞ (fun xy : L × L => B n xy.1 xy.2) := by
  change ContDiff ℝ ∞ (fun xy : L × L =>
    (BCHPolynomials.polynomial n).eval (inputMap xy.1 xy.2))
  induction BCHPolynomials.polynomial n with
  | nil => exact contDiff_const
  | cons a P ih => exact ((contDiff_word a.2).const_smul a.1).add ih

private theorem word_scale (w : Word (FormalBCH.Two ℝ)) (r : ℝ) (U V : L) :
    w.eval (k := ℝ) (inputMap (r • U) (r • V)) =
      r ^ w.length • w.eval (k := ℝ) (inputMap U V) := by
  induction w with
  | letter a =>
    simp [Word.eval, Word.length, inputMap, smul_add, smul_smul, mul_comm]
  | bracket a b ha hb =>
    simp [Word.eval, Word.length, ha, hb, pow_add, smul_lie, lie_smul, smul_smul, mul_comm]

private theorem B_scale (n : ℕ) (r : ℝ) (U V : L) :
    B n (r • U) (r • V) = r ^ n • B n U V := by
  let P := BCHPolynomials.polynomial n
  change (P.map fun a => a.1 • a.2.eval (k := ℝ) (inputMap (r • U) (r • V))).sum =
    r ^ n • (P.map fun a => a.1 • a.2.eval (k := ℝ) (inputMap U V)).sum
  rw [List.smul_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply, word_scale, BCHPolynomials.homogeneous n a ha,
    smul_smul, mul_comm]

private def partialB (n : ℕ) (X U : L) : L :=
  fderiv ℝ (B n U) 0 X

private theorem smooth_slice (n : ℕ) (U : L) :
    ContDiff ℝ ∞ (B n U) :=
  (contDiff_B n).comp (contDiff_const.prodMk contDiff_id)

private theorem smooth_partialB (n : ℕ) (X : L) : ContDiff ℝ ∞ (partialB n X) := by
  have h : ContDiff ℝ ∞ (fun U : L => fderiv ℝ (B n U) 0) :=
    (contDiff_B n).fderiv (g := fun _ : L => 0) contDiff_const (by simp)
  exact h.clm_apply contDiff_const

private theorem hasDerivAt_line (X : L) :
    HasDerivAt (fun s : ℝ => s • X) X 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const X

private theorem hasDerivAt_B_line (n : ℕ) (U X : L) :
    HasDerivAt (fun s : ℝ => B n U (s • X)) (partialB n X U) 0 := by
  have h := ((smooth_slice n U).differentiable (by simp) 0).hasFDerivAt
  exact h.comp_hasDerivAt_of_eq 0 (hasDerivAt_line X) (zero_smul ℝ X).symm

private theorem hasDerivAt_power_smul {n : ℕ} (hn : 2 ≤ n) (X : L) :
    HasDerivAt (fun s : ℝ => s ^ n • X) 0 0 := by
  simpa [zero_pow (show n - 1 ≠ 0 by omega)] using
    (hasDerivAt_pow n (0 : ℝ)).smul_const X

/-- Scaling the base point of the partial derivative lowers its degree by one. -/
private theorem partialB_scale {n : ℕ} (hn : 3 ≤ n) (r : ℝ) (X U : L) :
    partialB n X (r • U) = r ^ (n - 1) • partialB n X U := by
  by_cases hr : r = 0
  · subst r
    have h := hasDerivAt_power_smul (n := n) (by omega) (B n (0 : L) X)
    have heq : (fun s : ℝ => B n (0 : L) (s • X)) =
        (fun s : ℝ => s ^ n • B n (0 : L) X) := by
      funext s
      simpa only [smul_zero] using B_scale n s (0 : L) X
    rw [← heq] at h
    have hz := (hasDerivAt_B_line n (0 : L) X).unique h
    simpa [zero_pow (show n - 1 ≠ 0 by omega)] using hz
  · have hleft : HasDerivAt (fun s : ℝ => B n (r • U) (s • (r • X)))
        (r • partialB n X (r • U)) 0 := by
      have h := ((smooth_slice n (r • U)).differentiable (by simp) 0).hasFDerivAt
      have hd := h.comp_hasDerivAt_of_eq 0 (hasDerivAt_line (r • X)) (zero_smul ℝ (r • X)).symm
      rw [map_smul] at hd
      exact hd
    have hright := (hasDerivAt_B_line n U X).const_smul (r ^ n)
    have heq : (fun s : ℝ => B n (r • U) (s • (r • X))) =
        (fun s : ℝ => r ^ n • B n U (s • X)) := by
      funext s
      simpa only [smul_comm s r X] using B_scale n r U (s • X)
    change HasDerivAt (fun s : ℝ => r ^ n • B n U (s • X)) _ 0 at hright
    rw [← heq] at hright
    apply smul_right_injective (M := L) hr
    change r • partialB n X (r • U) = r • (r ^ (n - 1) • partialB n X U)
    rw [hleft.unique hright, smul_smul, ← pow_succ', show n - 1 + 1 = n by omega]

private theorem partialB_high {n : ℕ} (hn : 3 ≤ n) (X : L) :
    HasFDerivAt (𝕜 := ℝ) (partialB n X) 0 0 := by
  have h := ((smooth_partialB n X).differentiable (by simp) 0).hasFDerivAt
  convert h using 1
  ext V
  have hd := h.comp_hasDerivAt_of_eq 0 (hasDerivAt_line V) (zero_smul ℝ V).symm
  have hp := hasDerivAt_power_smul (n := n - 1) (by omega) (partialB n X V)
  have heq : (fun s : ℝ => partialB n X (s • V)) =
      (fun s : ℝ => s ^ (n - 1) • partialB n X V) :=
    funext fun s => partialB_scale hn s X V
  rw [← heq] at hp
  exact (hd.unique hp).symm

private theorem partialB_zero (X : L) : partialB 0 X = fun _ => 0 := by
  funext U
  simp [partialB, show B 0 U = fun _ => 0 from funext (BCHPolynomials.B_zero U)]

private theorem partialB_one (X : L) : partialB 1 X = fun _ => X := by
  funext U
  rw [partialB, show B 1 U = fun y => U + y from funext (BCHCubic.B_one U)]
  change fderiv ℝ (fun y : L => U + id y) 0 X = X
  rw [fderiv_const_add, fderiv_id]
  rfl

private theorem partialB_two (X : L) :
    partialB 2 X = ((-(1 / 2 : ℝ)) • bracketCLM X : L →L[ℝ] L) := by
  funext U
  have hf : B 2 U = ((1 / 2 : ℝ) • bracketCLM U : L →L[ℝ] L) := by
    funext Y
    simp [BCHCubic.B_two]
  rw [partialB, hf, ContinuousLinearMap.fderiv]
  rw [smul_apply, smul_apply, bracketCLM_apply,
    bracketCLM_apply, neg_smul, ← smul_neg, lie_skew]

private theorem partialProduct_derivative (c : ℕ)
    (hc : LieModule.lowerCentralSeries ℝ L L c = ⊥) (X : L) :
    HasFDerivAt (fun U : L => fderiv ℝ (NilpotentProduct.product c U) 0 X)
      ((-(1 / 2 : ℝ)) • bracketCLM X) 0 := by
  let d := max c 2
  have hcd : c ≤ d := le_max_left _ _
  have h2 : 2 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
  have hf : (fun U : L => fderiv ℝ (NilpotentProduct.product c U) 0 X) =
      fun U => ∑ n ∈ Finset.range (d + 1), partialB n X U := by
    funext U
    have he : NilpotentProduct.product c U =
        fun Y => ∑ n ∈ Finset.range (d + 1), B n U Y :=
      funext (NilpotentProduct.cutoff c d hcd hc U)
    rw [he, fderiv_fun_sum (fun i _ => (smooth_slice i U).differentiable (by simp) 0)]
    simp [partialB]
  rw [hf]
  let D (n : ℕ) : L →L[ℝ] L := if n = 2 then (-(1 / 2 : ℝ)) • bracketCLM X else 0
  have hn (n : ℕ) : HasFDerivAt (partialB n X) (D n) 0 := by
    rcases n with _ | _ | _ | n
    · simpa [D, partialB_zero] using (hasFDerivAt_const (0 : L) (0 : L))
    · simpa [D, partialB_one] using (hasFDerivAt_const X (0 : L))
    · simpa [D, partialB_two] using (((-(1 / 2 : ℝ)) • bracketCLM X).hasFDerivAt (x := 0))
    · simpa [D] using partialB_high (n := n + 3) (by omega) X
  simpa [D, h2] using HasFDerivAt.fun_sum (u := Finset.range (d + 1)) (fun n _ => hn n)

end Normed

section Group

variable [FiniteDimensional ℝ L] {c : ℕ}
  [Fact (LieModule.lowerCentralSeries ℝ L L c = ⊥)]

local notation "BCHSpace" => Carrier L c
local notation "BCHModel" => 𝓘(ℝ, BCHSpace)

local instance : Group BCHSpace := group c Fact.out

/-- The BCH operations are smooth in the global vector-space chart. -/
theorem smoothGroup : LieGroup BCHModel ∞ BCHSpace where
  contMDiff_mul := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    apply ContDiff.contMDiff
    let := coordinateNorm L
    exact NilpotentProduct.smooth (coordinateNorm_core L) c
  contMDiff_inv := contDiff_neg.contMDiff

omit [Fact (LieModule.lowerCentralSeries ℝ L L c = ⊥)] in
private theorem halfRightBracket_apply (X V : BCHSpace) :
    (halfRightBracket X V : L) = (1 / 2 : ℝ) • ⁅(show L from V), (show L from X)⁆ := by
  change (-(1 / 2 : ℝ)) • ⁅(show L from X), (show L from V)⁆ = _
  rw [neg_smul, ← smul_neg, lie_skew]

/-- The derivative at the identity of the invariant extension of a vector
is one half of the bracket in the second slot. -/
theorem hasFDerivAt_invariantField (X : BCHSpace) :
    HasFDerivAt (𝕜 := ℝ) (F := BCHSpace) (fun U : BCHSpace => (mfderiv BCHModel BCHModel (U * ·) (1 : BCHSpace) X : BCHSpace))
      (halfRightBracket X) 0 := by
  simp_rw [mfderiv_eq_fderiv]
  let := vectorNormedGroup (L := L)
  let := vectorNormedSpace (L := L)
  change HasFDerivAt (𝕜 := ℝ) (E := L) (F := L)
    (fun U : L => fderiv ℝ (NilpotentProduct.product c U) 0 X) (halfRightBracket X) 0
  exact partialProduct_derivative c Fact.out (show L from X)

local instance : LieGroup BCHModel ∞ BCHSpace := smoothGroup (L := L) (c := c)

private theorem invariantField_identity (X : BCHSpace) :
    (mulInvariantVectorField (I := BCHModel) X (1 : BCHSpace) : BCHSpace) = X := by
  change mfderiv BCHModel BCHModel ((1 : BCHSpace) * ·) (1 : BCHSpace) X = X
  rw [show ((1 : BCHSpace) * ·) = id from funext one_mul, mfderiv_id]
  rfl

/-- The identity in vector-space coordinates identifies the tangent Lie
algebra of the BCH Lie group with the original Lie algebra. -/
def tangentEquiv :
    letI : LieGroup BCHModel (minSmoothness ℝ 3) BCHSpace := LieGroup.of_le (n := ∞) (by simp)
    GroupLieAlgebra BCHModel BCHSpace ≃ₗ⁅ℝ⁆ L := by
  letI : LieGroup BCHModel (minSmoothness ℝ 3) BCHSpace := LieGroup.of_le (n := ∞) (by simp)
  refine { toFun := fun X => X
           invFun := fun X => X
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl
           map_lie' := ?_ }
  intro X Y
  change ((⁅X, Y⁆ : GroupLieAlgebra BCHModel BCHSpace) : L) = ⁅(show L from X), (show L from Y)⁆
  have hX := (hasFDerivAt_invariantField (show BCHSpace from X)).fderiv
  have hY := (hasFDerivAt_invariantField (show BCHSpace from Y)).fderiv
  change fderiv (E := BCHSpace) (F := BCHSpace) ℝ (fun U : BCHSpace => (mulInvariantVectorField (I := BCHModel) X U : BCHSpace)) 0 =
    halfRightBracket (show BCHSpace from X) at hX
  change fderiv (E := BCHSpace) (F := BCHSpace) ℝ (fun U : BCHSpace => (mulInvariantVectorField (I := BCHModel) Y U : BCHSpace)) 0 =
    halfRightBracket (show BCHSpace from Y) at hY
  rw [GroupLieAlgebra.bracket_def, ← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_eq_lieBracketWithin]
  erw [VectorField.lieBracketWithin_univ]
  unfold VectorField.lieBracket
  change (show L from
    fderiv (E := BCHSpace) (F := BCHSpace) ℝ (fun U : BCHSpace => (mulInvariantVectorField (I := BCHModel) Y U : BCHSpace)) 0
        (mulInvariantVectorField (I := BCHModel) X (1 : BCHSpace)) -
    fderiv (E := BCHSpace) (F := BCHSpace) ℝ (fun U : BCHSpace => (mulInvariantVectorField (I := BCHModel) X U : BCHSpace)) 0
        (mulInvariantVectorField (I := BCHModel) Y (1 : BCHSpace))) = _
  rw [hX, hY]
  erw [invariantField_identity (show BCHSpace from X),
    invariantField_identity (show BCHSpace from Y)]
  change (show L from halfRightBracket (show BCHSpace from Y) (show BCHSpace from X)) -
    (show L from halfRightBracket (show BCHSpace from X) (show BCHSpace from Y)) = _
  erw [halfRightBracket_apply, halfRightBracket_apply]
  rw [← lie_skew (show L from Y) (show L from X),
    smul_neg, sub_neg_eq_add, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]

end Group

theorem global : globalExpected := by
  intro L _ _ _ c hc
  let : Fact (LieModule.lowerCentralSeries ℝ L L c = ⊥) := ⟨hc⟩
  exact ⟨group c hc, fun n hn => NilpotentProduct.vanishing c n hc hn,
    fun _ _ => rfl, rfl, fun _ => rfl, inferInstance, smoothGroup (L := L) (c := c),
    hasFDerivAt_invariantField, ⟨tangentEquiv (L := L) (c := c), fun _ => rfl⟩⟩

end GeoEleven.C02.NilpotentBCH
