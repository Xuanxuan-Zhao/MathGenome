import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SpecialLinearKilling
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SemisimpleAlgebra
import Mathlib.LinearAlgebra.Matrix.StdBasis

namespace GeoEleven.D01.SpecialLinearKilling

open Specs.GeoEleven.D01.SpecialLinearKilling
open Specs.GeoEleven.SpecialLinear

attribute [local instance] LieRing.ofAssociativeRing

local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

private theorem trace_zero (X : SLAlgebra n) : Matrix.trace X.val = 0 :=
  X.property

private noncomputable def sandwich (A B : Mat[n]) : Module.End ℝ (Mat[n]) where
  toFun Z := A * Z * B
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' r X := by simp

private theorem stdBasis_repr (Z : Mat[n]) (i j : Fin n) :
    (Matrix.stdBasis ℝ (Fin n) (Fin n)).repr Z (i, j) = Z i j := by
  simp [Matrix.stdBasis]

private theorem trace_sandwich (A B : Mat[n]) :
    LinearMap.trace ℝ (Mat[n]) (sandwich A B) = Matrix.trace A * Matrix.trace B := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Matrix.stdBasis ℝ (Fin n) (Fin n))]
  unfold Matrix.trace
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, stdBasis_repr, Matrix.stdBasis_eq_single]
  change (A * Matrix.single i j (1 : ℝ) * B) i j = A i i * B j j
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hk, mul_zero]
  · simp

private noncomputable def commutator (A : Mat[n]) : Module.End ℝ (Mat[n]) :=
  sandwich A 1 - sandwich 1 A

private theorem commutator_apply (A Z : Mat[n]) :
    commutator A Z = A * Z - Z * A := by
  simp [commutator, sandwich]

private noncomputable def commutatorToSL (A : Mat[n]) : Mat[n] →ₗ[ℝ] SLAlgebra n :=
  (commutator A).codRestrict (traceZeroValue n ℝ).toSubmodule fun Z => by
    change Matrix.trace (commutator A Z) = 0
    rw [commutator_apply, Matrix.trace_sub, Matrix.trace_mul_comm A Z, sub_self]

/-- The ambient commutator lands in the trace-zero subspace, so the rectangular trace
identity identifies the ambient trace with the trace on that subspace. -/
private theorem trace_ad_comp (X Y : SLAlgebra n) :
    killingForm ℝ (SLAlgebra n) X Y =
      LinearMap.trace ℝ (Mat[n]) (commutator X.val ∘ₗ commutator Y.val) := by
  let inc : SLAlgebra n →ₗ[ℝ] Mat[n] := (traceZeroValue n ℝ).toSubmodule.subtype
  let T := commutatorToSL X.val ∘ₗ commutator Y.val
  have h₁ : LieAlgebra.ad ℝ (SLAlgebra n) X ∘ₗ LieAlgebra.ad ℝ (SLAlgebra n) Y =
      T ∘ₗ inc := by
    apply LinearMap.ext
    intro Z
    apply Subtype.ext
    change X.val * (Y.val * Z.val - Z.val * Y.val) -
      (Y.val * Z.val - Z.val * Y.val) * X.val =
        commutator X.val (commutator Y.val Z.val)
    rw [commutator_apply, commutator_apply]
  have h₂ : inc ∘ₗ T = commutator X.val ∘ₗ commutator Y.val := rfl
  rw [killingForm_apply_apply, h₁, LinearMap.trace_comp_comm' inc T, h₂]

theorem killingForm_eq : killingFormType := by
  intro n _ X Y
  rw [trace_ad_comp]
  have h :
      commutator X.val ∘ₗ commutator Y.val =
        sandwich (X.val * Y.val) 1 - sandwich X.val Y.val -
          sandwich Y.val X.val + sandwich 1 (Y.val * X.val) := by
    apply LinearMap.ext
    intro Z
    simp only [LinearMap.comp_apply, commutator_apply, LinearMap.add_apply,
      LinearMap.sub_apply, sandwich, LinearMap.coe_mk, AddHom.coe_mk, one_mul, mul_one,
      mul_sub, sub_mul, mul_assoc]
    abel
  rw [h, map_add, map_sub, map_sub]
  simp only [trace_sandwich, trace_zero, mul_zero, sub_zero, Matrix.trace_one,
    Fintype.card_fin]
  rw [Matrix.trace_mul_comm Y.val X.val]
  ring

private noncomputable def negTranspose (X : SLAlgebra n) : SLAlgebra n :=
  ⟨-X.val.transpose, by
    change Matrix.trace (-X.val.transpose) = 0
    rw [Matrix.trace_neg, Matrix.trace_transpose, trace_zero, neg_zero]⟩

private noncomputable def theta : SLAlgebra n ≃ₗ⁅ℝ⁆ SLAlgebra n where
  toFun := negTranspose
  invFun := negTranspose
  left_inv X := Subtype.ext (by simp [negTranspose, Matrix.transpose_neg])
  right_inv X := Subtype.ext (by simp [negTranspose, Matrix.transpose_neg])
  map_add' X Y := Subtype.ext (by simp [negTranspose, Matrix.transpose_add, add_comm])
  map_smul' r X := Subtype.ext (by simp [negTranspose, Matrix.transpose_smul])
  map_lie' {X Y} := by
    apply Subtype.ext
    change -(X.val * Y.val - Y.val * X.val).transpose =
      -X.val.transpose * -Y.val.transpose - -Y.val.transpose * -X.val.transpose
    simp [Matrix.transpose_sub, Matrix.transpose_mul, neg_sub]

private theorem trace_mul_transpose_pos (X : SLAlgebra n) (hX : X ≠ 0) :
    0 < Matrix.trace (X.val * X.val.transpose) := by
  obtain ⟨i, j, hij⟩ : ∃ i j, X.val i j ≠ 0 := by
    by_contra! h
    apply hX
    apply Subtype.ext
    ext i j
    exact h i j
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ => mul_self_nonneg _)
  exact ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun l _ => mul_self_nonneg _)
    ⟨j, Finset.mem_univ _, mul_self_pos.mpr hij⟩⟩

private theorem killingForm_transpose_pos (hn : 1 ≤ n) (X : SLAlgebra n) (hX : X ≠ 0) :
    0 < killingForm ℝ (SLAlgebra n) X (-negTranspose X) := by
  rw [killingForm_eq n hn]
  change 0 < 2 * (n : ℝ) * Matrix.trace (X.val * - -X.val.transpose)
  rw [neg_neg]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos (mul_pos (by norm_num) hn') (trace_mul_transpose_pos X hX)

theorem semisimple : semisimpleType := by
  intro n hn
  apply (D02.SemisimpleAlgebra.semisimple_iff_killingForm_nondegenerate ℝ (SLAlgebra n)).2
  have left : (killingForm ℝ (SLAlgebra n)).SeparatingLeft := by
    intro X hX
    by_contra h
    exact (ne_of_gt (killingForm_transpose_pos hn X h)) (hX (-negTranspose X))
  refine ⟨left, fun X hX => left X fun Y => ?_⟩
  rw [LieModule.traceForm_comm, hX]

theorem cartanData : cartanDataType := by
  intro n hn
  let d : Specs.GeoEleven.D01.CartanData.Data (SLAlgebra n) :=
    { radical_eq_bot := semisimple n hn
      theta := theta
      involutive := theta.left_inv
      positive := by
        intro X hX
        change 0 < -killingForm ℝ (SLAlgebra n) X (negTranspose X)
        rw [← map_neg]
        exact killingForm_transpose_pos hn X hX }
  refine ⟨d, fun X => rfl, fun X => ?_⟩
  rw [Specs.GeoEleven.D01.CartanData.kValue, Module.End.mem_eigenspace_iff, one_smul]
  change negTranspose X = X ↔ X.val.transpose = -X.val
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    change -X.val.transpose = X.val at hv
    simpa using congrArg Neg.neg hv
  · intro h
    apply Subtype.ext
    change -X.val.transpose = X.val
    rw [h, neg_neg]

end GeoEleven.D01.SpecialLinearKilling
