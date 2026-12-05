import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FormContraction
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.Cartan
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.Tensors
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-! First-slot contraction in the intrinsic cotangent exterior powers. -/

set_option autoImplicit false
noncomputable section

namespace Geo06.FormContraction

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.DifferentialData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.VectorFieldData
open _root_.SmoothManifolds.CartanData (evaluationEquiv)
open _root_.SmoothManifolds.CartanResults (evaluationEquiv_apply)
open Specs.Geo06.FormContraction Filter
open scoped Topology

universe u

def contraction : contractionType.{u} := @contractionValue.{u}

theorem contraction_apply : contraction_applyType.{u} :=
  _root_.SmoothManifolds.CartanResults.contraction_apply

theorem contraction_zero : contraction_zeroType.{u} := by
  intro n a M _ S C X ω
  rfl

theorem contraction_linear : contraction_linearType.{u} :=
  _root_.SmoothManifolds.CartanResults.contraction_linear

theorem contraction_anticomm : contraction_anticommType.{u} :=
  _root_.SmoothManifolds.CartanResults.contraction_anticomm

theorem contraction_smooth : contraction_smoothType.{u} := by
  intro n a M _ S C B X k ω hω
  exact _root_.SmoothManifolds.CartanResults.contraction_smooth C B X k ω hω

section Wedge

open Module

private theorem contractLeft_mul {W : Type u} [AddCommGroup W] [Module ℝ W]
    (d : Dual ℝ W) (a b : ExteriorAlgebra ℝ W) :
    CliffordAlgebra.contractLeft d (a * b) =
      CliffordAlgebra.contractLeft d a * b +
        CliffordAlgebra.involute a * CliffordAlgebra.contractLeft d b := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r => simp [CliffordAlgebra.contractLeft_algebraMap_mul]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]; abel
  | ι_mul x y hy =>
    rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, hy, CliffordAlgebra.contractLeft_ι_mul]
    simp only [map_mul, CliffordAlgebra.involute_ι, smul_mul_assoc, mul_add,
      sub_mul, neg_mul, mul_assoc]
    abel

private theorem involute_homogeneous {W : Type u} [AddCommGroup W] [Module ℝ W]
    (k : ℕ) (a : ⋀[ℝ]^k W) :
    CliffordAlgebra.involute (a : ExteriorAlgebra ℝ W) =
      (-1 : ℝ) ^ k • (a : ExteriorAlgebra ℝ W) := by
  let inc := (⋀[ℝ]^k W).subtype
  have h : CliffordAlgebra.involute.toLinearMap.comp inc = ((-1 : ℝ) ^ k) • inc := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change CliffordAlgebra.involute (ExteriorAlgebra.ιMulti ℝ k v) =
      (-1 : ℝ) ^ k • ExteriorAlgebra.ιMulti ℝ k v
    simpa only [ExteriorAlgebra.ιMulti_apply, List.map_ofFn, List.length_ofFn,
      Function.comp_def] using
      CliffordAlgebra.involute_prod_map_ι (Q := (0 : QuadraticForm ℝ W)) (List.ofFn v)
  exact LinearMap.congr_fun h a

/-- The contraction of a product of covectors is the signed sum of
products with one covector omitted. -/
private theorem contractLeft_ιMulti {W : Type u} [AddCommGroup W] [Module ℝ W]
    (d : Dual ℝ W) (k : ℕ) (v : Fin (k + 1) → W) :
    CliffordAlgebra.contractLeft d (ExteriorAlgebra.ιMulti ℝ (k + 1) v) =
      ∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ) * d (v i)) •
        ExteriorAlgebra.ιMulti ℝ k (v ∘ i.succAbove) := by
  induction k with
  | zero =>
    simp [ExteriorAlgebra.ιMulti_succ_apply, Algebra.algebraMap_eq_smul_one]
  | succ k ih =>
    rw [Fin.sum_univ_succ, ExteriorAlgebra.ιMulti_succ_apply,
      CliffordAlgebra.contractLeft_ι_mul, ih, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have htail : Matrix.vecTail (v ∘ i.succ.succAbove) = Matrix.vecTail v ∘ i.succAbove := by
      funext j
      simp only [Matrix.vecTail, Function.comp_apply, Fin.succ_succAbove_succ]
    rw [ExteriorAlgebra.ιMulti_succ_apply (v := v ∘ i.succ.succAbove),
      htail]
    simp only [mul_smul_comm, ← neg_smul]
    have hhead : (v ∘ i.succ.succAbove) 0 = v 0 := by
      simp only [Function.comp_apply, Fin.succ_succAbove_zero]
    rw [hhead, Fin.val_succ, pow_succ]
    congr 1
    change -((-1 : ℝ) ^ (i : ℕ) * d (v i.succ)) = _
    ring

private theorem contraction_eq_contractLeft {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} (C : CotangentBundle S)
    (X : Section S) (p : M) (k : ℕ) (ω : Field S k) :
    (↑(contractionValue C X k ω p) : ExteriorAlgebra ℝ (CotangentFiber S p)) =
      CliffordAlgebra.contractLeft (Dual.eval ℝ (TangentSpace S p) (X p)) ↑(ω p) := by
  let V := TangentSpace S p
  let d : Dual ℝ (Dual ℝ V) := Dual.eval ℝ V (X p)
  cases k with
  | zero =>
    let L := (CliffordAlgebra.contractLeft d).comp (⋀[ℝ]^0 (Dual ℝ V)).subtype
    have h : L = 0 := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro α
      change CliffordAlgebra.contractLeft d (ExteriorAlgebra.ιMulti ℝ 0 α) = 0
      rw [ExteriorAlgebra.ιMulti_zero_apply, CliffordAlgebra.contractLeft_one]
    exact (LinearMap.congr_fun h (ω p)).symm
  | succ k =>
    let E := evaluationEquiv C.tangent.fiberCoordinates p k
    let L : Fiber V (k + 1) →ₗ[ℝ] Fiber V k :=
      E.symm.toLinearMap.comp
        ((AlternatingMap.curryLeftLinearMap.flip (X p)).comp (evaluate V (k + 1)))
    let inc := (⋀[ℝ]^k (Dual ℝ V)).subtype
    have h : inc.comp L =
        (CliffordAlgebra.contractLeft d).comp (⋀[ℝ]^(k + 1) (Dual ℝ V)).subtype := by
      apply exteriorPower.linearMap_ext
      apply AlternatingMap.ext
      intro α
      change (L (exteriorPower.ιMulti ℝ (k + 1) α) : ExteriorAlgebra ℝ (Dual ℝ V)) =
        CliffordAlgebra.contractLeft d (ExteriorAlgebra.ιMulti ℝ (k + 1) α)
      rw [contractLeft_ιMulti]
      let η : Fiber V k :=
        ∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ) * d (α i)) •
          exteriorPower.ιMulti ℝ k (α ∘ i.succAbove)
      have hη : L (exteriorPower.ιMulti ℝ (k + 1) α) = η := by
        apply E.injective
        apply AlternatingMap.ext
        intro v
        change (E (E.symm ((evaluate V (k + 1) (exteriorPower.ιMulti ℝ (k + 1) α)).curryLeft
          (X p)))) v = E η v
        rw [LinearEquiv.apply_symm_apply]
        change evaluate V (k + 1) (exteriorPower.ιMulti ℝ (k + 1) α) (Matrix.vecCons (X p) v) =
          evaluate V k η v
        rw [_root_.SmoothManifolds.ExteriorAlgebraResults.determinant_normalization,
          Matrix.det_succ_column_zero]
        simp only [η, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [_root_.SmoothManifolds.ExteriorAlgebraResults.determinant_normalization V k]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.submatrix, Matrix.cons_val_succ]
        rfl
      rw [hη]
      change inc η = _
      simp only [η, map_sum, map_smul]
      rfl
    exact LinearMap.congr_fun h (ω p)

set_option maxHeartbeats 700000 in
theorem contraction_wedge : contraction_wedgeType.{u} := by
  intro n a M _ S C X k l α β p
  rw [contraction_eq_contractLeft C X p (k + l) (fieldWedge α β),
    contraction_eq_contractLeft C X p k α, contraction_eq_contractLeft C X p l β]
  change CliffordAlgebra.contractLeft _ ((α p : ExteriorAlgebra ℝ (CotangentFiber S p)) *
    (β p : ExteriorAlgebra ℝ (CotangentFiber S p))) = _
  rw [contractLeft_mul, involute_homogeneous k (α p), smul_mul_assoc]

end Wedge

def pullbackVector : pullbackVectorType.{u} := @pullbackVectorValue.{u}

section Pullback

theorem pullbackVector_related : pullbackVector_relatedType.{u} := by
  intro n m a b M N _ _ S T f hf Y p
  let E := _root_.SmoothManifolds.Tensors.localDiffeomorphismDifferential S T f hf p
  have h : ∃ v, Specs.Geo06.TangentDifferential.differentialValue S T f hf.1 p v = Y (f p) :=
    E.surjective (Y (f p))
  unfold pullbackVectorValue
  rw [dite_eq_left h]
  exact Classical.choose_spec h

section Transport

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

private def tangentTransport {p q : M} (h : p = q) :
    TangentSpace S p ≃ₗ[ℝ] TangentSpace S q := by
  subst q
  exact LinearEquiv.refl ℝ _

private theorem tangentTransport_eval {p q : M} (h : p = q) (v : TangentSpace S p)
    (j : SmoothGerm S q) :
    (tangentTransport h v).val j = v.val (cast (congrArg (SmoothGerm S) h.symm) j) := by
  subst q
  rfl

private theorem germ_transport {p q : M} (h : p = q) (r : M → ℝ) (j : SmoothGerm S p)
    (hr : Germ.ofFun r = j.val) :
    Germ.ofFun r = (cast (congrArg (SmoothGerm S) h) j).val := by
  subst q
  exact hr

private theorem tangentTransport_apply {p q : M} (h : p = q) (v : TangentSpace S p) :
    tangentTransport h v = cast (congrArg (TangentSpace S) h) v := by
  subst q
  rfl

end Transport

theorem pullbackVector_inverse : pullbackVector_inverseType.{u} := by
  intro n m a b M N _ _ S T f hf p g _ hgp hgf _
  let E := _root_.SmoothManifolds.Tensors.localDiffeomorphismDifferential S T f hf p
  let K := (tangentTransport (S := S) hgp.symm).toLinearMap.comp E.symm.toLinearMap
  refine ⟨K, ?_, ?_⟩
  · intro w j k r hr hk
    let j' : SmoothGerm S p := cast (congrArg (SmoothGerm S) hgp) j
    have hr' : Germ.ofFun r = j'.val := germ_transport hgp r j hr
    have hc : Germ.ofFun ((r ∘ g) ∘ f) = j'.val :=
      (Germ.coe_eq.mpr (hgf.fun_comp r)).trans hr'
    have hd := _root_.SmoothManifolds.Tensors.localDiffeomorphismDifferential_spec S T f hf p
      (E.symm w) k j' (r ∘ g) hk hc
    change (E (E.symm w)).val k = (E.symm w).val j' at hd
    rw [E.apply_symm_apply] at hd
    exact (tangentTransport_eval hgp.symm (E.symm w) j).trans hd.symm
  · intro Y
    have h : E (pullbackVectorValue f hf Y p) = Y (f p) :=
      pullbackVector_related f hf Y p
    change _ = cast (congrArg (TangentSpace S) hgp)
      (tangentTransport hgp.symm (E.symm (Y (f p))))
    rw [tangentTransport_apply, cast_cast, ← h, E.symm_apply_apply]
    rfl

theorem contraction_pullback : contraction_pullbackType.{u} := by
  intro n m a b M N _ _ S T C D f hf Y k ω
  exact _root_.SmoothManifolds.CartanResults.contraction_pullback_related C D f
    (Specs.Geo06.TangentDifferential.differentialValue S T f hf.1)
    (pullbackVectorValue f hf Y) Y (pullbackVector_related f hf Y) k ω

end Pullback

end Geo06.FormContraction
