import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.FiniteProjective
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.MatrixCornerEquivalence

/-! The right-module equivalence for a matrix ring and its first corner. -/

noncomputable section

universe u v

namespace KTheoryFoundations.MatrixCorner

open CategoryTheory MulOpposite Matrix
open Specs.MatrixCorner (MatrixRing e e_idempotent)

abbrev equivalence (R : Type u) [Ring R] (n : ℕ) [NeZero n] :=
  Specs.MatrixCorner.equivalence.{u,v} R n

abbrev cornerVal {R : Type u} [Ring R] {n : ℕ} [NeZero n]
    {P : RightModuleCat.{u,v} (MatrixRing R n)} (x : (equivalence R n).functor.obj P) : P :=
  Specs.MatrixCorner.cornerVal x

theorem cornerRingIdentification : Specs.MatrixCorner.CornerRingIdentification.{u} := by
  intro R _ n _
  let b : R ≃+* (e_idempotent R n).Corner :=
    { toFun := fun r => ⟨single 0 0 r, single 0 0 r, by simp [e]⟩
      invFun := fun A => A.val 0 0
      left_inv := fun r => by simp
      right_inv := by
        intro A
        obtain ⟨B, hB⟩ := A.property
        have h : single (0 : Fin n) 0 (B 0 0) = A.val := by
          simpa [e] using hB
        apply Subtype.ext
        change single 0 0 (A.val 0 0) = A.val
        rw [← h]
        simp
      map_mul' := fun r s => Subtype.ext (by
        change single (0 : Fin n) 0 (r * s) = single 0 0 r * single 0 0 s
        simp)
      map_add' := fun r s => Subtype.ext (single_add _ _ _ _) }
  exact ⟨b, fun _ => rfl⟩

private theorem transport_e (R : Type u) [Ring R] (n : ℕ) [NeZero n] :
    (RingEquiv.mopMatrix : MatrixRing Rᵐᵒᵖ n ≃+* (MatrixRing R n)ᵐᵒᵖ)
      (e Rᵐᵒᵖ n) = op (e R n) := by
  apply unop_injective
  change (single (0 : Fin n) (0 : Fin n) (1 : Rᵐᵒᵖ)).transpose.map unop = single 0 0 1
  rw [transpose_single]
  exact map_single _ _ _ (MulOpposite.opAddEquiv.symm : Rᵐᵒᵖ ≃+ R)

private theorem transport_scalar (R : Type u) [Ring R] (n : ℕ) (r : R) :
    (RingEquiv.mopMatrix : MatrixRing Rᵐᵒᵖ n ≃+* (MatrixRing R n)ᵐᵒᵖ)
      (Matrix.scalar (Fin n) (op r)) = op (Matrix.scalar (Fin n) r) := by
  apply unop_injective
  ext i j
  simp only [RingEquiv.mopMatrix_apply, unop_op, map_apply, transpose_apply,
    scalar_apply, diagonal_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

private theorem cornerVal_mem {R : Type u} [Ring R] {n : ℕ} [NeZero n]
    (P : RightModuleCat.{u,v} (MatrixRing R n)) (x : (equivalence R n).functor.obj P) :
    ∃ p : P, op (e R n) • p = cornerVal x := by
  have h := x.property
  change (∃ p : P, (RingEquiv.mopMatrix :
    MatrixRing Rᵐᵒᵖ n ≃+* (MatrixRing R n)ᵐᵒᵖ) (e Rᵐᵒᵖ n) • p = cornerVal x) at h
  rwa [transport_e] at h

private theorem cornerVal_fixed {R : Type u} [Ring R] {n : ℕ} [NeZero n]
    (P : RightModuleCat.{u,v} (MatrixRing R n)) (x : (equivalence R n).functor.obj P) :
    op (e R n) • cornerVal x = cornerVal x := by
  obtain ⟨p, hp⟩ := cornerVal_mem P x
  rw [← hp, ← mul_smul, ← op_mul, (e_idempotent R n).eq]

theorem cornerImage : Specs.MatrixCorner.CornerImage.{u,v} := by
  intro R _ n _ P
  refine ⟨fun _ _ h => Subtype.ext h, ?_, fun _ _ => rfl⟩
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact cornerVal_mem P x
  · rintro ⟨y, rfl⟩
    refine ⟨⟨op (e R n) • y, y, ?_⟩, rfl⟩
    change (RingEquiv.mopMatrix :
      MatrixRing Rᵐᵒᵖ n ≃+* (MatrixRing R n)ᵐᵒᵖ) (e Rᵐᵒᵖ n) • y = op (e R n) • y
    rw [transport_e]

theorem cornerAction : Specs.MatrixCorner.CornerAction.{u,v} := by
  intro R _ n _ P r x
  change (RingEquiv.mopMatrix :
    MatrixRing Rᵐᵒᵖ n ≃+* (MatrixRing R n)ᵐᵒᵖ) (Matrix.scalar (Fin n) (op r)) • cornerVal x =
      op (single (0 : Fin n) (0 : Fin n) r) • cornerVal x
  rw [transport_scalar, ← cornerVal_fixed P x, ← mul_smul, ← mul_smul, ← op_mul, ← op_mul]
  congr 2
  ext i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp [e, mul_diagonal]
    · simp [e, mul_diagonal, hj, Ne.symm hj]
  · simp [e, mul_diagonal, hi, Ne.symm hi, single_mul_apply_of_ne]

theorem cornerMap : Specs.MatrixCorner.CornerMap.{u,v} := by
  intro R _ n _ P Q f x
  rfl

theorem cornerAdditive : Specs.MatrixCorner.CornerAdditive.{u,v} := by
  intro R _ n _
  constructor
  intro P Q f g
  apply ModuleCat.hom_ext
  ext x
  apply (cornerImage R n Q).1
  rfl

theorem regularImage : Specs.MatrixCorner.RegularImage.{u} := by
  intro R _ n _
  let S := MatrixRing R n
  let P : RightModuleCat.{u,u} S := ModuleCat.of Sᵐᵒᵖ S
  let Q := (equivalence R n).functor.obj P
  let f : Q →ₗ[Rᵐᵒᵖ] (Fin n → R) :=
    { toFun := fun x i => cornerVal x i 0
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r x
        funext i
        have h : (cornerVal (r • x) : S) =
            (cornerVal x : S) * single (0 : Fin n) 0 (unop r) :=
          cornerAction R n P (unop r) x
        exact (congrArg (fun A : S => A i 0) h).trans (mul_single_apply_same _ _ _ _ _) }
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      apply (cornerImage R n P).1
      have hx : (cornerVal x : S) * e R n = cornerVal x := cornerVal_fixed P x
      have hy : (cornerVal y : S) * e R n = cornerVal y := cornerVal_fixed P y
      refine hx.symm.trans (Eq.trans ?_ hy)
      ext i j
      by_cases hj : j = 0
      · subst j
        have hi : (cornerVal x : S) i 0 = (cornerVal y : S) i 0 := congrFun h i
        exact (mul_single_apply_same 1 0 0 i (cornerVal x : S)).trans
          ((congrArg (· * 1) hi).trans (mul_single_apply_same 1 0 0 i (cornerVal y : S)).symm)
      · exact (mul_single_apply_of_ne 1 0 0 i j hj (cornerVal x : S)).trans
          (mul_single_apply_of_ne 1 0 0 i j hj (cornerVal y : S)).symm
    · intro w
      let A : S := of fun i _ => w i
      have h : A * e R n ∈ Set.range (fun p : P => op (e R n) • p) := ⟨A, rfl⟩
      rw [← (cornerImage R n P).2.1] at h
      obtain ⟨x, hx⟩ := h
      refine ⟨x, funext fun i => ?_⟩
      exact (congrArg (fun B : S => B i 0) hx).trans
        ((mul_single_apply_same 1 0 0 i A).trans (mul_one (w i)))
  exact ⟨(LinearEquiv.ofBijective f bij).toModuleIso, fun _ _ => rfl⟩

end KTheoryFoundations.MatrixCorner
