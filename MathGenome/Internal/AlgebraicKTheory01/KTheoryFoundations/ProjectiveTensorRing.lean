import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveKZero
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveTensorRing

/-! Tensor multiplication on the Grothendieck group of a commutative ring. -/

noncomputable section

universe u v w

namespace KTheoryFoundations

open MulOpposite
open scoped TensorProduct

variable {R : Type u} [CommRing R]

namespace FiniteProjective

attribute [local instance] Specs.toOppositeInvPair Specs.fromOppositeInvPair

/-- View a right module as a left module over the commutative ring. -/
abbrev commutativeModule (P : FiniteProjective.{u,v} R) := Specs.commutativeModule P

/-- The tensor product of two finite projective right modules. -/
abbrev tensor (P : FiniteProjective.{u,v} R) (Q : FiniteProjective.{u,w} R) :=
  Specs.tensor P Q

theorem commutativeModule_smul : Specs.CommutativeModuleSMul := by
  intro R _ P r x
  rfl

private def changeScalars (P : FiniteProjective.{u,v} R) :
    letI := commutativeModule P
    P.obj ≃ₛₗ[(RingEquiv.toOpposite R).symm.toRingHom] P.obj := by
  letI := commutativeModule P
  exact { Equiv.refl P.obj with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem tensor_comparison : Specs.TensorComparison := by
  intro R _ P Q
  let := commutativeModule P
  let := commutativeModule Q
  exact ⟨TensorProduct.congr (changeScalars P) (changeScalars Q), fun _ _ => rfl⟩

end FiniteProjective

open FiniteProjective (tensor)

namespace ProjectiveClass

private def representative (a : ProjectiveClass R) : FiniteProjective.{u,u} R :=
  (of_surjective a).choose

private theorem of_representative (a : ProjectiveClass R) : of (representative a) = a :=
  (of_surjective a).choose_spec

private def tensorClass (a b : ProjectiveClass R) : ProjectiveClass R :=
  of (tensor (representative a) (representative b))

private theorem tensorClass_of (P : FiniteProjective.{u,v} R) (Q : FiniteProjective.{u,w} R) :
    tensorClass (of P) (of Q) = of (tensor P Q) := by
  obtain ⟨e⟩ := (of_eq_iff _ _).1 (of_representative (of P))
  obtain ⟨f⟩ := (of_eq_iff _ _).1 (of_representative (of Q))
  exact (of_eq_iff _ _).2 ⟨TensorProduct.congr e f⟩

private theorem tensorClass_comm (a b : ProjectiveClass R) :
    tensorClass a b = tensorClass b a :=
  (of_eq_iff _ _).2 ⟨TensorProduct.comm Rᵐᵒᵖ _ _⟩

private theorem tensorClass_zero (a : ProjectiveClass R) : tensorClass a 0 = 0 := by
  obtain ⟨P, rfl⟩ := of_surjective a
  rw [← of_zero.{u,u} R, tensorClass_of]
  exact (of_eq_iff _ _).2 ⟨LinearEquiv.ofSubsingleton _ _⟩

private theorem tensorClass_add (a b c : ProjectiveClass R) :
    tensorClass a (b + c) = tensorClass a b + tensorClass a c := by
  obtain ⟨P, rfl⟩ := of_surjective a
  obtain ⟨Q, rfl⟩ := of_surjective b
  obtain ⟨T, rfl⟩ := of_surjective c
  rw [← of_directSum, tensorClass_of, tensorClass_of, tensorClass_of, ← of_directSum]
  exact (of_eq_iff _ _).2 ⟨TensorProduct.prodRight Rᵐᵒᵖ Rᵐᵒᵖ P.obj Q.obj T.obj⟩

private def tensorAddHom (a : ProjectiveClass R) : ProjectiveClass R →+ ProjectiveClass R where
  toFun := tensorClass a
  map_zero' := tensorClass_zero a
  map_add' := tensorClass_add a

private def tensorBilinear : ProjectiveClass R →+ ProjectiveClass R →+ ProjectiveClass R where
  toFun := tensorAddHom
  map_zero' := by
    ext a
    exact (tensorClass_comm 0 a).trans (tensorClass_zero a)
  map_add' a b := by
    ext c
    change tensorClass (a + b) c = tensorClass a c + tensorClass b c
    rw [tensorClass_comm (a + b), tensorClass_add, tensorClass_comm c a, tensorClass_comm c b]

end ProjectiveClass

namespace KZero

private theorem lift_apply_of {M A : Type u} [AddCommMonoid M] [AddCommGroup A]
    (h : M →+ A) (a : M) : MonoidCompletion.lift h (MonoidCompletion.of a) = h a :=
  DFunLike.congr_fun (MonoidCompletion.lift_comp_of h) a

/-- Bilinear extension of tensor multiplication from projective classes to K₀. -/
def tensorBilinear (R : Type u) [CommRing R] : KZero R →+ KZero R →+ KZero R :=
  let b := ProjectiveClass.tensorBilinear.compr₂ (ofClass (R := R))
  (MonoidCompletion.lift (MonoidCompletion.lift b).flip).flip

theorem tensorBilinear_of (P : FiniteProjective.{u,v} R) (Q : FiniteProjective.{u,w} R) :
    tensorBilinear R (of P) (of Q) = of (tensor P Q) := by
  unfold tensorBilinear of ofClass
  simp only [AddMonoidHom.flip_apply, lift_apply_of, AddMonoidHom.compr₂_apply]
  exact congrArg ofClass (ProjectiveClass.tensorClass_of P Q)

private theorem eq_on_classes {A : Type u} [AddCommGroup A] (f g : KZero R →+ A)
    (h : ∀ P : FiniteProjective.{u,u} R, f (of P) = g (of P)) (x : KZero R) :
    f x = g x := by
  obtain ⟨a, b, rfl⟩ := MonoidCompletion.exists_mk x
  obtain ⟨P, rfl⟩ := ProjectiveClass.of_surjective a
  obtain ⟨Q, rfl⟩ := ProjectiveClass.of_surjective b
  rw [MonoidCompletion.mk_eq_sub]
  change f (of P - of Q) = g (of P - of Q)
  rw [map_sub, map_sub, h, h]

private theorem tensorBilinear_comm (x y : KZero R) :
    tensorBilinear R x y = tensorBilinear R y x := by
  let b := tensorBilinear R
  refine eq_on_classes (b.flip y) (b y) (fun P => ?_) x
  exact eq_on_classes (b (of P)) (b.flip (of P)) (fun Q => by
    change b (of P) (of Q) = b (of Q) (of P)
    simp only [b, tensorBilinear_of]
    exact congrArg ofClass ((ProjectiveClass.of_eq_iff _ _).2
      ⟨TensorProduct.comm Rᵐᵒᵖ _ _⟩)) y

private theorem tensorBilinear_assoc (x y z : KZero R) :
    tensorBilinear R (tensorBilinear R x y) z = tensorBilinear R x (tensorBilinear R y z) := by
  let b := tensorBilinear R
  refine eq_on_classes ((b.flip z).comp (b.flip y)) (b.flip (b y z)) (fun P => ?_) x
  refine eq_on_classes ((b.flip z).comp (b (of P))) ((b (of P)).comp (b.flip z)) (fun Q => ?_) y
  refine eq_on_classes (b (b (of P) (of Q))) ((b (of P)).comp (b (of Q))) (fun T => ?_) z
  change b (b (of P) (of Q)) (of T) = b (of P) (b (of Q) (of T))
  simp only [b, tensorBilinear_of]
  exact congrArg ofClass ((ProjectiveClass.of_eq_iff _ _).2 ⟨TensorProduct.assoc Rᵐᵒᵖ _ _ _⟩)

private theorem tensorBilinear_unit (x : KZero R) :
    tensorBilinear R (freeClass R) x = x := by
  refine eq_on_classes (tensorBilinear R (freeClass R)) (AddMonoidHom.id _) (fun P => ?_) x
  rw [freeClass_eq_regular, tensorBilinear_of]
  exact congrArg ofClass ((ProjectiveClass.of_eq_iff _ _).2
    ⟨(TensorProduct.congr (P103.Ch03.MoritaEquivalence.regularRightEquiv R)
      (LinearEquiv.refl Rᵐᵒᵖ P.obj)).trans (TensorProduct.lid Rᵐᵒᵖ P.obj)⟩)

/-- The commutative ring structure on the original projective Grothendieck group. -/
@[instance_reducible]
def tensorCommRing (R : Type u) [CommRing R] : CommRing (KZero R) where
  __ := (inferInstance : AddCommGroup (KZero R))
  mul x y := tensorBilinear R x y
  one := freeClass R
  mul_assoc := tensorBilinear_assoc
  mul_comm := tensorBilinear_comm
  one_mul := tensorBilinear_unit
  mul_one x := (tensorBilinear_comm x _).trans (tensorBilinear_unit x)
  left_distrib x := map_add (tensorBilinear R x)
  right_distrib x y z := DFunLike.congr_fun (map_add (tensorBilinear R) x y) z
  zero_mul x := DFunLike.congr_fun (map_zero (tensorBilinear R)) x
  mul_zero x := map_zero (tensorBilinear R x)

theorem tensor_ring : Specs.TensorRing := by
  intro R _
  exact ⟨tensorBilinear R, tensorCommRing R, rfl, fun _ _ => rfl,
    freeClass_eq_regular R, tensorBilinear_of⟩

end KZero

end KTheoryFoundations
