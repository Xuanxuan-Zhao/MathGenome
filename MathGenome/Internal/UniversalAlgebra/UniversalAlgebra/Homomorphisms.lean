import Mathlib.CategoryTheory.ConcreteCategory.Forget
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Homomorphisms

universe s u v w

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} {B : Type v} {C : Type w}
  {M : Algebra S A} {N : Algebra S B} {P : Algebra S C}

namespace Hom

@[simp]
theorem map_op (f : Hom M N) (σ : S.Symbol) (a : Fin (S.arity σ) → A) :
    f (M.op σ a) = N.op σ (fun i => f (a i)) :=
  f.map_op' σ a

@[ext]
theorem ext {f g : Hom M N} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- The identity homomorphism on an interpretation. -/
def id (M : Algebra S A) : Hom M M where
  toFun := _root_.id
  map_op' _ _ := rfl

/-- Compose homomorphisms by applying the second argument first. -/
def comp (g : Hom N P) (f : Hom M N) : Hom M P where
  toFun := g ∘ f
  map_op' σ a := by
    change g (f (M.op σ a)) = P.op σ (fun i => g (f (a i)))
    rw [f.map_op, g.map_op]

@[simp]
theorem id_apply (a : A) : id M a = a :=
  rfl

@[simp]
theorem comp_apply (g : Hom N P) (f : Hom M N) (a : A) :
    g.comp f a = g (f a) :=
  rfl

end Hom

/-- An embedding is an injective homomorphism. -/
abbrev Embedding (M : Algebra S A) (N : Algebra S B) :=
  {f : Hom M N // Function.Injective f}

namespace AlgIso

/-- The forward homomorphism of an algebra isomorphism. -/
def toHom (e : AlgIso M N) : Hom M N where
  toFun := e
  map_op' := e.map_op'

/-- Invert an algebra isomorphism by applying its forward map to the two sides
of the operation-preservation equation for the inverse. -/
def symm (e : AlgIso M N) : AlgIso N M where
  toEquiv := e.toEquiv.symm
  map_op' σ a := e.toEquiv.injective <| calc
    e (e.toEquiv.symm (N.op σ a)) = N.op σ a :=
      e.toEquiv.apply_symm_apply _
    _ = N.op σ (fun i => e (e.toEquiv.symm (a i))) :=
      congrArg (N.op σ) (funext fun i => (e.toEquiv.apply_symm_apply (a i)).symm)
    _ = e (M.op σ (fun i => e.toEquiv.symm (a i))) :=
      (e.map_op' σ (fun i => e.toEquiv.symm (a i))).symm

end AlgIso

/-- A bijective homomorphism gives an algebra isomorphism on its carrier equivalence. -/
noncomputable def Hom.toAlgIso (f : Hom M N) (hf : Function.Bijective f) : AlgIso M N where
  toEquiv := Equiv.ofBijective f hf
  map_op' := f.map_op'

/-- The inverse of a bijective homomorphism, as a homomorphism. -/
noncomputable def Hom.inverse (f : Hom M N) (hf : Function.Bijective f) : Hom N M :=
  (f.toAlgIso hf).symm.toHom

theorem Hom.inverse_laws (f : Hom M N) (hf : Function.Bijective f) :
    Function.LeftInverse (f.inverse hf) f ∧ Function.RightInverse (f.inverse hf) f :=
  ⟨(f.toAlgIso hf).toEquiv.symm_apply_apply, (f.toAlgIso hf).toEquiv.apply_symm_apply⟩

open CategoryTheory

namespace Alg

instance category (S : Signature.{s}) : Category.{u} (Alg.{s, u} S) where
  Hom M N := UniversalAlgebra.Hom M.algebra N.algebra
  id M := Hom.id M.algebra
  comp f g := Hom.comp g f
  id_comp _ := Hom.ext fun _ => rfl
  comp_id _ := Hom.ext fun _ => rfl
  assoc _ _ _ := Hom.ext fun _ => rfl

instance concreteCategory (S : Signature.{s}) :
    ConcreteCategory (Alg.{s, u} S) (fun M N => Hom M.algebra N.algebra)
      (CC := Alg.Carrier) where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- Forget the operations of a bundled algebra and retain its carrier. -/
def forget (S : Signature.{s}) : Alg.{s, u} S ⥤ Type u :=
  CategoryTheory.forget (Alg.{s, u} S)

instance forget_faithful (S : Signature.{s}) : (forget.{s, u} S).Faithful :=
  inferInstanceAs (CategoryTheory.forget (Alg.{s, u} S)).Faithful

end Alg

/-- An operation-preserving equivalence gives an isomorphism of bundled algebras. -/
def AlgIso.toCategoryIso {M N : Alg.{s, u} S} (e : AlgIso M.algebra N.algebra) :
    @CategoryTheory.Iso (Alg.{s, u} S) _ M N where
  hom := e.toHom
  inv := e.symm.toHom
  hom_inv_id := Hom.ext e.toEquiv.symm_apply_apply
  inv_hom_id := Hom.ext e.toEquiv.apply_symm_apply

namespace Alg

/-- The isomorphisms of the algebra category are exactly its bijective morphisms. -/
theorem isIso_iff_bijective {M N : Alg.{s, u} S} (f : M ⟶ N) :
    IsIso f ↔ Function.Bijective (fun a => f.toFun a) := by
  constructor
  · intro hf
    exact (CategoryTheory.isIso_iff_bijective ((forget S).map f)).mp inferInstance
  · intro hf
    exact (AlgIso.toCategoryIso (M := M) (N := N) (Hom.toAlgIso f hf)).isIso_hom

instance forget_reflectsIsos (S : Signature.{s}) : (forget.{s, u} S).ReflectsIsomorphisms where
  reflects f hf :=
    (Alg.isIso_iff_bijective f).mpr ((CategoryTheory.isIso_iff_bijective _).mp hf)

end Alg

namespace NonemptyAlg

instance category (S : Signature.{s}) : Category.{u} (NonemptyAlg.{s, u} S) where
  Hom M N := UniversalAlgebra.Hom M.val.algebra N.val.algebra
  id M := Hom.id M.val.algebra
  comp f g := Hom.comp g f
  id_comp _ := Hom.ext fun _ => rfl
  comp_id _ := Hom.ext fun _ => rfl
  assoc _ _ _ := Hom.ext fun _ => rfl

instance concreteCategory (S : Signature.{s}) :
    ConcreteCategory (NonemptyAlg.{s, u} S) (fun M N => Hom M.val.algebra N.val.algebra)
      (CC := fun M => M.val.Carrier) where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- The inclusion of the nonempty algebras as a full subcategory. -/
def inclusion (S : Signature.{s}) : NonemptyAlg.{s, u} S ⥤ Alg.{s, u} S where
  obj M := M.val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance inclusion_full (S : Signature.{s}) : (inclusion.{s, u} S).Full where
  map_surjective f := ⟨f, rfl⟩

instance inclusion_faithful (S : Signature.{s}) : (inclusion.{s, u} S).Faithful where
  map_injective h := h

end NonemptyAlg

end UniversalAlgebra
