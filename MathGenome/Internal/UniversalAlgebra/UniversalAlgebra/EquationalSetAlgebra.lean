import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Homomorphisms
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Semantics

universe s u

namespace UniversalAlgebra

open CategoryTheory

/-- A Set-algebra of the contextual presentation `(S, E)`. -/
abbrev EquationalSetAlgebra (S : Signature.{s}) (E : Set (ContextualIdentity S)) :=
  {A : Alg.{s, u} S // A.algebra.SatisfiesIdentities E}

namespace EquationalSetAlgebra

variable {S : Signature.{s}} {E : Set (ContextualIdentity S)}

/-- The underlying bundled algebra. -/
abbrev toAlg (A : EquationalSetAlgebra.{s, u} S E) : Alg.{s, u} S := A.val

abbrev Carrier (A : EquationalSetAlgebra.{s, u} S E) : Type u := A.toAlg.Carrier

instance : CoeSort (EquationalSetAlgebra.{s, u} S E) (Type u) where
  coe := Carrier

abbrev algebra (A : EquationalSetAlgebra.{s, u} S E) : Algebra S A.Carrier :=
  A.toAlg.algebra

theorem satisfies (A : EquationalSetAlgebra.{s, u} S E) : A.algebra.SatisfiesIdentities E :=
  A.property

/-- Bundle an interpretation that satisfies every equation of the presentation. -/
def ofAlgebra {X : Type u} (M : Algebra S X) (h : M.SatisfiesIdentities E) :
    EquationalSetAlgebra.{s, u} S E :=
  ⟨{ Carrier := X, algebra := M }, h⟩

instance category (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    Category.{u} (EquationalSetAlgebra.{s, u} S E) where
  Hom A B := Hom A.algebra B.algebra
  id A := Hom.id A.algebra
  comp f g := Hom.comp g f
  id_comp _ := Hom.ext fun _ => rfl
  comp_id _ := Hom.ext fun _ => rfl
  assoc _ _ _ := Hom.ext fun _ => rfl

instance concreteCategory (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    ConcreteCategory (EquationalSetAlgebra.{s, u} S E) (fun A B => Hom A.algebra B.algebra)
      (CC := Carrier) where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- The inclusion of models into the category of algebras for the signature. -/
def inclusion (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    EquationalSetAlgebra.{s, u} S E ⥤ Alg.{s, u} S where
  obj := toAlg
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance inclusion_full (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    (inclusion.{s, u} S E).Full where
  map_surjective f := ⟨f, rfl⟩

instance inclusion_faithful (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    (inclusion.{s, u} S E).Faithful where
  map_injective h := h

/-- Forget the equations and operations, retaining the carrier and underlying map. -/
def forget (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    EquationalSetAlgebra.{s, u} S E ⥤ Type u :=
  CategoryTheory.forget (EquationalSetAlgebra.{s, u} S E)

instance forget_faithful (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    (forget.{s, u} S E).Faithful :=
  inferInstanceAs (CategoryTheory.forget (EquationalSetAlgebra.{s, u} S E)).Faithful

instance forget_reflectsIsomorphisms (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    (forget.{s, u} S E).ReflectsIsomorphisms :=
  inferInstanceAs (inclusion S E ⋙ Alg.forget S).ReflectsIsomorphisms

/-- An empty type supports a model precisely when every operation has positive arity. -/
theorem emptyCarrier_iff (E : Set (ContextualIdentity S)) (X : Type u) [IsEmpty X] :
    (∃ A : EquationalSetAlgebra.{s, u} S E, A.Carrier = X) ↔ ∀ σ : S.Symbol, 0 < S.arity σ := by
  constructor
  · rintro ⟨A, hA⟩ σ
    refine Nat.pos_of_ne_zero fun hσ => ?_
    have : IsEmpty A.Carrier := hA.symm ▸ (inferInstance : IsEmpty X)
    exact isEmptyElim (A.algebra.op σ (fun i => Fin.elim0 (Fin.cast hσ i)))
  · intro h
    let M : Algebra S X := ⟨fun σ a => a ⟨0, h σ⟩⟩
    have hM : M.SatisfiesIdentities E := by
      intro e _ v
      exact isEmptyElim (e.2.1.eval M v)
    exact ⟨ofAlgebra M hM, rfl⟩

end EquationalSetAlgebra
end UniversalAlgebra
