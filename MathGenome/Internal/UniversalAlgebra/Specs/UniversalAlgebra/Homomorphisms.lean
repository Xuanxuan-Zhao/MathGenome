import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Signatures
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
import Mathlib.CategoryTheory.Types.Basic

universe s u v w

namespace UniversalAlgebra

/-- A function between interpretations of the same signature that preserves every basic operation. -/
structure Hom {S : Signature.{s}} {A : Type u} {B : Type v}
    (M : Algebra S A) (N : Algebra S B) : Type (max u v) where
  toFun : A → B
  map_op' : ∀ (σ : S.Symbol) (a : Fin (S.arity σ) → A),
    toFun (M.op σ a) = N.op σ (fun i => toFun (a i))

instance {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} : FunLike (Hom M N) A B where
  coe := Hom.toFun
  coe_injective f g h := by
    cases f
    cases g
    cases h
    rfl

/-- An equivalence of carriers that preserves every basic operation. -/
structure AlgIso {S : Signature.{s}} {A : Type u} {B : Type v}
    (M : Algebra S A) (N : Algebra S B) extends A ≃ B where
  map_op' : ∀ (σ : S.Symbol) (a : Fin (S.arity σ) → A),
    toEquiv (M.op σ a) = N.op σ (fun i => toEquiv (a i))

instance {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} : CoeFun (AlgIso M N) (fun _ => A → B) where
  coe e := e.toEquiv

namespace HomomorphismSpec

set_option linter.checkUnivs false

open CategoryTheory

def PreservesOperations : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N) (σ : S.Symbol) (a : Fin (S.arity σ) → A),
    f (M.op σ a) = N.op σ (fun i => f (a i))

def EmbeddingType :=
  {S : Signature.{s}} → {A : Type u} → {B : Type v} → Algebra S A → Algebra S B →
    Type (max u v)

def embeddingValue : EmbeddingType.{s, u, v} :=
  fun M N => {f : Hom M N // Function.Injective (fun a => f a)}

def IdType :=
  {S : Signature.{s}} → {A : Type u} → (M : Algebra S A) → Hom M M

def idValue : IdType.{s, u} := fun _ => ⟨fun a => a, fun _ _ => rfl⟩

def CompType :=
  {S : Signature.{s}} → {A : Type u} → {B : Type v} → {C : Type w} →
    {M : Algebra S A} → {N : Algebra S B} → {P : Algebra S C} →
    Hom N P → Hom M N → Hom M P

def compValue : CompType.{s, u, v, w} := fun g f =>
  ⟨fun a => g (f a), fun σ a =>
    (congrArg g.toFun (f.map_op' σ a)).trans (g.map_op' σ (fun i => f (a i)))⟩

def IsoHomType :=
  {S : Signature.{s}} → {A : Type u} → {B : Type v} →
    {M : Algebra S A} → {N : Algebra S B} → AlgIso M N → Hom M N

def isoHomValue : IsoHomType.{s, u, v} := fun e => ⟨e.toEquiv, e.map_op'⟩

def IsoSymmType :=
  {S : Signature.{s}} → {A : Type u} → {B : Type v} →
    {M : Algebra S A} → {N : Algebra S B} → AlgIso M N → AlgIso N M

def isoSymmValue : IsoSymmType.{s, u, v} := fun e =>
  { toEquiv := e.toEquiv.symm
    map_op' := fun σ a => e.toEquiv.injective <| by
      rw [Equiv.apply_symm_apply, e.map_op']
      congr 1
      funext i
      exact (e.toEquiv.apply_symm_apply (a i)).symm }

def OfBijectiveType :=
  {S : Signature.{s}} → {A : Type u} → {B : Type v} →
    {M : Algebra S A} → {N : Algebra S B} →
    (f : Hom M N) → Function.Bijective (fun a => f a) → AlgIso M N

noncomputable def ofBijectiveValue : OfBijectiveType.{s, u, v} := fun f hf =>
  { toEquiv := Equiv.ofBijective f.toFun hf
    map_op' := f.map_op' }

def InverseType :=
  {S : Signature.{s}} → {A : Type u} → {B : Type v} →
    {M : Algebra S A} → {N : Algebra S B} →
    (f : Hom M N) → Function.Bijective (fun a => f a) → Hom N M

noncomputable def inverseValue : InverseType.{s, u, v} := fun f hf =>
  isoHomValue (isoSymmValue (ofBijectiveValue f hf))

def InverseLaws : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N) (hf : Function.Bijective (fun a => f a)),
    Function.LeftInverse (inverseValue f hf) f ∧ Function.RightInverse (inverseValue f hf) f

def CategoryType := (S : Signature.{s}) → Category.{u} (Alg.{s, u} S)

def categoryValue : CategoryType.{s, u} := fun _ =>
  { Hom := fun M N => Hom M.algebra N.algebra
    id := fun M => idValue M.algebra
    comp := fun f g => compValue g f
    id_comp := fun _ => DFunLike.coe_injective rfl
    comp_id := fun _ => DFunLike.coe_injective rfl
    assoc := fun _ _ _ => DFunLike.coe_injective rfl }

section
local instance (S : Signature.{s}) : Category.{u} (Alg.{s, u} S) := categoryValue S

def ForgetType := (S : Signature.{s}) → Alg.{s, u} S ⥤ Type u

def forgetValue : ForgetType.{s, u} := fun _ =>
  { obj := Alg.Carrier
    map := fun f => TypeCat.ofHom f.toFun
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

def ForgetFaithful : Prop :=
  ∀ (S : Signature.{s}), (forgetValue.{s, u} S).Faithful

def BundledIsoType :=
  {S : Signature.{s}} → {M N : Alg.{s, u} S} → AlgIso M.algebra N.algebra → @CategoryTheory.Iso (Alg.{s, u} S) _ M N

def bundledIsoValue : BundledIsoType.{s, u} := fun e =>
  { hom := isoHomValue e
    inv := isoHomValue (isoSymmValue e)
    hom_inv_id := by
      change compValue (isoHomValue (isoSymmValue e)) (isoHomValue e) = idValue _
      exact DFunLike.ext _ _ e.toEquiv.symm_apply_apply
    inv_hom_id := by
      change compValue (isoHomValue e) (isoHomValue (isoSymmValue e)) = idValue _
      exact DFunLike.ext _ _ e.toEquiv.apply_symm_apply }

def IsIsoIffBijective : Prop :=
  ∀ {S : Signature.{s}} {M N : Alg.{s, u} S} (f : M ⟶ N),
    IsIso f ↔ Function.Bijective (fun a => f.toFun a)

def ForgetReflectsIsos : Prop :=
  ∀ (S : Signature.{s}), (forgetValue.{s, u} S).ReflectsIsomorphisms

def NonemptyCategoryType := (S : Signature.{s}) → Category.{u} (NonemptyAlg.{s, u} S)

def nonemptyCategoryValue : NonemptyCategoryType.{s, u} := fun _ =>
  { Hom := fun M N => Hom M.val.algebra N.val.algebra
    id := fun M => idValue M.val.algebra
    comp := fun f g => compValue g f
    id_comp := fun _ => DFunLike.coe_injective rfl
    comp_id := fun _ => DFunLike.coe_injective rfl
    assoc := fun _ _ _ => DFunLike.coe_injective rfl }

local instance (S : Signature.{s}) : Category.{u} (NonemptyAlg.{s, u} S) :=
  nonemptyCategoryValue S

def InclusionType := (S : Signature.{s}) → NonemptyAlg.{s, u} S ⥤ Alg.{s, u} S

def inclusionValue : InclusionType.{s, u} := fun _ =>
  { obj := Subtype.val
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

def InclusionFull : Prop :=
  ∀ (S : Signature.{s}), (inclusionValue.{s, u} S).Full

def InclusionFaithful : Prop :=
  ∀ (S : Signature.{s}), (inclusionValue.{s, u} S).Faithful

end
end HomomorphismSpec
end UniversalAlgebra
