import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Homomorphisms
import Mathlib.CategoryTheory.Limits.Shapes.Products

universe s w u v

namespace UniversalAlgebra

variable {S : Signature.{s}} {I : Type w} {A : I → Type u}
  {B : Type v} {N : Algebra S B}

/-- The product interpretation on the Cartesian product of the carriers. -/
def Algebra.pi (M : ∀ i, Algebra S (A i)) : Algebra S (∀ i, A i) where
  op σ a i := (M i).op σ (fun j => a j i)

namespace Hom

/-- The projection onto one factor of a product algebra. -/
def piProj (M : ∀ i, Algebra S (A i)) (i : I) : Hom (Algebra.pi M) (M i) where
  toFun a := a i
  map_op' _ _ := rfl

/-- Assemble a family of coordinate homomorphisms into a product homomorphism. -/
def piLift {M : ∀ i, Algebra S (A i)} (f : ∀ i, Hom N (M i)) : Hom N (Algebra.pi M) where
  toFun b i := f i b
  map_op' σ a := funext fun i => (f i).map_op σ a

@[simp]
theorem piProj_apply (M : ∀ i, Algebra S (A i)) (i : I) (a : ∀ j, A j) :
    piProj M i a = a i :=
  rfl

@[simp]
theorem piLift_apply {M : ∀ i, Algebra S (A i)} (f : ∀ i, Hom N (M i)) (b : B) (i : I) :
    piLift f b i = f i b :=
  rfl

@[simp]
theorem piProj_comp_piLift {M : ∀ i, Algebra S (A i)} (f : ∀ i, Hom N (M i)) (i : I) :
    (piProj M i).comp (piLift f) = f i :=
  Hom.ext fun _ => rfl

theorem piLift_unique {M : ∀ i, Algebra S (A i)} (f : ∀ i, Hom N (M i))
    (g : Hom N (Algebra.pi M)) (h : ∀ i, (piProj M i).comp g = f i) : g = piLift f :=
  Hom.ext fun b => funext fun i => congrArg (fun k : Hom N (M i) => k b) (h i)

theorem piLift_injective_iff {M : ∀ i, Algebra S (A i)} (f : ∀ i, Hom N (M i)) :
    Function.Injective (piLift f) ↔ ∀ ⦃a b : B⦄, a ≠ b → ∃ i, f i a ≠ f i b := by
  classical
  constructor
  · intro hf a b hab
    by_contra! h
    exact hab (hf (funext h))
  · intro separates a b hab
    by_contra hne
    obtain ⟨i, hi⟩ := separates hne
    exact hi (congrFun hab i)

end Hom

/-- The carrier of an empty product has exactly one element, the empty tuple. -/
theorem Algebra.pi_empty_carrier {I : Type w} [IsEmpty I] (A : I → Type u) :
    Nonempty (∀ i, A i) ∧ Subsingleton (∀ i, A i) :=
  ⟨⟨fun i => isEmptyElim i⟩, ⟨fun _ _ => funext fun i => isEmptyElim i⟩⟩

theorem Hom.piLift_injective_iff_subsingleton [IsEmpty I] {M : ∀ i, Algebra S (A i)}
    (f : ∀ i, Hom N (M i)) : Function.Injective (piLift f) ↔ Subsingleton B := by
  constructor
  · intro hf
    exact ⟨fun a b => hf ((Algebra.pi_empty_carrier A).2.elim (piLift f a) (piLift f b))⟩
  · intro h a b _
    exact h.elim a b

/-- The bundled product algebra, allowing empty carriers when the signature permits them. -/
def Alg.pi (M : I → Alg.{s, u} S) : Alg.{s, max w u} S where
  Carrier := ∀ i, (M i).Carrier
  algebra := Algebra.pi (fun i => (M i).algebra)

/-- A set-indexed product of nonempty algebras has nonempty carrier by choice. -/
def NonemptyAlg.pi (M : I → NonemptyAlg.{s, u} S) : NonemptyAlg.{s, max w u} S :=
  ⟨Alg.pi (fun i => (M i).val), ⟨fun i => Classical.choice (M i).property⟩⟩

open CategoryTheory CategoryTheory.Limits

/-- The coordinate projections as a fan in the algebra category. -/
def Alg.piFan {I : Type u} (M : I → Alg.{s, u} S) : Fan M :=
  Fan.mk (Alg.pi M) (Hom.piProj (fun i => (M i).algebra))

/-- The coordinatewise algebra is the categorical product. -/
def Alg.piIsLimit {I : Type u} (M : I → Alg.{s, u} S) : IsLimit (Alg.piFan M) :=
  Fan.IsLimit.mk (Alg.piFan M)
    (fun c => Hom.piLift c.proj)
    (fun c i => Hom.piProj_comp_piLift c.proj i)
    (fun c g hg => Hom.piLift_unique c.proj g hg)

/-- The coordinate projections as a fan in the category of nonempty algebras. -/
def NonemptyAlg.piFan {I : Type u} (M : I → NonemptyAlg.{s, u} S) : Fan M :=
  Fan.mk (NonemptyAlg.pi M) (Hom.piProj (fun i => (M i).val.algebra))

/-- The nonempty coordinatewise algebra is the product in the nonempty subcategory. -/
def NonemptyAlg.piIsLimit {I : Type u} (M : I → NonemptyAlg.{s, u} S) :
    IsLimit (NonemptyAlg.piFan M) :=
  Fan.IsLimit.mk (NonemptyAlg.piFan M)
    (fun c => Hom.piLift c.proj)
    (fun c i => Hom.piProj_comp_piLift c.proj i)
    (fun c g hg => Hom.piLift_unique c.proj g hg)

end UniversalAlgebra
