import Mathlib.Data.Set.Image
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subuniverses

universe s u v

namespace UniversalAlgebra.HomomorphismImageSpec

set_option linter.checkUnivs false

open SubuniverseSpec

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B}

def ImageClosed : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N) {U : Set A},
    isSubuniverseValue M U → isSubuniverseValue N (f '' U)

def PreimageClosed : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N) {V : Set B},
    isSubuniverseValue N V → isSubuniverseValue M (f ⁻¹' V)

def RangeClosed : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N), isSubuniverseValue N (Set.range f)

private theorem rangeClosed (f : Hom M N) : isSubuniverseValue N (Set.range f) := by
  intro σ b hb
  choose a ha using hb
  exact ⟨M.op σ a, (f.map_op' σ a).trans (congrArg (N.op σ) (funext ha))⟩

def RangeAlgebraType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N), Algebra S (Set.range f)

def rangeAlgebraValue (f : Hom M N) : Algebra S (Set.range f) :=
  restrictedAlgebraValue (rangeClosed f)

def RangeInclusionType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N), Hom (rangeAlgebraValue f) N

def rangeInclusionValue (f : Hom M N) : Hom (rangeAlgebraValue f) N :=
  ⟨Subtype.val, fun _ _ => rfl⟩

def ToRangeType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N), Hom M (rangeAlgebraValue f)

def toRangeValue (f : Hom M N) : Hom M (rangeAlgebraValue f) :=
  ⟨fun a => ⟨f a, ⟨a, rfl⟩⟩, fun σ a => Subtype.ext (f.map_op' σ a)⟩

def ToRangeSurjective : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N), Function.Surjective (toRangeValue f)

def RangeFactorization : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N), HomomorphismSpec.compValue (rangeInclusionValue f) (toRangeValue f) = f

def RangeAlgebraUnique : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N) (R : Algebra S (Set.range f)) (i : Hom R N),
    (∀ b, i b = b.val) → R = rangeAlgebraValue f

def RangeNonempty : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N) [Nonempty A], (Set.range f).Nonempty

def RangeSubalgebraType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B},
    Hom M N → [Nonempty A] → Subalgebra N

def rangeSubalgebraValue (f : Hom M N) [Nonempty A] : Subalgebra N :=
  ⟨⟨Set.range f, rangeClosed f⟩, Set.range_nonempty _⟩

def PreimageNonempty : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N), Function.Surjective f → ∀ {V : Set B}, V.Nonempty → (f ⁻¹' V).Nonempty

def PreimageSubalgebraType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N), Function.Surjective f → Subalgebra N → Subalgebra M

def preimageSubalgebraValue (f : Hom M N) (hf : Function.Surjective f)
    (V : Subalgebra N) : Subalgebra M :=
  ⟨⟨f ⁻¹' V.val.val, by
      intro σ a ha
      change f.toFun (M.op σ a) ∈ V.val.val
      rw [f.map_op']
      exact V.val.property σ _ ha⟩,
    hf.nonempty_preimage.mpr V.property⟩

end UniversalAlgebra.HomomorphismImageSpec
