import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Kernels
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientAlgebra

universe s u

namespace UniversalAlgebra.SubalgebraSaturationSpec

open HomomorphismImageSpec KernelSpec QuotientAlgebraSpec SubuniverseSpec

set_option linter.checkUnivs false

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

def QuotientImageType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (_ : Subalgebra M) (θ : Congruence M), Subalgebra (quotientAlgebraValue θ)

def quotientImageValue (U : Subalgebra M) (θ : Congruence M) :
    Subalgebra (quotientAlgebraValue θ) :=
  ⟨⟨quotientMapValue θ '' U.val.val, by
      intro σ b hb
      choose a ha hab using hb
      exact ⟨M.op σ a, U.val.property σ a ha,
        ((quotientMapValue θ).map_op' σ a).trans
          (congrArg ((quotientAlgebraValue θ).op σ) (funext hab))⟩⟩,
    U.property.image (quotientMapValue θ)⟩

def SaturationType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A},
    Subalgebra M → Congruence M → Subalgebra M

def saturationValue (U : Subalgebra M) (θ : Congruence M) : Subalgebra M :=
  preimageSubalgebraValue (quotientMapValue θ) Quotient.mk_surjective (quotientImageValue U θ)

def RestrictType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (_ : Congruence M) (U : Subuniverse M), Congruence (restrictedAlgebraValue U.property)

def restrictValue (θ : Congruence M) (U : Subuniverse M) :
    Congruence (restrictedAlgebraValue U.property) where
  toSetoid := Setoid.comap Subtype.val θ.toSetoid
  compatible σ a b hab := θ.compatible σ (fun i => (a i).val) (fun i => (b i).val) hab

private def restrictedMap (θ : Congruence M) (U : Subalgebra M)
    (V : Subalgebra (quotientAlgebraValue θ))
    (h : ∀ a : U.val.val, quotientMapValue θ a.val ∈ V.val.val) :
    Hom (restrictedAlgebraValue U.val.property) (restrictedAlgebraValue V.val.property) :=
  ⟨fun a => ⟨quotientMapValue θ a.val, h a⟩,
    fun σ a => Subtype.ext ((quotientMapValue θ).map_op' σ (fun i => (a i).val))⟩

def QuotientImageMapType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (U : Subalgebra M) (θ : Congruence M),
    Hom (restrictedAlgebraValue U.val.property)
      (restrictedAlgebraValue (quotientImageValue U θ).val.property)

def quotientImageMapValue (U : Subalgebra M) (θ : Congruence M) :
    Hom (restrictedAlgebraValue U.val.property)
      (restrictedAlgebraValue (quotientImageValue U θ).val.property) :=
  restrictedMap θ U (quotientImageValue U θ) (fun a => ⟨a.val, a.property, rfl⟩)

def SaturationMapType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (U : Subalgebra M) (θ : Congruence M),
    Hom (restrictedAlgebraValue (saturationValue U θ).val.property)
      (restrictedAlgebraValue (quotientImageValue U θ).val.property)

def saturationMapValue (U : Subalgebra M) (θ : Congruence M) :
    Hom (restrictedAlgebraValue (saturationValue U θ).val.property)
      (restrictedAlgebraValue (quotientImageValue U θ).val.property) :=
  restrictedMap θ (saturationValue U θ) (quotientImageValue U θ) Subtype.property

def QuotientImageMapSurjective : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (U : Subalgebra M) (θ : Congruence M), Function.Surjective (quotientImageMapValue U θ)

def SaturationMapSurjective : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (U : Subalgebra M) (θ : Congruence M), Function.Surjective (saturationMapValue U θ)

def QuotientImageMapKernel : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (U : Subalgebra M) (θ : Congruence M),
    kernelValue (quotientImageMapValue U θ) = restrictValue θ U.val

def SaturationMapKernel : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (U : Subalgebra M) (θ : Congruence M),
    kernelValue (saturationMapValue U θ) = restrictValue θ (saturationValue U θ).val

def QuotientIsomorphisms : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}
    (U : Subalgebra M) (θ : Congruence M),
    ∃ e : AlgIso (quotientAlgebraValue (restrictValue θ U.val))
        (restrictedAlgebraValue (quotientImageValue U θ).val.property),
    ∃ d : AlgIso (restrictedAlgebraValue (quotientImageValue U θ).val.property)
        (quotientAlgebraValue (restrictValue θ (saturationValue U θ).val)),
      (∀ a : U.val.val, e (quotientMapValue (restrictValue θ U.val) a) =
        quotientImageMapValue U θ a) ∧
      (∀ a : (saturationValue U θ).val.val, d (saturationMapValue U θ a) =
        quotientMapValue (restrictValue θ (saturationValue U θ).val) a)

end UniversalAlgebra.SubalgebraSaturationSpec
