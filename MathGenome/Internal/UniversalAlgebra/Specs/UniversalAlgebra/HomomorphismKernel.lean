import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Kernels
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientFactorization

universe s u v

namespace UniversalAlgebra.HomomorphismKernelSpec

open HomomorphismImageSpec HomomorphismSpec KernelSpec QuotientAlgebraSpec
  QuotientFactorizationSpec

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B}

private noncomputable def quotientIso (θ : Congruence M) (g : Hom M N)
    (rel : ∀ a b, θ a b ↔ g a = g b) (surj : Function.Surjective g) :
    AlgIso (quotientAlgebraValue θ) N := by
  let lift := quotientLiftValue θ g (fun a b => (rel a b).mp)
  apply ofBijectiveValue lift
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y (fun a b hab => ?_)
    exact Quotient.sound ((rel a b).mpr hab)
  · intro b
    obtain ⟨a, rfl⟩ := surj b
    exact ⟨Quotient.mk θ.toSetoid a, rfl⟩

set_option linter.checkUnivs false in
def QuotientKerIsoRangeType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (h : Hom M N),
    AlgIso (quotientAlgebraValue (kernelValue h)) (rangeAlgebraValue h)

noncomputable def quotientKerIsoRangeValue (h : Hom M N) :
    AlgIso (quotientAlgebraValue (kernelValue h)) (rangeAlgebraValue h) :=
  quotientIso (kernelValue h) (toRangeValue h)
    (fun a b => by
      change h a = h b ↔ toRangeValue h a = toRangeValue h b
      exact ⟨fun hab => Subtype.ext hab, congrArg Subtype.val⟩) (by
      rintro ⟨_, a, rfl⟩
      exact ⟨a, rfl⟩)

def QuotientKerIsoRangeOnClasses : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (h : Hom M N) (a : A),
    quotientKerIsoRangeValue h (quotientMapValue (kernelValue h) a) = toRangeValue h a

set_option linter.checkUnivs false in
def QuotientKerIsoOfSurjectiveType :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (h : Hom M N), Function.Surjective h →
    AlgIso (quotientAlgebraValue (kernelValue h)) N

noncomputable def quotientKerIsoOfSurjectiveValue (h : Hom M N)
    (surj : Function.Surjective h) : AlgIso (quotientAlgebraValue (kernelValue h)) N :=
  quotientIso (kernelValue h) h (fun _ _ => Iff.rfl) surj

def QuotientKerIsoOfSurjectiveOnClasses : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (h : Hom M N) (surj : Function.Surjective h) (a : A),
    quotientKerIsoOfSurjectiveValue h surj (quotientMapValue (kernelValue h) a) = h a

def KerQuotientMap : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M),
    kernelValue (quotientMapValue θ) = θ

end UniversalAlgebra.HomomorphismKernelSpec
