import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Kernels
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.QuotientFactorization

universe s u v

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B}

namespace Hom

private noncomputable def quotientIso (θ : Congruence M) (g : Hom M N)
    (rel : ∀ a b, θ a b ↔ g a = g b) (surj : Function.Surjective g) :
    AlgIso θ.quotientAlgebra N := by
  let lift := θ.quotientLift g (fun a b => (rel a b).mp)
  apply lift.toAlgIso
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := θ.quotientMap_surjective x
    obtain ⟨b, rfl⟩ := θ.quotientMap_surjective y
    change g a = g b at hxy
    exact (θ.quotientMap_eq_iff a b).mpr ((rel a b).mpr hxy)
  · intro b
    obtain ⟨a, rfl⟩ := surj b
    exact ⟨θ.quotientMap a, rfl⟩

/-- The first isomorphism theorem, with the restricted algebra on the range. -/
noncomputable def quotientKerIsoRange (h : Hom M N) :
    AlgIso h.ker.quotientAlgebra h.rangeAlgebra :=
  quotientIso h.ker h.toRange (fun a b => by
    rw [ker_iff]
    exact ⟨fun hab => Subtype.ext hab, congrArg Subtype.val⟩) h.toRange_surjective

@[simp]
theorem quotientKerIsoRange_apply (h : Hom M N) (a : A) :
    h.quotientKerIsoRange (h.ker.quotientMap a) = h.toRange a :=
  rfl

/-- The first isomorphism theorem for a surjective homomorphism. -/
noncomputable def quotientKerIsoOfSurjective (h : Hom M N) (surj : Function.Surjective h) :
    AlgIso h.ker.quotientAlgebra N :=
  quotientIso h.ker h h.ker_iff surj

@[simp]
theorem quotientKerIsoOfSurjective_apply (h : Hom M N) (surj : Function.Surjective h) (a : A) :
    h.quotientKerIsoOfSurjective surj (h.ker.quotientMap a) = h a :=
  rfl

end Hom

/-- A congruence is recovered as the kernel of its quotient map. -/
@[simp]
theorem Congruence.ker_quotientMap (θ : Congruence M) : θ.quotientMap.ker = θ :=
  Congruence.ext fun a b => (θ.quotientMap.ker_iff a b).trans (θ.quotientMap_eq_iff a b)

end UniversalAlgebra
