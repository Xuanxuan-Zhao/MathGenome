import Mathlib.Data.Set.Image
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Homomorphisms
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subuniverses

universe s u v

namespace UniversalAlgebra.Hom

variable {S : Signature.{s}} {A : Type u} {B : Type v}
  {M : Algebra S A} {N : Algebra S B}

/-- The direct image of a subuniverse is closed under the target operations. -/
theorem isSubuniverse_image (f : Hom M N) {U : Set A} (hU : IsSubuniverse M U) :
    IsSubuniverse N (f '' U) := by
  intro σ b hb
  choose a ha hab using hb
  refine ⟨M.op σ a, hU σ a ha, ?_⟩
  exact (f.map_op σ a).trans (congrArg (N.op σ) (funext hab))

/-- The inverse image of a subuniverse is closed under the source operations. -/
theorem isSubuniverse_preimage (f : Hom M N) {V : Set B} (hV : IsSubuniverse N V) :
    IsSubuniverse M (f ⁻¹' V) := by
  intro σ a ha
  change f (M.op σ a) ∈ V
  rw [f.map_op]
  exact hV σ _ ha

theorem isSubuniverse_range (f : Hom M N) : IsSubuniverse N (Set.range f) := by
  rw [← Set.image_univ]
  exact f.isSubuniverse_image (fun _ _ _ => Set.mem_univ _)

/-- The operations on the range are the restrictions of the target operations. -/
def rangeAlgebra (f : Hom M N) : Algebra S (Set.range f) :=
  f.isSubuniverse_range.algebra

/-- The inclusion of the range into the target algebra. -/
def rangeInclusion (f : Hom M N) : Hom f.rangeAlgebra N :=
  f.isSubuniverse_range.inclusion

/-- The homomorphism obtained by corestricting to the range. -/
def toRange (f : Hom M N) : Hom M f.rangeAlgebra where
  toFun := Set.rangeFactorization f
  map_op' σ a := Subtype.ext (f.map_op σ a)

theorem toRange_surjective (f : Hom M N) : Function.Surjective f.toRange :=
  Set.rangeFactorization_surjective

theorem rangeInclusion_comp_toRange (f : Hom M N) :
    f.rangeInclusion.comp f.toRange = f :=
  Hom.ext fun _ => rfl

/-- A homomorphic inclusion forces every operation on the range. -/
theorem rangeAlgebra_unique (f : Hom M N) (R : Algebra S (Set.range f))
    (i : Hom R N) (hi : ∀ b, i b = b.val) : R = f.rangeAlgebra := by
  apply congrArg Algebra.mk
  funext σ a
  apply Subtype.ext
  simpa only [hi] using i.map_op σ a

theorem range_nonempty (f : Hom M N) [Nonempty A] : (Set.range f).Nonempty :=
  Set.range_nonempty _

/-- The range of a homomorphism from a nonempty algebra is a subalgebra. -/
def rangeSubalgebra (f : Hom M N) [Nonempty A] : Subalgebra N :=
  Subalgebra.ofSubuniverse (Subuniverse.ofSet (Set.range f) f.isSubuniverse_range) f.range_nonempty

theorem preimage_nonempty (f : Hom M N) (hf : Function.Surjective f) {V : Set B}
    (hV : V.Nonempty) : (f ⁻¹' V).Nonempty :=
  hf.nonempty_preimage.mpr hV

/-- A surjection pulls back a nonempty subalgebra to a nonempty subalgebra. -/
def preimageSubalgebra (f : Hom M N) (hf : Function.Surjective f) (V : Subalgebra N) :
    Subalgebra M :=
  Subalgebra.ofSubuniverse
    (Subuniverse.ofSet (f ⁻¹' V.val.val) (f.isSubuniverse_preimage V.val.property))
    (f.preimage_nonempty hf V.property)

end UniversalAlgebra.Hom
