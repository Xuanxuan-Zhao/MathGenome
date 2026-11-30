import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismKernel

universe s u v

namespace UniversalAlgebra

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}

/-- Restrict a congruence to the algebra on a subuniverse. -/
def Congruence.restrict (θ : Congruence M) (U : Subuniverse M) :
    Congruence (IsSubuniverse.algebra U.property) :=
  Congruence.ofSetoid (Setoid.comap Subtype.val θ.toSetoid)
    (fun σ a b hab => θ.compatible σ (fun i => (a i).val) (fun i => (b i).val) hab)

namespace Subalgebra

/-- The image of a nonempty subalgebra under the quotient map. -/
def quotientImage (U : Subalgebra M) (θ : Congruence M) : Subalgebra θ.quotientAlgebra :=
  ⟨⟨θ.quotientMap '' U.val.val, θ.quotientMap.isSubuniverse_image U.val.property⟩,
    U.property.image θ.quotientMap⟩

/-- The full preimage of the image subalgebra under the quotient map. -/
def saturation (U : Subalgebra M) (θ : Congruence M) : Subalgebra M :=
  θ.quotientMap.preimageSubalgebra θ.quotientMap_surjective (U.quotientImage θ)

private def restrictedMap (θ : Congruence M) (U : Subalgebra M)
    (V : Subalgebra θ.quotientAlgebra) (h : ∀ a : U.val.val, θ.quotientMap a.val ∈ V.val.val) :
    Hom (IsSubuniverse.algebra U.val.property) (IsSubuniverse.algebra V.val.property) where
  toFun a := ⟨θ.quotientMap a.val, h a⟩
  map_op' σ a := Subtype.ext (θ.quotientMap.map_op σ (fun i => (a i).val))

/-- The quotient map from the subalgebra onto its image. -/
def quotientImageMap (U : Subalgebra M) (θ : Congruence M) :
    Hom (IsSubuniverse.algebra U.val.property)
      (IsSubuniverse.algebra (U.quotientImage θ).val.property) :=
  restrictedMap θ U (U.quotientImage θ) (fun a => ⟨a.val, a.property, rfl⟩)

/-- The quotient map from the saturation onto the same image. -/
def saturationMap (U : Subalgebra M) (θ : Congruence M) :
    Hom (IsSubuniverse.algebra (U.saturation θ).val.property)
      (IsSubuniverse.algebra (U.quotientImage θ).val.property) :=
  restrictedMap θ (U.saturation θ) (U.quotientImage θ) Subtype.property

theorem quotientImageMap_surjective (U : Subalgebra M) (θ : Congruence M) :
    Function.Surjective (U.quotientImageMap θ) := by
  rintro ⟨_, a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

theorem saturationMap_surjective (U : Subalgebra M) (θ : Congruence M) :
    Function.Surjective (U.saturationMap θ) := by
  intro b
  obtain ⟨a, ha⟩ := θ.quotientMap_surjective b.val
  have hm : θ.quotientMap a ∈ (U.quotientImage θ).val.val := ha.symm ▸ b.property
  exact ⟨⟨a, hm⟩, Subtype.ext ha⟩

private theorem restrictedMap_ker (θ : Congruence M) (U : Subalgebra M)
    (V : Subalgebra θ.quotientAlgebra) (h : ∀ a : U.val.val, θ.quotientMap a.val ∈ V.val.val) :
    (restrictedMap θ U V h).ker = θ.restrict U.val := by
  apply Congruence.ext
  intro a b
  rw [Hom.ker_iff]
  exact Subtype.ext_iff.trans (θ.quotientMap_eq_iff a.val b.val)

theorem quotientImageMap_ker (U : Subalgebra M) (θ : Congruence M) :
    (U.quotientImageMap θ).ker = θ.restrict U.val :=
  restrictedMap_ker θ U (U.quotientImage θ) _

theorem saturationMap_ker (U : Subalgebra M) (θ : Congruence M) :
    (U.saturationMap θ).ker = θ.restrict (U.saturation θ).val :=
  restrictedMap_ker θ (U.saturation θ) (U.quotientImage θ) _

private theorem exists_iso_on_classes {B : Type v} {N : Algebra S B}
    (f : Hom M N) (hf : Function.Surjective f) (ρ : Congruence M) (hρ : f.ker = ρ) :
    ∃ e : AlgIso ρ.quotientAlgebra N, ∀ a : A, e (ρ.quotientMap a) = f a := by
  subst ρ
  exact ⟨f.quotientKerIsoOfSurjective hf, f.quotientKerIsoOfSurjective_apply hf⟩

/-- The image and the two quotients by the restrictions of the congruence
are isomorphic via the restricted quotient maps. -/
theorem quotient_isomorphisms (U : Subalgebra M) (θ : Congruence M) :
    ∃ e : AlgIso (θ.restrict U.val).quotientAlgebra
        (IsSubuniverse.algebra (U.quotientImage θ).val.property),
    ∃ d : AlgIso (IsSubuniverse.algebra (U.quotientImage θ).val.property)
        (θ.restrict (U.saturation θ).val).quotientAlgebra,
      (∀ a : U.val.val, e ((θ.restrict U.val).quotientMap a) = U.quotientImageMap θ a) ∧
      (∀ a : (U.saturation θ).val.val, d (U.saturationMap θ a) =
        (θ.restrict (U.saturation θ).val).quotientMap a) := by
  obtain ⟨e, he⟩ := exists_iso_on_classes (U.quotientImageMap θ)
    (U.quotientImageMap_surjective θ) _ (U.quotientImageMap_ker θ)
  obtain ⟨d, hd⟩ := exists_iso_on_classes (U.saturationMap θ)
    (U.saturationMap_surjective θ) _ (U.saturationMap_ker θ)
  refine ⟨e, d.symm, he, fun a => ?_⟩
  change d.toEquiv.symm (U.saturationMap θ a) = _
  rw [← hd a, Equiv.symm_apply_apply]

end Subalgebra
end UniversalAlgebra
