import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BaseChangeImmersions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineFiberProducts
import Mathlib.RingTheory.TensorProduct.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace SchemeFoundations.BaseChangeImmersions

open Specs.SchemeFoundations.ClosedSubschemes (quotientImmersion)
open Algebra.TensorProduct (commRight quotIdealMapEquivTensorQuot)

/-- The pullback projection identifies with the inclusion of the inverse-image open. -/
theorem open_base_change :
    Specs.SchemeFoundations.BaseChangeImmersions.open_base_change.{u} := by
  intro Z X Y i hi g
  have h : (pullback.snd i g).opensRange = g ⁻¹ᵁ i.opensRange :=
    Scheme.Hom.opensRange_pullbackSnd i g
  refine ⟨inferInstance, (pullback.snd i g).isoOpensRange ≪≫ Y.isoOfEq h, ?_⟩
  simp only [Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι,
    Scheme.Hom.isoOpensRange_hom_ι]

/-- Closed immersions are stable under arbitrary base change. -/
theorem closed_base_change :
    Specs.SchemeFoundations.BaseChangeImmersions.closed_base_change.{u} := by
  intro Z X Y i hi g
  infer_instance

/-- The quotient comparison sends a pure tensor to the product of its images. -/
theorem quotient_tensor_comparison :
    Specs.SchemeFoundations.BaseChangeImmersions.quotient_tensor_comparison.{u} := by
  intro A B f I
  let : Algebra A B := f.hom.toAlgebra
  let : Algebra B ((A ⧸ I) ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  let e : (A ⧸ I) ⊗[A] B ≃ₐ[B] B ⧸ I.map f.hom :=
    (commRight A B (A ⧸ I)).symm.trans (quotIdealMapEquivTensorQuot B I).symm
  refine ⟨e, ?_, ?_⟩
  · intro a b
    simp only [e, AlgEquiv.trans_apply, Algebra.TensorProduct.commRight_symm_tmul]
    change Ideal.Quotient.mk (I.map f.hom) (a • b) = _
    rw [Algebra.smul_def]
    rfl
  · intro b
    rfl

/-- Transport the affine tensor-product pullback to the extended-ideal quotient. -/
theorem affine_closed_base_change :
    Specs.SchemeFoundations.BaseChangeImmersions.affine_closed_base_change.{u} := by
  intro A B f I
  let : Algebra A B := f.hom.toAlgebra
  let : Algebra B ((A ⧸ I) ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  let J := I.map f.hom
  let q : A ⟶ CommRingCat.of (A ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let q' : B ⟶ CommRingCat.of (B ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let r : CommRingCat.of (A ⧸ I) ⟶ CommRingCat.of (B ⧸ J) :=
    CommRingCat.ofHom (Ideal.quotientMap J f.hom Ideal.le_comap_map)
  obtain ⟨e, he, _⟩ := quotient_tensor_comparison f I
  let E := e.toRingEquiv.toCommRingCatIso
  have hfst :
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := A) (A := A ⧸ I) (B := B)) ≫ E.hom = r := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change e (Ideal.Quotient.mk I a ⊗ₜ[A] (1 : B)) =
      Ideal.quotientMap J f.hom Ideal.le_comap_map (Ideal.Quotient.mk I a)
    simpa only [mul_one, Ideal.quotientMap_mk] using he a 1
  have hsnd :
      CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[A] (A ⧸ I) ⊗[A] B).toRingHom ≫
        E.hom = q' := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    exact e.commutes b
  let s := Scheme.Spec.mapIso E.op
  refine (SchemeFoundations.AffineFiberProducts.affine_fiber_product q f).of_iso'
    s (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    exact (Spec.map_comp _ _).symm.trans (congrArg (fun k => Spec.map k) hfst)
  · rw [Iso.refl_hom, Category.comp_id]
    exact (Spec.map_comp _ _).symm.trans (congrArg (fun k => Spec.map k) hsnd)
  · change Spec.map q = Spec.map q ≫ 𝟙 _
    exact (Category.comp_id _).symm

end SchemeFoundations.BaseChangeImmersions
