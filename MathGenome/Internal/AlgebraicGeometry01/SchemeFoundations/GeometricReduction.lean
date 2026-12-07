import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GeometricReduction
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ReducedAffineProducts
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Flat.Basic

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReducedAffineProducts
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace SchemeFoundations.GeometricReduction

universe u

open Specs.SchemeFoundations.GeometricReduction
open Specs.SchemeFoundations.ReducedAffineProducts (ReducedTensor)

private theorem reduced_tensor_of_alg_closed (tensorReduced : ReducedTensor.{u,u,u})
    (k A L : Type u) [Field k] [IsAlgClosed k] [CommRing A] [Field L]
    [Algebra k A] [Algebra k L] [IsReduced A] [Algebra.FiniteType k A] :
    IsReduced (L ⊗[k] A) := by
  suffices IsReduced (A ⊗[k] L) from
    isReduced_of_injective (Algebra.TensorProduct.comm k L A)
      (Algebra.TensorProduct.comm k L A).injective
  -- Each tensor comes from a finitely generated subalgebra of the extension field.
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB ↦ ?_
  have : Algebra.FiniteType k B := B.fg_iff_finiteType.mp hB
  exact (tensorReduced k A B).2.1

private theorem reduced_tensor_of_algebraic_closure (tensorReduced : ReducedTensor.{u,u,u})
    (k A L : Type u) [Field k] [CommRing A] [Field L]
    [Algebra k A] [Algebra k L] [Algebra.FiniteType k A]
    [IsReduced (AlgebraicClosure k ⊗[k] A)] :
    IsReduced (L ⊗[k] A) := by
  -- The algebraic closure of L contains a copy of the algebraic closure of k.
  let M := AlgebraicClosure L
  let emb : AlgebraicClosure k →ₐ[k] M := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure k) M := emb.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) M :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (emb.commutes x).symm
  have : IsReduced (M ⊗[AlgebraicClosure k] (AlgebraicClosure k ⊗[k] A)) :=
    reduced_tensor_of_alg_closed tensorReduced (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A) M
  let e := Algebra.TensorProduct.cancelBaseChange k (AlgebraicClosure k) M M A
  have : IsReduced (M ⊗[k] A) := isReduced_of_injective e.symm e.symm.injective
  -- Tensoring the field embedding with A is injective over k.
  let j := IsScalarTower.toAlgHom k L M
  exact isReduced_of_injective (Algebra.TensorProduct.map j (AlgHom.id k A))
    (Module.Flat.rTensor_preserves_injective_linearMap j.toLinearMap (RingHom.injective j.toRingHom))

private theorem isReduced_pullback_spec_iff (k A L : Type u) [Field k] [CommRing A] [Field L]
    [Algebra k A] [Algebra k L] :
    AlgebraicGeometry.IsReduced
      (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))
        (Spec.map (CommRingCat.ofHom (algebraMap k L)))) ↔
      IsReduced (L ⊗[k] A) := by
  let e := pullbackSymmetry (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) ≪≫ pullbackSpecIso k L A
  rw [← affine_isReduced_iff (CommRingCat.of (L ⊗[k] A))]
  exact ⟨fun h ↦ isReduced_of_isOpenImmersion e.inv,
    fun h ↦ isReduced_of_isOpenImmersion e.hom⟩

private theorem reduced_pullback_of_algebraic_closure_affine
    (tensorReduced : ReducedTensor.{u,u,u}) (k L : Type u) [Field k] [Field L] [Algebra k L]
    {A : CommRingCat.{u}} (f : Spec A ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    (h : AlgebraicGeometry.IsReduced
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))))) :
    AlgebraicGeometry.IsReduced (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  have hφ : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ‹_›
  algebraize [φ.hom]
  have : IsReduced (AlgebraicClosure k ⊗[k] A) :=
    (isReduced_pullback_spec_iff k A (AlgebraicClosure k)).mp h
  exact (isReduced_pullback_spec_iff k A L).mpr (reduced_tensor_of_algebraic_closure tensorReduced k A L)

/-- The algebraic closure test for geometric reducedness, assuming the
reduced tensor product theorem for finite-type algebras over an algebraically closed field. -/
theorem geometrically_reduced_iff_algebraic_closure_conditional
    (tensorReduced : ReducedTensor.{u,u,u}) : GeometricallyReducedIffAlgebraicClosure.{u} := by
  intro k _ X f _ _
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  refine ⟨fun h ↦ h (AlgebraicClosure k), fun h L _ _ ↦ ?_⟩
  -- Use the same affine charts for both scalar extensions.
  let V := Scheme.Pullback.openCoverOfLeft X.affineCover f
    (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
  let W := Scheme.Pullback.openCoverOfLeft X.affineCover f (Spec.map (CommRingCat.ofHom (algebraMap k L)))
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ W).mpr
  intro i
  change X.affineCover.I₀ at i
  have hf : LocallyOfFiniteType (X.affineCover.f i ≫ f) := inferInstance
  exact @reduced_pullback_of_algebraic_closure_affine tensorReduced k L _ _ _ _ _ hf
    ((AlgebraicGeometry.IsReduced.iff_of_openCover _ V).mp h i)

end SchemeFoundations.GeometricReduction

universe v8_closure_35fe4fb13b944929_u0
theorem _root_.«SchemeFoundations».«GeometricReduction».«geometrically_reduced_iff_algebraic_closure» : _root_.«Specs».«SchemeFoundations».«GeometricReduction».«GeometricallyReducedIffAlgebraicClosure».{v8_closure_35fe4fb13b944929_u0} :=
  @_root_.«SchemeFoundations».«GeometricReduction».«geometrically_reduced_iff_algebraic_closure_conditional».{v8_closure_35fe4fb13b944929_u0} (@_root_.«SchemeFoundations».«ReducedAffineProducts».«tensor_reduced».{v8_closure_35fe4fb13b944929_u0, v8_closure_35fe4fb13b944929_u0, v8_closure_35fe4fb13b944929_u0})
