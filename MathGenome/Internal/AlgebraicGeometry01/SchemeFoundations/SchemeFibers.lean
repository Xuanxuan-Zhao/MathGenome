import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeFibers
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineFiberProducts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace SchemeFoundations.SchemeFibers

open Specs.SchemeFoundations.SchemeFibers
open Specs.SchemeFoundations.AffineFiberProducts

noncomputable section

def fiber : fiberType.{u} := fiberValue

def fiberInclusion : fiberInclusionType.{u} := fiberInclusionValue

def fiberProjection : fiberProjectionType.{u} := fiberProjectionValue

def geometricFiber : geometricFiberType.{u} := geometricFiberValue

theorem fiber_isPullback : Specs.SchemeFoundations.SchemeFibers.fiber_isPullback.{u} := by
  intro X S f s
  exact IsPullback.of_hasPullback f (S.fromSpecResidueField s)

theorem geometric_fiber_comparison :
    Specs.SchemeFoundations.SchemeFibers.geometric_fiber_comparison.{u} := by
  intro X S f s L _ _ _ g
  exact ⟨pullbackLeftPullbackSndIso f (S.fromSpecResidueField s) g,
    pullbackLeftPullbackSndIso_hom_fst _ _ _, pullbackLeftPullbackSndIso_hom_snd _ _ _⟩

theorem fiber_homeomorphism :
    Specs.SchemeFoundations.SchemeFibers.fiber_homeomorphism.{u} := by
  intro X S f s
  exact ⟨f.fiberHomeo s, f.fiberHomeo_apply s⟩

theorem affine_fiber : Specs.SchemeFoundations.SchemeFibers.affine_fiber.{u} := by
  intro A B f p
  let i := Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso A p).op
  have h := SchemeFoundations.AffineFiberProducts.affine_fiber_product f (affineResidueMap p)
  have h' : IsPullback (fst f (affineResidueMap p)) (snd f (affineResidueMap p) ≫ i.hom)
      (Spec.map f) ((Spec A).fromSpecResidueField p) := by
    apply h.of_iso' (Iso.refl _) (Iso.refl _) i.symm (Iso.refl _)
    · simp
    · simp
    · simp
    · simpa [i] using
        Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField A p
  exact ⟨h'.isoPullback.symm, h'.isoPullback_inv_fst, h'.isoPullback_inv_snd⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
theorem affine_fiber_localized_quotient :
    Specs.SchemeFoundations.SchemeFibers.affine_fiber_localized_quotient.{u} := by
  intro A B f p
  let : Algebra A B := f.hom.toAlgebra
  exact ⟨(Algebra.TensorProduct.commRight A B p.asIdeal.ResidueField).trans
    (Ideal.Fiber.algEquivAux₁ (S := B) p.asIdeal)⟩

private theorem origin_asIdeal_eq_ker (k : Type u) [Field k] :
    (origin k).asIdeal = RingHom.ker (Polynomial.evalRingHom (0 : k)) := by
  change (IsLocalRing.maximalIdeal k).comap _ = _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

theorem origin_ideal : Specs.SchemeFoundations.SchemeFibers.origin_ideal.{u} := by
  intro k _
  rw [origin_asIdeal_eq_ker]
  ext q
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
    Polynomial.coeff_zero_eq_eval_zero]
  rfl

/-- At a maximal ideal the tensor with the residue field is a quotient by the
extended maximal ideal. This comparison is over the source affine scheme. -/
private theorem fiber_at_maximal {A B : CommRingCat.{u}} (f : A ⟶ B)
    (p : PrimeSpectrum A) (hp : p.asIdeal.IsMaximal) (J : Ideal B)
    (hJ : J = p.asIdeal.map f.hom) :
    ∃ e : fiberValue (Spec.map f) p ≅ Spec (CommRingCat.of (B ⧸ J)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
        fiberInclusionValue (Spec.map f) p := by
  let : Algebra A B := f.hom.toAlgebra
  let : p.asIdeal.IsMaximal := hp
  let r : (A ⧸ p.asIdeal) ≃ₐ[A] p.asIdeal.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom A (A ⧸ p.asIdeal) p.asIdeal.ResidueField)
      (Ideal.bijective_algebraMap_quotient_residueField p.asIdeal)
  let q : (B ⧸ J) ≃ₐ[B] B ⊗[A] p.asIdeal.ResidueField :=
    (Ideal.quotientEquivAlgOfEq B hJ).trans
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B p.asIdeal).trans
        (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B) r))
  -- The affine comparison uses the algebra induced by the bundled ring map.
  -- Transport it to the residue field's scalar tower for the quotient comparison.
  let comparisonOverSource (C : Type u) [CommRing C] (a : Algebra A C) : Prop :=
    letI : Algebra A C := a
    ∃ e : fiberValue (Spec.map f) p ≅ Spec (CommRingCat.of (B ⊗[A] C)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] C))) =
        fiberInclusionValue (Spec.map f) p
  have hComparison :
      comparisonOverSource p.asIdeal.ResidueField ((affineResidueMap p).hom.toAlgebra) := by
    obtain ⟨e, he, _⟩ := affine_fiber f p
    exact ⟨e, he⟩
  have hAlgebra : (affineResidueMap p).hom.toAlgebra = (inferInstance :
      Algebra A p.asIdeal.ResidueField) := toAlgebra_algebraMap
  obtain ⟨e, he⟩ :=
    (congrArg (comparisonOverSource p.asIdeal.ResidueField) hAlgebra).mp hComparison
  let i := Scheme.Spec.mapIso q.toRingEquiv.toCommRingCatIso.op
  have hi : i.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] p.asIdeal.ResidueField))) := by
    change Spec.map (CommRingCat.ofHom q.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext b
    exact q.commutes b
  exact ⟨e.trans i, by simpa only [Iso.trans_hom, Category.assoc, hi] using he⟩

theorem squaring_fiber : Specs.SchemeFoundations.SchemeFibers.squaring_fiber.{u} := by
  intro k _
  have hmax : (origin k).asIdeal.IsMaximal := by
    rw [origin_asIdeal_eq_ker]
    exact RingHom.ker_isMaximal_of_surjective _ fun a => ⟨Polynomial.C a, by simp⟩
  refine fiber_at_maximal (squaringRingMap k) (origin k) hmax (squareIdeal k) ?_
  rw [origin_ideal k, Ideal.map_span, Set.image_singleton]
  simp [squaringRingMap]

theorem squaring_fiber_nilpotent :
    Specs.SchemeFoundations.SchemeFibers.squaring_fiber_nilpotent.{u} := by
  intro k _
  dsimp only
  constructor
  · intro h
    have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hdeg := Polynomial.natDegree_le_of_dvd hd (Polynomial.X_ne_zero (R := k))
    simp at hdeg
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)

theorem squaring_fiber_nonreduced :
    Specs.SchemeFoundations.SchemeFibers.squaring_fiber_nonreduced.{u} := by
  intro k _
  constructor
  · infer_instance
  · intro hf
    obtain ⟨e, _⟩ := squaring_fiber k
    let := (affine_isReduced_iff _).mp (isReduced_of_isOpenImmersion e.inv)
    obtain ⟨ht, ht2⟩ := squaring_fiber_nilpotent k
    exact ht (IsNilpotent.eq_zero ⟨2, ht2⟩)

end

end SchemeFoundations.SchemeFibers
