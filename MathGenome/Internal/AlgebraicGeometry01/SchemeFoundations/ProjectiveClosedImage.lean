import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveClosedImage
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HomogeneousSpectrum
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjHomogeneousQuotients
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjAffineBaseChange
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SchemeFibers
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.EmptyProjectiveSpectrum
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteModuleFiberVanishing
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Quotient
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct

namespace SchemeFoundations.ProjectiveClosedImage

open Specs.SchemeFoundations.ProjectiveClosedImage
open Specs.SchemeFoundations.EmptyProjectiveSpectrum (PolynomialGrade quotientGrade)
open Specs.SchemeFoundations.ProjAffineBaseChange (structureMap scalarToZero)
open Specs.SchemeFoundations.ProjHomogeneousQuotients (quotientPiece quotientHom quotientMapValue)
open Specs.SchemeFoundations.RelativeProjectiveSpace (affineProj projectiveSpace)

open private map_toSpecZero from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjAffineBaseChange
open private projMap_congr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjAffineBaseChange

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {K : Type u} [CommRing K] [Algebra A K] {n : ℕ}

private abbrev Polys (A : Type u) [CommRing A] (n : ℕ) := MvPolynomial (Fin (n + 1)) A

private abbrev QuotientRing (I : HomogeneousIdeal (PolynomialGrade A n)) :=
  Polys A n ⧸ I.toIdeal

private def coefficientMap (n : ℕ) : PolynomialGrade A n →+*ᵍ PolynomialGrade K n where
  __ := MvPolynomial.map (algebraMap A K)
  map_mem hx := IsHomogeneous.map hx _

private def extendedIdeal (I : HomogeneousIdeal (PolynomialGrade A n)) :
    HomogeneousIdeal (PolynomialGrade K n) :=
  I.map (coefficientMap n)

/-- Polynomial scalar extension carries the extended ideal to the scalar extension of
the same generators in the polynomial ring over the new base. -/
private def quotientTensor (I : HomogeneousIdeal (PolynomialGrade A n)) :
    QuotientRing (extendedIdeal (K := K) I) ≃+* K ⊗[A] QuotientRing I := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin (n + 1)) A K
  let J := I.toIdeal.map (Algebra.TensorProduct.includeRight (R := A) (A := K))
  have hJ : (extendedIdeal (K := K) I).toIdeal = J.map e.toRingHom := by
    change (extendedIdeal (K := K) I).toIdeal =
      (I.toIdeal.map (Algebra.TensorProduct.includeRight (R := A) (A := K)).toRingHom).map
        e.toRingEquiv.toRingHom
    rw [Ideal.map_map]
    apply congrArg (fun q : Polys A n →+* Polys K n => I.toIdeal.map q)
    apply RingHom.ext
    intro f
    change MvPolynomial.map (algebraMap A K) f = e (1 ⊗ₜ[A] f)
    simp [e]
  exact (Ideal.quotientEquiv J _ e.toRingEquiv hJ).symm.trans
    (Algebra.TensorProduct.tensorQuotientEquiv (R := A) K (Polys A n) K I.toIdeal).toRingEquiv.symm

private theorem quotientTensor_mk_smul_map (I : HomogeneousIdeal (PolynomialGrade A n))
    (k : K) (f : Polys A n) :
    quotientTensor (K := K) I
        (Ideal.Quotient.mk _ (k • MvPolynomial.map (algebraMap A K) f)) =
      k ⊗ₜ[A] Ideal.Quotient.mk I.toIdeal f := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := Fin (n + 1)) A K
  let t := Algebra.TensorProduct.tensorQuotientEquiv (R := A) K (Polys A n) K I.toIdeal
  change t.symm (Ideal.Quotient.mk _ (e.symm (k • MvPolynomial.map (algebraMap A K) f))) = _
  rw [← MvPolynomial.algebraTensorAlgEquiv_tmul, AlgEquiv.symm_apply_apply]
  rfl

private theorem quotientTensor_mem (I : HomogeneousIdeal (PolynomialGrade A n))
    {d : ℕ} {x : QuotientRing (extendedIdeal (K := K) I)}
    (hx : x ∈ quotientGrade (extendedIdeal (K := K) I) d) :
    quotientTensor (K := K) I x ∈ (quotientGrade I d).baseChange K := by
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
  change quotientTensor (K := K) I (Ideal.Quotient.mk _ f) ∈ _
  rw [f.as_sum, map_sum, map_sum]
  apply Submodule.sum_mem
  intro m hm
  have hd : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.mp hm)
  have hmono : monomial m (f.coeff m) =
      f.coeff m • MvPolynomial.map (algebraMap A K) (monomial m (1 : A)) := by
    simp [MvPolynomial.smul_monomial]
  rw [hmono, quotientTensor_mk_smul_map]
  apply Submodule.tmul_mem_baseChange_of_mem
  exact Submodule.mem_map.mpr ⟨_, isHomogeneous_monomial (1 : A) hd, rfl⟩

private theorem quotientTensor_degree_surjective (I : HomogeneousIdeal (PolynomialGrade A n))
    {d : ℕ} {x : K ⊗[A] QuotientRing I}
    (hx : x ∈ (quotientGrade I d).baseChange K) :
    ∃ y ∈ quotientGrade (extendedIdeal (K := K) I) d, quotientTensor (K := K) I y = x := by
  obtain ⟨t, rfl⟩ := (quotientGrade I d).toBaseChange_surjective' K hx
  clear hx
  induction t using TensorProduct.inductionOn with
  | tmul k b =>
    obtain ⟨f, hf, he⟩ := Submodule.mem_map.mp b.property
    refine ⟨Ideal.Quotient.mk _ (k • MvPolynomial.map (algebraMap A K) f),
      Submodule.mem_map.mpr ⟨_, Submodule.smul_mem _ k (IsHomogeneous.map hf _), rfl⟩, ?_⟩
    rw [quotientTensor_mk_smul_map]
    exact congrArg (k ⊗ₜ[A] ·) he
  | add a b ha hb =>
    obtain ⟨x, hx, ex⟩ := ha
    obtain ⟨y, hy, ey⟩ := hb
    exact ⟨x + y, add_mem hx hy, by simp [ex, ey]⟩

private theorem irrelevant_le_map_of_surjective_on_degrees
    {B C σ τ : Type u} [CommRing B] [CommRing C]
    [SetLike σ B] [SetLike τ C] [AddSubgroupClass σ B] [AddSubgroupClass τ C]
    {D : ℕ → σ} {H : ℕ → τ} [GradedRing D] [GradedRing H] (f : D →+*ᵍ H)
    (hf : ∀ d (x : H d), ∃ y : D d, f y = (x : C)) :
    HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant D).map f := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le H).mpr
  intro d hd x hx
  obtain ⟨y, hy⟩ := hf d ⟨x, hx⟩
  change f (y : B) = x at hy
  rw [← hy]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem D hd y.property)

/-- A ring equivalence respecting all degree pieces induces an isomorphism of Proj. -/
private def gradedProjIso
    {B C σ τ : Type u} [CommRing B] [CommRing C]
    [SetLike σ B] [SetLike τ C] [AddSubgroupClass σ B] [AddSubgroupClass τ C]
    {D : ℕ → σ} {H : ℕ → τ} [GradedRing D] [GradedRing H] (e : B ≃+* C)
    (he : ∀ d x, e x ∈ H d ↔ x ∈ D d) : Proj H ≅ Proj D := by
  have hs {d x} (hx : x ∈ H d) : e.symm x ∈ D d :=
    (he d (e.symm x)).mp (by simpa only [e.apply_symm_apply] using hx)
  let f : D →+*ᵍ H := ⟨e.toRingHom, fun {d x} hx => (he d x).mpr hx⟩
  let g : H →+*ᵍ D := ⟨e.symm.toRingHom, hs⟩
  have hf : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant D).map f :=
    irrelevant_le_map_of_surjective_on_degrees f fun _ x =>
      ⟨⟨e.symm x, hs x.property⟩, e.apply_symm_apply x⟩
  have hg : HomogeneousIdeal.irrelevant D ≤ (HomogeneousIdeal.irrelevant H).map g :=
    irrelevant_le_map_of_surjective_on_degrees g fun d x =>
      ⟨⟨e x, (he d x).mpr x.property⟩, e.symm_apply_apply x⟩
  refine ⟨Proj.map f hf, Proj.map g hg, ?_, ?_⟩
  · rw [← Proj.map_comp, ← (Proj.map_id (𝒜 := H))]
    apply projMap_congr
    ext x
    exact e.apply_symm_apply x
  · rw [← Proj.map_comp, ← (Proj.map_id (𝒜 := D))]
    apply projMap_congr
    ext x
    exact e.symm_apply_apply x

/-- The residue-field scalar extension and the quotient by the extended ideal give
the same projective vanishing test, degree by degree. -/
private theorem tensorProj_empty_iff (I : HomogeneousIdeal (PolynomialGrade A n))
    [GradedRing (quotientGrade I)] :
    IsEmpty (Proj (fun d ↦ (quotientGrade I d).baseChange K)) ↔
      ∃ d > 0, Subsingleton (K ⊗[A] quotientGrade I d) := by
  let J := extendedIdeal (K := K) I
  let Q := quotientGrade J
  let T := fun d ↦ (quotientGrade I d).baseChange K
  let _ : GradedRing Q := (SchemeFoundations.EmptyProjectiveSpectrum.quotientGraded J).some
  let e := quotientTensor (K := K) I
  have he {d x} (hx : x ∈ Q d) : e x ∈ T d := quotientTensor_mem I hx
  have hs {d x} (hx : x ∈ T d) : e.symm x ∈ Q d := by
    obtain ⟨y, hy, ey⟩ := quotientTensor_degree_surjective I hx
    rwa [← ey, e.symm_apply_apply]
  let iso := gradedProjIso e (D := Q) (H := T) fun d x =>
    ⟨fun hx => e.symm_apply_apply x ▸ hs hx, he⟩
  have hEmpty : IsEmpty (Proj T) ↔ IsEmpty (Proj Q) :=
    iso.hom.homeomorph.toEquiv.isEmpty_congr
  rw [hEmpty, (SchemeFoundations.EmptyProjectiveSpectrum.emptyIffVanishing J).1]
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  obtain ⟨l, _⟩ := SchemeFoundations.ProjAffineBaseChange.gradedPieces
    (S := K) (quotientGrade I) d
  let q : Q d ≃ T d :=
    { toFun := fun x => ⟨e x, he x.property⟩
      invFun := fun x => ⟨e.symm x, hs x.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x) }
  exact (Submodule.subsingleton_iff_eq_bot (p := Q d)).symm.trans (q.trans l.toEquiv.symm).subsingleton_congr

private theorem quotientPiece_mem_iff (I : HomogeneousIdeal (PolynomialGrade A n))
    (d : ℕ) (x : QuotientRing I) : x ∈ quotientGrade I d ↔ x ∈ quotientPiece I d := by
  change (∃ f ∈ PolynomialGrade A n d, Ideal.Quotient.mk I.toIdeal f = x) ↔ _
  rfl

/-- Compare the two descriptions of the image grading used for the quotient. -/
private def quotientGradingIso (I : HomogeneousIdeal (PolynomialGrade A n))
    [GradedRing (quotientGrade I)] : Proj (quotientGrade I) ≅ Proj (quotientPiece I) :=
  gradedProjIso (RingEquiv.refl (QuotientRing I)) (quotientPiece_mem_iff I)

private theorem quotient_range (A : CommRingCat.{u}) (n : ℕ)
    (I : HomogeneousIdeal (PolynomialGrade A n)) [GradedRing (quotientGrade I)] :
    Set.range (structureMap (quotientGrade I)) =
      (affineProj A n).hom '' ProjectiveSpectrum.zeroLocus (PolynomialGrade A n)
        (I : Set (Polys A n)) := by
  let iso := quotientGradingIso I
  let j := iso.hom ≫ quotientMapValue I
  have hRange : Set.range j =
      ProjectiveSpectrum.zeroLocus (PolynomialGrade A n) (I : Set (Polys A n)) := by
    change Set.range ((quotientMapValue I : _ → _) ∘ (iso.hom : _ → _)) = _
    have hSurj : Function.Surjective (iso.hom : Proj (quotientGrade I) → Proj (quotientPiece I)) :=
      iso.hom.homeomorph.surjective
    rw [Set.range_comp, hSurj.range_eq, Set.image_univ,
      SchemeFoundations.ProjHomogeneousQuotients.image I]
    ext p
    exact (SchemeFoundations.HomogeneousSpectrum.mem_zeroLocus_iff (PolynomialGrade A n) I p).symm
  have hStructure : j ≫ (affineProj A n).hom = structureMap (quotientGrade I) := by
    let g : quotientPiece I →+*ᵍ quotientGrade I :=
      ⟨RingHom.id _, fun hx => (quotientPiece_mem_iff I _ _).mpr hx⟩
    have hg : HomogeneousIdeal.irrelevant (quotientGrade I) ≤
        (HomogeneousIdeal.irrelevant (quotientPiece I)).map g :=
      irrelevant_le_map_of_surjective_on_degrees g fun d x =>
        ⟨⟨x, (quotientPiece_mem_iff I d x).mp x.property⟩, rfl⟩
    let f := quotientHom I
    have hf := Specs.SchemeFoundations.ProjHomogeneousQuotients.irrelevant_le_map I
    have hfg := HomogeneousIdeal.irrelevant_le_map_comp hf hg
    change (Proj.map g hg ≫ Proj.map f hf) ≫
      (Proj.toSpecZero (PolynomialGrade A n) ≫ Spec.map (CommRingCat.ofHom (scalarToZero _))) = _
    rw [← Proj.map_comp, ← Category.assoc, map_toSpecZero (g.comp f) hfg,
      Category.assoc, ← Spec.map_comp]
    congr 2
  rw [← hRange, ← hStructure]
  change Set.range (((affineProj A n).hom : _ → _) ∘ (j : _ → _)) = _
  exact Set.range_comp _ _

private theorem fiber_empty_iff (A : CommRingCat.{u}) (n : ℕ)
    (I : HomogeneousIdeal (PolynomialGrade A n)) [GradedRing (quotientGrade I)]
    (p : PrimeSpectrum A) :
    IsEmpty ((structureMap (quotientGrade I)).fiber p) ↔
      ∃ N > 0, Subsingleton (quotientGrade I N ⊗[A] p.asIdeal.ResidueField) := by
  let K := p.asIdeal.ResidueField
  let i := Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso A p).op
  let T := Specs.SchemeFoundations.ProjAffineBaseChange.grading K (quotientGrade I)
  let f := structureMap (quotientGrade I)
  obtain ⟨hS, h⟩ := SchemeFoundations.ProjAffineBaseChange.isPullback (S := K) (quotientGrade I)
  have h' : IsPullback
      (Proj.map (Specs.SchemeFoundations.ProjAffineBaseChange.scalarInclusion (S := K)
        (quotientGrade I)) hS) (structureMap T ≫ i.hom) f ((Spec A).fromSpecResidueField p) := by
    apply h.of_iso' (Iso.refl _) (Iso.refl _) i.symm (Iso.refl _)
    · simp
    · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
      rfl
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl
    · simpa [i, Specs.SchemeFoundations.ProjAffineBaseChange.ringBaseMap] using
        Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField A p
  have hEmpty : IsEmpty (Proj T) ↔ IsEmpty (f.fiber p) :=
    h'.isoPullback.hom.homeomorph.toEquiv.isEmpty_congr
  rw [← hEmpty, tensorProj_empty_iff]
  apply exists_congr
  intro d
  exact and_congr_right fun _ => (TensorProduct.comm A K (quotientGrade I d)).toEquiv.subsingleton_congr

private theorem affine_pointCriterion (A : CommRingCat.{u}) (n : ℕ)
    (I : HomogeneousIdeal (PolynomialGrade A n)) (p : PrimeSpectrum A) :
    p ∉ (affineProj A n).hom '' ProjectiveSpectrum.zeroLocus (PolynomialGrade A n)
      (I : Set (Polys A n)) ↔
      ∃ N > 0, Subsingleton (quotientGrade I N ⊗[A] p.asIdeal.ResidueField) := by
  let _ : GradedRing (quotientGrade I) :=
    (SchemeFoundations.EmptyProjectiveSpectrum.quotientGraded I).some
  rw [← quotient_range A n I, ← fiber_empty_iff A n I p]
  obtain ⟨e, _⟩ := SchemeFoundations.SchemeFibers.fiber_homeomorphism
    (structureMap (quotientGrade I)) p
  have hEmpty : IsEmpty ((structureMap (quotientGrade I)).fiber p) ↔
      IsEmpty ((structureMap (quotientGrade I)) ⁻¹' {p}) := e.toEquiv.isEmpty_congr
  refine Iff.trans ?_ hEmpty.symm
  exact ⟨fun h => ⟨fun x => h ⟨x.val, x.property⟩⟩,
    fun h ⟨x, hx⟩ => h.false ⟨x, hx⟩⟩

private theorem finite_quotientGrade (I : HomogeneousIdeal (PolynomialGrade A n)) (d : ℕ) :
    Module.Finite A (quotientGrade I d) :=
  Module.Finite.iff_fg.mpr ((MvPolynomial.homogeneousSubmodule_fg _ _ d).map
    (Ideal.Quotient.mkₐ A I.toIdeal).toLinearMap)

private theorem affine_isClosedMap (A : CommRingCat.{u}) (n : ℕ) :
    IsClosedMap (affineProj A n).hom := by
  intro Z hZ
  obtain ⟨I, rfl⟩ := (SchemeFoundations.HomogeneousSpectrum.isClosed_iff_zeroLocus
    (PolynomialGrade A n) Z).mp hZ
  apply isOpen_compl_iff.mp
  have h : ((affineProj A n).hom '' ProjectiveSpectrum.zeroLocus (PolynomialGrade A n)
        (I : Set (Polys A n)))ᶜ =
      ⋃ d : {d : ℕ // 0 < d}, {p : PrimeSpectrum A |
        Subsingleton (quotientGrade I d.val ⊗[A] p.asIdeal.ResidueField)} := by
    ext p
    refine (affine_pointCriterion A n I p).trans ?_
    exact ⟨fun ⟨d, hd, h⟩ => Set.mem_iUnion.mpr ⟨⟨d, hd⟩, h⟩,
      fun h => let ⟨d, hd⟩ := Set.mem_iUnion.mp h; ⟨d.val, d.property, hd⟩⟩
  rw [h]
  apply isOpen_iUnion
  intro d
  let _ := finite_quotientGrade I d.val
  exact SchemeFoundations.FiniteModuleFiberVanishing.isOpen_zeroFiber

theorem pointCriterion_conditional : PointCriterionStatement.{u} := by
  intro A n e I p
  rw [← Over.w e.hom]
  change p ∉ ((affineProj A n).hom : _ → _) ∘ (e.hom.left : _ → _) '' _ ↔ _
  have hSurj : Function.Surjective (e.hom.left :
      (projectiveSpace (Spec A) n).left → (affineProj A n).left) :=
    e.hom.left.homeomorph.surjective
  rw [Set.image_comp]
  let Z : Set (affineProj A n).left := ProjectiveSpectrum.zeroLocus (PolynomialGrade A n)
    (I : Set (Polys A n))
  have hZ : (e.hom.left : _ → _) '' (e.hom.left : _ → _) ⁻¹' Z = Z :=
    Set.image_preimage_eq Z hSurj
  change ((p : Spec A) ∉ (affineProj A n).hom '' (e.hom.left '' e.hom.left ⁻¹' Z)) ↔ _
  rw [hZ]
  exact affine_pointCriterion A n I p

theorem isClosedMap_conditional
    (specialization : Specs.SchemeFoundations.RelativeProjectiveSpace.ProjectiveSpecializationStatement.{u}) :
    ClosedMapStatement.{u} := by
  intro A n
  obtain ⟨e⟩ := specialization A n
  rw [← Over.w e.hom]
  exact (affine_isClosedMap A n).comp e.hom.left.homeomorph.isClosedMap

end

end SchemeFoundations.ProjectiveClosedImage

universe v8_closure_074eeba19882a2aa_u0
theorem _root_.«SchemeFoundations».«ProjectiveClosedImage».«isClosedMap» : _root_.«Specs».«SchemeFoundations».«ProjectiveClosedImage».«ClosedMapStatement».{v8_closure_074eeba19882a2aa_u0} :=
  @_root_.«SchemeFoundations».«ProjectiveClosedImage».«isClosedMap_conditional».{v8_closure_074eeba19882a2aa_u0} (@_root_.«SchemeFoundations».«RelativeProjectiveSpace».«projectiveSpecialization».{v8_closure_074eeba19882a2aa_u0})
theorem _root_.«SchemeFoundations».«ProjectiveClosedImage».«pointCriterion» : _root_.«Specs».«SchemeFoundations».«ProjectiveClosedImage».«PointCriterionStatement».{v8_closure_074eeba19882a2aa_u0} :=
  @_root_.«SchemeFoundations».«ProjectiveClosedImage».«pointCriterion_conditional».{v8_closure_074eeba19882a2aa_u0}
