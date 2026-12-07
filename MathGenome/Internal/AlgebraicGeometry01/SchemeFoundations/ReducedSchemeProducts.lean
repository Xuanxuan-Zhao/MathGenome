import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ReducedSchemeProducts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalSchemeEquivalence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReducedAffineProducts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiberProductRestrictions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCompactMorphisms
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.RingTheory.FiniteStability
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open IsLocalRing (closedPoint)
open scoped TensorProduct

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace SchemeFoundations.ReducedSchemeProducts

open Specs.SchemeFoundations.ReducedSchemeProducts
open Specs.SchemeFoundations.ClassicalPrevarieties
open Specs.SchemeFoundations.ClassicalComparisonMorphisms
open Specs.SchemeFoundations.FiniteTypeMorphisms
open Specs.SchemeFoundations.FiniteTypeClosedPoints

open private fromSpec_over affineObject specScalar keepsClosedPoints
  closedMap_openImmersion closedMap_range affineComparisonIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalComparisonMorphisms

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

private abbrev chartScalar (X : ReducedFiniteType k) (U : X.obj.left.Opens) :=
  chartScalarMap X.obj.hom U

private theorem chartFiniteType (X : ReducedFiniteType k) {U : X.obj.left.Opens}
    (hU : IsAffineOpen U) :
    letI := (chartScalar X U).hom.toAlgebra
    Algebra.FiniteType k Γ(X.obj.left, U) := by
  letI := (chartScalar X U).hom.toAlgebra
  exact RingHom.finiteType_algebraMap.mp
    (FiniteTypeClosedPoints.chart_scalar_finite_type k _ _ X.property.2.1 U hU)

private abbrev productOpen (X Y : ReducedFiniteType k) (U : X.obj.left.Opens)
    (V : Y.obj.left.Opens) : (productScheme X Y).Opens :=
  pullback.fst X.obj.hom Y.obj.hom ⁻¹ᵁ U ⊓ pullback.snd X.obj.hom Y.obj.hom ⁻¹ᵁ V

open Specs.SchemeFoundations.AffineFiberProducts in
private theorem tensorChart (X Y : ReducedFiniteType k) {U : X.obj.left.Opens}
    {V : Y.obj.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    ∃ e : tensorSpectrum (chartScalar X U) (chartScalar Y V) ≅ (productOpen X Y U V).toScheme,
      e.hom ≫ (productOpen X Y U V).ι ≫ pullback.fst X.obj.hom Y.obj.hom =
        fst (chartScalar X U) (chartScalar Y V) ≫ hU.fromSpec ∧
      e.hom ≫ (productOpen X Y U V).ι ≫ pullback.snd X.obj.hom Y.obj.hom =
        snd (chartScalar X U) (chartScalar Y V) ≫ hV.fromSpec := by
  let W := productOpen X Y U V
  obtain ⟨e, he, _⟩ := FiberProductRestrictions.open_fiber_product
    X.obj.hom Y.obj.hom U V
  let a := U.ι ≫ X.obj.hom
  let b := V.ι ≫ Y.obj.hom
  let f := chartScalar X U
  let g := chartScalar Y V
  have hfa : a = hU.isoSpec.hom ≫ Spec.map f := by
    rw [← cancel_epi hU.isoSpec.inv, Iso.inv_hom_id_assoc]
    exact (Category.assoc ..).symm.trans (fromSpec_over X U hU)
  have hgb : b = hV.isoSpec.hom ≫ Spec.map g := by
    rw [← cancel_epi hV.isoSpec.inv, Iso.inv_hom_id_assoc]
    exact (Category.assoc ..).symm.trans (fromSpec_over Y V hV)
  let p := e.hom ≫ pullback.fst a b ≫ hU.isoSpec.hom
  let q := e.hom ≫ pullback.snd a b ≫ hV.isoSpec.hom
  have hW : IsPullback p q (Spec.map f) (Spec.map g) :=
    (IsPullback.of_hasPullback a b).of_iso e.symm hU.isoSpec hV.isoSpec (Iso.refl _)
      (by simp [p]) (by simp [q]) (by simpa using hfa) (by simpa using hgb)
  let H := AffineFiberProducts.affine_fiber_product f g
  let t := H.isoIsPullback _ _ hW
  refine ⟨t, ?_, ?_⟩
  · have hp : p ≫ hU.fromSpec = W.ι ≫ pullback.fst X.obj.hom Y.obj.hom := by
      change (e.hom ≫ pullback.fst a b ≫ hU.isoSpec.hom) ≫ hU.isoSpec.inv ≫ U.ι = _
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      exact he.1
    rw [← hp, ← Category.assoc, H.isoIsPullback_hom_fst _ _ hW]
  · have hq : q ≫ hV.fromSpec = W.ι ≫ pullback.snd X.obj.hom Y.obj.hom := by
      change (e.hom ≫ pullback.snd a b ≫ hV.isoSpec.hom) ≫ hV.isoSpec.inv ≫ V.ι = _
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
      exact he.2
    rw [← hq, ← Category.assoc, H.isoIsPullback_hom_snd _ _ hW]

private theorem productOpenReduced (X Y : ReducedFiniteType k) {U : X.obj.left.Opens}
    {V : Y.obj.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsReduced (productOpen X Y U V).toScheme := by
  let A := Γ(X.obj.left, U)
  let B := Γ(Y.obj.left, V)
  letI : Algebra k A := (chartScalar X U).hom.toAlgebra
  letI : Algebra k B := (chartScalar Y V).hom.toAlgebra
  letI : Algebra.FiniteType k A := chartFiniteType X hU
  letI : Algebra.FiniteType k B := chartFiniteType Y hV
  letI : _root_.IsReduced A := X.property.1.component_reduced U
  letI : _root_.IsReduced B := Y.property.1.component_reduced V
  letI : _root_.IsReduced (A ⊗[k] B) :=
    (ReducedAffineProducts.tensor_reduced k A B).2.1
  obtain ⟨e, -⟩ := tensorChart X Y hU hV
  letI : IsReduced (Specs.SchemeFoundations.AffineFiberProducts.tensorSpectrum
      (chartScalar X U) (chartScalar Y V)) :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of (A ⊗[k] B))))
  exact isReduced_of_isOpenImmersion e.inv

theorem scheme_product_reduced_finite : SchemeProductReducedFinite.{u} := by
  intro k _ _ X Y
  let f := X.obj.hom
  let g := Y.obj.hom
  let pb := IsPullback.of_hasPullback f g
  refine ⟨?_, ?_, ?_⟩
  · apply +allowSynthFailures @isReduced_of_isReduced_stalk
    intro x
    obtain ⟨U, hU, hxU, _⟩ :=
      exists_isAffineOpen_mem_and_subset (U := ⊤) (x := pullback.fst f g x) (by simp)
    obtain ⟨V, hV, hxV, _⟩ :=
      exists_isAffineOpen_mem_and_subset (U := ⊤) (x := pullback.snd f g x) (by simp)
    let W := productOpen X Y U V
    let y : W := ⟨x, hxU, hxV⟩
    letI : IsReduced W.toScheme := productOpenReduced X Y hU hV
    let i : W.toScheme ⟶ productScheme X Y := W.ι
    letI : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion W.ι)
    let e := asIso (i.stalkMap y)
    have : _root_.IsReduced ((productScheme X Y).presheaf.stalk (i y)) :=
      isReduced_of_injective e.commRingCatIsoToRingEquiv
        e.commRingCatIsoToRingEquiv.injective
    exact this
  · exact locallyOfFiniteType_comp _ _
      (locallyOfFiniteType_baseChange pb.flip Y.property.2.1) X.property.2.1
  · exact QuasiCompactMorphisms.quasiCompact_comp _ _
      (QuasiCompactMorphisms.quasiCompact_baseChange g f _ _ pb.flip Y.property.2.2) X.property.2.2

private def overSectionEquiv (X : ReducedFiniteType k) :
    (fieldObject k ⟶ X.obj) ≃ {p : Spec (CommRingCat.of k) ⟶ X.obj.left //
      p ≫ X.obj.hom = 𝟙 _} where
  toFun p := ⟨p.left, Over.w p⟩
  invFun p := Over.homMk p.val p.property
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := rfl

private def sectionPointEquiv (X : ReducedFiniteType k) :
    (fieldObject k ⟶ X.obj) ≃ closedPoints X.obj.left :=
  letI : LocallyOfFiniteType X.obj.hom := X.property.2.1
  (overSectionEquiv X).trans (pointEquivClosedPoint X.obj.hom)

theorem closed_points_as_sections : ClosedPointsAsSections.{u} := by
  intro k _ _ X
  exact ⟨sectionPointEquiv X, fun _ => rfl⟩

private def overProductEquiv (X Y : ReducedFiniteType k) (h) (T : Over (Spec (CommRingCat.of k))) :
    (T ⟶ (productObject X Y h).obj) ≃ (T ⟶ X.obj) × (T ⟶ Y.obj) where
  toFun f := (f ≫ (productFst X Y h).hom, f ≫ (productSnd X Y h).hom)
  invFun p := Over.homMk (pullback.lift p.1.left p.2.left ((Over.w p.1).trans (Over.w p.2).symm))
    (by simp [productObject, productScalar])
  left_inv f := by
    ext
    apply pullback.hom_ext <;> simp [productFst, productSnd, Over.homMk]
  right_inv p := by
    apply Prod.ext <;> ext <;> simp [productFst, productSnd, Over.homMk]

private def schemeProductLimit (X Y : ReducedFiniteType k) (h) :
    IsLimit (BinaryFan.mk (P := productObject X Y h) (productFst X Y h) (productSnd X Y h)) :=
  BinaryFan.isLimitMk (fun s => ObjectProperty.homMk
    ((overProductEquiv X Y h s.pt.obj).symm (s.fst.hom, s.snd.hom)))
    (fun s => ObjectProperty.hom_ext _ (congrArg Prod.fst
      ((overProductEquiv X Y h s.pt.obj).apply_symm_apply (s.fst.hom, s.snd.hom))))
    (fun s => ObjectProperty.hom_ext _ (congrArg Prod.snd
      ((overProductEquiv X Y h s.pt.obj).apply_symm_apply (s.fst.hom, s.snd.hom))))
    (fun s m h₁ h₂ => ObjectProperty.hom_ext _ (by
      apply (overProductEquiv X Y h s.pt.obj).injective
      let e := overProductEquiv X Y h s.pt.obj
      change e m.hom = e (e.symm (s.fst.hom, s.snd.hom))
      rw [e.apply_symm_apply]
      exact Prod.ext (congrArg InducedCategory.Hom.hom h₁)
        (congrArg InducedCategory.Hom.hom h₂)))

private def closedProductEquiv (X Y : ReducedFiniteType k)
    (h : IsReduced (productScheme X Y) ∧ isOfFiniteTypeValue (productScalar X Y)) :
    closedPoints (productScheme X Y) ≃ closedPoints X.obj.left × closedPoints Y.obj.left :=
  ((sectionPointEquiv (productObject X Y h)).symm.trans
    (overProductEquiv X Y h (fieldObject k))).trans
    (Equiv.prodCongr (sectionPointEquiv X) (sectionPointEquiv Y))

private theorem closedProductEquiv_fst (X Y : ReducedFiniteType k) (h)
    (z : closedPoints (productScheme X Y)) :
    (closedProductEquiv X Y h z).1.val = pullback.fst X.obj.hom Y.obj.hom z.val := by
  obtain ⟨a, rfl⟩ := (sectionPointEquiv (productObject X Y h)).surjective z
  let e := sectionPointEquiv (productObject X Y h)
  change ((sectionPointEquiv X) (e.symm (e a) ≫ (productFst X Y h).hom)).val = _
  rw [e.symm_apply_apply]
  rfl

private theorem closedProductEquiv_snd (X Y : ReducedFiniteType k) (h)
    (z : closedPoints (productScheme X Y)) :
    (closedProductEquiv X Y h z).2.val = pullback.snd X.obj.hom Y.obj.hom z.val := by
  obtain ⟨a, rfl⟩ := (sectionPointEquiv (productObject X Y h)).surjective z
  let e := sectionPointEquiv (productObject X Y h)
  change ((sectionPointEquiv Y) (e.symm (e a) ≫ (productSnd X Y h).hom)).val = _
  rw [e.symm_apply_apply]
  rfl

section AffineModels

open Specs.SchemeFoundations.ClassicalAffineSets
open Specs.SchemeFoundations.AffineClosedPointComparison
open MvPolynomial

private theorem finiteAffineCover (X : ReducedFiniteType k) :
    ∃ (n : ℕ) (U : Fin n → X.obj.left.affineOpens), ∀ x : X.obj.left, ∃ i, x ∈ (U i).1 := by
  classical
  letI : QuasiCompact X.obj.hom := X.property.2.2
  letI : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  obtain ⟨I, hI, hcover⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (show IsCompact ((⊤ : X.obj.left.Opens) : Set X.obj.left) from isCompact_univ)
  letI : Fintype I := hI.fintype
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => (e.symm i).val, fun x => ?_⟩
  have hx : x ∈ (⊤ : X.obj.left.Opens) := trivial
  rw [hcover, Opens.mem_iSup] at hx
  obtain ⟨U, hU⟩ := hx
  obtain ⟨hi, hx⟩ := Opens.mem_iSup.mp hU
  exact ⟨e ⟨U, hi⟩, by simpa only [e.symm_apply_apply] using hx⟩

private theorem affineModelIso {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [_root_.IsReduced A] {n : ℕ}
    (π : MvPolynomial (Fin n) k →ₐ[k] A) (hπ : Function.Surjective π) :
    ∃ e : affineModel (presentedSet π) ≅ closedSpace (affineObject (k := k) A),
      ∀ x : (presentedSet π).Points, (e.hom.base x).val = spectrumPoint π hπ x := by
  obtain ⟨⟨e, he⟩, -⟩ := AffineClosedPointComparison.closed_point_topology π hπ
  obtain ⟨s, hs⟩ := AffineClosedPointComparison.section_comparison π hπ
  exact ⟨affineComparisonIso π hπ e he s hs, he⟩

private theorem tensorPresentation {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [_root_.IsReduced A] [_root_.IsReduced B]
    {m n : ℕ} (π : MvPolynomial (Fin m) k →ₐ[k] A) (ρ : MvPolynomial (Fin n) k →ₐ[k] B)
    (hπ : Function.Surjective π) (hρ : Function.Surjective ρ) :
    ∃ (τ : MvPolynomial (Fin (m + n)) k →ₐ[k] A ⊗[k] B) (_ : Function.Surjective τ),
      presentedSet τ =
        Specs.SchemeFoundations.ReducedAffineProducts.affineProduct (presentedSet π) (presentedSet ρ) ∧
      (∀ p, τ (rename (Fin.castAdd n) p) = Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := B) (π p)) ∧
      (∀ q, τ (rename (Fin.natAdd m) q) = Algebra.TensorProduct.includeRight (ρ q)) := by
  let I := RingHom.ker π
  let J := RingHom.ker ρ
  let L := Specs.SchemeFoundations.ReducedAffineProducts.joinedIdeal I J
  obtain ⟨_, _, _, e, he⟩ := ReducedAffineProducts.product_presentation π ρ hπ hρ
  let τ : MvPolynomial (Fin (m + n)) k →ₐ[k] A ⊗[k] B :=
    e.toAlgHom.comp (Ideal.Quotient.mkₐ k L)
  have hker : RingHom.ker τ.toRingHom = L := by
    ext p
    change e (Ideal.Quotient.mk L p) = 0 ↔ p ∈ L
    constructor
    · intro hp
      exact Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (hp.trans (map_zero e).symm))
    · intro hp
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  have hI : vanishingIdeal k (presentedSet π).carrier = I :=
    (vanishingIdeal_zeroLocus_eq_radical I).trans
      ((RingHom.ker_isRadical_iff_reduced_of_surjective hπ).mpr inferInstance).radical
  have hJ : vanishingIdeal k (presentedSet ρ).carrier = J :=
    (vanishingIdeal_zeroLocus_eq_radical J).trans
      ((RingHom.ker_isRadical_iff_reduced_of_surjective hρ).mpr inferInstance).radical
  refine ⟨τ, e.surjective.comp (Ideal.Quotient.mkₐ_surjective k L), ?_, ?_, ?_⟩
  · change AlgebraicSet.ofIdeal (RingHom.ker τ.toRingHom) =
      AlgebraicSet.ofIdeal (Specs.SchemeFoundations.ReducedAffineProducts.joinedIdeal _ _)
    rw [hker, hI, hJ]
  · intro p
    change e (Ideal.Quotient.mk L (rename (Fin.castAdd n) p)) = π p ⊗ₜ[k] 1
    dsimp only [L, I, J]
    simpa only [map_one, mul_one] using he p 1
  · intro q
    change e (Ideal.Quotient.mk L (rename (Fin.natAdd m) q)) = 1 ⊗ₜ[k] ρ q
    dsimp only [L, I, J]
    simpa only [map_one, one_mul] using he 1 q

private theorem spectrumPoint_left {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] {m n : ℕ} {π : MvPolynomial (Fin m) k →ₐ[k] A}
    {τ : MvPolynomial (Fin (m + n)) k →ₐ[k] A ⊗[k] B}
    (hπ : Function.Surjective π) (hτ : Function.Surjective τ)
    (hLeft : ∀ p, τ (rename (Fin.castAdd n) p) = Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := B) (π p))
    (z : (presentedSet τ).Points) (x : (presentedSet π).Points)
    (hx : x.val = z.val ∘ Fin.castAdd n) :
    PrimeSpectrum.comap (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A) (B := B)) (spectrumPoint τ hτ z) =
      spectrumPoint π hπ x := by
  apply PrimeSpectrum.ext
  ext a
  obtain ⟨p, rfl⟩ := hπ a
  change pointEvaluation τ hτ z (Algebra.TensorProduct.includeLeft (R := k) (S := k) (B := B) (π p)) = 0 ↔
    pointEvaluation π hπ x (π p) = 0
  have ht (r) : pointEvaluation τ hτ z (τ r) = aeval z.val r :=
    AlgHom.liftOfSurjective_apply τ hτ _ _ r
  have hp : pointEvaluation π hπ x (π p) = aeval x.val p :=
    AlgHom.liftOfSurjective_apply π hπ _ _ p
  rw [← hLeft, ht, hp, aeval_rename, hx]

private theorem spectrumPoint_right {A B : Type u} [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] {m n : ℕ} {ρ : MvPolynomial (Fin n) k →ₐ[k] B}
    {τ : MvPolynomial (Fin (m + n)) k →ₐ[k] A ⊗[k] B}
    (hρ : Function.Surjective ρ) (hτ : Function.Surjective τ)
    (hRight : ∀ q, τ (rename (Fin.natAdd m) q) = Algebra.TensorProduct.includeRight (ρ q))
    (z : (presentedSet τ).Points) (y : (presentedSet ρ).Points)
    (hy : y.val = z.val ∘ Fin.natAdd m) :
    PrimeSpectrum.comap (Algebra.TensorProduct.includeRight (R := k) (A := A)).toRingHom
      (spectrumPoint τ hτ z) = spectrumPoint ρ hρ y := by
  apply PrimeSpectrum.ext
  ext a
  obtain ⟨q, rfl⟩ := hρ a
  change pointEvaluation τ hτ z (Algebra.TensorProduct.includeRight (ρ q)) = 0 ↔
    pointEvaluation ρ hρ y (ρ q) = 0
  have ht (r) : pointEvaluation τ hτ z (τ r) = aeval z.val r :=
    AlgHom.liftOfSurjective_apply τ hτ _ _ r
  have hq : pointEvaluation ρ hρ y (ρ q) = aeval y.val q :=
    AlgHom.liftOfSurjective_apply ρ hρ _ _ q
  rw [← hRight, ht, hq, aeval_rename, hy]

private abbrev closedArrow {X Y : ReducedFiniteType k} (f : X ⟶ Y) :=
  closedSchemeMap f (keepsClosedPoints f)

private theorem closedArrow_open {X Y : ReducedFiniteType k} (f : X ⟶ Y)
    [IsOpenImmersion f.hom.left] : PresheafedSpace.IsOpenImmersion (closedArrow f) :=
  closedMap_openImmersion f (keepsClosedPoints f)

private theorem closedChartRange {X Y : ReducedFiniteType k} {S : PresheafedSpace (CommAlgCat k)}
    (f : X ⟶ Y) [IsOpenImmersion f.hom.left] (e : S ≅ closedSpace X) :
    Set.range (e.hom ≫ closedArrow f).base = Subtype.val ⁻¹' Set.range f.hom.left := by
  let e' := (PresheafedSpace.forget (CommAlgCat k)).mapIso e
  have h : Function.Surjective e.hom.base := (TopCat.homeoOfIso e').surjective
  change Set.range ((closedBase f (keepsClosedPoints f)) ∘ e.hom.base) = _
  rw [Function.Surjective.range_comp h]
  exact closedMap_range f (keepsClosedPoints f)

private theorem castAffinePoint {m : ℕ} {Z W : AlgebraicSet k m} (e : Z = W) (z : W.Points) :
    ((eqToIso (congrArg affineModel e.symm)).hom.base z).val = z.val := by
  subst W
  rfl

private structure ChartPresentation (X : ReducedFiniteType k) (U : X.obj.left.Opens) where
  dimension : ℕ
  map :
    letI := (chartScalar X U).hom.toAlgebra
    MvPolynomial (Fin dimension) k →ₐ[k] Γ(X.obj.left, U)
  surjective :
    letI := (chartScalar X U).hom.toAlgebra
    Function.Surjective map

private def chooseChartPresentation (X : ReducedFiniteType k) (U : X.obj.left.affineOpens) :
    ChartPresentation X U.1 := by
  letI := (chartScalar X U.1).hom.toAlgebra
  letI := chartFiniteType X U.2
  have h : Nonempty (ChartPresentation X U.1) := by
    obtain ⟨m, π, hπ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := k)
      (S := Γ(X.obj.left, U.1))).mp inferInstance
    exact ⟨⟨m, π, hπ⟩⟩
  exact Classical.choice h

private abbrev chartSet {X : ReducedFiniteType k} {U : X.obj.left.Opens}
    (P : ChartPresentation X U) : AlgebraicSet k P.dimension :=
  letI := (chartScalar X U).hom.toAlgebra
  presentedSet P.map

private abbrev chartObject (X : ReducedFiniteType k) (U : X.obj.left.affineOpens) :
    ReducedFiniteType k :=
  letI := (chartScalar X U.1).hom.toAlgebra
  letI := chartFiniteType X U.2
  letI := X.property.1.component_reduced U.1
  affineObject (k := k) Γ(X.obj.left, U.1)

private def chartArrow (X : ReducedFiniteType k) (U : X.obj.left.affineOpens) :
    chartObject X U ⟶ X :=
  ObjectProperty.homMk (Over.homMk U.2.fromSpec (fromSpec_over X U.1 U.2))

private instance (X : ReducedFiniteType k) (U : X.obj.left.affineOpens) :
    IsOpenImmersion (chartArrow X U).hom.left :=
  inferInstanceAs (IsOpenImmersion U.2.fromSpec)

private theorem chartIsoExists (X : ReducedFiniteType k) (U : X.obj.left.affineOpens)
    (P : ChartPresentation X U.1) :
    ∃ e : affineModel (chartSet P) ≅ closedSpace (chartObject X U),
      ∀ x : (chartSet P).Points,
        letI := (chartScalar X U.1).hom.toAlgebra
        (e.hom.base x).val = spectrumPoint P.map P.surjective x := by
  letI := (chartScalar X U.1).hom.toAlgebra
  letI := chartFiniteType X U.2
  letI := X.property.1.component_reduced U.1
  exact affineModelIso P.map P.surjective

private def chartIso (X : ReducedFiniteType k) (U : X.obj.left.affineOpens)
    (P : ChartPresentation X U.1) :
    affineModel (chartSet P) ≅ closedSpace (chartObject X U) :=
  (chartIsoExists X U P).choose

private abbrev closedChart (X : ReducedFiniteType k) (U : X.obj.left.affineOpens)
    (P : ChartPresentation X U.1) : affineModel (chartSet P) ⟶ closedSpace X :=
  (chartIso X U P).hom ≫ closedArrow (chartArrow X U)

private theorem closedChart_open (X : ReducedFiniteType k) (U : X.obj.left.affineOpens)
    (P : ChartPresentation X U.1) : PresheafedSpace.IsOpenImmersion (closedChart X U P) := by
  letI := closedArrow_open (chartArrow X U)
  dsimp only [closedChart]
  infer_instance

private theorem closedChart_range (X : ReducedFiniteType k) (U : X.obj.left.affineOpens)
    (P : ChartPresentation X U.1) :
    Set.range (closedChart X U P).base = Subtype.val ⁻¹' (U.1 : Set X.obj.left) :=
  (closedChartRange (chartArrow X U) (chartIso X U P)).trans
    (congrArg (fun S => Subtype.val ⁻¹' S) U.2.range_fromSpec)

open Specs.SchemeFoundations.AffineFiberProducts in
private theorem closedChartPair (X Y : ReducedFiniteType k) (h)
    (U : X.obj.left.affineOpens) (V : Y.obj.left.affineOpens)
    (P : ChartPresentation X U.1) (Q : ChartPresentation Y V.1) :
    let D := Specs.SchemeFoundations.ReducedAffineProducts.affineProduct (chartSet P) (chartSet Q)
    ∃ b : affineModel D ⟶ closedSpace (productObject X Y h),
      PresheafedSpace.IsOpenImmersion b ∧
      Set.range b.base = Subtype.val ⁻¹' (productOpen X Y U.1 V.1 : Set (productScheme X Y)) ∧
      (∀ (z : D.Points) (x : (chartSet P).Points), x.val = z.val ∘ Fin.castAdd Q.dimension →
        pullback.fst X.obj.hom Y.obj.hom (b.base z).val = ((closedChart X U P).base x).val) ∧
      (∀ (z : D.Points) (y : (chartSet Q).Points), y.val = z.val ∘ Fin.natAdd P.dimension →
        pullback.snd X.obj.hom Y.obj.hom (b.base z).val = ((closedChart Y V Q).base y).val) := by
  let A := Γ(X.obj.left, U.1)
  let B := Γ(Y.obj.left, V.1)
  let f := chartScalar X U.1
  let g := chartScalar Y V.1
  letI : Algebra k A := f.hom.toAlgebra
  letI : Algebra k B := g.hom.toAlgebra
  letI : _root_.IsReduced A := X.property.1.component_reduced U.1
  letI : _root_.IsReduced B := Y.property.1.component_reduced V.1
  letI : Algebra.FiniteType k A := chartFiniteType X U.2
  letI : Algebra.FiniteType k B := chartFiniteType Y V.2
  let T := A ⊗[k] B
  letI : _root_.IsReduced T := (ReducedAffineProducts.tensor_reduced k A B).2.1
  letI : Algebra.FiniteType k T := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k A) (inferInstance : Algebra.FiniteType A T)
  let W := productOpen X Y U.1 V.1
  obtain ⟨e, he₁, he₂⟩ := tensorChart X Y U.2 V.2
  have hw : (e.hom ≫ W.ι) ≫ productScalar X Y = specScalar (k := k) T := by
    calc
      _ = (e.hom ≫ W.ι ≫ pullback.fst X.obj.hom Y.obj.hom) ≫ X.obj.hom := by
        simp only [productScalar, Category.assoc]
      _ = _ := by
        rw [he₁, Category.assoc, fromSpec_over X U.1 U.2]
        change Spec.map _ ≫ Spec.map _ = _
        rw [← Spec.map_comp]
        rfl
  let w : affineObject (k := k) T ⟶ productObject X Y h :=
    ObjectProperty.homMk (Over.homMk (e.hom ≫ W.ι) hw)
  letI : IsOpenImmersion w.hom.left := inferInstanceAs (IsOpenImmersion (e.hom ≫ W.ι))
  obtain ⟨τ, hτ, ht, hL, hR⟩ := tensorPresentation P.map Q.map P.surjective Q.surjective
  obtain ⟨σ, hσ⟩ := affineModelIso τ hτ
  let d := eqToIso (congrArg affineModel ht.symm)
  let b := (d ≪≫ σ).hom ≫ closedArrow w
  letI := closedArrow_open w
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · dsimp only [b]
    infer_instance
  · refine (closedChartRange w (d ≪≫ σ)).trans ?_
    congr 1
    change Set.range (W.ι ∘ e.hom) = (W : Set (productScheme X Y))
    have hsurj : Function.Surjective e.hom := e.hom.homeomorph.surjective
    exact (hsurj.range_comp _).trans Subtype.range_coe
  · intro z x hx
    let z' := d.hom.base z
    have hz' : z'.val = z.val := castAffinePoint ht z
    change (e.hom ≫ W.ι ≫ pullback.fst X.obj.hom Y.obj.hom) (σ.hom.base z').val =
      U.2.fromSpec ((chartIso X U P).hom.base x).val
    have hxSpec : ((chartIso X U P).hom.base x).val = spectrumPoint P.map P.surjective x :=
      (chartIsoExists X U P).choose_spec x
    rw [he₁, hσ z', hxSpec]
    change U.2.fromSpec (PrimeSpectrum.comap
      (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A) (B := B))
      (spectrumPoint τ hτ z')) = _
    rw [spectrumPoint_left P.surjective hτ hL z' x (by rw [hz']; exact hx)]
  · intro z y hy
    let z' := d.hom.base z
    have hz' : z'.val = z.val := castAffinePoint ht z
    change (e.hom ≫ W.ι ≫ pullback.snd X.obj.hom Y.obj.hom) (σ.hom.base z').val =
      V.2.fromSpec ((chartIso Y V Q).hom.base y).val
    have hySpec : ((chartIso Y V Q).hom.base y).val = spectrumPoint Q.map Q.surjective y :=
      (chartIsoExists Y V Q).choose_spec y
    rw [he₂, hσ z', hySpec]
    change V.2.fromSpec (PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight (R := k) (A := A)).toRingHom
      (spectrumPoint τ hτ z')) = _
    rw [spectrumPoint_right Q.surjective hτ hR z' y (by rw [hz']; exact hy)]

end AffineModels

private def presheafHomeo {A B : PresheafedSpace (CommAlgCat.{u} k)} (e : A ≅ B) :
    A.carrier ≃ₜ B.carrier :=
  TopCat.homeoOfIso ((PresheafedSpace.forget (CommAlgCat k)).mapIso e)

private theorem range_postIso {A B C : PresheafedSpace (CommAlgCat.{u} k)} (f : A ⟶ B)
    (e : C ≅ B) (x : C.carrier) :
    x ∈ Set.range (f ≫ e.inv).base ↔ e.hom.base x ∈ Set.range f.base := by
  change (∃ a, (presheafHomeo e).symm (f.base a) = x) ↔ ∃ a, f.base a = presheafHomeo e x
  simp_rw [Homeomorph.symm_apply_eq]

private def transportChart {P : Prevariety k} {X : ReducedFiniteType k}
    (α : P.space.toPresheafedSpace ≅ closedSpace X)
    (U : X.obj.left.affineOpens) (D : ChartPresentation X U.1) : AffineChart P.space where
  dimension := D.dimension
  algebraicSet := chartSet D
  embedding := closedChart X U D ≫ α.inv
  isOpenImmersion := by
    letI := closedChart_open X U D
    infer_instance

private theorem transportChart_range {P : Prevariety k} {X : ReducedFiniteType k}
    (α : P.space.toPresheafedSpace ≅ closedSpace X)
    (U : X.obj.left.affineOpens) (D : ChartPresentation X U.1) :
    Set.range ((transportChart α U D).embedding ≫ α.hom).base =
      Subtype.val ⁻¹' (U.1 : Set X.obj.left) := by
  change Set.range ((closedChart X U D ≫ α.inv) ≫ α.hom).base = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, closedChart_range]

private theorem transportChart_mem {P : Prevariety k} {X : ReducedFiniteType k}
    (α : P.space.toPresheafedSpace ≅ closedSpace X)
    (U : X.obj.left.affineOpens) (D : ChartPresentation X U.1) (x : P.space) :
    x ∈ Set.range (transportChart α U D).embedding.base ↔ (α.hom.base x).val ∈ U.1 := by
  change x ∈ Set.range (closedChart X U D ≫ α.inv).base ↔ _
  rw [range_postIso, closedChart_range]
  rfl

private theorem comparisonAtlas (X Y : ReducedFiniteType k) (h)
    {P Q R : Prevariety k}
    (α : P.space.toPresheafedSpace ≅ closedSpace X)
    (β : Q.space.toPresheafedSpace ≅ closedSpace Y)
    (γ : R.space.toPresheafedSpace ≅ closedSpace (productObject X Y h))
    (p : R ⟶ P) (q : R ⟶ Q)
    (hp : ∀ z : R.space,
      (α.hom.base (p.val z)).val = pullback.fst X.obj.hom Y.obj.hom (γ.hom.base z).val)
    (hq : ∀ z : R.space,
      (β.hom.base (q.val z)).val = pullback.snd X.obj.hom Y.obj.hom (γ.hom.base z).val) :
    ∃ A : ProductAtlas p q,
      (∀ i, ∃ U : X.obj.left.Opens, IsAffineOpen U ∧
        Set.range ((A.leftChart i).embedding ≫ α.hom).base =
          (Subtype.val ⁻¹' (U : Set X.obj.left))) ∧
      (∀ j, ∃ V : Y.obj.left.Opens, IsAffineOpen V ∧
        Set.range ((A.rightChart j).embedding ≫ β.hom).base =
          (Subtype.val ⁻¹' (V : Set Y.obj.left))) := by
  obtain ⟨m, U, hU⟩ := finiteAffineCover X
  obtain ⟨n, V, hV⟩ := finiteAffineCover Y
  let D i := chooseChartPresentation X (U i)
  let F j := chooseChartPresentation Y (V j)
  choose b bOpen bRange bFst bSnd using fun i j => closedChartPair X Y h (U i) (V j) (D i) (F j)
  let A : ProductAtlas p q := {
    leftCount := m
    rightCount := n
    leftChart i := transportChart α (U i) (D i)
    rightChart j := transportChart β (V j) (F j)
    leftCover x := by
      obtain ⟨i, hi⟩ := hU (α.hom.base x).val
      exact ⟨i, (transportChart_mem α (U i) (D i) x).mpr hi⟩
    rightCover y := by
      obtain ⟨j, hj⟩ := hV (β.hom.base y).val
      exact ⟨j, (transportChart_mem β (V j) (F j) y).mpr hj⟩
    embedding i j := b i j ≫ γ.inv
    isOpenImmersion i j := by
      letI := bOpen i j
      infer_instance
    range_eq i j := by
      ext z
      change z ∈ Set.range (b i j ≫ γ.inv).base ↔
        p.val z ∈ Set.range (transportChart α (U i) (D i)).embedding.base ∧
        q.val z ∈ Set.range (transportChart β (V j) (F j)).embedding.base
      rw [range_postIso, bRange, transportChart_mem, transportChart_mem, hp, hq]
      rfl
    leftProjection i j z x hx := by
      apply (presheafHomeo α).injective
      apply Subtype.ext
      change (α.hom.base (p.val ((presheafHomeo γ).symm ((b i j).base z)))).val =
        ((presheafHomeo α) ((presheafHomeo α).symm ((closedChart X (U i) (D i)).base x))).val
      rw [hp, (presheafHomeo α).apply_symm_apply]
      change pullback.fst X.obj.hom Y.obj.hom
        ((presheafHomeo γ) ((presheafHomeo γ).symm ((b i j).base z))).val = _
      rw [(presheafHomeo γ).apply_symm_apply]
      exact bFst i j z x hx
    rightProjection i j z y hy := by
      apply (presheafHomeo β).injective
      apply Subtype.ext
      change (β.hom.base (q.val ((presheafHomeo γ).symm ((b i j).base z)))).val =
        ((presheafHomeo β) ((presheafHomeo β).symm ((closedChart Y (V j) (F j)).base y))).val
      rw [hq, (presheafHomeo β).apply_symm_apply]
      change pullback.snd X.obj.hom Y.obj.hom
        ((presheafHomeo γ) ((presheafHomeo γ).symm ((b i j).base z))).val = _
      rw [(presheafHomeo γ).apply_symm_apply]
      exact bSnd i j z y hy }
  exact ⟨A, fun i => ⟨(U i).1, (U i).2, transportChart_range α (U i) (D i)⟩,
    fun j => ⟨(V j).1, (V j).2, transportChart_range β (V j) (F j)⟩⟩

private theorem comparisonMap_apply {X Y : ReducedFiniteType k} {A : ComparisonModel X}
    {B : ComparisonModel Y} {f : X ⟶ Y} {g : A.prevariety ⟶ B.prevariety}
    (h : IsComparisonMap A B f g) (z : A.prevariety.space) :
    (B.identification.hom.base (g.val z)).val = f.hom.left (A.identification.hom.base z).val := by
  obtain ⟨hf, t, ht, hcomp⟩ := h
  have hb := congrArg (fun f => f.base z) hcomp
  change B.identification.hom.base (t.val.base z) =
    closedBase f hf (A.identification.hom.base z) at hb
  rw [ht] at hb
  exact congrArg Subtype.val hb

theorem scheme_product_comparison : SchemeProductComparison.{u} := by
  intro k _ _ E α hm X Y h
  obtain ⟨A, hA, hB⟩ := comparisonAtlas X Y h (α X) (α Y) (α (productObject X Y h))
    (E.functor.map (productFst X Y h)) (E.functor.map (productSnd X Y h))
    (comparisonMap_apply (hm _)) (comparisonMap_apply (hm _))
  exact ⟨A, hA, hB, ⟨mapIsLimitOfPreservesOfIsLimit E.functor _ _ (schemeProductLimit X Y h)⟩⟩

private theorem comparedPointsBijective (X Y : ReducedFiniteType k) (h)
    {P Q R : Prevariety k}
    (α : P.space.toPresheafedSpace ≅ closedSpace X)
    (β : Q.space.toPresheafedSpace ≅ closedSpace Y)
    (γ : R.space.toPresheafedSpace ≅ closedSpace (productObject X Y h))
    (p : R ⟶ P) (q : R ⟶ Q)
    (hp : ∀ z : R.space,
      (α.hom.base (p.val z)).val = pullback.fst X.obj.hom Y.obj.hom (γ.hom.base z).val)
    (hq : ∀ z : R.space,
      (β.hom.base (q.val z)).val = pullback.snd X.obj.hom Y.obj.hom (γ.hom.base z).val) :
    Function.Bijective (fun z : R.space => (p.val z, q.val z)) := by
  let e := ((presheafHomeo γ).toEquiv.trans (closedProductEquiv X Y h)).trans
    (Equiv.prodCongr (presheafHomeo α).symm.toEquiv (presheafHomeo β).symm.toEquiv)
  have he : (fun z : R.space => (p.val z, q.val z)) = e := by
    funext z
    apply Prod.ext
    · apply (presheafHomeo α).injective
      change (α.hom.base (p.val z)) = (presheafHomeo α)
        ((presheafHomeo α).symm (closedProductEquiv X Y h (γ.hom.base z)).1)
      rw [(presheafHomeo α).apply_symm_apply]
      exact Subtype.ext ((hp z).trans (closedProductEquiv_fst X Y h _).symm)
    · apply (presheafHomeo β).injective
      change (β.hom.base (q.val z)) = (presheafHomeo β)
        ((presheafHomeo β).symm (closedProductEquiv X Y h (γ.hom.base z)).2)
      rw [(presheafHomeo β).apply_symm_apply]
      exact Subtype.ext ((hq z).trans (closedProductEquiv_snd X Y h _).symm)
  exact he.symm ▸ e.bijective

open private schemeModels regularIsoOfPresheafedIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalSchemeEquivalence
open private iso_isLocal from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalPrevarieties

private theorem regularIso_base {P Q : Prevariety k}
    (e : P.space.toPresheafedSpace ≅ Q.space.toPresheafedSpace) :
    (regularIsoOfPresheafedIso e).hom.val = e.hom.base := by
  let t : LocalMorphism P Q := ⟨e.hom, fun x =>
    iso_isLocal (PresheafedSpace.stalkMap.stalkIso e x)⟩
  let h := ClassicalPrevarieties.regular_map_equivalence P Q
  let u := h.choose
  change (u.symm t).val = _
  rw [← h.choose_spec (u.symm t)]
  change (u (u.symm t)).val.base = e.hom.base
  rw [u.apply_symm_apply]

theorem classical_products : ClassicalProducts.{u} := by
  intro k _ _ P Q
  obtain ⟨E, α, hMap, -⟩ := ClassicalSchemeEquivalence.classical_scheme_equivalence k
  obtain ⟨X, ⟨β⟩⟩ := schemeModels k P
  obtain ⟨Y, ⟨γ⟩⟩ := schemeModels k Q
  let h := scheme_product_reduced_finite k X Y
  let Z := productObject X Y h
  let p₀ := E.functor.map (productFst X Y h)
  let q₀ := E.functor.map (productSnd X Y h)
  let e := regularIsoOfPresheafedIso (α X ≪≫ β.symm)
  let f := regularIsoOfPresheafedIso (α Y ≪≫ γ.symm)
  let p := p₀ ≫ e.hom
  let q := q₀ ≫ f.hom
  have hp (z : (E.functor.obj Z).space) :
      (β.hom.base (p.val z)).val = pullback.fst X.obj.hom Y.obj.hom ((α Z).hom.base z).val := by
    change (β.hom.base (e.hom.val (p₀.val z))).val = _
    rw [regularIso_base (α X ≪≫ β.symm)]
    change ((presheafHomeo β) ((presheafHomeo β).symm ((α X).hom.base (p₀.val z)))).val = _
    rw [(presheafHomeo β).apply_symm_apply]
    exact comparisonMap_apply (hMap (productFst X Y h)) z
  have hq (z : (E.functor.obj Z).space) :
      (γ.hom.base (q.val z)).val = pullback.snd X.obj.hom Y.obj.hom ((α Z).hom.base z).val := by
    change (γ.hom.base (f.hom.val (q₀.val z))).val = _
    rw [regularIso_base (α Y ≪≫ γ.symm)]
    change ((presheafHomeo γ) ((presheafHomeo γ).symm ((α Y).hom.base (q₀.val z)))).val = _
    rw [(presheafHomeo γ).apply_symm_apply]
    exact comparisonMap_apply (hMap (productSnd X Y h)) z
  obtain ⟨A, -, -⟩ := comparisonAtlas X Y h β γ (α Z) p q hp hq
  let H := mapIsLimitOfPreservesOfIsLimit E.functor _ _ (schemeProductLimit X Y h)
  let H' := BinaryFan.isLimitCompLeftIso (BinaryFan.mk p₀ q₀) e.hom H
  let H'' := BinaryFan.isLimitCompRightIso (BinaryFan.mk p q₀) f.hom H'
  exact ⟨⟨E.functor.obj Z, p, q, A, H'',
    comparedPointsBijective X Y h β γ (α Z) p q hp hq⟩⟩

/-- The ordinary algebraic product, obtained from scheme representatives over the field. -/
def algebraicProduct (P Q : Prevariety k) : AlgebraicProduct P Q :=
  Classical.choice (classical_products k P Q)

/-- The bijection with pairs of classical points is given by the two projections. -/
def algebraicProductPoints (P Q : Prevariety k) :
    (algebraicProduct P Q).obj.space ≃ P.space × Q.space :=
  Equiv.ofBijective _ (algebraicProduct P Q).points

/-- Any two constructions with the product universal property are canonically
isomorphic with their projections. -/
def productIso {P Q : Prevariety k} (A B : AlgebraicProduct P Q) : A.obj ≅ B.obj :=
  A.isLimit.conePointUniqueUpToIso B.isLimit

theorem productIso_fst {P Q : Prevariety k} (A B : AlgebraicProduct P Q) :
    (productIso A B).hom ≫ B.fst = A.fst :=
  A.isLimit.conePointUniqueUpToIso_hom_comp B.isLimit ⟨WalkingPair.left⟩

theorem productIso_snd {P Q : Prevariety k} (A B : AlgebraicProduct P Q) :
    (productIso A B).hom ≫ B.snd = A.snd :=
  A.isLimit.conePointUniqueUpToIso_hom_comp B.isLimit ⟨WalkingPair.right⟩

theorem productIso_unique {P Q : Prevariety k} (A B : AlgebraicProduct P Q)
    (f : A.obj ⟶ B.obj) (hf : f ≫ B.fst = A.fst) (hg : f ≫ B.snd = A.snd) :
    f = (productIso A B).hom :=
  BinaryFan.IsLimit.hom_ext B.isLimit
    (hf.trans (productIso_fst A B).symm) (hg.trans (productIso_snd A B).symm)

section Gluing

variable {P Q R : Prevariety k} {p : R ⟶ P} {q : R ⟶ Q} (A : ProductAtlas p q)

/-- Each product chart has the algebraic product as its model as a ringed space. -/
def productChart (i : Fin A.leftCount) (j : Fin A.rightCount) : AffineChart R.space :=
  ⟨_, _, A.embedding i j, A.isOpenImmersion i j⟩

theorem productChart_covers (z : R.space) : ∃ i j, z ∈ Set.range (A.embedding i j).base := by
  obtain ⟨i, hi⟩ := A.leftCover (p.val z)
  obtain ⟨j, hj⟩ := A.rightCover (q.val z)
  exact ⟨i, j, (A.range_eq i j).symm ▸ ⟨hi, hj⟩⟩

/-- Openness is precisely chartwise openness in the algebraic Zariski topologies. -/
theorem product_isOpen_iff (S : Set R.space) :
    IsOpen S ↔ ∀ i j, IsOpen ((A.embedding i j).base ⁻¹' S) := by
  constructor
  · intro h i j
    exact h.preimage (A.isOpenImmersion i j).base_open.continuous
  · intro h
    have hS : S = ⋃ i, ⋃ j, (A.embedding i j).base '' ((A.embedding i j).base ⁻¹' S) := by
      ext z
      constructor
      · intro hz
        obtain ⟨i, j, x, rfl⟩ := productChart_covers A z
        exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, x, hz, rfl⟩⟩
      · intro hz
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
        obtain ⟨j, x, hx, rfl⟩ := Set.mem_iUnion.mp hi
        exact hx
    rw [hS]
    exact isOpen_iUnion fun i => isOpen_iUnion fun j =>
      (A.isOpenImmersion i j).base_open.isOpenMap _ (h i j)

/-- The chart gluing uses the restrictions of the same sheaf over the common
open image. Both projections therefore agree on each overlap. -/
theorem productChart_overlap (i i' : Fin A.leftCount) (j j' : Fin A.rightCount) :
    let B := productChart A i j
    let C := productChart A i' j'
    ∃! e : (affineModel B.algebraicSet |>.restrict (Opens.isOpenEmbedding (overlap B C))) ≅
        (affineModel C.algebraicSet |>.restrict (Opens.isOpenEmbedding (overlap C B))),
      e.hom ≫ openChartMap C (overlap C B) = openChartMap B (overlap B C) :=
  ClassicalPrevarieties.overlap_transition R.space _ _

end Gluing

open private localOfRegular eq_of_local_algebra_maps affine_evaluation_isLocal
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalPrevarieties

open Specs.SchemeFoundations.ClassicalAffineSets in
private theorem affine_pointwise_pullback {m n : ℕ} {Z : AlgebraicSet k m} {W : AlgebraicSet k n}
    (f : affineModel Z ⟶ affineModel W) : AffinePointwisePullback f := by
  intro U a x
  have h : f.stalkMap x.val ≫ affineEvaluation x.val = affineEvaluation (f.base x.val) := by
    apply CommAlgCat.hom_ext
    letI := affine_evaluation_isLocal (f.base x.val)
    exact eq_of_local_algebra_maps _ _
  have hg := PresheafedSpace.stalkMap_germ_assoc f U x.val x.property (affineEvaluation x.val)
  rw [h] at hg
  exact (ClassicalPrevarieties.affine_evaluation_germ Z _ x _).symm.trans
    ((ConcreteCategory.congr_hom hg a).symm.trans
      (ClassicalPrevarieties.affine_evaluation_germ W U ⟨f.base x.val, x.property⟩ a))

theorem product_chart_projections : ProductChartProjections.{u} := by
  intro k _ _ P Q R p q A
  let l := localOfRegular p
  let r := localOfRegular q
  refine ⟨l, r, rfl, rfl, fun i j => ?_⟩
  let B := A.leftChart i
  let C := A.rightChart j
  let f := A.embedding i j
  letI := B.isOpenImmersion
  letI := C.isOpenImmersion
  have hL : Set.range (f ≫ l.val).base ⊆ Set.range B.embedding.base := by
    rintro _ ⟨z, rfl⟩
    have hz : f.base z ∈ Set.range f.base := ⟨z, rfl⟩
    exact ((A.range_eq i j ▸ hz) :
      f.base z ∈ p.val ⁻¹' Set.range B.embedding.base ∩ q.val ⁻¹' Set.range C.embedding.base).1
  have hR : Set.range (f ≫ r.val).base ⊆ Set.range C.embedding.base := by
    rintro _ ⟨z, rfl⟩
    have hz : f.base z ∈ Set.range f.base := ⟨z, rfl⟩
    exact ((A.range_eq i j ▸ hz) :
      f.base z ∈ p.val ⁻¹' Set.range B.embedding.base ∩ q.val ⁻¹' Set.range C.embedding.base).2
  let s := PresheafedSpace.IsOpenImmersion.lift B.embedding (f ≫ l.val) hL
  let t := PresheafedSpace.IsOpenImmersion.lift C.embedding (f ≫ r.val) hR
  have hs : s ≫ B.embedding = f ≫ l.val := PresheafedSpace.IsOpenImmersion.lift_fac ..
  have ht : t ≫ C.embedding = f ≫ r.val := PresheafedSpace.IsOpenImmersion.lift_fac ..
  obtain ⟨_, π₁, π₂, _, _, hπ, _, _, _⟩ :=
    ReducedAffineProducts.classical_product B.algebraicSet C.algebraicSet
  refine ⟨s, t, hs, ht, fun z => ?_, affine_pointwise_pullback s, affine_pointwise_pullback t⟩
  have hl : B.embedding.base (s.base z) = p.val (f.base z) :=
    congrArg (fun m => m.base z) hs
  have hr : C.embedding.base (t.base z) = q.val (f.base z) :=
    congrArg (fun m => m.base z) ht
  have h₁ : s.base z = π₁ z := B.isOpenImmersion.base_open.injective
    (hl.trans (A.leftProjection i j z (π₁ z) (hπ z).1))
  have h₂ : t.base z = π₂ z := C.isOpenImmersion.base_open.injective
    (hr.trans (A.rightProjection i j z (π₂ z) (hπ z).2))
  exact ⟨h₁ ▸ (hπ z).1, h₂ ▸ (hπ z).2⟩

end SchemeFoundations.ReducedSchemeProducts
