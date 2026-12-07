import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothJacobianCharts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LocalFinitePresentation

open AlgebraicGeometry CategoryTheory

universe u v w

namespace SchemeFoundations

abbrev IsSquareZeroThickening : Specs.SchemeFoundations.squareZeroThickeningType.{u} :=
  Specs.SchemeFoundations.squareZeroThickeningValue

abbrev FormallySmoothMorphism : Specs.SchemeFoundations.formallySmoothMorphismType.{u} :=
  Specs.SchemeFoundations.formallySmoothMorphismValue

abbrev HasUnitJacobianMinor : Specs.SchemeFoundations.unitJacobianMinorType.{u, v} :=
  Specs.SchemeFoundations.unitJacobianMinorValue

private theorem jacobian_eq_minor {A B ι σ : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Fintype σ] [DecidableEq σ] (P : Algebra.PreSubmersivePresentation A B ι σ) :
    P.jacobian = (Matrix.det fun a b : σ =>
      MvPolynomial.aeval P.val (MvPolynomial.pderiv (P.map b) (P.relation a))) := by
  rw [P.jacobian_eq_jacobiMatrix_det, RingHom.map_det, ← Matrix.det_transpose]
  congr 1
  ext i j : 1
  rw [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, P.jacobiMatrix_apply]
  exact P.toPresentation.toGenerators.algebraMap_apply _

theorem hasUnitJacobianMinor_iff_isStandardSmooth {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    HasUnitJacobianMinor f ↔ f.IsStandardSmooth := by
  let := f.toAlgebra
  change (∃ (n r : ℕ) (P : Algebra.Presentation A B (Fin n) (Fin r)) (j : Fin r ↪ Fin n),
    IsUnit (Matrix.det fun a b : Fin r =>
      MvPolynomial.aeval P.val (MvPolynomial.pderiv (j b) (P.relation a)))) ↔
        Algebra.IsStandardSmooth A B
  constructor
  · rintro ⟨n, r, P, j, hj⟩
    let Q : Algebra.PreSubmersivePresentation A B (Fin n) (Fin r) :=
      ⟨P, j, j.injective⟩
    exact (⟨Q, (jacobian_eq_minor Q).symm ▸ hj⟩ :
      Algebra.SubmersivePresentation A B (Fin n) (Fin r)).isStandardSmooth
  · intro h
    obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := h.out
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite σ
    let Q := P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm
    exact ⟨_, _, Q.toPresentation, ⟨Q.map, Q.map_inj⟩,
      jacobian_eq_minor Q.toPreSubmersivePresentation ▸ Q.jacobian_isUnit⟩

/-- Adjoining a principal inverse adds one relation and one chosen variable.
The new minor is the image of the old minor multiplied by the inverted element. -/
theorem hasUnitJacobianMinor_of_localizationAway
    {A : Type u} {B : Type v} {C : Type w} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (c : B) [IsLocalization.Away c C] (n r : ℕ)
    (P : Algebra.Presentation A B (Fin n) (Fin r)) (j : Fin r ↪ Fin n)
    (h : IsUnit (algebraMap B C (Matrix.det fun a b : Fin r =>
      MvPolynomial.aeval P.val (MvPolynomial.pderiv (j b) (P.relation a))))) :
    HasUnitJacobianMinor (algebraMap A C) := by
  let Q : Algebra.PreSubmersivePresentation A B (Fin n) (Fin r) := ⟨P, j, j.injective⟩
  let L := Algebra.SubmersivePresentation.localizationAway C c
  have hj : IsUnit ((L.toPreSubmersivePresentation.comp Q).jacobian) := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def]
    exact ((jacobian_eq_minor Q).symm ▸ h : IsUnit (algebraMap B C Q.jacobian)).mul L.jacobian_isUnit
  let E : Algebra.SubmersivePresentation A C (Unit ⊕ Fin n) (Unit ⊕ Fin r) :=
    ⟨L.toPreSubmersivePresentation.comp Q, hj⟩
  exact (hasUnitJacobianMinor_iff_isStandardSmooth _).mpr <|
    RingHom.isStandardSmooth_algebraMap.mpr E.isStandardSmooth

theorem emptyRelationJacobianMinor {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) (P : Algebra.Presentation A B (Fin n) (Fin 0)) (j : Fin 0 ↪ Fin n) :
    (Matrix.det fun a b : Fin 0 =>
      MvPolynomial.aeval P.val (MvPolynomial.pderiv (j b) (P.relation a))) = 1 :=
  Matrix.det_isEmpty

theorem smooth_iff_unitJacobianCharts {X S : Scheme.{u}} (f : X ⟶ S) :
    Smooth f ↔
      ∀ x : X, ∃ (V : S.Opens) (_ : IsAffineOpen V) (U : X.Opens)
        (_ : IsAffineOpen U) (_ : x ∈ U) (e : U ≤ f ⁻¹ᵁ V),
        HasUnitJacobianMinor (f.appLE V U e).hom := by
  simpa only [hasUnitJacobianMinor_iff_isStandardSmooth]
    using Smooth.iff_forall_exists_isStandardSmooth f

private theorem squareZeroKernel_respectsIso :
    RingHom.RespectsIso (fun {_ _} [_] [_] f => RingHom.ker f ^ 2 = ⊥) := by
  constructor
  · intro R S T _ _ _ f e hf
    simpa only [RingHom.ker_equiv_comp] using hf
  · intro R S T _ _ _ f e hf
    have he : RingHom.ker (f.comp e.toRingHom) = (RingHom.ker f).map e.symm.toRingHom := by
      rw [← RingHom.comap_ker]
      exact (Ideal.map_comap_of_equiv e.symm).symm
    rw [he, ← Ideal.map_pow, hf, Ideal.map_bot]

private theorem squareZeroThickening_surjective {T₀ T : Scheme.{u}} {i : T₀ ⟶ T}
    (hi : IsSquareZeroThickening i) : Function.Surjective i := by
  let : IsClosedImmersion i := hi.1
  have hs := congrArg Scheme.IdealSheafData.support hi.2
  rw [show (2 : ℕ) = 1 + 1 by rfl, Scheme.IdealSheafData.support_pow_succ,
    Scheme.IdealSheafData.support_bot] at hs
  have hs' := congrArg (fun K : TopologicalSpace.Closeds T => (K : Set T)) hs
  rw [i.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq] at hs'
  exact Set.range_eq_univ.mp hs'

private theorem squareZeroKernel_app {T₀ T : Scheme.{u}} {i : T₀ ⟶ T}
    (hi : IsSquareZeroThickening i) (W : T.Opens) (hW : IsAffineOpen W) :
    RingHom.ker (i.app W).hom ^ 2 = ⊥ := by
  let : IsClosedImmersion i := hi.1
  simpa only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.Hom.ker_apply,
    Scheme.IdealSheafData.ideal_bot, Pi.bot_apply] using
    congrArg (fun I : T.IdealSheafData => I.ideal ⟨W, hW⟩) hi.2

private theorem squareZeroThickening_spec {C D : CommRingCat.{u}} (q : C ⟶ D)
    (hq : Function.Surjective q) (hsq : RingHom.ker q.hom ^ 2 = ⊥) :
    IsSquareZeroThickening (Spec.map q) := by
  let := IsClosedImmersion.spec_of_surjective q hq
  refine ⟨inferInstance, Scheme.IdealSheafData.ext_of_isAffine ?_⟩
  simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.Hom.ker_apply,
    Scheme.IdealSheafData.ideal_bot]
  exact (squareZeroKernel_respectsIso.arrow_mk_iso_iff (arrowIsoΓSpecOfIsAffine q)).mp hsq

private theorem lift_ringHom {A B C D : CommRingCat.{u}}
    (p : A ⟶ B) (q : C ⟶ D) (a : B ⟶ D) (b : A ⟶ C)
    (hp : p.hom.FormallySmooth) (hq : Function.Surjective q)
    (hsq : RingHom.ker q.hom ^ 2 = ⊥) (h : p ≫ a = b ≫ q) :
    ∃ l : B ⟶ C, l ≫ q = a ∧ p ≫ l = b := by
  let := p.hom.toAlgebra
  let := b.hom.toAlgebra
  let := (q.hom.comp b.hom).toAlgebra
  let q' : C →ₐ[A] D := { q.hom with commutes' := fun _ => rfl }
  let a' : B →ₐ[A] D := { a.hom with commutes' := fun x => congr($(h) x) }
  let : Algebra.FormallySmooth A B := hp
  let l := Algebra.FormallySmooth.liftOfSurjective a' q' hq ⟨2, hsq⟩
  refine ⟨CommRingCat.ofHom l.toRingHom, ?_, ?_⟩
  · ext x
    exact Algebra.FormallySmooth.liftOfSurjective_apply a' q' hq ⟨2, hsq⟩ x
  · ext x
    exact l.commutes x

private theorem lift_affine {X S T₀ T : Scheme.{u}} [IsAffine X] [IsAffine S]
    [IsAffine T₀] [IsAffine T] (f : X ⟶ S) (i : T₀ ⟶ T) (a : T₀ ⟶ X) (b : T ⟶ S)
    (hf : f.appTop.hom.FormallySmooth) (hi : Function.Surjective i.appTop)
    (hsq : RingHom.ker i.appTop.hom ^ 2 = ⊥) (hab : a ≫ f = i ≫ b) :
    ∃ l : T ⟶ X, i ≫ l = a ∧ l ≫ f = b := by
  have h := congrArg Scheme.Hom.appTop hab
  simp only [Scheme.Hom.comp_appTop] at h
  obtain ⟨l, h₁, h₂⟩ := lift_ringHom _ _ _ _ hf hi hsq h
  let L := T.isoSpec.hom ≫ Spec.map l ≫ X.isoSpec.inv
  have hL : L ≫ X.isoSpec.hom = T.isoSpec.hom ≫ Spec.map l := by simp [L]
  refine ⟨L, (cancel_mono X.isoSpec.hom).mp ?_, (cancel_mono S.isoSpec.hom).mp ?_⟩
  · rw [Category.assoc, hL, ← Category.assoc, ← Scheme.isoSpec_hom_naturality,
      Category.assoc, ← Spec.map_comp, h₁, Scheme.isoSpec_hom_naturality]
  · rw [Category.assoc, ← Scheme.isoSpec_hom_naturality, ← Category.assoc,
      hL, Category.assoc, ← Spec.map_comp, h₂, Scheme.isoSpec_hom_naturality]

private theorem smooth_formallySmoothMorphism {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : Smooth f) : FormallySmoothMorphism f := by
  intro T₀ T i hi a b hab t
  let : IsClosedImmersion i := hi.1
  obtain ⟨t₀, rfl⟩ := squareZeroThickening_surjective hi t
  obtain ⟨V, hV, U, hU, ht₀, e, -⟩ :=
    (Smooth.iff_forall_exists_isStandardSmooth f).mp hf (a t₀)
  let N : T.Opens :=
    ⟨_, (i.isClosedEmbedding.isClosedMap _ (a ⁻¹ᵁ U).2.isClosed_compl).isOpen_compl⟩
  have hn : i t₀ ∈ N := by
    rintro ⟨z, hz, heq⟩
    exact hz (by simpa [i.isClosedEmbedding.injective heq] using ht₀)
  have hb : i t₀ ∈ b ⁻¹ᵁ V := by
    have h := congr($(hab) t₀)
    change f (a t₀) = b (i t₀) at h
    change b (i t₀) ∈ V
    rw [← h]
    exact e ht₀
  obtain ⟨_, ⟨W, hW, rfl⟩, htW, hWN⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open
      (show i t₀ ∈ b ⁻¹ᵁ V ⊓ N from ⟨hb, hn⟩) (b ⁻¹ᵁ V ⊓ N).2
  have hWV : W ≤ b ⁻¹ᵁ V := fun _ h => (hWN h).1
  have hW₀U : i ⁻¹ᵁ W ≤ a ⁻¹ᵁ U := by
    intro z hz
    by_contra hz'
    exact (hWN hz).2 ⟨z, hz', rfl⟩
  let W₀ := i ⁻¹ᵁ W
  let ir := i.resLE W W₀ le_rfl
  let ar := a.resLE U W₀ hW₀U
  let br := b.resLE V W hWV
  let fr := f.resLE V U e
  have h : ar ≫ fr = ir ≫ br := by
    apply (cancel_mono V.ι).mp
    simp [ar, fr, ir, br, Category.assoc, hab]
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  let : IsAffine (Scheme.Opens.toScheme W) := hW
  let : IsAffine W₀.toScheme := hW.preimage i
  have : IsClosedImmersion ir := by
    dsimp only [ir, W₀]
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    infer_instance
  have hfr : fr.appTop.hom.FormallySmooth :=
    (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f V U e)).mpr
      ((@Scheme.Hom.smooth_appLE _ _ f hf V hV U hU e).formallySmooth)
  have hsq : RingHom.ker ir.appTop.hom ^ 2 = ⊥ := by
    apply (squareZeroKernel_respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso i W W₀ le_rfl)).mpr
    rw [Scheme.Hom.appLE_eq_app]
    exact squareZeroKernel_app hi W hW
  obtain ⟨l, h₁, h₂⟩ := lift_affine fr ir ar br hfr
    (IsClosedImmersion.isAffine_surjective_of_isAffine ir).2 hsq h
  refine ⟨W, htW, l ≫ U.ι, ?_, ?_⟩
  · rw [← Category.assoc, h₁, Scheme.Hom.resLE_comp_ι]
  · rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι f e, ← Category.assoc, h₂,
      Scheme.Hom.resLE_comp_ι]

private theorem formallySmoothMorphism_resLE {X S : Scheme.{u}} {f : X ⟶ S}
    (hf : FormallySmoothMorphism f) {V : S.Opens} {U : X.Opens} (e : U ≤ f ⁻¹ᵁ V) :
    FormallySmoothMorphism (f.resLE V U e) := by
  intro T₀ T i hi a b hab t
  have hsquare : (a ≫ U.ι) ≫ f = i ≫ b ≫ V.ι := by
    rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι f e, ← Category.assoc, hab, Category.assoc]
  obtain ⟨W, ht, l, h₁, h₂⟩ := hf i hi (a ≫ U.ι) (b ≫ V.ι) hsquare t
  have hrange : Set.range l ⊆ Set.range U.ι := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨z, hz⟩ := squareZeroThickening_surjective hi w.1
    let z' : (i ⁻¹ᵁ W : T₀.Opens) := ⟨z, show i z ∈ W from hz.symm ▸ w.2⟩
    have hw : i.resLE W (i ⁻¹ᵁ W) le_rfl z' = w := Subtype.ext (by simpa using hz)
    have ha := congr($(h₁) z')
    change l (i.resLE W (i ⁻¹ᵁ W) le_rfl z') = U.ι (a z') at ha
    exact ⟨a z', (hw ▸ ha).symm⟩
  let L := IsOpenImmersion.lift U.ι l hrange
  have hL : L ≫ U.ι = l := IsOpenImmersion.lift_fac _ _ _
  refine ⟨W, ht, L, (cancel_mono U.ι).mp ?_, (cancel_mono V.ι).mp ?_⟩
  · rw [Category.assoc, hL, h₁, Category.assoc]
  · rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, hL, h₂, Category.assoc]

private theorem formallySmoothMorphism_spec_of_affine {X S : Scheme.{u}} [IsAffine X] [IsAffine S]
    {f : X ⟶ S} (hf : FormallySmoothMorphism f) :
    FormallySmoothMorphism (Spec.map f.appTop) := by
  intro T₀ T i hi a b hab t
  have hsquare : (a ≫ X.isoSpec.inv) ≫ f = i ≫ b ≫ S.isoSpec.inv := by
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc, hab, Category.assoc]
  obtain ⟨W, ht, l, h₁, h₂⟩ := hf i hi _ _ hsquare t
  refine ⟨W, ht, l ≫ X.isoSpec.hom, ?_, ?_⟩
  · rw [← Category.assoc, h₁, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [Category.assoc, Scheme.isoSpec_hom_naturality, ← Category.assoc,
      h₂, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A local lift on the spectrum of a first-order thickening of a local ring
extends over the entire test scheme. -/
private theorem lift_over_local_ring {B C D S : CommRingCat.{u}} [IsLocalRing D]
    (f : Spec B ⟶ Spec S) (hf : FormallySmoothMorphism f)
    (q : C ⟶ D) (hq : IsSquareZeroThickening (Spec.map q))
    (a : Spec D ⟶ Spec B) (b : Spec C ⟶ Spec S)
    (hab : a ≫ f = Spec.map q ≫ b) :
    ∃ l : Spec C ⟶ Spec B, Spec.map q ≫ l = a ∧ l ≫ f = b := by
  let i := Spec.map q
  obtain ⟨W, ht, l, h₁, h₂⟩ := hf i hq a b hab (i (IsLocalRing.closedPoint D))
  have hpre : i ⁻¹ᵁ W = ⊤ := (IsLocalRing.closedPoint_mem_iff _).mp ht
  have htop : W = ⊤ := top_unique fun y _ => by
    obtain ⟨z, rfl⟩ := squareZeroThickening_surjective hq y
    change z ∈ i ⁻¹ᵁ W
    rw [hpre]
    trivial
  have : IsIso W.ι := by rw [htop, ← Scheme.topIso_hom]; infer_instance
  have : IsIso (i ⁻¹ᵁ W).ι := by rw [hpre, ← Scheme.topIso_hom]; infer_instance
  let L := inv W.ι ≫ l
  have hL : W.ι ≫ L = l := by simp [L]
  refine ⟨L, (cancel_epi (i ⁻¹ᵁ W).ι).mp ?_, (cancel_epi W.ι).mp ?_⟩
  · rw [← Scheme.Hom.resLE_comp_ι_assoc i (e := le_rfl), hL, h₁]
  · rw [← Category.assoc, hL, h₂]

private theorem formallySmooth_ringHom_of_spec {A B : CommRingCat.{u}} (p : A ⟶ B)
    (hfp : p.hom.FinitePresentation) (hf : FormallySmoothMorphism (Spec.map p)) :
    p.hom.FormallySmooth := by
  let := p.hom.toAlgebra
  let : Algebra.FinitePresentation A B := hfp
  change Algebra.FormallySmooth A B
  apply Algebra.smoothLocus_eq_univ_iff.mp
  rw [Set.eq_univ_iff_forall]
  intro x
  let D := Localization.AtPrime x.asIdeal
  change Algebra.FormallySmooth A D
  obtain ⟨n, r, ⟨presentation⟩⟩ := Algebra.Presentation.exists_presentation_fin A B
  let P := presentation.toGenerators.toExtension
  let Q := P.localization (S' := D) x.asIdeal.primeCompl
  have : Algebra.FormallySmooth A P.Ring :=
    inferInstanceAs (Algebra.FormallySmooth A (MvPolynomial (Fin n) A))
  have : Algebra.FormallySmooth A Q.Ring := by
    change Algebra.FormallySmooth A (Localization (x.asIdeal.primeCompl.comap (algebraMap P.Ring B)))
    infer_instance
  let φ := IsScalarTower.toAlgHom A Q.Ring D
  let ψ := φ.kerSquareLift
  let C := Q.Ring ⧸ RingHom.ker φ.toRingHom ^ 2
  let q : CommRingCat.of C ⟶ CommRingCat.of D := CommRingCat.ofHom ψ.toRingHom
  let a : B ⟶ CommRingCat.of D := CommRingCat.ofHom (algebraMap B D)
  let b : A ⟶ CommRingCat.of C := CommRingCat.ofHom (algebraMap A C)
  have hq_surj : Function.Surjective q :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ Q.algebraMap_surjective
  have hq_sq : RingHom.ker q.hom ^ 2 = ⊥ := by
    change RingHom.ker φ.kerSquareLift.toRingHom ^ 2 = ⊥
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  have hq := squareZeroThickening_spec q hq_surj hq_sq
  have hab : p ≫ a = b ≫ q := by
    ext r
    change algebraMap B D (algebraMap A B r) = ψ (algebraMap A C r)
    rw [ψ.commutes, IsScalarTower.algebraMap_apply A B D]
  obtain ⟨l, h₁, h₂⟩ := lift_over_local_ring (Spec.map p) hf q hq (Spec.map a) (Spec.map b)
    (by rw [← Spec.map_comp, ← Spec.map_comp, hab])
  obtain ⟨s, rfl⟩ := Spec.map_surjective l
  have hs₁ : s ≫ q = a := Spec.map_injective (by rwa [Spec.map_comp])
  have hs₂ : p ≫ s = b := Spec.map_injective (by rwa [Spec.map_comp])
  let s' : B →ₐ[A] C := { s.hom with commutes' := fun r => congr($(hs₂) r) }
  have hs (x : B) : ψ (s' x) = algebraMap B D x := congr($(hs₁) x)
  -- The lift inverts every element outside the prime, since it does so modulo
  -- the square-zero kernel. It therefore extends to the local ring.
  have hu (m : x.asIdeal.primeCompl) : IsUnit (s' m) := by
    have hunit : IsUnit (ψ (s' m)) := (hs (m : B)).symm ▸ IsLocalization.map_units D m
    change IsUnit (q.hom (s' m)) at hunit
    apply (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hq_sq⟩).mp
    simpa only [RingHom.quotientKerEquivOfSurjective_symm_apply] using
      hunit.map (RingHom.quotientKerEquivOfSurjective hq_surj).symm
  let g : D →ₐ[A] C :=
    { IsLocalization.lift (S := D) (g := s'.toRingHom) hu with
      commutes' := fun r => by
        change IsLocalization.lift hu (algebraMap A D r) = algebraMap A C r
        rw [IsScalarTower.algebraMap_apply A B D, IsLocalization.lift_eq]
        exact s'.commutes r }
  apply Algebra.FormallySmooth.of_split φ g
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext x.asIdeal.primeCompl
  ext y
  change ψ (IsLocalization.lift hu (algebraMap B D y)) = algebraMap B D y
  rw [IsLocalization.lift_eq]
  exact hs y

theorem smooth_iff_formallySmoothMorphism {X S : Scheme.{u}} (f : X ⟶ S)
    (hfp : LocallyOfFinitePresentation f) : Smooth f ↔ FormallySmoothMorphism f := by
  refine ⟨smooth_formallySmoothMorphism f, fun hf => ⟨?_⟩⟩
  intro V hV U hU e
  let : IsAffine V.toScheme := hV
  let : IsAffine U.toScheme := hU
  let fr := f.resLE V U e
  have hfr : FormallySmoothMorphism (Spec.map fr.appTop) :=
    formallySmoothMorphism_spec_of_affine (formallySmoothMorphism_resLE hf e)
  have hfinite := (locallyOfFinitePresentation_iff_affineCharts f).mp hfp hV hU e
  have hfp' : fr.appTop.hom.FinitePresentation :=
    (RingHom.finitePresentation_respectsIso.arrow_mk_iso_iff
      (arrowResLEAppIso f V U e)).mpr hfinite
  exact RingHom.smooth_def.mpr
    ⟨(RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f V U e)).mp
      (formallySmooth_ringHom_of_spec fr.appTop hfp' hfr), hfinite⟩

end SchemeFoundations
