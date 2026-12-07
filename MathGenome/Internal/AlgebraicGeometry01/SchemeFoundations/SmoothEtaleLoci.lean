import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothEtaleLoci
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.EtaleMorphisms

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeFoundations.SmoothEtaleLoci

universe u v

open Specs.SchemeFoundations.SmoothEtaleLoci (squareJacobian)

/-- The open union of all source opens on which the restriction is smooth. -/
def smoothLocus {X S : Scheme.{u}} (f : X ⟶ S) : X.Opens :=
  ⨆ U : {U : X.Opens // Smooth (U.ι ≫ f)}, U.val

/-- The open union of all source opens on which the restriction is étale. -/
def etaleLocus {X S : Scheme.{u}} (f : X ⟶ S) : X.Opens :=
  ⨆ U : {U : X.Opens // Etale (U.ι ≫ f)}, U.val

theorem memSmoothLocus {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    x ∈ smoothLocus f ↔ ∃ U : X.Opens, x ∈ U ∧ Smooth (U.ι ≫ f) := by
  rw [smoothLocus, Opens.mem_iSup]
  exact ⟨fun ⟨⟨U, h⟩, hx⟩ => ⟨U, hx, h⟩, fun ⟨U, hx, h⟩ => ⟨⟨U, h⟩, hx⟩⟩

theorem memEtaleLocus {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    x ∈ etaleLocus f ↔ ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f) := by
  rw [etaleLocus, Opens.mem_iSup]
  exact ⟨fun ⟨⟨U, h⟩, hx⟩ => ⟨U, hx, h⟩, fun ⟨U, hx, h⟩ => ⟨⟨U, h⟩, hx⟩⟩

private theorem propertyOnSup {P : MorphismProperty Scheme.{u}}
    [locality : IsZariskiLocalAtSource P]
    {X S : Scheme.{u}} (f : X ⟶ S) :
    P ((⨆ U : {U : X.Opens // P (U.ι ≫ f)}, U.val : X.Opens).ι ≫ f) := by
  let L : X.Opens := ⨆ U : {U : X.Opens // P (U.ι ≫ f)}, U.val
  change P (L.ι ≫ f)
  apply IsZariskiLocalAtSource.of_iSup_eq_top
    (fun U : {U : X.Opens // P (U.ι ≫ f)} => L.ι ⁻¹ᵁ U.val)
  · rw [← Scheme.Hom.preimage_iSup, L.ι_preimage_self]
  · intro U
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    exact IsZariskiLocalAtSource.comp U.property (L.ι ∣_ U.val)

theorem smoothOnSmoothLocus {X S : Scheme.{u}} (f : X ⟶ S) :
    Smooth ((smoothLocus f).ι ≫ f) :=
  propertyOnSup (P := @Smooth)
    (locality := HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Smooth)) f

theorem etaleOnEtaleLocus {X S : Scheme.{u}} (f : X ⟶ S) :
    Etale ((etaleLocus f).ι ≫ f) :=
  propertyOnSup (P := @Etale)
    (locality := HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Etale)) f

theorem smoothLocusEq {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f] :
    smoothLocus f = f.smoothLocus := by
  apply le_antisymm
  · intro x hx
    obtain ⟨U, hxU, hU⟩ := (memSmoothLocus f x).mp hx
    have htop := Scheme.Hom.smoothLocus_eq_top_iff.mpr hU
    have hy : (⟨x, hxU⟩ : U.toScheme) ∈ U.ι ⁻¹ᵁ f.smoothLocus := by
      rw [Scheme.Hom.preimage_smoothLocus_eq, htop]
      exact Opens.mem_top _
    exact hy
  · intro x hx
    refine (memSmoothLocus f x).mpr ⟨f.smoothLocus, hx,
      Scheme.Hom.smoothLocus_eq_top_iff.mp ?_⟩
    rw [← Scheme.Hom.preimage_smoothLocus_eq, Scheme.Opens.ι_preimage_self]

open private jacobian_eq_minor from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothJacobianCharts

theorem squareJacobianIffStandardSmoothZero {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) :
    squareJacobian f ↔ f.IsStandardSmoothOfRelativeDimension 0 := by
  classical
  let := f.toAlgebra
  change (∃ (n : ℕ) (P : Algebra.Presentation A B (Fin n) (Fin n)),
    IsUnit (Matrix.det fun a b : Fin n =>
      MvPolynomial.aeval P.val (MvPolynomial.pderiv b (P.relation a)))) ↔
    Algebra.IsStandardSmoothOfRelativeDimension 0 A B
  constructor
  · rintro ⟨n, P, hj⟩
    let Q : Algebra.PreSubmersivePresentation A B (Fin n) (Fin n) :=
      ⟨P, id, Function.injective_id⟩
    let R : Algebra.SubmersivePresentation A B (Fin n) (Fin n) :=
      ⟨Q, (jacobian_eq_minor Q).symm ▸ hj⟩
    exact R.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  · intro h
    obtain ⟨ι, σ, hσ, hι, P, hd⟩ := h.out
    let := Fintype.ofFinite σ
    let := Fintype.ofFinite ι
    have hcard : Fintype.card σ = Fintype.card ι := by
      have hle := Fintype.card_le_of_injective P.map P.map_inj
      simp [Algebra.Presentation.dimension, Nat.card_eq_fintype_card] at hd
      omega
    let e := (Fintype.equivFin σ).symm
    let j := Equiv.ofBijective P.map
      ((Fintype.bijective_iff_injective_and_card P.map).mpr ⟨P.map_inj, hcard⟩)
    let Q := P.reindex (e.trans j) e
    have hm (b : Fin (Fintype.card σ)) : Q.map b = b := by
      change (e.trans j).symm (P.map (e b)) = b
      exact (e.trans j).symm_apply_apply b
    refine ⟨_, Q.toPresentation, ?_⟩
    have hunit := Q.jacobian_isUnit
    rw [jacobian_eq_minor Q.toPreSubmersivePresentation] at hunit
    simpa only [hm] using hunit

private noncomputable def appLEOfOpenImmersion {Y X S : Scheme.{u}} (i : Y ⟶ X) [IsOpenImmersion i]
    (f : X ⟶ S) (V : S.Opens) (U : Y.Opens) (e : U ≤ (i ≫ f) ⁻¹ᵁ V)
    (e' : i ''ᵁ U ≤ f ⁻¹ᵁ V) :
    Arrow.mk (f.appLE V (i ''ᵁ U) e') ≅
      Arrow.mk ((i ≫ f).appLE V U e) :=
  Arrow.isoMk' _ _ (Iso.refl _) (i.appIso U) (by
    rw [Iso.refl_hom, Category.id_comp, i.appIso_hom', Scheme.Hom.appLE_comp_appLE])

theorem memSmoothLocusIffJacobianChart {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    x ∈ smoothLocus f ↔
      ∃ (V : S.Opens) (_ : IsAffineOpen V) (U : X.Opens)
        (_ : IsAffineOpen U) (_ : x ∈ U) (e : U ≤ f ⁻¹ᵁ V),
        HasUnitJacobianMinor (f.appLE V U e).hom := by
  rw [memSmoothLocus]
  constructor
  · rintro ⟨W, hxW, hW⟩
    obtain ⟨V, hV, U, hU, hxU, e, hJ⟩ :=
      (smooth_iff_unitJacobianCharts (W.ι ≫ f)).mp hW ⟨x, hxW⟩
    have e' : W.ι ''ᵁ U ≤ f ⁻¹ᵁ V := Set.image_subset_iff.mpr e
    refine ⟨V, hV, W.ι ''ᵁ U, hU.image_of_isOpenImmersion W.ι,
      ⟨⟨x, hxW⟩, hxU, rfl⟩, e', ?_⟩
    rw [hasUnitJacobianMinor_iff_isStandardSmooth] at hJ ⊢
    exact (RingHom.isStandardSmooth_respectsIso.arrow_mk_iso_iff
      (appLEOfOpenImmersion W.ι f V U e e')).mpr hJ
  · rintro ⟨V, hV, U, hU, hxU, e, hJ⟩
    refine ⟨U, hxU, ?_⟩
    rw [← Scheme.Hom.resLE_comp_ι f e]
    have : IsAffine V.toScheme := hV
    have : IsAffine U.toScheme := hU
    have hSmooth : Smooth (f.resLE V U e) := by
      rw [HasRingHomProperty.iff_of_isAffine (P := @Smooth)]
      exact (RingHom.Smooth.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f V U e)).mpr
        ((hasUnitJacobianMinor_iff_isStandardSmooth _).mp hJ).smooth
    infer_instance

theorem memEtaleLocusIffSquareJacobianChart {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    x ∈ etaleLocus f ↔
      ∃ (V : S.Opens) (_ : IsAffineOpen V) (U : X.Opens)
        (_ : IsAffineOpen U) (_ : x ∈ U) (e : U ≤ f ⁻¹ᵁ V),
        squareJacobian (f.appLE V U e).hom := by
  rw [memEtaleLocus]
  constructor
  · rintro ⟨W, hxW, hW⟩
    have hzero := (EtaleMorphisms.etaleIffSmoothOfRelativeDimensionZero (W.ι ≫ f)).mp hW
    obtain ⟨V, hV, U, hU, hxU, e, hJ⟩ :=
      hzero.exists_isStandardSmoothOfRelativeDimension ⟨x, hxW⟩
    have e' : W.ι ''ᵁ U ≤ f ⁻¹ᵁ V := Set.image_subset_iff.mpr e
    refine ⟨V, hV, W.ι ''ᵁ U, hU.image_of_isOpenImmersion W.ι,
      ⟨⟨x, hxW⟩, hxU, rfl⟩, e', ?_⟩
    apply (squareJacobianIffStandardSmoothZero _).mpr
    exact ((RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 0)).arrow_mk_iso_iff
      (appLEOfOpenImmersion W.ι f V U e e')).mpr hJ
  · rintro ⟨V, hV, U, hU, hxU, e, hJ⟩
    refine ⟨U, hxU, ?_⟩
    rw [← Scheme.Hom.resLE_comp_ι f e]
    have : IsAffine V.toScheme := hV
    have : IsAffine U.toScheme := hU
    have hEtale : Etale (f.resLE V U e) := by
      rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)]
      exact (RingHom.Etale.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f V U e)).mpr
        (RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.mpr
          ((squareJacobianIffStandardSmoothZero _).mp hJ))
    infer_instance

theorem smoothBaseChange {X S T X' : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {p : X' ⟶ X} {f' : X' ⟶ T} (h : IsPullback p f' f g) (hf : Smooth f) : Smooth f' :=
  MorphismProperty.of_isPullback (P := @Smooth) h hf

theorem etaleBaseChange {X S T X' : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {p : X' ⟶ X} {f' : X' ⟶ T} (h : IsPullback p f' f g) (hf : Etale f) : Etale f' :=
  MorphismProperty.of_isPullback (P := @Etale) h hf

theorem preimageSmoothLocusLe {X S T X' : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {p : X' ⟶ X} {f' : X' ⟶ T} (h : IsPullback p f' f g) :
    p ⁻¹ᵁ smoothLocus f ≤ smoothLocus f' := by
  intro x hx
  obtain ⟨U, hxU, hU⟩ := (memSmoothLocus f (p x)).mp hx
  exact (memSmoothLocus f' x).mpr ⟨p ⁻¹ᵁ U, hxU,
    smoothBaseChange ((isPullback_morphismRestrict p U).paste_vert h) hU⟩

theorem preimageEtaleLocusLe {X S T X' : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {p : X' ⟶ X} {f' : X' ⟶ T} (h : IsPullback p f' f g) :
    p ⁻¹ᵁ etaleLocus f ≤ etaleLocus f' := by
  intro x hx
  obtain ⟨U, hxU, hU⟩ := (memEtaleLocus f (p x)).mp hx
  exact (memEtaleLocus f' x).mpr ⟨p ⁻¹ᵁ U, hxU,
    etaleBaseChange ((isPullback_morphismRestrict p U).paste_vert h) hU⟩

end SchemeFoundations.SmoothEtaleLoci
