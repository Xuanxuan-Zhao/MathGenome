import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GluedAffineLines
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LocallyRingedSchemes

/-! The two affine-chart gluings in G06. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace SchemeFoundations.GluedAffineLines

open Specs.SchemeFoundations.GluedAffineLines (Transition affineLine puncturedOpen desc)

noncomputable section

abbrev projectiveLineModel := @Specs.SchemeFoundations.GluedAffineLines.projectiveLineModel
abbrev doubledOriginLine := @Specs.SchemeFoundations.GluedAffineLines.doubledOriginLine
abbrev coordinateChange := @Specs.SchemeFoundations.GluedAffineLines.coordinateChange
abbrev overlapIso := @Specs.SchemeFoundations.GluedAffineLines.overlapIso
abbrev punctureInclusion := @Specs.SchemeFoundations.GluedAffineLines.punctureInclusion
abbrev origin := @Specs.SchemeFoundations.GluedAffineLines.origin
abbrev glueData := @Specs.SchemeFoundations.GluedAffineLines.glueData
abbrev chart := @Specs.SchemeFoundations.GluedAffineLines.chart
abbrev doubledOriginProjection := @Specs.SchemeFoundations.GluedAffineLines.doubledOriginProjection

theorem coordinate_change_on_generator : Specs.SchemeFoundations.GluedAffineLines.coordinate_change_on_generator.{u} := by
  intro k _
  exact ⟨rfl, LaurentPolynomial.invert_T 1⟩

theorem puncture_inclusion_eq_spec_map : Specs.SchemeFoundations.GluedAffineLines.puncture_inclusion_eq_spec_map.{u} := by
  intro k _
  let A := CommRingCat.of (Polynomial k)
  let x : A := Polynomial.X
  let e := IsLocalization.algEquiv (Submonoid.powers x)
    (Localization.Away x) (LaurentPolynomial k)
  change (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫
      (Specs.SchemeFoundations.LocallyRingedSchemes.principalOpenIso A x).hom) ≫
      (puncturedOpen k).ι = _
  rw [Category.assoc, SchemeFoundations.LocallyRingedSchemes.principal_open_over_spectrum,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext e.commutes

theorem puncture_range : Specs.SchemeFoundations.GluedAffineLines.puncture_range.{u} := by
  intro k _
  rw [puncture_inclusion_eq_spec_map k]
  exact PrimeSpectrum.localization_away_comap_range (LaurentPolynomial k) (Polynomial.X : Polynomial k)

theorem charts_are_open_and_cover : Specs.SchemeFoundations.GluedAffineLines.charts_are_open_and_cover.{u} := by
  intro k _ c
  refine ⟨fun i => (glueData k c).ι_isOpenImmersion ⟨i⟩, ?_⟩
  intro z
  obtain ⟨⟨i⟩, x, hx⟩ := (glueData k c).ι_jointly_surjective z
  exact ⟨i, x, hx⟩

theorem overlap_is_pullback : Specs.SchemeFoundations.GluedAffineLines.overlap_is_pullback.{u} := by
  intro k _ c
  exact IsPullback.of_isLimit ((glueData k c).vPullbackConeIsLimit ⟨false⟩ ⟨true⟩)

private theorem iso_surjective {X Y : Scheme.{u}} (e : X ≅ Y) :
    Function.Surjective e.hom := by
  intro y
  exact ⟨e.inv y, congrArg (fun f : Y ⟶ Y => f y) e.inv_hom_id⟩

theorem overlap_eq_intersection : Specs.SchemeFoundations.GluedAffineLines.overlap_eq_intersection.{u} := by
  intro k _ c
  let left := chart k c false
  let right := chart k c true
  have h := overlap_is_pullback k c
  have : IsOpenImmersion left := (charts_are_open_and_cover k c).1 false
  have hleft : Set.range (punctureInclusion k ≫ left) = Set.range left ∩ Set.range right := by
    rw [← h.isoPullback_hom_fst_assoc left]
    change Set.range ((pullback.fst left right ≫ left) ∘ h.isoPullback.hom) = _
    rw [(iso_surjective h.isoPullback).range_comp]
    exact IsOpenImmersion.range_pullback_to_base_of_left left right
  refine ⟨hleft, ?_⟩
  rw [← hleft, h.w]
  change Set.range (punctureInclusion k ≫ right) =
    Set.range ((punctureInclusion k ≫ right) ∘ (overlapIso k c).hom)
  rw [(iso_surjective (overlapIso k c)).range_comp]

theorem origins_distinct : Specs.SchemeFoundations.GluedAffineLines.origins_distinct.{u} := by
  intro k _ c h
  have : IsOpenImmersion (chart k c false) := (charts_are_open_and_cover k c).1 false
  have hmem : chart k c false (origin k) ∈ Set.range (punctureInclusion k ≫ chart k c false) := by
    rw [(overlap_eq_intersection k c).1]
    exact ⟨⟨origin k, rfl⟩, ⟨origin k, h.symm⟩⟩
  obtain ⟨x, hx⟩ := hmem
  have hx' : punctureInclusion k x = origin k := (chart k c false).isOpenEmbedding.injective hx
  have horigin : origin k ∈ Set.range (punctureInclusion k) := ⟨x, hx'⟩
  rw [puncture_range k] at horigin
  exact horigin (Ideal.subset_span (Set.mem_singleton _))

private theorem desc_on_chart (k : Type u) [Field k] (c : Transition)
    {Y : Scheme.{u}} (left right : affineLine k ⟶ Y)
    (h : punctureInclusion k ≫ left = (overlapIso k c).hom ≫ punctureInclusion k ≫ right)
    (i : Bool) :
    chart k c i ≫ desc k c left right h = (if i then right else left) := by
  change Multicoequalizer.π (glueData k c).toGlueData.diagram ⟨i⟩ ≫ _ = _
  exact Multicoequalizer.π_desc _ _ _ _ _

theorem gluing_is_pushout : Specs.SchemeFoundations.GluedAffineLines.gluing_is_pushout.{u} := by
  intro k _ c
  apply IsPushout.of_isColimit' (overlap_is_pullback k c).toCommSq
  refine PushoutCocone.isColimitAux' _ fun s => ?_
  refine ⟨desc k c s.inl s.inr (by simpa only [Category.assoc] using s.condition),
      desc_on_chart k c s.inl s.inr _ false, desc_on_chart k c s.inl s.inr _ true, ?_⟩
  intro m hleft hright
  apply Multicoequalizer.hom_ext
  rintro ⟨_ | _⟩
  · exact hleft.trans (desc_on_chart k c s.inl s.inr _ false).symm
  · exact hright.trans (desc_on_chart k c s.inl s.inr _ true).symm

theorem doubled_projection_on_charts : Specs.SchemeFoundations.GluedAffineLines.doubled_projection_on_charts.{u} := by
  intro k _ i
  unfold Specs.SchemeFoundations.GluedAffineLines.doubledOriginProjection
  rw [desc_on_chart]
  cases i <;> rfl

end

end SchemeFoundations.GluedAffineLines
