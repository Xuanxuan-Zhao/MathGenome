import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupStrata
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
open Specs.SchemeFoundations.SmoothDimensionStrata
open Specs.SchemeFoundations.SmoothCenterBlowupStrata

universe u

namespace SchemeFoundations.SmoothCenterBlowupStrata

noncomputable section

private def restrictionIso {X Y T : Scheme.{u}} {f : Y ⟶ X} {U : X.Opens}
    {a : T ⟶ Y} {b : T ⟶ U} (h : IsPullback a b f U.ι) :
    T ≅ (f ⁻¹ᵁ U).toScheme :=
  h.isoPullback ≪≫ pullbackRestrictIsoRestrict f U

@[reassoc]
private theorem restrictionIso_ι {X Y T : Scheme.{u}} {f : Y ⟶ X} {U : X.Opens}
    {a : T ⟶ Y} {b : T ⟶ U} (h : IsPullback a b f U.ι) :
    (restrictionIso h).hom ≫ (f ⁻¹ᵁ U).ι = a := by
  simp [restrictionIso]

private theorem restrictionIso_over {X Y T : Scheme.{u}} {f : Y ⟶ X} {U : X.Opens}
    {a : T ⟶ Y} {b : T ⟶ U} (h : IsPullback a b f U.ι) :
    (restrictionIso h).hom ≫ (f ∣_ U) = b := by
  simp [restrictionIso]

set_option backward.isDefEq.respectTransparency false in
theorem openRestriction : openRestrictionType.{u} := by
  intro X I U
  let J := openIdeal I U
  obtain ⟨M, N, a, G, H, hcoeff, hten, g, ⟨hrees, hB⟩, _⟩ :=
    BlowupUniversalProperty.flatBaseChange I U.ι
  let β := restrictionIso hB
  have hβ : β.hom ≫ (blowupOpen I U).ι = g := restrictionIso_ι hB
  let z : Z J ⟶ Z I := J.subschemeMap I U.ι (I.le_map_comap U.ι)
  have hz : z ≫ i I = i J ≫ U.ι :=
    J.subschemeMap_subschemeι I U.ι _
  have hZ : IsPullback z (i J) (i I) U.ι :=
    (isPullback_of_isClosedImmersion (i J) (i I) z U.ι hz.symm
      (by simp only [Scheme.IdealSheafData.ker_subschemeι]; rfl)).flip
  let ζ := restrictionIso hZ
  have hζ : ζ.hom ≫ (centerOpen I U).ι = z := restrictionIso_ι hZ
  have hj : (exceptionalIdeal I).comap g = exceptionalIdeal J := by
    change (I.comap (π I)).comap g = (I.comap U.ι).comap (π J)
    rw [← Scheme.IdealSheafData.comap_comp, hB.w, Scheme.IdealSheafData.comap_comp]
  let t : E J ⟶ E I := (exceptionalIdeal J).subschemeMap (exceptionalIdeal I) g
    (hj ▸ (exceptionalIdeal I).le_map_comap g)
  have ht : t ≫ e I = e J ≫ g := (exceptionalIdeal J).subschemeMap_subschemeι _ _ _
  have hE : IsPullback (e J) t g (e I) :=
    isPullback_of_isClosedImmersion (e J) (e I) t g ht.symm
      (by simpa only [Scheme.IdealSheafData.ker_subschemeι] using hj)
  have hE' : IsPullback t (e J ≫ β.hom) (e I) (blowupOpen I U).ι := by
    rw [← hβ] at hE
    exact (hE.of_iso (Iso.refl _) β (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)).flip
  let ε := restrictionIso hE'
  refine ⟨⟨β, ζ, ε, restrictionIso_over hB, restrictionIso_over hZ, ?_, ?_,
    restrictionIso_over hE', ?_, (SmoothCenterBlowupCharts.exceptionalPullback J).2⟩⟩
  · rw [hβ]
    exact ⟨M, N, a, G, H, hcoeff, hten, hrees, hB⟩
  · rw [hβ]
    exact hj
  · rw [restrictionIso_ι_assoc hE', hζ]
    apply (cancel_mono (i I)).mp
    trans (t ≫ e I) ≫ π I
    · simp only [Category.assoc, (SmoothCenterBlowupCharts.exceptionalPullback I).2.w]
    rw [ht, Category.assoc, hB.w]
    change e J ≫ π J ≫ U.ι = (p J ≫ z) ≫ i I
    rw [← Category.assoc, (SmoothCenterBlowupCharts.exceptionalPullback J).2.w]
    simp only [Category.assoc, hz]

set_option backward.isDefEq.respectTransparency false in
theorem emptyCenter : emptyCenterType.{u} := by
  intro X I U h
  let J := openIdeal I U
  have hU : U ≤ I.support.compl := by
    intro x hx hsupport
    obtain ⟨z, rfl⟩ : x ∈ Set.range (i I) := by
      rwa [Scheme.IdealSheafData.range_subschemeι]
    exact h.false ⟨z, hx⟩
  have hJ : J = ⊤ := by
    apply (Scheme.IdealSheafData.support_eq_bot_iff J).mp
    change (I.comap U.ι).support = ⊥
    rw [Scheme.IdealSheafData.support_comap]
    apply TopologicalSpace.Closeds.ext
    exact Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hU x.property hx)
  have hj : exceptionalIdeal J = ⊤ := by
    change J.comap (π J) = ⊤
    rw [hJ, Scheme.IdealSheafData.comap_top]
  have : IsIso (π J) := hJ.symm ▸ BlowupUniversalProperty.boundaryCases.2.1 U
  obtain ⟨r⟩ := openRestriction I U
  have hπ : IsIso (π I ∣_ U) := by
    have : IsIso (r.blowupIso.hom ≫ (π I ∣_ U)) := r.blowup_over.symm ▸ ‹IsIso (π J)›
    exact IsIso.of_isIso_comp_left r.blowupIso.hom _
  have he : IsEmpty (E J) := ⟨fun x => by
    have hx : e J x ∈ Set.range (e J) := Set.mem_range_self x
    rw [Scheme.IdealSheafData.range_subschemeι, hj, Scheme.IdealSheafData.support_top] at hx
    exact hx⟩
  exact ⟨hU, hJ, hj, inferInstance, hπ, he, ⟨fun x => he.false (r.exceptionalIso.inv x)⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem stratumCenter : stratumCenterType.{u} := by
  intro k _ _ X s I _ _ _ _ c d hc hcodim
  let U := dimensionStratum s d
  let J := openIdeal I U
  obtain ⟨hZ, hd⟩ := SmoothDimensionStrata.centerOnStratum s (i I) c d hcodim
  refine ⟨?_, fun hlt => ⟨fun z => (Nat.not_le_of_gt hlt) (hd ⟨z⟩)⟩⟩
  intro h
  obtain ⟨r⟩ := openRestriction I U
  refine ⟨hc, hd h, (SmoothDimensionStrata.strata s d).2.2, ?_⟩
  have hw : r.centerIso.hom ≫ ((centerOpen I U).ι ≫ i I ≫ s) = i J ≫ U.ι ≫ s := by
    rw [← morphismRestrict_ι_assoc, ← Category.assoc, r.center_over]
  rw [← hw]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension (d - c))
    r.centerIso.hom _).2 hZ

theorem stratumCovers : stratumCoversType.{u} := by
  intro X S s _ I
  have h := (SmoothDimensionStrata.strataCover s).1
  have hB := (π I).iSup_preimage_eq_top h
  exact ⟨hB, (i I).iSup_preimage_eq_top h, (e I).iSup_preimage_eq_top hB⟩

open Specs.SchemeFoundations.RelativeProj (Gluing QCGradedAlgebra)
open Specs.SchemeFoundations.ProjAffineBaseChange (scalarToZero)

private theorem chartBaseProperties {X : Scheme.{u}} [IsLocallyNoetherian X]
    {I : X.IdealSheafData} (M : ReesModel I) (U : X.affineOpens) :
    LocallyOfFiniteType (M.algebra.chartBase U) ∧
      QuasiCompact (M.algebra.chartBase U) ∧ IsSeparated (M.algebra.chartBase U) := by
  obtain ⟨q, _⟩ := BlowupOfIdeal.affineRees M U
  let R := Γ(X, U.1)
  let A := M.algebra.ring U.1
  let grade := M.algebra.grading U.1
  let : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian U
  have : Algebra.FiniteType R A := Algebra.FiniteType.equiv
    (inferInstanceAs (Algebra.FiniteType R (reesAlgebra (I.ideal U)))) q.symm
  have : IsScalarTower R (grade 0) A := ⟨fun r x a => by
    change (↑(r • x) : A) * a = r • ((x : A) * a)
    rw [SetLike.val_smul, smul_mul_assoc]⟩
  have : Algebra.FiniteType (grade 0) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (grade 0) A
  let m : CommRingCat.of R ⟶ CommRingCat.of (grade 0) :=
    CommRingCat.ofHom (scalarToZero grade)
  have : IsIso m :=
    (ConcreteCategory.isIso_iff_bijective m).mpr (M.algebra.zero_bijective U.1)
  have : LocallyOfFiniteType (Proj.toSpecZero grade) := inferInstance
  have : QuasiCompact (Proj.toSpecZero grade) := inferInstance
  have : IsSeparated (Proj.toSpecZero grade) := inferInstance
  change LocallyOfFiniteType (Proj.toSpecZero grade ≫ Spec.map m ≫ U.2.isoSpec.inv) ∧
    QuasiCompact (Proj.toSpecZero grade ≫ Spec.map m ≫ U.2.isoSpec.inv) ∧
    IsSeparated (Proj.toSpecZero grade ≫ Spec.map m ≫ U.2.isoSpec.inv)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

private theorem projectionOfCharts (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    {X : Scheme.{u}} {I : X.IdealSheafData} {M : ReesModel I}
    (G : Gluing M.algebra (blowup X I))
    (h : ∀ U : X.affineOpens, P (M.algebra.chartBase U)) : P (π I) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := P)
  intro x
  obtain ⟨U, hU, hx, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  let V : X.affineOpens := ⟨U, hU⟩
  let b := restrictionIso (G.isPullback V).flip
  refine ⟨U, hx, (P.cancel_left_of_respectsIso b.hom _).mp ?_⟩
  rw [restrictionIso_over (G.isPullback V).flip]
  exact h V

set_option backward.isDefEq.respectTransparency false in
theorem blowupProjection : blowupProjectionType.{u} := by
  intro X _ I
  obtain ⟨M, hM⟩ := BlowupOfIdeal.blowupModel X I
  obtain ⟨G⟩ := hM ▸ RelativeProj.gluing X M.algebra
  exact ⟨projectionOfCharts @LocallyOfFiniteType G (fun U => (chartBaseProperties M U).1),
    projectionOfCharts @QuasiCompact G (fun U => (chartBaseProperties M U).2.1),
    projectionOfCharts @IsSeparated G (fun U => (chartBaseProperties M U).2.2)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem relativeDimensionOnBlowupStratum {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) (I : X.IdealSheafData)
    [Smooth s] [IsSeparated s] [QuasiCompact s] [Smooth (i I ≫ s)] {c : ℕ}
    (hc : 0 < c) (hcodim : ConstantCodimension (i I) c) (d : ℕ) :
    SmoothOfRelativeDimension d ((blowupOpen I (dimensionStratum s d)).ι ≫ π I ≫ s) := by
  let U := dimensionStratum s d
  let J := openIdeal I U
  obtain ⟨r⟩ := openRestriction I U
  have hs : SmoothOfRelativeDimension d (π J ≫ U.ι ≫ s) := by
    cases isEmpty_or_nonempty (centerOpen I U) with
    | inl h =>
      have : IsIso (π J) := (emptyCenter I U h).2.2.2.1
      have : SmoothOfRelativeDimension d (U.ι ≫ s) := (SmoothDimensionStrata.strata s d).2.2
      exact (MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension d)
        (π J) _).2 inferInstance
    | inr h =>
      exact SmoothCenterBlowupCharts.smoothBlowup (U.ι ≫ s) J d c
        ((stratumCenter s I c d hc hcodim).1 h)
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension d)
    r.blowupIso.hom _).mp
  rw [← morphismRestrict_ι_assoc, ← Category.assoc, r.blowup_over]
  exact hs

private theorem rankOnBlowupStratum {X S : Scheme.{u}} (s : X ⟶ S) (I : X.IdealSheafData)
    [Smooth s] [Smooth (π I ≫ s)] (d : ℕ)
    (h : SmoothOfRelativeDimension d ((blowupOpen I (dimensionStratum s d)).ι ≫ π I ≫ s))
    (x : blowupOpen I (dimensionStratum s d)) : dimensionRank (π I ≫ s) x.val = d := by
  let U := blowupOpen I (dimensionStratum s d)
  have hr := SmoothDimensionStrata.rankOfRelativeDimension (U.ι ≫ π I ≫ s) d x
  exact (SmoothDimensionStrata.rankOpenImmersion U.ι (π I ≫ s) x).symm.trans hr

set_option backward.isDefEq.respectTransparency false in
private theorem smoothOfStrata {X S : Scheme.{u}} (s : X ⟶ S) (I : X.IdealSheafData)
    [Smooth s]
    (hdim : ∀ d : ℕ, SmoothOfRelativeDimension d
      ((blowupOpen I (dimensionStratum s d)).ι ≫ π I ≫ s)) : Smooth (π I ≫ s) :=
  IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth)
    (fun d => blowupOpen I (dimensionStratum s d)) (stratumCovers s I).1
    (fun d => by
      let := hdim d
      exact SmoothOfRelativeDimension.smooth d _)

theorem smoothStrata : smoothStrataType.{u} := by
  intro k _ _ X s I _ _ _ _ c hc hcodim
  have hdim := relativeDimensionOnBlowupStratum s I hc hcodim
  have hsm := smoothOfStrata s I hdim
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  obtain ⟨hft, hqc, hsep⟩ := blowupProjection I
  refine ⟨hsm, ?_, ?_, ?_, hdim, fun x => ?_⟩
  · exact AlgebraicGeometry.locallyOfFiniteType_comp (π I) s
  · exact quasiCompact_comp (π I) s
  · exact MorphismProperty.comp_mem @IsSeparated (π I) s hsep ‹IsSeparated s›
  · let d := dimensionRank s (π I x)
    have hx : x ∈ blowupOpen I (dimensionStratum s d) := by
      change π I x ∈ (↑(dimensionStratum s d) : Set X)
      rw [(SmoothDimensionStrata.strata s d).1]
      rfl
    exact rankOnBlowupStratum s I d (hdim d) ⟨x, hx⟩

end

end SchemeFoundations.SmoothCenterBlowupStrata
