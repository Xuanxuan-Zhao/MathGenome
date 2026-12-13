import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SurfaceModels
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModelDimension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SURA05
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Modification
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PowerSeries

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.IntegralSchemeNormalization
universe u
namespace GeoVolumeTwo.SurfaceModels
open private finiteGenericPowerSeries from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModelDimension

lemma generic {Y X : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X)
    (h : Scheme.BirationalOver f (𝟙 X)) :
    f (genericPoint Y) = genericPoint X ∧ Function.Bijective (f.stalkMap (genericPoint Y)) := by
  obtain ⟨p,hp⟩ := h
  unfold Scheme.PartialIso.IsOver at hp
  rw [Category.comp_id] at hp
  have : Nonempty p.source := p.dense_source.nonempty.to_subtype
  have : IsOpenImmersion (p.source.ι ≫ f) := hp ▸ inferInstance
  rw [← genericPoint_eq_of_isOpenImmersion p.source.ι]
  refine ⟨genericPoint_eq_of_isOpenImmersion (p.source.ι ≫ f), ?_⟩
  have hi : IsIso ((p.source.ι ≫ f : _ ⟶ X).stalkMap (genericPoint p.source.toScheme)) :=
    inferInstance
  rw [Scheme.Hom.stalkMap_comp] at hi
  have hi' : IsIso (f.stalkMap (p.source.ι (genericPoint p.source.toScheme)) ≫
      p.source.ι.stalkMap (genericPoint p.source.toScheme)) := hi
  rw [isIso_comp_right_iff] at hi'
  exact (ConcreteCategory.isIso_iff_bijective _).mp hi'

lemma baseCharts {R : CommRingCat.{u}} (hr : IsSurfaceBase R) :
    Specs.GeoVolumeTwo.SURA05.charts.{u,u,u,u} R := by
  cases hr with
  | field k => exact (SURA05.fieldBase k).2.1
  | series k => exact (SURA05.seriesBase k).2.1

lemma noetherian {X : Scheme.{u}} (hx : SurfacePresentation X) : IsLocallyNoetherian X := by
  obtain ⟨_,R,hR,A,_,_,s,_⟩ := hx
  have : IsNoetherianRing R := by cases hR <;> infer_instance
  have : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing R A
  exact LocallyOfFiniteType.isLocallyNoetherian s

lemma transfer {Y X : Scheme.{u}} (f : Y ⟶ X) (hf : IsModification f)
    (hx : SurfacePresentation X) : SurfacePresentation Y := by
  obtain ⟨hX,hY,hf,hb⟩ := hf
  have := noetherian hx
  obtain ⟨hg,hi⟩ := generic f hb
  obtain ⟨hd,R,hR,A,a,hA,s,hs⟩ := hx
  exact ⟨ModelDimension.birational f hd hg hi,R,hR,A,a,hA,f ≫ s,inferInstance⟩

lemma compose (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra.EssFiniteType R A] [Algebra A B] [Algebra.EssFiniteType A B] :
    ∃ _ : Algebra R B, Algebra.EssFiniteType R B := by
  let a := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨a, Algebra.EssFiniteType.comp R A B⟩

set_option backward.isDefEq.respectTransparency false in
lemma chart {X : Scheme.{u}} (hx : SurfacePresentation X) {U : X.Opens} (hu : IsAffineOpen U) :
    ringKrullDim Γ(X,U) ≤ 2 ∧ ∃ R : CommRingCat.{u}, IsSurfaceBase R ∧
      ∃ _ : Algebra R Γ(X,U), Algebra.EssFiniteType R Γ(X,U) := by
  obtain ⟨hd,R,hR,A,a,hA,s,hs⟩ := hx
  refine ⟨?_,R,hR,?_⟩
  · rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact hu.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hd
  let r := (Scheme.ΓSpecIso A).inv ≫ s.appLE ⊤ U le_top
  let := r.hom.toAlgebra
  have : Algebra.FiniteType A Γ(X,U) := show r.hom.FiniteType from
    (s.finiteType_appLE (isAffineOpen_top _) hu le_top).comp
      (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv.finite.finiteType
  exact compose R A Γ(X,U)

open private finite_of_iso from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SURA05

set_option backward.isDefEq.respectTransparency false in
lemma finite {X : Scheme.{u}} [IsIntegral X] (hx : SurfacePresentation X) :
    IsFinite (fromNormalization X) := by
  refine { toIsAffineHom := inferInstance, finite_app := fun U hu => ?_ }
  by_cases h : Nonempty U
  · obtain ⟨hd,R,hR,a,ha⟩ := chart hx hu
    have := functionField_isFractionRing_of_isAffineOpen X U hu
    obtain ⟨e,he,_⟩ := SchemeFoundations.NormalizationAffineComparison.affineSections X U hu
    apply finite_of_iso _ e
    rw [he]
    exact RingHom.finite_algebraMap.mpr (baseCharts hR Γ(X,U) hd X.functionField X.functionField)
  · have : U = ⊥ := eq_bot_iff.mpr fun x hx => (h ⟨⟨x,hx⟩⟩).elim
    subst U
    have : Subsingleton Γ(normalization X, (fromNormalization X) ⁻¹ᵁ ⊥) := by
      rw [Scheme.Hom.preimage_bot]
      infer_instance
    exact RingHom.Finite.of_surjective _ fun _ => ⟨0, Subsingleton.elim _ _⟩

theorem models : Specs.GeoVolumeTwo.SurfaceModels.models.{u} := by
  intro X _ hx Y _ f hf
  have hy := transfer f hf hx
  exact ⟨hy.1,finite hy⟩

theorem modification : Specs.GeoVolumeTwo.SurfaceModels.modification.{u} := by
  intro Y X f hf hx
  have := hf.2.1
  have hy := transfer f hf hx
  exact ⟨hy,models Y hy⟩

theorem affine : Specs.GeoVolumeTwo.SurfaceModels.affine.{u} := by
  intro R hR A _ _ a ha hd
  have hx : SurfacePresentation (Spec (.of A)) :=
    ⟨(PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).le.trans hd,
      R,hR,.of A,a,ha,𝟙 _,inferInstance⟩
  exact ⟨hx,models _ hx⟩

theorem localized : Specs.GeoVolumeTwo.SurfaceModels.localized.{u} := by
  intro R hR A _ _ _ hd S B _ _ _ _
  have := Algebra.EssFiniteType.of_isLocalization B S
  obtain ⟨a,ha⟩ := compose R A B
  exact affine R hR B ((ModelDimension.localization A S B).trans hd)

theorem localRing : Specs.GeoVolumeTwo.SurfaceModels.localRing.{u} := by
  intro X _ hx x
  obtain ⟨_, ⟨U, hu, rfl⟩, hxu, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨hd,R,hR,a,ha⟩ := chart hx hu
  let := X.presheaf.algebra_section_stalk (⟨x,hxu⟩ : U)
  have := hu.isLocalization_stalk ⟨x,hxu⟩
  exact localized R hR Γ(X,U) hd (hu.primeIdealOf ⟨x,hxu⟩).asIdeal.primeCompl
    (X.presheaf.stalk x)

theorem complete : Specs.GeoVolumeTwo.SurfaceModels.complete.{u} := by
  intro A _ _ _ _ _ _ hd hc
  obtain ⟨_,F,_,_,_,_,_,hf,_⟩ := PowerSeries.finiteNormalization A 2
    (by simpa using hd) hc (ResidueField A) (RingEquiv.refl _)
  let := F.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin 2) (ResidueField A)) A := hf
  exact affine _ (.series (ResidueField A)) A hd.le

lemma overBase {R : CommRingCat.{u}} (hr : IsSurfaceBase R) {X : Scheme.{u}} [IsIntegral X]
    (s : X ⟶ Spec R) [LocallyOfFiniteType s] (hd : schemeDimension X ≤ 2) :
    SurfacePresentation X ∧ HasFiniteSurfaceModels X := by
  have hx : SurfacePresentation X := ⟨hd,R,hr,R,Algebra.id _,
    inferInstance,s,inferInstance⟩
  exact ⟨hx,models _ hx⟩

theorem algebraic : Specs.GeoVolumeTwo.SurfaceModels.algebraic.{u} := by
  intro k _ _ X _ s _ hd
  exact overBase (.field k) s hd

theorem genericSeries : Specs.GeoVolumeTwo.SurfaceModels.genericSeries.{u} := by
  intro k _ _ X _ s _ Y hg hf
  exact overBase (.series k) s (finiteGenericPowerSeries k X s hg hf)

end GeoVolumeTwo.SurfaceModels
