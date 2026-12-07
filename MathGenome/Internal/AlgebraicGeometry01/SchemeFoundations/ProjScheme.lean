import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjScheme
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HomogeneousSpectrum
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HomogeneousChartOverlaps

/-! The scheme associated with a commutative ℕ-graded ring. -/

noncomputable section

namespace SchemeFoundations.ProjScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization Opposite
open Specs.SchemeFoundations.ProjScheme

universe u v

variable {B : Type u} {σ : Type v} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The projective spectrum with its sheaf of locally represented homogeneous fractions. -/
def scheme : Scheme.{u} := AlgebraicGeometry.Proj 𝒜

/-- The structure morphism to the spectrum of the degree-zero part of the grading. -/
def structureMap : scheme 𝒜 ⟶ Spec (CommRingCat.of (𝒜 0)) :=
  Proj.toSpecZero 𝒜

/-- Evaluation of germs identifies the stalk with the homogeneous localization. -/
def stalkEquiv (p : ProjectiveSpectrum 𝒜) :
    (scheme 𝒜).presheaf.stalk p ≃+* AtPrime 𝒜 p.asHomogeneousIdeal.toIdeal :=
  Proj.stalkIso' 𝒜 p

theorem underlyingSpace : UnderlyingSpace.{u, v} := by
  intro B σ _ _ _ 𝒜 _
  exact HomogeneousSpectrum.exists_homeomorph_primeSubtype 𝒜

theorem affineChart : AffineChart.{u, v} := by
  intro B σ _ _ _ 𝒜 _ f d hf hd
  obtain ⟨E, hE⟩ := HomogeneousAffineChartPoints.awayEquiv 𝒜 hf hd
  let K := Scheme.Spec.mapIso E.toCommRingCatIso.symm.op
  refine ⟨E, Proj.basicOpenIsoSpec 𝒜 f hf hd ≪≫ K, hE, rfl, ?_, ?_⟩
  · intro a
    rw [hE]
    exact Localization.mk_one_eq_algebraMap (a : B)
  · change Spec.map (CommRingCat.ofHom E.toRingHom) ≫
        (Proj.basicOpenIsoSpec 𝒜 f hf hd).inv ≫ (Proj.basicOpen 𝒜 f).ι ≫ Proj.toSpecZero 𝒜 =
      Spec.map (CommRingCat.ofHom (E.toRingHom.comp (fromZeroRingHom 𝒜 (Submonoid.powers f))))
    rw [Proj.basicOpenIsoSpec_inv_ι_assoc, Proj.awayι_toSpecZero, ← Spec.map_comp,
      CommRingCat.ofHom_comp]

theorem chartRestriction : ChartRestriction.{u, v} := by
  intro B σ _ _ _ 𝒜 _ f g x e hg hx
  exact Proj.basicOpenToSpec_SpecMap_awayMap 𝒜 hg hx

theorem pairOverlap : PairOverlap.{u, v} := by
  intro B σ _ _ _ 𝒜 _ f g d e hf hg hd he
  refine ⟨Proj.pullbackAwayιIso 𝒜 hf hd hg he rfl, ?_, ?_, ?_, ?_⟩
  · exact Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left 𝒜 hf hd hg he rfl
  · exact Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right 𝒜 hf hd hg he rfl
  · exact Proj.awayι_preimage_basicOpen 𝒜 hf hd hg he
  · exact Proj.awayι_preimage_basicOpen 𝒜 hg he hf hd

theorem tripleOverlap : TripleOverlap.{u, v} := by
  intro B σ _ _ _ 𝒜 _ f g h d e k hf hg hh hd he hk
  refine ⟨?_, HomogeneousChartOverlaps.tripleCompatibility 𝒜 hf hg hh hd he hk⟩
  rw [Proj.basicOpen_mul, Proj.basicOpen_mul]

theorem gluing : Gluing.{u, v} := by
  intro B σ _ _ _ 𝒜 _
  let C := (Proj.affineOpenCover 𝒜).openCover
  exact ⟨asIso C.fromGlued, C.ι_fromGlued⟩

theorem stalkGerm : StalkGerm.{u, v} := by
  intro B σ _ _ _ 𝒜 _ U p hp s
  exact Proj.stalkIso'_germ 𝒜 U p hp s

theorem stalkFractions : StalkFractions.{u, v} := by
  intro B σ _ _ _ 𝒜 _ p
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨q, hq⟩ := mk_surjective (stalkEquivValue 𝒜 p s)
    exact ⟨q.deg, q.num, q.den, q.den_mem, congrArg val hq.symm⟩
  · rintro ⟨n, b, h, hh, rfl⟩
    let q : NumDenSameDeg 𝒜 p.asHomogeneousIdeal.toIdeal.primeCompl := ⟨n, b, h, hh⟩
    refine ⟨(stalkEquivValue 𝒜 p).symm (mk q), ?_⟩
    exact congrArg val ((stalkEquivValue 𝒜 p).apply_symm_apply (mk q))

end SchemeFoundations.ProjScheme
