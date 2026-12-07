import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HomogeneousChartOverlaps
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HomogeneousSpectrum

/-! The scheme, affine gluing, structure morphism, and local rings in GEO-01, Construction 6.3. -/

noncomputable section

namespace Specs.SchemeFoundations.ProjScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization Opposite
open Specs.SchemeFoundations.HomogeneousAffineChartPoints (zeroPart)
open Specs.SchemeFoundations.HomogeneousChartOverlaps (tripleCompatibilityStatement)

universe u v

variable {B : Type u} {σ : Type v} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

def SchemeType :=
  ∀ {B : Type u} {σ : Type v} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜], Scheme.{u}

/-- The scheme with the sheaf of locally represented balanced homogeneous fractions. -/
def schemeValue : Scheme.{u} := AlgebraicGeometry.Proj 𝒜

def StructureMapType :=
  ∀ {B : Type u} {σ : Type v} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜],
    AlgebraicGeometry.Proj 𝒜 ⟶ Spec (CommRingCat.of (𝒜 0))

def structureMapValue : AlgebraicGeometry.Proj 𝒜 ⟶ Spec (CommRingCat.of (𝒜 0)) :=
  Proj.toSpecZero 𝒜

def StalkEquivType :=
  ∀ {B : Type u} {σ : Type v} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (p : ProjectiveSpectrum 𝒜),
    (AlgebraicGeometry.Proj 𝒜).presheaf.stalk p ≃+* AtPrime 𝒜 p.asHomogeneousIdeal.toIdeal

def stalkEquivValue (p : ProjectiveSpectrum 𝒜) :
    (AlgebraicGeometry.Proj 𝒜).presheaf.stalk p ≃+* AtPrime 𝒜 p.asHomogeneousIdeal.toIdeal :=
  Proj.stalkIso' 𝒜 p

/-- The underlying space has the prime-subtype topology and the indicated point map. -/
def UnderlyingSpace : Prop :=
  ∀ {B : Type u} {σ : Type v} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜],
    ∃ H : (AlgebraicGeometry.Proj 𝒜) ≃ₜ
        {p : PrimeSpectrum B // p.asIdeal.IsHomogeneous 𝒜 ∧
          ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ p.asIdeal},
      ∀ p, (H p).val = HomogeneousSpectrum.toPrimeSpectrumValue 𝒜 p

/-- The canonical affine chart and its transport to the ordinary degree-zero subring.
The base morphism in these coordinates is induced by sending `a` to `a / 1`. -/
def AffineChart : Prop :=
  ∀ {B : Type u} {σ : Type v} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : B} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d),
    ∃ (E : Away 𝒜 f ≃+* zeroPart 𝒜 f d)
      (C : (Proj.basicOpen 𝒜 f).toScheme ≅ Spec (CommRingCat.of (zeroPart 𝒜 f d))),
      (∀ a, (E a : Localization.Away f) = val a) ∧
      C.hom = (Proj.basicOpenIsoSpec 𝒜 f hf hd).hom ≫
        Spec.map (CommRingCat.ofHom E.symm.toRingHom) ∧
      (∀ a : 𝒜 0, (E (fromZeroRingHom 𝒜 (Submonoid.powers f) a) : Localization.Away f) =
        algebraMap B (Localization.Away f) (a : B)) ∧
      C.inv ≫ (Proj.basicOpen 𝒜 f).ι ≫ Proj.toSpecZero 𝒜 =
        Spec.map (CommRingCat.ofHom (E.toRingHom.comp (fromZeroRingHom 𝒜 (Submonoid.powers f))))

/-- In canonical homogeneous fraction coordinates, every restriction along a homogeneous
product is induced by the canonical map of localizations. This also applies to a pair
of factors and a further factor on triple overlaps. -/
def ChartRestriction : Prop :=
  ∀ {B : Type u} {σ : Type v} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g x : B} {e : ℕ}
    (hg : g ∈ 𝒜 e) (hx : x = f * g),
    Proj.basicOpenToSpec 𝒜 x ≫ Spec.map (CommRingCat.ofHom (awayMap 𝒜 hg hx)) =
      (AlgebraicGeometry.Proj 𝒜).homOfLE (Proj.basicOpen_mono 𝒜 f x ⟨g, hx⟩) ≫
        Proj.basicOpenToSpec 𝒜 f

/-- The two maps out of the pullback of the canonical chart immersions are the two
localization maps on spectra, and the overlap is the specified principal open in each chart. -/
def PairOverlap : Prop :=
  ∀ {B : Type u} {σ : Type v} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : B} {d e : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hd : 0 < d) (he : 0 < e),
    let i := Proj.awayι 𝒜 f hf hd
    let j := Proj.awayι 𝒜 g hg he
    ∃ P : pullback i j ≅ Spec (CommRingCat.of (Away 𝒜 (f * g))),
      P.hom ≫ Spec.map (CommRingCat.ofHom (awayMap 𝒜 hg (rfl : f * g = f * g))) =
        pullback.fst i j ∧
      P.hom ≫ Spec.map (CommRingCat.ofHom (awayMap 𝒜 hf (mul_comm f g))) =
        pullback.snd i j ∧
      i ⁻¹ᵁ Proj.basicOpen 𝒜 g = PrimeSpectrum.basicOpen (Away.isLocalizationElem hf hg) ∧
      j ⁻¹ᵁ Proj.basicOpen 𝒜 f = PrimeSpectrum.basicOpen (Away.isLocalizationElem hg hf)

/-- The triple intersection has the product chart and the corresponding localization
maps satisfy the cocycle condition in the common fraction ring. -/
def TripleOverlap : Prop :=
  ∀ {B : Type u} {σ : Type v} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g h : B} {d e k : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hh : h ∈ 𝒜 k)
    (_hd : 0 < d) (_he : 0 < e) (_hk : 0 < k),
    Proj.basicOpen 𝒜 ((f * g) * h) =
      (Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g) ⊓ Proj.basicOpen 𝒜 h ∧
    tripleCompatibilityStatement 𝒜 hf hg hh

/-- Gluing the affine cover of positive-degree homogeneous standard charts by their
pairwise pullbacks recovers the scheme, compatibly with the chart immersions. -/
def Gluing : Prop :=
  ∀ {B : Type u} {σ : Type v} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜],
    let C := (Proj.affineOpenCover 𝒜).openCover
    ∃ G : C.gluedCover.glued ≅ AlgebraicGeometry.Proj 𝒜,
      ∀ i : C.I₀, C.gluedCover.ι i ≫ G.hom = C.f i

/-- The canonical stalk isomorphism sends the germ of a section to its evaluation. -/
def StalkGerm : Prop :=
  ∀ {B : Type u} {σ : Type v} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (p : ProjectiveSpectrum 𝒜) (hp : p ∈ U)
    (s : (AlgebraicGeometry.Proj 𝒜).presheaf.obj (op U)),
    stalkEquivValue 𝒜 p ((AlgebraicGeometry.Proj 𝒜).presheaf.germ U p hp s) =
      AlgebraicGeometry.openToLocalization 𝒜 U p hp s

/-- Inside ordinary localization at the prime, the canonical image of the stalk
consists exactly of fractions whose numerator and denominator share a degree,
with denominator outside the prime. -/
def StalkFractions : Prop :=
  ∀ {B : Type u} {σ : Type v} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (p : ProjectiveSpectrum 𝒜),
    Set.range (fun s => (stalkEquivValue 𝒜 p s).val) =
      {z : Localization.AtPrime p.asHomogeneousIdeal.toIdeal |
        ∃ (n : ℕ) (b h : 𝒜 n) (hh : (h : B) ∉ p.asHomogeneousIdeal.toIdeal),
          z = Localization.mk (b : B) ⟨h, hh⟩}

end Specs.SchemeFoundations.ProjScheme
