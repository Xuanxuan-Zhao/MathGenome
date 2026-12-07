import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HomogeneousAffineChartPoints

/-! The standard chart overlaps in GEO-01, Construction 6.3. -/

namespace Specs.SchemeFoundations.HomogeneousChartOverlaps

open HomogeneousLocalization AlgebraicGeometry CategoryTheory TopologicalSpace.Opens
open Specs.SchemeFoundations.HomogeneousAffineChartPoints

/-- An isomorphism from the ordinary localization, extending the given restriction map. -/
def IsLocalizationComparison {R S : Type*} [CommRing R] [CommRing S]
    (t : R) (r : R →+* S) : Prop :=
  ∃ E : Localization.Away t ≃+* S,
    E.toRingHom.comp (algebraMap R (Localization.Away t)) = r

/-- Inverting the product represents ordinary localization at both factors, compatibly
with the canonical map from the first ordinary localization. -/
def TwoLocalizations : Prop :=
  ∀ {B : Type*} [CommRing B] (f g : B),
    IsLocalizationComparison (algebraMap B (Localization.Away f) g)
      (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away f) (P := Localization.Away (f * g)) f g)

section Graded

variable {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Both affine chart localizations identify with the same homogeneous localization.
The elements inverted are respectively `g ^ d / f ^ e` and `f ^ e / g ^ d`. -/
def pairComparisonStatement {f g : B} {d e : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) : Prop :=
  IsLocalizationComparison (Away.isLocalizationElem hf hg)
    (awayMap 𝒜 hg (rfl : f * g = f * g)) ∧
  IsLocalizationComparison (Away.isLocalizationElem hg hf)
    (awayMap 𝒜 hf (mul_comm f g))

/-- The comparison on the actual degree-zero subrings of the ordinary localizations.
The restriction is induced by the map of ordinary localizations. -/
def degreeZeroComparisonStatement {f g : B} {d e : ℕ} : Prop :=
  ∃ t : zeroPart 𝒜 f d, (t : Localization.Away f) = fraction f (g ^ d) e ∧
    ∃ E : Localization.Away t ≃+* zeroPart 𝒜 (f * g) (d + e),
      ∀ a : zeroPart 𝒜 f d,
        (E (algebraMap (zeroPart 𝒜 f d) (Localization.Away t) a) :
          Localization.Away (f * g)) =
          IsLocalization.Away.awayToAwayRight f g (a : Localization.Away f)

/-- Under the homogeneous chart coordinates, the sheaf restriction is the canonical
map of homogeneous localizations. -/
def chartRestrictionStatement {f g x : B} {e : ℕ} (hg : g ∈ 𝒜 e) (hx : x = f * g) : Prop :=
  CommRingCat.ofHom (awayMap 𝒜 hg hx) ≫ Proj.awayToSection 𝒜 x =
    Proj.awayToSection 𝒜 f ≫
      (Proj 𝒜).presheaf.map (homOfLE (Proj.basicOpen_mono 𝒜 _ _ ⟨g, hx⟩)).op

/-- Restricting through either pair containing a chart gives its direct map to the
common degree-zero localization at the triple product. Each restriction from a pair
is itself the indicated localization. In each original chart the triple open is the
principal open of the product of its two overlap elements. The transitions between
these three localized charts satisfy the cocycle identity. -/
def tripleCompatibilityStatement {f g h : B} {d e k : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hh : h ∈ 𝒜 k) : Prop :=
  let x := (f * g) * h
  let hfg : x = (f * g) * h := rfl
  let hgh : x = (g * h) * f := (mul_assoc f g h).trans (mul_comm f (g * h))
  let hhf : x = (h * f) * g := mul_right_comm f g h |>.trans
    (congrArg (· * g) (mul_comm f h))
  let rfg := awayMap 𝒜 hh hfg
  let rgh := awayMap 𝒜 hf hgh
  let rhf := awayMap 𝒜 hg hhf
  let rf := awayMap 𝒜 (SetLike.mul_mem_graded hg hh) (mul_assoc f g h)
  let rg := awayMap 𝒜 (SetLike.mul_mem_graded hh hf)
    (hgh.trans (mul_assoc g h f))
  let rh := awayMap 𝒜 (SetLike.mul_mem_graded hf hg) (mul_comm (f * g) h)
  IsLocalizationComparison (Away.isLocalizationElem (SetLike.mul_mem_graded hf hg) hh) rfg ∧
  IsLocalizationComparison (Away.isLocalizationElem (SetLike.mul_mem_graded hg hh) hf) rgh ∧
  IsLocalizationComparison (Away.isLocalizationElem (SetLike.mul_mem_graded hh hf) hg) rhf ∧
  rfg.comp (awayMap 𝒜 hg (rfl : f * g = f * g)) = rf ∧
  rhf.comp (awayMap 𝒜 hh (mul_comm h f)) = rf ∧
  rgh.comp (awayMap 𝒜 hh (rfl : g * h = g * h)) = rg ∧
  rfg.comp (awayMap 𝒜 hf (mul_comm f g)) = rg ∧
  rhf.comp (awayMap 𝒜 hf (rfl : h * f = h * f)) = rh ∧
  rgh.comp (awayMap 𝒜 hg (mul_comm g h)) = rh ∧
  ∃ (Ef : Localization.Away
        (Away.isLocalizationElem hf hg * Away.isLocalizationElem hf hh) ≃+* Away 𝒜 x)
    (Eg : Localization.Away
        (Away.isLocalizationElem hg hh * Away.isLocalizationElem hg hf) ≃+* Away 𝒜 x)
    (Eh : Localization.Away
        (Away.isLocalizationElem hh hf * Away.isLocalizationElem hh hg) ≃+* Away 𝒜 x),
    Ef.toRingHom.comp (algebraMap _ _) = rf ∧
    Eg.toRingHom.comp (algebraMap _ _) = rg ∧
    Eh.toRingHom.comp (algebraMap _ _) = rh ∧
    (Ef.trans Eg.symm).trans (Eg.trans Eh.symm) = Ef.trans Eh.symm

end Graded

def PairComparison : Prop :=
  ∀ {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : B} {d e : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e), 0 < d → 0 < e → pairComparisonStatement 𝒜 hf hg

def DegreeZeroComparison : Prop :=
  ∀ {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : B} {d e : ℕ},
    f ∈ 𝒜 d → g ∈ 𝒜 e → 0 < d → 0 < e →
      degreeZeroComparisonStatement 𝒜 (f := f) (g := g) (d := d) (e := e)

def ChartRestriction : Prop :=
  ∀ {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g x : B} {e : ℕ}
    (hg : g ∈ 𝒜 e) (hx : x = f * g), chartRestrictionStatement 𝒜 hg hx

def TripleCompatibility : Prop :=
  ∀ {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g h : B} {d e k : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hh : h ∈ 𝒜 k),
    0 < d → 0 < e → 0 < k → tripleCompatibilityStatement 𝒜 hf hg hh

end Specs.SchemeFoundations.HomogeneousChartOverlaps
