import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HomogeneousChartOverlaps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HomogeneousAffineChartPoints

/-! The localization maps and their compatibility on standard opens of Proj. -/

namespace SchemeFoundations.HomogeneousChartOverlaps

open HomogeneousLocalization AlgebraicGeometry
open Specs.SchemeFoundations.HomogeneousChartOverlaps
open Specs.SchemeFoundations.HomogeneousAffineChartPoints (fraction)
open SchemeFoundations.HomogeneousAffineChartPoints (zeroPart awayEquiv)

variable {B σ : Type*} [CommRing B]

private theorem comparison_of_isLocalization {R S : Type*} [CommRing R] [CommRing S]
    (t : R) (r : R →+* S)
    (hr : letI := r.toAlgebra; IsLocalization.Away t S) :
    IsLocalizationComparison t r := by
  let := r.toAlgebra
  let : IsLocalization.Away t S := hr
  let E := IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) S
  refine ⟨E.toRingEquiv, RingHom.ext fun a => ?_⟩
  exact E.commutes a

theorem twoLocalizations (f g : B) :
    IsLocalizationComparison (algebraMap B (Localization.Away f) g)
      (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away f) (P := Localization.Away (f * g)) f g) := by
  let t := algebraMap B (Localization.Away f) g
  let E := IsLocalization.algEquiv (Submonoid.powers (f * g))
    (Localization.Away t) (Localization.Away (f * g))
  refine ⟨E.toRingEquiv, IsLocalization.ringHom_ext (Submonoid.powers f) ?_⟩
  apply RingHom.ext
  intro a
  change E (algebraMap (Localization.Away f) (Localization.Away t)
    (algebraMap B (Localization.Away f) a)) =
      IsLocalization.Away.awayToAwayRight f g (algebraMap B (Localization.Away f) a)
  rw [← IsScalarTower.algebraMap_apply, E.commutes,
    IsLocalization.Away.awayToAwayRight_eq]

variable [SetLike σ B] [AddSubgroupClass σ B] (𝒜 : ℕ → σ) [GradedRing 𝒜]

private theorem awayComparison {f g x : B} {d e : ℕ} (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e)
    (hx : x = f * g) (hd : 0 < d) :
    IsLocalizationComparison (Away.isLocalizationElem hf hg) (awayMap 𝒜 hg hx) :=
  comparison_of_isLocalization _ _ (Away.isLocalization_mul hf hg hx hd.ne')

theorem pairComparison {f g : B} {d e : ℕ} (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e)
    (hd : 0 < d) (he : 0 < e) : pairComparisonStatement 𝒜 hf hg :=
  ⟨awayComparison 𝒜 hf hg rfl hd, awayComparison 𝒜 hg hf (mul_comm f g) he⟩

theorem degreeZeroComparison {f g : B} {d e : ℕ} (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e)
    (hd : 0 < d) (he : 0 < e) :
    degreeZeroComparisonStatement 𝒜 (f := f) (g := g) (d := d) (e := e) := by
  obtain ⟨F, hF⟩ := awayEquiv 𝒜 hf hd
  obtain ⟨G, hG⟩ := awayEquiv 𝒜 (SetLike.mul_mem_graded hf hg) (Nat.add_pos_left hd _)
  obtain ⟨E, hE⟩ := (pairComparison 𝒜 hf hg hd he).1
  let t := Away.isLocalizationElem hf hg
  let z := F t
  have hz : (z : Localization.Away f) = fraction f (g ^ d) e :=
    (hF t).trans (Away.val_mk 𝒜 e hf _ _)
  have hp : (Submonoid.powers z).map F.symm.toMonoidHom = Submonoid.powers t := by
    rw [Submonoid.map_powers]
    simp [z]
  let L := IsLocalization.ringEquivOfRingEquiv (Localization.Away z)
    (Localization.Away t) F.symm hp
  refine ⟨z, hz, L.trans (E.trans G), fun a => ?_⟩
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, IsLocalization.ringEquivOfRingEquiv_eq,
    hG]
  have h := RingHom.congr_fun hE (F.symm a)
  change E (algebraMap _ _ (F.symm a)) = awayMap 𝒜 hg (rfl : f * g = f * g) (F.symm a) at h
  rw [h, val_awayMap, ← hF, F.apply_symm_apply]
  rfl

theorem chartRestriction {f g x : B} {e : ℕ} (hg : g ∈ 𝒜 e) (hx : x = f * g) :
    chartRestrictionStatement 𝒜 hg hx :=
  Proj.awayMap_awayToSection 𝒜 hg hx

private noncomputable def ordinaryRestriction {f x : B} (hx : f ∣ x) :
    Localization.Away f →+* Localization.Away x :=
  Localization.awayLift (algebraMap B _) f (IsLocalization.Away.isUnit_of_dvd x hx)

private theorem ordinaryRestriction_comp {f y x : B} (hy : f ∣ y) (hx : y ∣ x)
    (hfx : f ∣ x) :
    (ordinaryRestriction hx).comp (ordinaryRestriction hy) = ordinaryRestriction hfx := by
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  apply RingHom.ext
  intro a
  simp [ordinaryRestriction, Localization.awayLift]

/-- The restriction maps compose along successive homogeneous standard open inclusions. -/
private theorem awayMap_comp {f g h y x v : B} {e k l : ℕ}
    (hg : g ∈ 𝒜 e) (hh : h ∈ 𝒜 k) (hv : v ∈ 𝒜 l)
    (hy : y = f * g) (hx : x = y * h) (hfx : x = f * v) :
    (awayMap 𝒜 hh hx).comp (awayMap 𝒜 hg hy) = awayMap 𝒜 hv hfx := by
  apply RingHom.ext
  intro a
  apply val_injective (𝒜 := 𝒜)
  simp only [RingHom.comp_apply, val_awayMap]
  exact RingHom.congr_fun
    (ordinaryRestriction_comp ⟨g, hy⟩ ⟨h, hx⟩ ⟨v, hfx⟩) a.val

private theorem tripleChartComparison {f g h x : B} {d e k : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hh : h ∈ 𝒜 k)
    (hx : x = f * (g * h)) (hd : 0 < d) :
    IsLocalizationComparison (Away.isLocalizationElem hf hg * Away.isLocalizationElem hf hh)
      (awayMap 𝒜 (SetLike.mul_mem_graded hg hh) hx) := by
  have ht : Away.isLocalizationElem hf (SetLike.mul_mem_graded hg hh) =
      Away.isLocalizationElem hf hg * Away.isLocalizationElem hf hh := by
    apply val_injective (𝒜 := 𝒜)
    simp only [Away.isLocalizationElem, val_mul, Away.val_mk, Localization.mk_mul, mul_pow,
      pow_add]
    rfl
  rw [← ht]
  exact awayComparison 𝒜 hf (SetLike.mul_mem_graded hg hh) hx hd

theorem tripleCompatibility {f g h : B} {d e k : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hh : h ∈ 𝒜 k)
    (hd : 0 < d) (he : 0 < e) (hk : 0 < k) :
    tripleCompatibilityStatement 𝒜 hf hg hh := by
  dsimp only [tripleCompatibilityStatement]
  refine ⟨awayComparison 𝒜 (SetLike.mul_mem_graded hf hg) hh _ (Nat.add_pos_left hd _),
    awayComparison 𝒜 (SetLike.mul_mem_graded hg hh) hf _ (Nat.add_pos_left he _),
    awayComparison 𝒜 (SetLike.mul_mem_graded hh hf) hg _ (Nat.add_pos_left hk _),
    awayMap_comp 𝒜 _ _ _ _ _ _, awayMap_comp 𝒜 _ _ _ _ _ _,
    awayMap_comp 𝒜 _ _ _ _ _ _, awayMap_comp 𝒜 _ _ _ _ _ _,
    awayMap_comp 𝒜 _ _ _ _ _ _, awayMap_comp 𝒜 _ _ _ _ _ _, ?_⟩
  have hfg : (f * g) * h = f * (g * h) := mul_assoc f g h
  have hgh : (f * g) * h = g * (h * f) := hfg.trans ((mul_comm f (g * h)).trans (mul_assoc g h f))
  have hhf : (f * g) * h = h * (f * g) := mul_comm (f * g) h
  obtain ⟨Ef, hf'⟩ := tripleChartComparison 𝒜 hf hg hh hfg hd
  obtain ⟨Eg, hg'⟩ := tripleChartComparison 𝒜 hg hh hf hgh he
  obtain ⟨Eh, hh'⟩ := tripleChartComparison 𝒜 hh hf hg hhf hk
  refine ⟨Ef, Eg, Eh, hf', hg', hh', RingEquiv.ext fun a => ?_⟩
  simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]

end SchemeFoundations.HomogeneousChartOverlaps
