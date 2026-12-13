import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RegDepth
import Batteries.Tactic.OpenPrivate

open AdvCommAlg AdvCommAlg.Normality AdvCommAlg.CohenMacaulay
open CategoryTheory CategoryTheory.Abelian
universe u v
namespace GeoVolumeTwo.RegDepth

open private ringSerreCondition_iff_local_depth from MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.SerreCriterion

theorem normal_iff_serre (A : Type u) [CommRing A] [IsNoetherianRing A] :
    IsNormal A ↔ RegularInCodimension A 1 ∧ RingSerreCondition A 2 :=
  serreCriterion A

theorem normal_iff_integrallyClosed (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A] :
    IsNormal A ↔ IsIntegrallyClosed A :=
  isNormal_iff_isIntegrallyClosed A

theorem normal_of_regular (A : Type u) [CommRing A] [IsNoetherianRing A]
    (h : ∀ p : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime p.asIdeal)) :
    IsNormal A :=
  isNormal_of_regular_at_every_prime A h

theorem cm_normal_iff (A : Type u) [CommRing A] [IsNoetherianRing A] (h : CohenMacaulayRing A) :
    IsNormal A ↔ RegularInCodimension A 1 :=
  cohenMacaulay_isNormal_iff_regularInCodimension_one A h

theorem dimensionOne (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A] [IsLocalRing A] (hd : ringKrullDim A = 1) :
    (IsIntegrallyClosed A ↔ IsRegularLocalRing A) ∧
    (IsRegularLocalRing A ↔ IsDiscreteValuationRing A) :=
  dimension_one_dvr_equivalences A hd

theorem heightOne_dvr (A : Type u) [CommRing A] [IsNoetherianRing A] (h : IsNormal A)
    (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1) :
    letI : IsDomain (Localization.AtPrime p.asIdeal) := (h p).1; IsDiscreteValuationRing (Localization.AtPrime p.asIdeal) := by
  let : IsDomain (Localization.AtPrime p.asIdeal) := (h p).1
  have hd : ringKrullDim (Localization.AtPrime p.asIdeal) = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal, hp]
    rfl
  exact (dimensionOne _ hd).2.mp ((dimensionOne _ hd).1.mp (h p).2)

theorem uniqueOrder (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
    (hd : ringKrullDim A = 1) (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
    (π : A) (hπ : IsLocalRing.maximalIdeal A = Ideal.span {π}) (z : K) (hz : z ≠ 0) :
    ∃! n : ℤ, ∃ a : Aˣ, z = algebraMap A K (a : A) * (algebraMap A K π) ^ n :=
  dimension_one_fractional_factorization A hd K π hπ z hz

theorem mem_iff_order_nonneg (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
    (hd : ringKrullDim A = 1) (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
    (π : A) (hπ : IsLocalRing.maximalIdeal A = Ideal.span {π}) (z : K) (hz : z ≠ 0)
    (n : ℤ) (a : Aˣ) (he : z = algebraMap A K (a : A) * (algebraMap A K π) ^ n) :
    z ∈ Set.range (algebraMap A K) ↔ 0 ≤ n := by
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x ≠ 0 := fun h => hz (by rw [h, map_zero])
    exact dimension_one_fractional_exponent_nonnegative A hd K π hπ x hx n a he
  · intro hn
    refine ⟨(a : A) * π ^ n.toNat, ?_⟩
    rw [map_mul, map_pow, he, ← zpow_natCast, Int.toNat_of_nonneg hn]

theorem mem_of_s2 (A : Type u) [CommRing A] [IsNoetherianRing A] (h : RingSerreCondition A 2)
    (z : FractionRing A) (hl : ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 →
      totalQuotientToAtPrime A p z ∈ Set.range
        (algebraMap (Localization.AtPrime p.asIdeal)
          (FractionRing (Localization.AtPrime p.asIdeal)))) :
    z ∈ Set.range (algebraMap A (FractionRing A)) :=
  codimensionOne_membership A h z hl

theorem heightOne_intersection_eq (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A]
    (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
    (h : IsNormal A) (hd : 0 < ringKrullDim A) :
    (algebraMap A K).range =
      ⨅ (p : PrimeSpectrum A) (_ : p.asIdeal.height = 1),
        (atPrimeToFractionField A K p).range :=
  heightOne_intersection A K h hd

theorem depth_bound (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A] :
    min (2 : WithBot ℕ∞) (ringKrullDim A) ≤ (Depth.depth A A : WithBot ℕ∞) :=
  normal_local_depth_lower_bound A

theorem localCM (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
    (hd : ringKrullDim A ≤ 2) :
    LocalCohenMacaulay A A := by
  apply (localCohenMacaulay_self_iff A).mpr
  rw [← Depth.depth_eq_libraryDepth (ModuleCat.of A A)]
  have hb := depth_bound A
  rw [min_eq_right hd] at hb
  exact le_antisymm ((Depth.depth_le_supportDim A).trans_eq
    (Module.supportDim_self_eq_ringKrullDim A)) hb

theorem s2_iff_cm (A : Type u) [CommRing A] [IsNoetherianRing A] (hd : ringKrullDim A ≤ 2) :
    RingSerreCondition A 2 ↔ CohenMacaulayRing A := by
  rw [ringSerreCondition_iff_local_depth]
  constructor
  · intro h p
    have hp := h p
    have hdim : ringKrullDim (Localization.AtPrime p.asIdeal) ≤ 2 := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal]
      exact Ideal.height_le_ringKrullDim_of_isPrime.trans hd
    rw [Nat.cast_ofNat, min_eq_right hdim] at hp
    apply (cohenMacaulayAt_iff_depth_eq A p).mpr
    refine le_antisymm ?_ hp
    rw [← Depth.depth_eq_libraryDepth]
    exact (Depth.depth_le_supportDim _).trans_eq
      (Module.supportDim_self_eq_ringKrullDim _)
  · intro h p
    exact (min_le_right _ _).trans ((cohenMacaulayAt_iff_depth_eq A p).mp (h p)).symm.le

theorem regularCM (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    LocalCohenMacaulay R R :=
  regularLocal_cohenMacaulay R

theorem pd_le (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) (hd : ringKrullDim R = (d : WithBot ℕ∞)) :
    projectiveDimension M ≤ (d : WithBot ℕ∞) :=
  regularLocal_projectiveDimension_le R M d hd

theorem finiteResolution (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial M] (d e : ℕ)
    (hd : ringKrullDim R = (d : WithBot ℕ∞)) (he : Depth.depth R M = (e : ℕ∞)) :
    ∃ P : ProjectiveResolution M,
      (∀ i, Module.Finite R (P.complex.X i)) ∧
      (∀ i, Module.Free R (P.complex.X i)) ∧
      (∀ i : ℕ, d - e < i → Subsingleton (P.complex.X i)) :=
  regularLocal_exists_finiteFreeResolution R M d e hd he

theorem pd_add_depth (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial M]
    (e : ℕ) (he : projectiveDimension M = (e : WithBot ℕ∞)) :
    (e : ℕ∞) + Depth.depth R M = Depth.depth R R :=
  Depth.auslanderBuchsbaum M e he

theorem regular_pd_add_depth (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial M]
    (d : ℕ) (hd : ringKrullDim R = (d : WithBot ℕ∞)) :
    ∃ e : ℕ, projectiveDimension M = (e : WithBot ℕ∞) ∧
      (e : ℕ∞) + Depth.depth R M = (d : ℕ∞) := by
  have hb := pd_le R M d hd
  have hn : projectiveDimension M ≠ ⊥ := by
    intro hz
    exact not_subsingleton M (ModuleCat.subsingleton_of_isZero
      ((projectiveDimension_eq_bot_iff M).mp hz))
  obtain ⟨p, hp⟩ := WithBot.ne_bot_iff_exists.mp hn
  rw [← hp] at hb
  obtain ⟨e, he, _⟩ := ENat.le_natCast_iff.mp (WithBot.coe_le_coe.mp hb)
  have hpd : projectiveDimension M = (e : WithBot ℕ∞) := by simpa [he] using hp.symm
  exact ⟨e, hpd, (pd_add_depth R M e hpd).trans
    (depth_self_eq_dimension d (regularCM R) hd)⟩

end GeoVolumeTwo.RegDepth
