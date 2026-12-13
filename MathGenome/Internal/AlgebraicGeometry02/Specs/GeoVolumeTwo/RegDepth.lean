import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.RegularAndCohenMacaulayNormality
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.DimensionOneDVR
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.HeightOneIntersection
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularFiniteProjectiveDimension

open AdvCommAlg AdvCommAlg.Normality AdvCommAlg.CohenMacaulay
open CategoryTheory CategoryTheory.Abelian
universe u v
namespace Specs.GeoVolumeTwo.RegDepth

def normal_iff_serre : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A],
    IsNormal A ↔ RegularInCodimension A 1 ∧ RingSerreCondition A 2

def normal_iff_integrallyClosed : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A],
    IsNormal A ↔ IsIntegrallyClosed A

def normal_of_regular : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A]
    (_h : ∀ p : PrimeSpectrum A, IsRegularLocalRing (Localization.AtPrime p.asIdeal)),
    IsNormal A

def cm_normal_iff : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (_h : CohenMacaulayRing A),
    IsNormal A ↔ RegularInCodimension A 1

def dimensionOne : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A] [IsLocalRing A] (_hd : ringKrullDim A = 1),
    (IsIntegrallyClosed A ↔ IsRegularLocalRing A) ∧
    (IsRegularLocalRing A ↔ IsDiscreteValuationRing A)

def heightOne_dvr : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (_h : IsNormal A)
    (p : PrimeSpectrum A) (_hp : p.asIdeal.height = 1),
    letI : IsDomain (Localization.AtPrime p.asIdeal) := (_h p).1; IsDiscreteValuationRing (Localization.AtPrime p.asIdeal)

def uniqueOrder : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
    (_hd : ringKrullDim A = 1) (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
    (π : A) (_hπ : IsLocalRing.maximalIdeal A = Ideal.span {π}) (z : K) (_hz : z ≠ 0),
    ∃! n : ℤ, ∃ a : Aˣ, z = algebraMap A K (a : A) * (algebraMap A K π) ^ n

def mem_iff_order_nonneg : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
    (_hd : ringKrullDim A = 1) (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
    (π : A) (_hπ : IsLocalRing.maximalIdeal A = Ideal.span {π}) (z : K) (_hz : z ≠ 0)
    (n : ℤ) (a : Aˣ) (_he : z = algebraMap A K (a : A) * (algebraMap A K π) ^ n),
    z ∈ Set.range (algebraMap A K) ↔ 0 ≤ n

def mem_of_s2 : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (_h : RingSerreCondition A 2)
    (z : FractionRing A) (_hl : ∀ p : PrimeSpectrum A, p.asIdeal.height ≤ 1 →
      totalQuotientToAtPrime A p z ∈ Set.range
        (algebraMap (Localization.AtPrime p.asIdeal)
          (FractionRing (Localization.AtPrime p.asIdeal)))),
    z ∈ Set.range (algebraMap A (FractionRing A))

def heightOne_intersection_eq : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A]
    (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
    (_h : IsNormal A) (_hd : 0 < ringKrullDim A),
    (algebraMap A K).range =
      ⨅ (p : PrimeSpectrum A) (_ : p.asIdeal.height = 1),
        (atPrimeToFractionField A K p).range

def depth_bound : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A],
    min (2 : WithBot ℕ∞) (ringKrullDim A) ≤ (Depth.depth A A : WithBot ℕ∞)

def localCM : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsDomain A] [IsLocalRing A] [IsIntegrallyClosed A]
    (_hd : ringKrullDim A ≤ 2),
    LocalCohenMacaulay A A

def s2_iff_cm : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (_hd : ringKrullDim A ≤ 2),
    RingSerreCondition A 2 ↔ CohenMacaulayRing A

def regularCM : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
    LocalCohenMacaulay R R

def pd_le : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] (d : ℕ) (_hd : ringKrullDim R = (d : WithBot ℕ∞)),
    projectiveDimension M ≤ (d : WithBot ℕ∞)

def finiteResolution : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial M] (d e : ℕ)
    (_hd : ringKrullDim R = (d : WithBot ℕ∞)) (_he : Depth.depth R M = (e : ℕ∞)),
    ∃ P : ProjectiveResolution M,
      (∀ i, Module.Finite R (P.complex.X i)) ∧
      (∀ i, Module.Free R (P.complex.X i)) ∧
      (∀ i : ℕ, d - e < i → Subsingleton (P.complex.X i))

def pd_add_depth : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial M]
    (e : ℕ) (_he : projectiveDimension M = (e : WithBot ℕ∞)),
    (e : ℕ∞) + Depth.depth R M = Depth.depth R R

def regular_pd_add_depth : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] [Nontrivial M]
    (d : ℕ) (_hd : ringKrullDim R = (d : WithBot ℕ∞)),
    ∃ e : ℕ, projectiveDimension M = (e : WithBot ℕ∞) ∧
      (e : ℕ∞) + Depth.depth R M = (d : ℕ∞)

end Specs.GeoVolumeTwo.RegDepth
