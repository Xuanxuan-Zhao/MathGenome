import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.Algebra.BigOperators.Finprod

namespace SchemeFoundations.NormalLocalTameReciprocity

open scoped nonZeroDivisors

universe u v

/-- The height-one points of the spectrum of the local ring. -/
abbrev HeightOnePrime (R : Type u) [CommRing R] :=
  {p : PrimeSpectrum R // p.asIdeal.height = 1}

abbrev HeightOnePrime.ideal {R : Type u} [CommRing R] (p : HeightOnePrime R) : Ideal R :=
  p.1.asIdeal

instance {R : Type u} [CommRing R] (p : HeightOnePrime R) : p.ideal.IsPrime :=
  p.1.isPrime

variable {R : Type u} [CommRing R] [IsDomain R]
variable {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The map from the actual localization to the given fraction field of the domain. -/
noncomputable abbrev localAlgebra (p : HeightOnePrime R) :
    Algebra (Localization.AtPrime p.ideal) K :=
  IsLocalization.localizationAlgebraOfSubmonoidLe _ _ p.ideal.primeCompl
    (nonZeroDivisors R) p.ideal.primeCompl_le_nonZeroDivisors

attribute [local instance] localAlgebra

noncomputable abbrev localMap (p : HeightOnePrime R) : Localization.AtPrime p.ideal →+* K :=
  algebraMap (Localization.AtPrime p.ideal) K

theorem localFractionRing (p : HeightOnePrime R) : IsFractionRing (Localization.AtPrime p.ideal) K := by
  let := IsLocalization.localization_isScalarTower_of_submonoid_le
    (Localization.AtPrime p.ideal) K p.ideal.primeCompl (nonZeroDivisors R)
    p.ideal.primeCompl_le_nonZeroDivisors
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.ideal.primeCompl _ _

omit [IsDomain R] in
theorem localDimLE (p : HeightOnePrime R) : Ring.KrullDimLE 1 (Localization.AtPrime p.ideal) := by
  apply Ring.krullDimLE_iff.mpr
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.ideal, p.2]
  rfl

theorem quotientDimLE (p : HeightOnePrime R) (hR : ringKrullDim R = 2) :
    Ring.KrullDimLE 1 (R ⧸ p.ideal) := by
  have hp : p.ideal ≠ ⊥ := by
    intro h
    have hp := p.2
    change p.ideal.height = 1 at hp
    rw [h, Ideal.height_bot] at hp
    exact zero_ne_one hp
  obtain ⟨x, hx, hx₀⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hp)
  apply Ring.krullDimLE_iff.mpr
  apply ENat.WithBot.add_le_add_one_right_iff.mp
  have h := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk p.ideal)
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa using hx₀))
    (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  rw [hR] at h
  exact h.trans (le_of_eq (show (2 : WithBot ℕ∞) = 1 + 1 by
    norm_num [← WithBot.coe_one, ← WithBot.coe_add]))

/-- Normalized integer order, defined by lengths of principal quotients on the base ring
and extended to its fraction field. -/
noncomputable def fractionOrder (A : Type*) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] {L : Type*} [Field L] [Algebra A L] [IsFractionRing A L]
    (a : Lˣ) : ℤ :=
  ((Ring.ordFrac A (a : L)).unzeroD 1).toAdd

variable [IsNoetherianRing R]

noncomputable def valuationOrder (p : HeightOnePrime R) (a : Kˣ) : ℤ :=
  letI := localFractionRing (K := K) p
  letI := localDimLE p
  fractionOrder (Localization.AtPrime p.ideal) a

/-- Order in the one-dimensional local quotient, on the actual residue field of the
height-one localization, with Mathlib's canonical fraction-field structure. -/
noncomputable def residueOrder (p : HeightOnePrime R) (hR : ringKrullDim R = 2)
    (a : p.ideal.ResidueFieldˣ) : ℤ :=
  letI := quotientDimLE p hR
  fractionOrder (R ⧸ p.ideal) a

/-- Reduction of a local unit to a unit of the actual residue field. -/
noncomputable abbrev reduceUnit (p : HeightOnePrime R) :
    (Localization.AtPrime p.ideal)ˣ →* p.ideal.ResidueFieldˣ :=
  Units.map (IsLocalRing.residue (Localization.AtPrime p.ideal))

noncomputable def tameRatio (p : HeightOnePrime R) (a b : Kˣ) : Kˣ :=
  a ^ valuationOrder p b * b ^ (-valuationOrder p a)

/-- The tame ratio lifts to a unique unit via the actual fraction-field map. -/
def liftExistsType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [IsIntegrallyClosed R] (_ : ringKrullDim R = 2)
    {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]
    (a b : Kˣ) (p : HeightOnePrime R),
    ∃! w : (Localization.AtPrime p.ideal)ˣ,
      Units.map (localMap (K := K) p) w = tameRatio p a b

/-- The unsigned tame residue orders are finitely supported and their sum is zero. -/
def reciprocityType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [IsIntegrallyClosed R] (hR : ringKrullDim R = 2)
    {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]
    (a b : Kˣ) (w : ∀ p : HeightOnePrime R, (Localization.AtPrime p.ideal)ˣ),
    (∀ p, Units.map (localMap (K := K) p) (w p) = tameRatio p a b) →
    let order := fun p ↦ residueOrder p hR (reduceUnit p (w p))
    (Function.support order).Finite ∧ ∑ᶠ p, order p = 0

end SchemeFoundations.NormalLocalTameReciprocity
