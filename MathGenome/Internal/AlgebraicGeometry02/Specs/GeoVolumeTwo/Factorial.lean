import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RegDepth
import Mathlib.RingTheory.Ideal.UFD

open AdvCommAlg.Normality
universe u v
namespace Specs.GeoVolumeTwo.Factorial

def factorial : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R], ringKrullDim R ≤ 2 →
    IsDomain R ∧ UniqueFactorizationMonoid R

def principal : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R], ringKrullDim R ≤ 2 →
    ∀ (p : Ideal R) [p.IsPrime], p.height = 1 → p.IsPrincipal

/-- For any choice of local equations, the finite product has exactly the
orders characterized by units in the corresponding height-one local rings. -/
def factorByOrders : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (_hd : ringKrullDim R ≤ 2)
    [IsDomain R] (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (g : {p : PrimeSpectrum R // p.asIdeal.height = 1} → R)
    (_hg : ∀ p, p.val.asIdeal = Ideal.span {g p}) (z : K) (_hz : z ≠ 0),
    ∃ (d : {p : PrimeSpectrum R // p.asIdeal.height = 1} →₀ ℤ) (a : Rˣ),
      z = algebraMap R K (a : R) * d.prod (fun p n => algebraMap R K (g p) ^ n) ∧
      ∀ p, ∀ n : ℤ, d p = n ↔
        ∃ b : (Localization.AtPrime p.val.asIdeal)ˣ,
          z = atPrimeToFractionField R K p.val b * algebraMap R K (g p) ^ n

end Specs.GeoVolumeTwo.Factorial
