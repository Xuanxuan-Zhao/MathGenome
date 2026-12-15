import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSelections
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMixing
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRecenter

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OrdinaryV89.CodingCenterEnergySpec

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec
  CodingHitsSpec CodingSelectionsSpec CodingSeedSpec

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}

/-- The fixed seed data used by the center estimate. These fields can be
taken from the seed in the original units while the sample uses the rescaled
prefix model. -/
structure SeedEnergyData where
  primes : Finset Nat.Primes
  π₀ : CodingWeightSpec.DivisorLaw
  divisor_primes : π₀.usesPrimes primes
  wIn : CodingWeightSpec.Cutoff primes
  M₀ : ℝ
  M₀_ge_one : 1 ≤ M₀
  weight_bounds : ∀ z, CodingWeightSpec.weight π₀ wIn z ∈ Set.Icc (0 : ℝ) M₀
  n : ℕ
  n_pos : 0 < n

def SeedEnergyData.rho (s : SeedEnergyData) : ProfiniteInt → ℝ :=
  CodingWeightSpec.weight s.π₀ s.wIn

def SeedEnergyData.ofSeed {O : Observable P} {η : ℝ} (s : Seed O η) : SeedEnergyData :=
  ⟨s.primes, s.π₀, s.divisor_primes, s.wIn, s.M₀, s.M₀_ge_one, s.weight_bounds, s.n, s.n_pos⟩

/-- The offsets of the same row as seen from target `i`. -/
def centeredOffsets (n i : ℕ) : Finset ℤ :=
  (offsets n).map (Equiv.subRight (i : ℤ)).toEmbedding

/-- The primes in the charged sum, tested on the lower sample. -/
def lowerHits (H : ℕ) (C : ℝ) (b : ℕ) (z : ProfiniteInt) : Finset (PoolPrime H C) := by
  classical
  exact (eligiblePrimes H C b).filter fun p => ProfiniteInt.Divides p.val.val z

/-- Energy charged to the eligible origin primes, before averaging. -/
def chargedEnergy (O : Observable P) (H : ℕ) (C D : ℝ) (b d : ℕ+)
    (ρ : ProfiniteInt → ℝ) (x : Ω) (w : Marks H C) (ξ : ℝ) : ℝ :=
  ρ (P.z x) / (totalValuationAtLeastOne H C (P.z x) : ℝ) *
    ∑ p ∈ lowerHits H C b.val (P.z x),
      markCost O H C w p (upperSample P b d x) ξ / markProbability H D

def originBoundStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (s : SeedEnergyData)
    (H : ℕ) (C D : ℝ) (b d : ℕ+),
    0 < markProbability H D →
    (∀ p ∈ pool H C, ¬ p.val ∣ d.val) →
    ∀ᵐ x ∂P.M CodingRecenterSpec.unitCutoff,
      ∀ (w : Marks H C) (ξ : ℝ),
        let y := upperSample P b d x
        originEnergy O H C w b y ξ ∈ Set.Icc (0 : ℝ) 1 ∧
          chargedEnergy O H C D b d s.rho x w ξ ≤
            s.rho (P.z x) * originWeight H C D b.val (P.z y) w *
              originEnergy O H C w b y ξ

/-- Expected marked energy for a target in the common window, in units
where the downstairs sampling law is `M₁`. -/
def targetMean (O : Observable P) (s : SeedEnergyData)
    (H : ℕ) (C D : ℝ) (b : ℕ+) (i : Fin s.n) : ℝ :=
  ∫ t, let d := CodingPosteriorSpec.positiveScale t.2.1
       let y := upperSample P b d t.1
       let w := t.2.2.1
       selectionWeight P H C D w b d s.n y *
         s.rho (P.z t.1 + (i.val : ProfiniteInt)) *
           targetEnergy O H C w b d i y t.2.2.2
    ∂sampleLaw P H C D

def originMean (O : Observable P) (s : SeedEnergyData)
    (H : ℕ) (C D : ℝ) (b : ℕ+) : ℝ :=
  ∫ t, let d := CodingPosteriorSpec.positiveScale t.2.1
       let y := upperSample P b d t.1
       let w := t.2.2.1
       originWeight H C D b.val (P.z y) w *
         s.rho (P.z t.1) * originEnergy O H C w b y t.2.2.2
    ∂sampleLaw P H C D

/-- With the seed data and exponent pair fixed, the error tends to zero
uniformly in the admissible multiplier and the target in the seed word. -/
def centeredEnergyStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    (O : Observable P) (s : SeedEnergyData)
    (C D : ℝ), 1 < D → D + 20 < C →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ (b : ℕ+), AdmissibleMultiplier H C b.val →
        ∀ i : Fin s.n, |targetMean O s H C D b i - originMean O s H C D b| ≤ ε

end
end OrdinaryV89.CodingCenterEnergySpec
