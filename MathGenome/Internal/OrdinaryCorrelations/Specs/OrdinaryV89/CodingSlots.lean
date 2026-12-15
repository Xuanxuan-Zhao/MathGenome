import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPairData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBins
import Mathlib.Data.Fin.Tuple.Basic

open Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace OrdinaryV89.CodingSlotsSpec

open CodingDrawsSpec CodingPairDataSpec CodingModelSpec CodingObservableSpec
noncomputable section

/-- The mass of a tuple of independent finite labels. -/
def tupleMass {A : Type*} (p : A → ℝ) {n : ℕ} (a : Fin n → A) : ℝ :=
  ∏ i, p (a i)

def binOccupancy {A B : Type*} [DecidableEq B] (bin : A → B) {n : ℕ}
    (a : Fin n → A) (b : B) : ℕ :=
  (Finset.univ.filter fun i => bin (a i) = b).card

/-- Equality of the two unnormalized expectations on each multiset fibre. -/
def slotUniformityStatement : Prop :=
  ∀ {A : Type} [Fintype A] (p : A → ℝ) {n : ℕ} (k : Fin n)
    (M : Multiset A) (f : A → ℝ),
    (∑ a : Fin n → A, if Finset.univ.val.map a = M then tupleMass p a * f (a k) else 0) =
    ∑ a : Fin n → A, if Finset.univ.val.map a = M then
      tupleMass p a * ((∑ i, f (a i)) / n) else 0

def occupancyTailStatement : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] [Nonempty B]
    (p : A → ℝ) (bin : A → B), (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
    (∀ b, (∑ a, if bin a = b then p a else 0) = (Fintype.card B : ℝ)⁻¹) →
    ∀ n : ℕ,
      (∑ a : Fin n → A,
        if ∃ b : B, 2 * (n : ℝ) / Fintype.card B < (binOccupancy bin a b : ℝ)
        then tupleMass p a else 0) ≤
      (Fintype.card B : ℝ) * Real.exp (-(2 * Real.log 2 - 1) * n / Fintype.card B)

def slotTail (c : ℝ) (H : ℕ) (C₀ : ℝ) (j : ℕ) : ℝ :=
  (binCount H C₀ : ℝ) * Real.exp (-c * (j + 1 : ℕ) / binCount H C₀)

def exceptionalDecayStatement : Prop :=
  ∀ c C₀ D₀ : ℝ, 0 < c → 1 < D₀ → D₀ + 20 < C₀ →
    Tendsto (fun H : ℕ =>
      (binCount H C₀ : ℝ) * (walkLength H C₀ + (markProbability H D₀)⁻¹) *
        slotTail c H C₀ (walkLength H C₀ / 2)) atTop (𝓝 0)

/-- The first term on the left of (compare), with the original cutoffs and laws. -/
def exchangeLoss {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {primes : Finset Nat.Primes} (O : Observable P) (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (H : ℕ) (C₀ D₀ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ a, (let (x, (b, d, w), ξ) := a
    if hb : 0 < b then
      if hd : 0 < d then
        ∑ e ∈ admissiblePairExchanges H C₀ b,
          exchangeWeight P e.1 e.2 x *
            (dilatedRisk O H C₀ ⟨b, hb⟩ ⟨d, hd⟩ w x ξ t -
              dilatedRisk O H C₀
                (⟨b, hb⟩ * ⟨pairProduct e.1, pairProduct_pos e.1⟩) ⟨d, hd⟩ w x ξ t)
      else 0
    else 0) ∂weightedSampleLaw P π wIn H C₀ D₀ j

abbrev exchangeLossType := ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {primes : Finset Nat.Primes}, Observable P → CodingWeightSpec.DivisorLaw →
    CodingWeightSpec.Cutoff primes → ℕ → ℝ → ℝ → ℕ → ℝ → ℝ

def exchangeLossBoundStatement : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {primes : Finset Nat.Primes}
    (O : Observable P) (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (C₀ D₀ : ℝ), 1 < D₀ → D₀ + 20 < C₀ →
    ∀ᶠ H : ℕ in atTop, ∀ j : ℕ, walkLength H C₀ / 2 ≤ j → j + 2 ≤ walkLength H C₀ →
      ∀ t : ℝ, 0 ≤ t → t ≤ walkLength H C₀ →
        let h := fun k => meanDilatedRisk O π wIn H C₀ D₀ k t
        exchangeLoss O π wIn H C₀ D₀ j t ≤
          (h j - h (j + 1)) + 2 * (h (j + 1) - h (j + 2)) +
            (binCount H C₀ : ℝ) * walkLength H C₀ * slotTail (2 * Real.log 2 - 1) H C₀ j

end
end OrdinaryV89.CodingSlotsSpec
