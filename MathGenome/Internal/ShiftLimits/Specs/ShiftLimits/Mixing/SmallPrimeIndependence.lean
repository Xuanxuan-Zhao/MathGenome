import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.SmallPrimeModel

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.SmallPrimeIndependence

open SmallPrimeModel

noncomputable section

/-- Uniform average of a function of the residue modulo p^l. -/
def localMean (p l : ℕ) (f : ℤ → ℂ) : ℂ :=
  (∑ a ∈ Finset.range (p ^ l), f (a : ℤ)) / ((p ^ l : ℕ) : ℂ)

/-- Joint local mean minus the product of its marginal means. -/
def localDifference {r : ℕ} (p l : ℕ) (b : Fin r → ℤ) (w : Fin r → Phase) : ℂ :=
  localMean p l (localFactor p l b w) -
    ∏ i, localMean p l (fun a ↦ (w i p : ℂ) ^ cappedValuation p l (a + b i))

/-- Uniform average over the integers of the real dyadic interval. -/
def dyadicMean (X : ℝ) (f : ℕ → ℂ) : ℂ :=
  let s := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  (∑ n ∈ s, f n) / (s.card : ℂ)

namespace Spec

def localBound : Prop :=
  ∀ (r p l : ℕ) (b : Fin r → ℤ) (w : Fin r → Phase), p.Prime →
    (∀ i j, i ≠ j → ¬ (p : ℤ) ∣ b i - b j) →
    ‖localDifference p l b w‖ ≤ (2 * (r : ℝ)) ^ 2 / (p : ℝ) ^ 2

def fixedPrime : Prop :=
  ∀ (r p : ℕ) (b : Fin r → ℤ) (w : ℕ → Fin r → Phase) (l : ℕ → ℕ),
    p.Prime → (∀ i, Tendsto (fun k ↦ w k i p) atTop (𝓝 (1 : Circle))) →
    Tendsto (fun k ↦ localDifference p (l k) b (w k)) atTop (𝓝 0)

/-- Equation (os:smallprimes) with independent choices of conjugation at each site. -/
def independence : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ) (X : ℕ → ℝ) (w : ℕ → Fin r → Phase)
    (conjugate : Fin r → Bool), Function.Injective b → Tendsto X atTop atTop →
    (∀ k i (p : ℕ), p.Prime → cutoff (X k) < (p : ℝ) → w k i p = 1) →
    (∀ i, Phase.PrimeConvergence (fun k ↦ w k i)) →
    let f (k : ℕ) (i : Fin r) (n : ℕ) :=
      if conjugate i then star ((w k i).zeroExtend ((n : ℤ) + b i))
      else (w k i).zeroExtend ((n : ℤ) + b i)
    Tendsto (fun k ↦ dyadicMean (X k) (fun n ↦ ∏ i, f k i n) -
      ∏ i, dyadicMean (X k) (f k i)) atTop (𝓝 0)

end Spec
end
end ShiftLimits.SmallPrimeIndependence
