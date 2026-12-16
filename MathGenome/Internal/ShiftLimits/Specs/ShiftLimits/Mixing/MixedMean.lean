import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.Excess

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.Mixing.MixedMeanSpec

/-- For distinct fixed signed shifts, the joint prefix mean of varying rows
differs from the product of their individual prefix means by (o(1)). -/
def mixedMean : Prop :=
  ∀ {r : ℕ} (N : ℕ → ℕ) (a : ℕ → Fin r → Phase) (h : Fin r → ℤ),
    (∀ j, 0 < N j) → Tendsto N atTop atTop → Function.Injective h →
    (∀ i, Phase.PrimeConvergence (fun j ↦ a j i)) →
    (∀ i, Phase.BoundedPrimeDistance N (fun j ↦ a j i)) →
    Tendsto (fun j ↦ ExcessSpec.excess (N j) (a j) h) atTop (𝓝 0)

/-- The same factorization with arbitrary fixed integer powers at the sites.
The powered phase is formed on positive integers before extending by zero. -/
def mixedMeanPowers : Prop :=
  ∀ {r : ℕ} (N : ℕ → ℕ) (a : ℕ → Fin r → Phase) (h e : Fin r → ℤ),
    (∀ j, 0 < N j) → Tendsto N atTop atTop → Function.Injective h →
    (∀ i, Phase.PrimeConvergence (fun j ↦ a j i)) →
    (∀ i, Phase.BoundedPrimeDistance N (fun j ↦ a j i)) →
    Tendsto (fun j ↦ ExcessSpec.excess (N j) (fun i ↦ a j i ^ e i) h) atTop (𝓝 0)

end ShiftLimits.Mixing.MixedMeanSpec
