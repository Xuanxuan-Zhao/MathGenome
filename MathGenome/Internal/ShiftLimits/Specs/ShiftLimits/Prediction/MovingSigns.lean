import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.ValuationCost

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.MovingSigns

noncomputable section

/-- The row with negative prime values precisely on the selected block. -/
def signPhase (B : Finset ℕ) : Phase :=
  Phase.ofPrimeValues (fun p ↦ if p ∈ B then -1 else 1)

/-- The sign obtained by flipping once for each selected prime divisor. -/
def divisorSign (B : Finset ℕ) (n : ℤ) : ℂ :=
  ∏ p ∈ B, if (p : ℤ) ∣ n then (-1 : ℂ) else 1

def period (B : Finset ℕ) : ℕ := ∏ p ∈ B, p

def reciprocalMass (B : Finset ℕ) : ℝ := ∑ p ∈ B, 1 / (p : ℝ)

def squareMass (B : Finset ℕ) : ℝ := ∑ p ∈ B, 1 / (p : ℝ) ^ 2

def IsBlockSequence (A : ℕ → ℕ) (c : ℝ) (B : ℕ → Finset ℕ) : Prop :=
  (∀ j p, p ∈ B j → p.Prime ∧ max (A j) (2 * j) < p) ∧
  Tendsto (fun j ↦ reciprocalMass (B j)) atTop (𝓝 (-Real.log c / 2))

def divisorMoment (B : Finset ℕ) {s : ℕ} (h : Fin s → ℤ) (n : ℤ) : ℂ :=
  ∏ i, divisorSign B (n + h i)

def signMoment (B : Finset ℕ) {s : ℕ} (h : Fin s → ℤ) (e : Fin s → ℤ) (n : ℕ) : ℂ :=
  ∏ i, ((signPhase B).circleExtend ((n : ℤ) + h i) : ℂ) ^ e i

def oddPositions {s : ℕ} (e : Fin s → ℤ) : Finset (Fin s) :=
  Finset.univ.filter (fun i ↦ e i % 2 = 1)

namespace Spec

def existsBlocks : Prop :=
  ∀ (c : ℝ), 0 < c → c < 1 → ∀ A : ℕ → ℕ, ∃ B, IsBlockSequence A c B

def fullPeriodMoment : Prop :=
  ∀ (B : Finset ℕ) (s : ℕ) (h : Fin s → ℤ),
    (∀ p ∈ B, Nat.Prime p) →
    (∀ p ∈ B, Function.Injective (fun i ↦ (h i : ZMod p))) →
    (∑ n ∈ Finset.range (period B), divisorMoment B h (n : ℤ)) / (period B : ℂ) =
      ∏ p ∈ B, (1 - 2 * (s : ℂ) / (p : ℂ))

def periodicMean : Prop :=
  ∀ (B : Finset ℕ) (s : ℕ) (h : Fin s → ℤ), (∀ p ∈ B, Nat.Prime p) →
    Tendsto (fun N ↦ Phase.mean N (fun n ↦ divisorMoment B h (n : ℤ))) atTop
      (𝓝 ((∑ n ∈ Finset.range (period B), divisorMoment B h (n : ℤ)) / (period B : ℂ)))

def squareMassLimit : Prop :=
  ∀ (A : ℕ → ℕ) (c : ℝ) (B : ℕ → Finset ℕ), IsBlockSequence A c B →
    Tendsto (fun j ↦ squareMass (B j)) atTop (𝓝 0)

def productLimit : Prop :=
  ∀ (A : ℕ → ℕ) (c : ℝ) (B : ℕ → Finset ℕ), 0 < c → IsBlockSequence A c B →
    ∀ s : ℕ, Tendsto (fun j ↦ ∏ p ∈ B j, (1 - 2 * (s : ℂ) / (p : ℂ))) atTop
      (𝓝 ((c : ℂ) ^ s))

/-- Finite-prefix bound whose limiting bound is four times the number of shifts
times the sum of the inverse squares. -/
def multiplicityError : Prop :=
  ∀ (B : Finset ℕ) (s : ℕ) (h : Fin s → ℤ) (N : ℕ), 0 < N →
    (∀ p ∈ B, Nat.Prime p) →
    ValuationCostSpec.average N
      (fun n ↦ ‖signMoment B h (fun _ ↦ 1) n - divisorMoment B h (n : ℤ)‖) ≤
      4 * squareMass B * (∑ i, ((N + (h i).toNat : ℕ) : ℝ) / (N : ℝ)) +
        2 * (∑ i, ((h i).natAbs : ℝ)) / (N : ℝ)

/-- For each sufficiently late row, every sufficiently long prefix approximates the
moment of independent signs of mean c. The prefix threshold may depend on the row. -/
def signedMoments : Prop :=
  ∀ (A : ℕ → ℕ) (c : ℝ) (B : ℕ → Finset ℕ), 0 < c → IsBlockSequence A c B →
    ∀ (s : ℕ) (h : Fin s → ℤ), Function.Injective h → ∀ (e : Fin s → ℤ) (ε : ℝ),
    0 < ε → ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      ‖Phase.mean N (signMoment (B j) h e) - (c : ℂ) ^ (oddPositions e).card‖ < ε

end Spec
end
end ShiftLimits.MovingSigns
