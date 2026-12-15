import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBins
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingWeight
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Filter MeasureTheory
open scoped Topology ENNReal

namespace OrdinaryV89.CodingDensitySpec

open CodingDrawsSpec CodingWeightSpec

noncomputable section

/-- The distribution of the product before conditioning on its logarithm. -/
def productLaw (H : ℕ) (C : ℝ) : Measure ℕ :=
  ((multiplierLaw H C (walkLength H C)).prod (auxiliaryLaw H)).map
    (fun x : ℕ × ℕ => x.1 * x.2)

/-- The event associated to a cell on the logarithmic axis. -/
def logEvent (cell : Set ℝ) : Set ℕ := {a | Real.log (a : ℝ) ∈ cell}

/-- The lower bound on the cell probability. -/
def substantial (H : ℕ) (C : ℝ) (cell : Set ℝ) : Prop :=
  (logHeight H)⁻¹ ^ 2 ≤ (productLaw H C (logEvent cell)).toReal

/-- The conditional point probabilities on the positive integers. -/
def IsConditional (H : ℕ) (C : ℝ) (cell : Set ℝ) (π : DivisorLaw) : Prop :=
  ∀ a : ℕ+, π.mass a =
    (productLaw H C ({(a : ℕ)} ∩ logEvent cell)).toReal /
      (productLaw H C (logEvent cell)).toReal

/-- The distinct pool primes dividing a profinite integer. -/
def poolDivisors (H : ℕ) (C : ℝ) (z : ProfiniteInt) : Finset Nat.Primes := by
  classical
  exact (pool H C).filter fun p => ProfiniteInt.Divides p.val z

/-- The cutoff in the density estimate counts distinct primes. -/
def cutoffFun (H : ℕ) (C : ℝ) (z : ProfiniteInt) : ℝ :=
  if (poolDivisors H C z).card ≤ walkLength H C then 1 else 0

def productLawType := ℕ → ℝ → Measure ℕ
def poolDivisorsType := ℕ → ℝ → ProfiniteInt → Finset Nat.Primes
def cutoffFunType := ℕ → ℝ → ProfiniteInt → ℝ

def conditionalLawStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ cell : Set ℝ, substantial H C cell →
      ∃ π : DivisorLaw, IsConditional H C cell π ∧
        π.usesPrimes (pool H C ∪ auxiliaryPrimes H)

def rawMassStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop,
      (∀ b : ℕ, (b : ℝ) * (multiplierLaw H C (walkLength H C) {b}).toReal ≤
        ((walkLength H C).factorial : ℝ) * K ^ walkLength H C) ∧
      (∀ d : ℕ, (d : ℝ) * (auxiliaryLaw H {d}).toReal ≤
        Real.exp (logHeight H ^ (7 / 12 : ℝ)))

def densityStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ C D : ℝ, 1 < D → D + 20 < C → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ H : ℕ in atTop, ∀ cell : Set ℝ, substantial H C cell →
      ∀ π : DivisorLaw, IsConditional H C cell π → ∀ a : ℕ+,
        ((a : ℕ) : ℝ) * π.mass a ≤
          logHeight H ^ 2 * Real.exp (logHeight H ^ (7 / 12 : ℝ)) *
            ((walkLength H C).factorial : ℝ) * K ^ walkLength H C ∧
        logHeight H ^ 2 * Real.exp (logHeight H ^ (7 / 12 : ℝ)) *
            ((walkLength H C).factorial : ℝ) * K ^ walkLength H C ≤
          Real.exp ((1 + ε) * (walkLength H C : ℝ) * logLogHeight H)

def cutoffStatement : Prop :=
  ∀ H : ℕ, ∀ C : ℝ, ∃ w : Cutoff (pool H C ∪ auxiliaryPrimes H),
    w.toFun = cutoffFun H C

def cutoffLimitStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C →
    Tendsto (fun H : ℕ => ∫ z, cutoffFun H C z ∂ProfiniteInt.haar) atTop (𝓝 1)

def summandCountStatement : Prop := by
  classical
  exact ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ cell : Set ℝ, ∀ π : DivisorLaw,
      IsConditional H C cell π → ∀ z : ProfiniteInt,
        ((π.mass.support.filter fun (a : ℕ+) =>
          ProfiniteInt.Divides (q := (a : ℕ)) z ∧ cutoffFun H C (quotient a z) = 1).card : ℝ) ≤
          (2 : ℝ) ^ (3 * walkLength H C) * Real.exp (logHeight H ^ (7 / 12 : ℝ))

def weightBoundStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ cell : Set ℝ, substantial H C cell →
      ∀ π : DivisorLaw, IsConditional H C cell π →
      ∀ w : Cutoff (pool H C ∪ auxiliaryPrimes H), w.toFun = cutoffFun H C →
      ∀ z : ProfiniteInt, 0 ≤ weight π w z ∧
        weight π w z ≤ Real.exp (2 * (walkLength H C : ℝ) * logLogHeight H)

/-- A pointwise uniform form of the final estimate, applicable along the diagonal. -/
def weightedBoundStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ cell : Set ℝ, substantial H C cell →
      ∀ π : DivisorLaw, IsConditional H C cell π →
      ∀ w : Cutoff (pool H C ∪ auxiliaryPrimes H), w.toFun = cutoffFun H C →
      ∀ (M₀ : ℝ) (N : ℕ), 1 ≤ M₀ → Real.log M₀ ≤ logHeight H / 16 → H ≤ N →
      ∀ ρ : ProfiniteInt → ℝ, (∀ z, 0 ≤ ρ z ∧ ρ z ≤ M₀) →
      let M := M₀ * Real.exp (2 * (walkLength H C : ℝ) * logLogHeight H)
      1 ≤ M ∧ M ≤ (N : ℝ) ^ (1 / 8 : ℝ) ∧
        ∀ z, 0 ≤ ρ z * weight π w z ∧ ρ z * weight π w z ≤ M

end

end OrdinaryV89.CodingDensitySpec
