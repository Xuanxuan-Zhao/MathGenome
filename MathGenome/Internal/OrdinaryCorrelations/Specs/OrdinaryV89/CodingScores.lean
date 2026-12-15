import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBins
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace OrdinaryV89.CodingScoresSpec
open scoped Classical

open CodingDrawsSpec

noncomputable section

/-- The summand of the score at a prime of the pool. -/
def localScore (p : Nat.Primes) (a : ℝ) (z : ProfiniteInt) : ℝ :=
  (if ProfiniteInt.Divides p.val z then a else 0) + ((valuationNat p z - 1 : ℕ) : ℝ)

/-- The exponential representation of (L^{D G}) for positive (L). -/
def scoreWeight (H : ℕ) (D t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (D * logLogHeight H * t))

def localMoment (H : ℕ) (D : ℝ) (p : Nat.Primes) : ℝ≥0∞ :=
  ∫⁻ a, (∫⁻ z, scoreWeight H D (localScore p a z) ∂ProfiniteInt.haar) ∂singleMarkLaw H D

def scoreMoment (H : ℕ) (C D : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, (∫⁻ z, scoreWeight H D (score H C w z) ∂ProfiniteInt.haar) ∂marksLaw H C D

def scoreTail (H : ℕ) (C : ℝ) (w : Marks H C) (t : ℝ) : ℝ≥0∞ :=
  ProfiniteInt.haar {z | t ≤ score H C w z}

abbrev localScoreType := Nat.Primes → ℝ → ProfiniteInt → ℝ
abbrev scoreWeightType := ℕ → ℝ → ℝ → ℝ≥0∞
abbrev localMomentType := ℕ → ℝ → Nat.Primes → ℝ≥0∞
abbrev scoreMomentType := ℕ → ℝ → ℝ → ℝ≥0∞
abbrev scoreTailType := ∀ (H : ℕ) (C : ℝ), Marks H C → ℝ → ℝ≥0∞

def dilationStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (w : Marks H C), (∀ p, w p ∈ Set.Icc 0 1) →
    ∀ (p : pool H C) (z : ProfiniteInt), (∀ q : pool H C, z q.val ≠ 0) →
      score H C w z + w p ≤ score H C w ((p.val.val : ProfiniteInt) * z)

def markChangeStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (w w' : Marks H C) (p : pool H C),
    w p ∈ Set.Icc 0 1 → w' p ∈ Set.Icc 0 1 →
    (∀ q ≠ p, w q = w' q) → ∀ z : ProfiniteInt, |score H C w z - score H C w' z| ≤ 1

def markMomentStatement : Prop :=
  ∀ (H : ℕ) (D : ℝ), 1 ≤ logHeight H → 1 < D →
    (∫⁻ a, scoreWeight H D a ∂singleMarkLaw H D) ≤ 2

def localMomentBoundStatement : Prop :=
  ∀ (H : ℕ) (D : ℝ) (p : Nat.Primes), 1 ≤ logHeight H → 1 < D →
    logHeight H ^ D < p.val →
    localMoment H D p ≤ ENNReal.ofReal (1 + 2 / ((p.val : ℝ) * (1 - logHeight H ^ D / p.val)))

def momentProductStatement : Prop :=
  ∀ (H : ℕ) (C D : ℝ), 1 ≤ logHeight H → 1 < D →
    scoreMoment H C D = ∏ p : pool H C, localMoment H D p.val

def momentBoundStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, scoreMoment H C D ≤ ENNReal.ofReal K

def tailBoundStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ C D τ : ℝ, 1 < D → D + 20 < C → 0 < τ →
    ∀ᶠ H : ℕ in atTop,
      (∫⁻ w, scoreTail H C w (τ * walkLength H C) ∂marksLaw H C D) ≤
        ENNReal.ofReal (K * Real.exp (-D * τ * walkLength H C * logLogHeight H))

def tailTypicalStatement : Prop :=
  ∀ C D τ : ℝ, 1 < D → D + 20 < C → 0 < τ → 8 < D * τ →
    Tendsto (fun H : ℕ => marksLaw H C D
      {w | ENNReal.ofReal (Real.exp (-6 * walkLength H C * logLogHeight H)) <
        scoreTail H C w (τ * walkLength H C)}) atTop (𝓝 0)

end

end OrdinaryV89.CodingScoresSpec
