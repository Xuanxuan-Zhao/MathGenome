import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.VaryingRecords
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineActions
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineInverseReadings

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace ShiftLimits.VaryingActionsSpec

open OrdinaryV89.AffineRecords
open OrdinaryV89.AffineActionsSpec (divisible)
open VaryingRecordsSpec (factorsOfPhases PrefixLimits oneFactors rowLaw)

noncomputable section

variable {k : ℕ}

/-- Restore the slope phase in every normalized reading. -/
def restoreSlopes (v : Fin k → Phase) (y : Record k) : Record k :=
  (y.1, y.2.1, y.2.2.1, fun j a b =>
    ⟨(v j a : ℂ) * (y.2.2.2 j a b : ℂ), by
      change ‖(v j a : ℂ) * (y.2.2.2 j a b : ℂ)‖ ≤ 1
      rw [norm_mul, Circle.norm_coe, one_mul]
      exact (y.2.2.2 j a b).property⟩)

def restoreSlopesType := ∀ {k : ℕ}, (Fin k → Phase) → Record k → Record k

def unnormalizedSample : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (v : Fin k → Phase) (N : ℝ) (n : ℕ)
    (ζ : Phases k) (j : Fin k) (a : ℕ+) (b : ℤ),
    ((restoreSlopes v (sample (factorsOfPhases hk v) N n ζ)).2.2.2 j a b : ℂ) =
      (ζ j : ℂ) * (v j).zeroExtend ((a : ℕ) * (n : ℤ) + b)

def samePrefixLimits : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (v : ℕ → Fin k → Phase) (N : ℕ → ℕ)
    (M : ℝ → ProbabilityMeasure (Record k)),
    (∀ l, 0 < N l) → Tendsto N atTop atTop →
    PrefixLimits (fun l => factorsOfPhases hk (v l)) N M →
    (∀ j, Phase.PrimeConvergence (fun l => v l j)) →
    ∀ t : ℝ, 0 < t → ∀ f : Record k →ᵇ ℝ,
    Tendsto (fun l => ∫ y, f y ∂(rowLaw (fun l => factorsOfPhases hk (v l)) N l t).map
      (restoreSlopes (v l))) atTop (𝓝 (∫ y, f y ∂(M t : Measure (Record k))))

def shiftInvariant : Prop :=
  ∀ {k : ℕ} (v : ℕ → Factors k) (N : ℕ → ℕ) (M : ℝ → ProbabilityMeasure (Record k)),
    (∀ l, 0 < N l) → Tendsto N atTop atTop → PrefixLimits v N M →
    ∀ t : ℝ, 0 < t → Measure.map shift (M t : Measure (Record k)) = M t

def dilationConditioned : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (v : ℕ → Fin k → Phase) (N : ℕ → ℕ)
    (M : ℝ → ProbabilityMeasure (Record k)),
    (∀ l, 0 < N l) → Tendsto N atTop atTop →
    PrefixLimits (fun l => factorsOfPhases hk (v l)) N M →
    (∀ j, Phase.PrimeConvergence (fun l => v l j)) →
    ∀ (t : ℝ) (c : ℕ+), 0 < t →
      Measure.map (dilate (oneFactors k hk) c) (M t : Measure (Record k)) =
        ProbabilityTheory.cond (M ((c : ℝ) * t) : Measure (Record k)) (divisible c)

def dilationShift : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (c : ℕ+),
    dilate (oneFactors k hk) c ∘ shift = shift^[(c : ℕ)] ∘ dilate (oneFactors k hk) c

def clopenDivisibility : Prop :=
  ∀ (k : ℕ) (c : ℕ+), IsClopen (divisible (k := k) c)

def readings : Prop :=
  ∀ {k : ℕ} (v : ℕ → Factors k) (N : ℕ → ℕ) (M : ℝ → ProbabilityMeasure (Record k)),
    Tendsto N atTop atTop → PrefixLimits v N M → ∀ (t : ℝ), 0 < t →
    ∀ᵐ y ∂(M t : Measure (Record k)),
      (∀ (j : Fin k) (a : ℕ+) (b : ℤ), ‖(y.2.2.2 j a b : ℂ)‖ = 1) ∧
      (∀ (j : Fin k) (a c : ℕ+) (b : ℤ),
        y.2.2.2 j (a * c) ((c : ℕ) * b) = y.2.2.2 j a b)

def inverseOnPrefixes : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (v : ℕ → Fin k → Phase) (N : ℕ → ℕ)
    (M : ℝ → ProbabilityMeasure (Record k)),
    (∀ l, 0 < N l) → Tendsto N atTop atTop →
    PrefixLimits (fun l => factorsOfPhases hk (v l)) N M →
    (∀ j, Phase.PrimeConvergence (fun l => v l j)) →
    ∀ (t : ℝ) (c : ℕ+), 0 < t →
    let D := dilate (oneFactors k hk) c
    let R := reverseDilation (oneFactors k hk) c
    let Q := ProbabilityTheory.cond (M ((c : ℝ) * t) : Measure (Record k)) (divisible c)
    Continuous (fun y : divisible (k := k) c => R y.val) ∧
      (∀ᵐ y ∂(M t : Measure (Record k)), R (D y) = y) ∧
      (∀ᵐ y ∂Q, D (R y) = y)

end

end ShiftLimits.VaryingActionsSpec
