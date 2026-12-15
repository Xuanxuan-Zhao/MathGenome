import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineMarginals
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

namespace OrdinaryV89.AffineWeakSpec

open AffineRecords AffineMarginalsSpec

/-- A cutoff in the compact record space. On positive finite times this is `u ≤ t`. -/
def cutoff {k : ℕ} (t : ℝ) : Set (Record k) :=
  {y | y.1 ≤ compactTime t}

def cutoffType := ∀ {k : ℕ}, ℝ → Set (Record k)

def cutoffTimeStatement : Prop :=
  ∀ {k : ℕ} {t : ℝ}, 0 < t → ∀ y : Record k, y ∈ positiveTime →
    (y ∈ cutoff t ↔ time y ≤ t)

def positiveRecordStatement : Prop :=
  ∀ {k : ℕ} {t : ℝ}, 0 < t → ∀ ρ : ProbabilityMeasure (Record k),
    (ρ : Measure (Record k)).map project = marginalLaw k t →
    ∃ μ : ProbabilityMeasure (PositiveRecord k),
      (μ : Measure (PositiveRecord k)).map Subtype.val = (ρ : Measure (Record k)) ∧
      (μ : Measure (PositiveRecord k)).map
        (fun y => (time y.val, y.val.2.1, y.val.2.2.1)) =
        (ProbabilityTheory.cond (volume : Measure ℝ) (Ioc 0 t)).prod
          (ProfiniteInt.haar.prod (phaseLaw k))

def weakLimitsStatement : Prop :=
  ∀ {k : ℕ} (v : Factors k) (N : ℕ → ℕ),
    (∀ l, 0 < N l) → Tendsto N atTop atTop →
    ∃ (φ : ℕ → ℕ) (M : ℝ → ProbabilityMeasure (Record k)), StrictMono φ ∧
      (∀ t : ℝ, 0 < t →
        (∀ f : Record k →ᵇ ℝ,
          Tendsto (fun l => ∫ y, f y ∂finiteLaw v (N (φ l) : ℝ) t) atTop
            (𝓝 (∫ y, f y ∂(M t : Measure (Record k))))) ∧
        (M t : Measure (Record k)).map project = marginalLaw k t ∧
        (∀ᵐ y ∂(M t : Measure (Record k)), y ∈ positiveTime) ∧
        (∀ s : ℝ, (M t : Measure (Record k)) (frontier (cutoff s)) = 0)) ∧
      (∀ s t : ℝ, 0 < s → s ≤ t →
        (M t : Measure (Record k)).restrict (cutoff s) =
          ENNReal.ofReal (s / t) • (M s : Measure (Record k))) ∧
      (∀ s t : ℝ, 0 < s → s ≤ t → ∀ f : Record k →ᵇ ℝ,
        Tendsto (fun l => ∫ y in cutoff s, f y ∂finiteLaw v (N (φ l) : ℝ) t) atTop
          (𝓝 (∫ y in cutoff s, f y ∂(M t : Measure (Record k)))))

end OrdinaryV89.AffineWeakSpec
