import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ComplexShiftLimits.FiniteCompactificationSpec

noncomputable section

abbrev Disc := Metric.closedBall (0 : ℂ) 1

def radialType : Type := ℂ → Disc

/-- The radial compactification into the closed unit disc. -/
def radial : radialType := fun z =>
  ⟨z / ((1 + ‖z‖ : ℝ) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact (div_lt_one (by positivity)).2 (by linarith) |>.le⟩

def compactifyType.{u, v} : Type (max (u + 1) (v + 1)) :=
  {ι : Type u} → {M : Type v} → M × (ι → ℂ) → M × (ι → Disc)

/-- Compactify each complex coordinate while preserving the shared mark. -/
def compactify : compactifyType := fun x => (x.1, fun i => radial (x.2 i))

/-- Complex path coordinates may be indexed by `ℤ`, or by `ℤ × Fin s`
for finite-vector paths. A singleton mark gives the unmarked case. -/
def weakConvergenceStatement : Prop :=
  ∀ {ι : Type*} [Countable ι] {M : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] [TopologicalSpace.PseudoMetrizableSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (laws : ℕ → ProbabilityMeasure (M × (ι → ℂ)))
    (limit : ProbabilityMeasure (M × (ι → Disc))),
    Tendsto (fun n => (laws n).map compactify) atTop (𝓝 limit) →
    (∀ᵐ x ∂(limit : Measure (M × (ι → Disc))), ∀ i, ‖(x.2 i : ℂ)‖ < 1) →
    ∃ law : ProbabilityMeasure (M × (ι → ℂ)),
      law.map compactify = limit ∧ Tendsto laws atTop (𝓝 law)

def coordinateTightnessStatement : Prop :=
  ∀ {ι : Type*} [Countable ι] {M : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (laws : ℕ → ProbabilityMeasure (M × (ι → ℂ)))
    (limit : ProbabilityMeasure (M × (ι → ℂ))),
    Tendsto laws atTop (𝓝 limit) →
    ∀ (i : ι) (ε : ℝ≥0∞), 0 < ε →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ law ∈ insert limit (range laws),
        (law : Measure (M × (ι → ℂ))) {x | R < ‖x.2 i‖} ≤ ε

/-- One compact product of closed finite discs, with the entire compact mark,
has uniformly small complement for all laws in the family. -/
def simultaneousTightnessStatement : Prop :=
  ∀ {ι : Type*} [Countable ι] {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (laws : ℕ → ProbabilityMeasure (M × (ι → ℂ)))
    (limit : ProbabilityMeasure (M × (ι → ℂ))),
    Tendsto laws atTop (𝓝 limit) →
    ∀ (ε : ℝ≥0∞), 0 < ε →
      ∃ R : ι → ℝ, (∀ i, 0 ≤ R i) ∧
        IsCompact {x : M × (ι → ℂ) | ∀ i, ‖x.2 i‖ ≤ R i} ∧
        ∀ law ∈ insert limit (range laws),
          (law : Measure (M × (ι → ℂ))) {x | ∀ i, ‖x.2 i‖ ≤ R i}ᶜ ≤ ε

end

end ComplexShiftLimits.FiniteCompactificationSpec
