import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Entropy
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Real.Irrational

open MeasureTheory Set

namespace ShiftLimits.ArcSpec

noncomputable section

/-- The admissible widths of the arc observations in Sections 4 and 42. -/
def IsArcLength (α : ℝ) : Prop :=
  Irrational α ∧ 0 < α ∧ α < 1 / 2

/-- Shortest angular distance in turns, including the value (1/2) at antipodes. -/
def angularDistance (z w : Circle) : ℝ :=
  |Complex.arg (↑(z / w) : ℂ)| / (2 * Real.pi)

/-- The base half-open arc, including the point at angle zero. -/
def halfOpenArc (α : ℝ) : Set Circle :=
  ProcessSpec.circleExp '' Ico 0 α

/-- The copy of the base arc starting at (u). -/
def translatedArc (α : ℝ) (u : Circle) : Set Circle :=
  (fun z => u * z) '' halfOpenArc α

/-- The probability (p_μ(u)) of a hit at the fixed start (u). -/
def arcProbability (α : ℝ) (μ : ProbabilityMeasure Circle) (u : Circle) : ℝ :=
  (μ : Measure Circle).real (translatedArc α u)

/-- The Haar average (F) of the binary entropy at a fixed arc start. -/
def arcEntropy (α : ℝ) (μ : ProbabilityMeasure Circle) : ℝ :=
  ∫ u, EntropySpec.binaryEntropy (arcProbability α μ u)
    ∂(ProcessSpec.circleHaar : Measure Circle)

/-- The Haar (L^2) distance between the two arc probability functions. -/
def arcDistance (α : ℝ) (μ ρ : ProbabilityMeasure Circle) : ℝ :=
  Real.sqrt (∫ u, (arcProbability α μ u - arcProbability α ρ u) ^ 2
    ∂(ProcessSpec.circleHaar : Measure Circle))

/-- The membership bits at a fixed word of arc starts. -/
def arcWordBits {m : ℕ} (α : ℝ) (u w : Fin m → Circle) : Fin m → Bool := by
  classical
  exact fun i => decide (w i ∈ translatedArc α (u i))

/-- Product Haar gives one independent start for each coordinate of the word. -/
def arcWordHaar (m : ℕ) : Measure (Fin m → Circle) :=
  Measure.pi (fun _ : Fin m => (ProcessSpec.circleHaar : Measure Circle))

/-- (J_m) on word laws. Compute the entropy with starts fixed before averaging. -/
def arcWordEntropy {m : ℕ} (α : ℝ) (μ : ProbabilityMeasure (Fin m → Circle)) : ℝ :=
  ∫ u, EntropySpec.letterEntropyBits (μ : Measure (Fin m → Circle)) (arcWordBits α u)
    ∂arcWordHaar m

/-- (J_m) on path laws uses the forward word starting at site zero. -/
def arcBlockEntropy (α : ℝ) (μ : ProcessSpec.ProcessLaw Circle) (m : ℕ) : ℝ :=
  arcWordEntropy α (ProcessSpec.wordLaw m μ)

/-- The arc entropy rate is the infimum of the normalized positive block entropies. -/
def arcEntropyRate (α : ℝ) (μ : ProcessSpec.ProcessLaw Circle) : ℝ :=
  ⨅ m : ℕ+, arcBlockEntropy α μ (m : ℕ) / (m : ℕ)

/-- The probability measure obtained by averaging a random probability measure. -/
def barycentre {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : ProbabilityMeasure Ω) (Λ : Ω → ProbabilityMeasure E)
    (hΛ : AEMeasurable Λ (P : Measure Ω)) : ProbabilityMeasure E :=
  ⟨(P : Measure Ω).bind (fun ω => (Λ ω : Measure E)), ⟨by
    have hcoe : Measurable (fun ν : ProbabilityMeasure E => (ν : Measure E)) :=
      measurable_subtype_coe
    have h : AEMeasurable (fun ω => (Λ ω : Measure E)) (P : Measure Ω) :=
      hcoe.comp_aemeasurable hΛ
    rw [Measure.bind_apply MeasurableSet.univ h]
    simp⟩⟩

/-- The barycentre averages the mass of every measurable set. -/
def barycentreApplyStatement : Prop :=
  ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : ProbabilityMeasure Ω) (Λ : Ω → ProbabilityMeasure E)
    (hΛ : AEMeasurable Λ (P : Measure Ω)) {s : Set E}, MeasurableSet s →
    (barycentre P Λ hΛ : Measure E) s = ∫⁻ ω, (Λ ω : Measure E) s ∂(P : Measure Ω)

set_option linter.checkUnivs false

abbrev IsArcLengthType := type_of% @IsArcLength
abbrev angularDistanceType := type_of% @angularDistance
abbrev halfOpenArcType := type_of% @halfOpenArc
abbrev translatedArcType := type_of% @translatedArc
abbrev arcProbabilityType := type_of% @arcProbability
abbrev arcEntropyType := type_of% @arcEntropy
abbrev arcDistanceType := type_of% @arcDistance
abbrev arcWordBitsType := type_of% @arcWordBits
abbrev arcWordHaarType := type_of% @arcWordHaar
abbrev arcWordEntropyType := type_of% @arcWordEntropy
abbrev arcBlockEntropyType := type_of% @arcBlockEntropy
abbrev arcEntropyRateType := type_of% @arcEntropyRate
abbrev barycentreType := type_of% @barycentre

end

end ShiftLimits.ArcSpec
