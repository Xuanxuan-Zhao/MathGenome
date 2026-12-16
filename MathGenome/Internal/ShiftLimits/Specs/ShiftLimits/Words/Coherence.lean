import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.CodeBound

open MeasureTheory

namespace ShiftLimits.CoherenceSpec

open ProcessSpec EntropySpec ArcSpec CodeBoundSpec

noncomputable section

/-- The one-site law of the phase after removing the phase specified by its label. -/
def phaseResidualLaw {L : Type*} [MeasurableSpace L]
    (Γ : ProcessLaw (Circle × L)) (c : L → Circle) : ProbabilityMeasure Circle :=
  Γ.map (fun x => (x 0).1 * (c (x 0).2)⁻¹)

/-- Expected squared arc distance from the conditional law to the rotated residual law. -/
def conditionalRotationError {L : Type*} [MeasurableSpace L] [Fintype L]
    (α : ℝ) (Γ : ProcessLaw (Circle × L)) (c : L → Circle) : ℝ :=
  ∑ b, (Γ : Measure (Path (Circle × L))).real ((fun x => (x 0).2) ⁻¹' {b}) *
    arcDistance α
      (labelConditionalLaw Γ (fun x => (x 0).1)
        (measurable_fst.comp (measurable_pi_apply 0)) (fun x => (x 0).2) b)
      (rotateLaw (c b) (phaseResidualLaw Γ c)) ^ 2

abbrev phaseResidualLawType := type_of% @phaseResidualLaw
abbrev conditionalRotationErrorType := type_of% @conditionalRotationError

/-- Both comparisons in the coherence estimate for two finite phase processes.
The labels may be the finite subtypes of the circle used by each process, with
the inclusion maps as the phase assignments. -/
def conditionalLawCoherenceStatement : Prop :=
  ∀ {L M : Type*} [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]
    [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype M]
    (α : ℝ), IsArcLength α →
    ∀ (Γ : ProcessLaw (Circle × (L × M))), Stationary Γ →
    ∀ (c : L → Circle) (d : M → Circle),
    let B := secondProcessMarginal Γ
    let hL := entropyRate (firstProcessMarginal B)
    let hM := entropyRate (secondProcessMarginal B)
    let J := arcEntropyRate α (firstProcessMarginal Γ)
    let cj := c ∘ Prod.fst
    let ck := d ∘ Prod.snd
    (2 / Real.log 2) * conditionalRotationError α Γ cj ≤
      arcEntropy α (phaseResidualLaw Γ cj) - J + hL + hM ∧
    (2 / Real.log 2) * conditionalRotationError α Γ ck ≤
      arcEntropy α (phaseResidualLaw Γ ck) - J + hL + hM

/-- On the diagonal the pair of labels has the same information as a single
label. The bound uses its entropy rate once. -/
def conditionalLawCoherenceDiagonalStatement : Prop :=
  ∀ {L : Type*} [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]
    (α : ℝ), IsArcLength α →
    ∀ (Γ : ProcessLaw (Circle × L)), Stationary Γ →
    ∀ (c : L → Circle),
    (2 / Real.log 2) * conditionalRotationError α Γ c ≤
      arcEntropy α (phaseResidualLaw Γ c) - arcEntropyRate α (firstProcessMarginal Γ) +
        entropyRate (secondProcessMarginal Γ)

end

end ShiftLimits.CoherenceSpec
