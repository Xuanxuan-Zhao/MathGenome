import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Dil
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Down

open Filter MeasureTheory Set
open scoped Topology

namespace LocalUniformity.StartSpec

noncomputable section

/-- The length scale associated to a stage parameter in (9.3). -/
def stageLength (t : ℝ) : ℝ := Real.exp (Real.exp t)

/-- The list is numbered in forward order, after at least one backward step.
Only the predecessors strictly between the bottom and the top failed the
stopping test. -/
def IsSchedule (X H : ℝ) (m : ℕ) (t : ℕ → ℝ) : Prop :=
  0 < m ∧
  t m = Real.log (Real.log (Real.log X)) ∧
  (∀ i ≤ m, 0 < t i) ∧
  (∀ i < m, t i = Real.log (t (i + 1)) ^ (2 : ℕ) ∧
    t (i + 1) = Real.exp (Real.sqrt (t i))) ∧
  stageLength (t 0) ≤ Real.sqrt H ∧
  ∀ i, 0 < i → i < m → Real.sqrt H < stageLength (t i)

def scheduleStatement : Prop :=
  ∀ (X H : ℕ → ℝ), DilSpec.TransferAdmissible X H →
    ∃ (m : ℕ → ℕ) (t : ℕ → ℕ → ℝ),
      Tendsto (fun j => t j 0) atTop atTop ∧
      Tendsto (fun j => stageLength (t j 0) / H j) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, IsSchedule (X j) (H j) (m j) (t j)

def initialTestStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ η₀ > 0, ∃ η₁ > 0,
      ∀ (X H : ℕ → ℝ) (r : ℕ → ArithmeticSequence),
      DilSpec.TransferAdmissible X H →
      (∀ᶠ j in atTop, OneBounded (r j) ∧
        η₀ * X j * H j ≤ AtomSpec.localUniformity F (r j) (X j) (H j)) →
      ∃ (m : ℕ → ℕ) (t : ℕ → ℕ → ℝ),
        Tendsto (fun j => t j 0) atTop atTop ∧
        Tendsto (fun j => stageLength (t j 0) / H j) atTop (𝓝 0) ∧
        ∀ᶠ j in atTop, IsSchedule (X j) (H j) (m j) (t j) ∧
          let θ := stageLength (t j 0) / X j
          ∃ a : DownSpec.Representative,
            DownSpec.isUnitTest (AtomSpec.conjugateObservable F) θ (X j) 1 1 1 3 a ∧
            η₁ ≤ ‖DownSpec.pairing θ (fun _ => 1) (fun _ => zeroExtend (r j)) a‖

end

end LocalUniformity.StartSpec
