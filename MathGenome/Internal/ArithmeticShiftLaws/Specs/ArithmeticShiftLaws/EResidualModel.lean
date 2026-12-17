import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EData

open Filter
open scoped Topology

namespace ArithmeticShiftLaws.EResidualModelSpec

open EDataSpec

/-- The full squared prime distance stays bounded at the dilated cutoff. -/
def boundedAtScaleStatement : Prop :=
  ∀ (N : ℕ → ℕ) (f : ℕ → CompletePhase) (α C : ℝ),
    0 < α → CoreSpec.IsCutoffSequence N →
    (∀ j, CharacterPhaseSpec.primeDistance (N j) (f j) 1 ≤ C) →
    ∀ j, CharacterPhaseSpec.primeDistance ⌊α * (N j : ℝ)⌋₊ (f j) 1 ≤ C + 4 * α

/-- The nonzero-coefficient branch on any sequence of rows, including a
reindexed extraction. The approximation in the annulus is uniform in n. -/
def nonzeroModelStatement : Prop :=
  ∀ (select : TieRule), IsTieRule select →
    ∀ (N : ℕ → ℕ) (f : ℕ → CompletePhase) (α : ℝ),
      0 < α → CoreSpec.IsCutoffSequence N →
      ShiftLimits.Phase.PrimeConvergence f →
      ShiftLimits.Phase.BoundedPrimeDistance N f →
      let X : ℕ → ℕ := fun j => ⌊α * (N j : ℝ)⌋₊
      let a := fun j => select (f j) (X j : ℝ)
      let c := fun j => coefficient (f j).toArithmeticSequence (X j : ℝ) (a j)
      let g := fun j => model (f j).toArithmeticSequence (X j : ℝ) (a j)
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ ≤ ‖c j‖) →
      (∀ᶠ j in atTop, (a j).xi = LocalUniformity.ModelSpec.zeroPair.xi) ∧
      Tendsto (fun j => (a j).tau) atTop (𝓝 0) ∧
      ∃ w : ℕ → CompletePhase,
        (∀ j p, p.Prime → w j p =
          if (p : ℝ) ≤ roughCutoff (X j : ℝ) then
            f j p * CharacterPhaseSpec.twist (-(a j).tau) p else 1) ∧
        ShiftLimits.Phase.PrimeConvergence w ∧
        (∀ᶠ j in atTop, ∀ n : ℕ, 0 < n →
          g j n = (CharacterPhaseSpec.twist (a j).tau * w j).toArithmeticSequence n) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ n : ℕ, X j < n → n ≤ 3 * X j →
          ‖g j n - (CharacterPhaseSpec.twist (a j).tau (X j) : ℂ) * (w j n : ℂ)‖ < ε)

/-- A coefficient tending to zero makes the model contribution uniformly
negligible over all positive integers. This holds at arbitrary scales. -/
def negligibleModelStatement : Prop :=
  ∀ (select : TieRule) (f : ℕ → CompletePhase) (X : ℕ → ℝ),
    let a := fun j => select (f j) (X j)
    let c := fun j => coefficient (f j).toArithmeticSequence (X j) (a j)
    let g := fun j => model (f j).toArithmeticSequence (X j) (a j)
    Tendsto (fun j => ‖c j‖) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ n : ℕ, 0 < n → ‖c j * g j n‖ < ε

end ArithmeticShiftLaws.EResidualModelSpec
