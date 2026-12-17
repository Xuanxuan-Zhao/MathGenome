import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.NormalizeData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BasisProbability
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SwitchCube

open scoped BigOperators InnerProductSpace

namespace ArithmeticShiftLaws.DenseCubeSpec

open CoreSpec MaxDetScaleSpec BalancedColour.Specs BandDetectionSpec
  BinExperimentSpec SwitchLawSpec SwitchCubeSpec NormalizeDataSpec BasisProbability

/-- For the chosen normalization, any dense set contains the whole switch cube
with a common exceptional part and the stated geometric bounds on its edges. -/
noncomputable def denseCubeStatement : Prop := by
  classical
  exact ∀ {N D m : ℕ} {ε α β ηmin M V : ℝ} {w : ℝ → ℝ} {initial : Finset ℕ}
    {a : ℕ → Row m} (data : Normalization N D m ε α β ηmin M V w initial a),
    0 < N → 0 < D → 0 < ε → α < β → β < 1 / 4 → 0 < ηmin → IsBinWindow w →
    (((Finset.Icc 1 N).filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n).card : ℝ)
      ≤ ε * N / 2 →
    0 < data.d →
    let P := primePool N α data.exceptions
    ∀ (scale : PositiveScale N D ε β ηmin w P data.coordinates.labels data.B data.H)
      (E : Finset ℕ), E ⊆ Finset.Icc 1 N → ε * N ≤ (E.card : ℝ) →
    ∀ direction : Row data.d,
      ∃ (sample : SwitchSample scale.k) (second : Fin scale.k → ℕ),
        let n := cubeVertex sample second
        let F := primeContribution P data.coordinates.labels
        let Y := fun t => matrixMul data.B (F t)
        let Δ := fun i => matrixMul data.B (F (second i) - F (sample.2.2 i))
        (∀ e, n e ∈ E ∧ primePart data.exceptions (n e) = sample.1 ∧
          Y (n e) = Y (n (fun _ => false)) + ∑ i, if e i then Δ i else 0) ∧
        (∀ S : Finset (Fin scale.k), S.card = data.d →
          BasisGood (scale.η / (2 * data.d)) (fun i : S => Δ i)) ∧
        (∀ i, scale.η * ‖direction‖ ≤ |⟪direction, Δ i⟫_ℝ|)

end ArithmeticShiftLaws.DenseCubeSpec
