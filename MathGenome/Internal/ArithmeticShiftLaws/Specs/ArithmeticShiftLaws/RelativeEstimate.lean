import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DenseCube
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CubeInterpolation

namespace ArithmeticShiftLaws.RelativeEstimateSpec

open CoreSpec BalancedColour.Specs MaxDetScaleSpec BandDetectionSpec BinExperimentSpec
  SwitchLawSpec NormalizeDataSpec

/-- The radius in the relative differential estimate is uniform over the
chosen normalizations and over all families of exceptional-part polynomials. -/
noncomputable def relativeEstimateStatement : Prop := by
  classical
  exact ∀ (m D : ℕ), 0 < m → 0 < D → ∀ ηmin : ℝ, 0 < ηmin →
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ {N : ℕ} {ε α β M V : ℝ} {w : ℝ → ℝ} {initial : Finset ℕ}
        {a : ℕ → Row m} (data : Normalization N D m ε α β ηmin M V w initial a),
        0 < N → 0 < ε → α < β → β < 1 / 4 → IsBinWindow w →
        (((Finset.Icc 1 N).filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n).card : ℝ)
          ≤ ε * N / 2 →
        0 < data.d →
        ∀ P : ℕ → MvPolynomial (Fin data.d) ℂ, (∀ r, (P r).totalDegree ≤ D) →
          let f := fun (r : ℕ) (y : Row data.d) =>
            MvPolynomial.eval (fun i => (y i : ℂ)) (P r)
          let r := primePart data.exceptions
          let Y := fun n =>
            matrixMul data.B (primeContribution (primePool N α data.exceptions)
              data.coordinates.labels n)
          (((Finset.Icc 1 N).filter fun n =>
            P (r n) ≠ 0 ∧ ‖f (r n) (Y n)‖ ≤
              ∑ j ∈ Finset.Icc 1 D, ρ ^ j * ‖iteratedFDeriv ℝ j (f (r n)) (Y n)‖).card : ℝ)
            < ε * N

end ArithmeticShiftLaws.RelativeEstimateSpec
