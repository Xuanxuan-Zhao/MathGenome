import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PolyStability

open scoped InnerProductSpace

namespace ArithmeticShiftLaws.TestStabilitySpec

open CoreSpec PrimePartsSpec BalancedColour.Specs BinExperimentSpec MaxDetScaleSpec
  NormalizeDataSpec WideAnnulusSpec PolyStabilitySpec

noncomputable section

/-- The exponential polynomial at the specified point in the normalized coordinates. -/
def expPolyValue {d : ℕ} (direction : Row d) (q : Polynomial d) (v : Row d) : ℂ :=
  (Real.exp ⟪direction, v⟫_ℝ : ℂ) * evaluate q v

/-- Compactly supported tests are stable under perturbations of the normalized coordinate
on a single set of original integers, uniformly in the additive data, row and polynomial.
The good set also avoids every modification of the original additive function. -/
def testStabilityStatement : Prop := by
  classical
  exact ∀ (m D : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 4 →
    ∀ φ : ℂ → ℂ, Continuous φ → HasCompactSupport φ →
    ∃ (y : ℕ) (α β ηmin M V ρ κ : ℝ) (N₀ : ℕ) (w : ℝ → ℝ),
      0 < α ∧ α < β ∧ β < 1 / 4 ∧ 0 < ηmin ∧ 0 < M ∧ 0 < V ∧
      0 < ρ ∧ 0 < κ ∧ κ ≤ ρ / 2 ∧ 3 ≤ N₀ ∧ IsBinWindow w ∧
      ∀ N ≥ N₀, ∀ (A : ℕ → Row m), IsAdditive A →
        let A' := replaceLargePowers y A
        let initial := N.primesLE.filter (· ≤ y)
        let a := fun p => pad (A p)
        IsAdditive A' ∧
        (((Finset.Icc 1 N).filter fun n => A' n ≠ A n).card : ℝ) ≤ ε * N ∧
        ∃ data : Normalization N (max 1 D) (m + 1) ε α β ηmin M V w initial a,
          let P := primePool N α data.exceptions
          let r := primePart data.exceptions
          let Y := fun n => matrixMul data.B (primeContribution P data.coordinates.labels n)
          ∃ J : Row data.d →ₗ[ℝ] Row m,
            Function.Injective J ∧
            LinearMap.range J = Submodule.span ℝ (Set.range fun p : P => A p.val) ∧
            (∀ v, J (matrixMul data.B v) = unpad (data.coordinates.inclusion v)) ∧
            (data.d = 0 → ∀ n, primeContribution P A n = 0) ∧
            (∀ n ∈ Finset.Icc 1 N, A' n = J (Y n) + A' (r n)) ∧
            ∀ (t : Row m) (p : Polynomial m), p.totalDegree ≤ D →
              ∃ (direction : Row data.d) (q : ℕ → Polynomial data.d),
                (∀ v, ⟪direction, v⟫_ℝ = ⟪t, J v⟫_ℝ) ∧
                (∀ j, (q j).totalDegree ≤ D) ∧
                (∀ j v, evaluate (q j) v =
                  (Real.exp ⟪t, A' j⟫_ℝ : ℂ) * evaluate p (J v + A' j)) ∧
                ∃ good : Finset ℕ, good ⊆ Finset.Icc 1 N ∧
                  (1 - 3 * ε) * (N : ℝ) ≤ (good.card : ℝ) ∧
                  (∀ n ∈ good, A' n = A n ∧
                    expPolyValue direction (q (r n)) (Y n) = expPolyValue t p (A n) ∧
                    ∀ u : Row data.d, ‖u‖ ≤ κ →
                      ‖φ (expPolyValue direction (q (r n)) (Y n + u)) -
                        φ (expPolyValue t p (A n))‖ ≤ ε) ∧
                  (∀ n u, q (r n) = 0 ∨ data.d = 0 →
                    expPolyValue direction (q (r n)) (Y n + u) =
                      expPolyValue direction (q (r n)) (Y n))

end
end ArithmeticShiftLaws.TestStabilitySpec
