import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Normalization
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeParts

open scoped BigOperators InnerProductSpace

namespace ArithmeticShiftLaws.PolyStabilitySpec

open CoreSpec PrimePartsSpec BalancedColour.Specs BinExperimentSpec MaxDetScaleSpec
  NormalizeDataSpec WideAnnulusSpec

noncomputable section

/-- The replacement keeps every small-prime power value and extends the other
prime values linearly in the exponent. -/
def replaceLargePowers {m : ℕ} (y : ℕ) (A : ℕ → Row m) : ℕ → Row m :=
  primePowerSum ∅ fun p k => if p ≤ y then A (p ^ k) else k • A p

/-- The added zero coordinate permits the common normalization in every
ambient dimension, including zero. -/
def pad {m : ℕ} (x : Row m) : Row (m + 1) :=
  WithLp.toLp 2 (Fin.lastCases 0 (fun i => x i))

def unpad {m : ℕ} (x : Row (m + 1)) : Row m :=
  WithLp.toLp 2 (fun i => x i.castSucc)

/-- Normalization and relative perturbation stability for additive exponential
polynomials on the positive prefix. The second exceptional set concerns only
the perturbation of the polynomial after the large-prime replacement. -/
def polyStabilityStatement : Prop := by
  classical
  exact ∀ (m D : ℕ) (ε : ℝ), 0 < ε → ε < 1 / 4 →
    ∃ (y : ℕ) (α β ηmin M V ρ : ℝ) (N₀ : ℕ) (w : ℝ → ℝ)
      (Cfixed : ∀ l L : ℝ, 0 < l → l < L → ℝ) (Cgrow : ℝ),
      0 < α ∧ α < β ∧ β < 1 / 4 ∧ 0 < ηmin ∧ 0 < M ∧ 0 < V ∧
      0 < ρ ∧ 3 ≤ N₀ ∧ IsBinWindow w ∧
      (∀ l L hl hlL, 0 < Cfixed l L hl hlL) ∧ 0 < Cgrow ∧
      ∀ N ≥ N₀, ∀ (A : ℕ → Row m), IsAdditive A →
        let A' := replaceLargePowers y A
        let initial := N.primesLE.filter (· ≤ y)
        let a := fun p => pad (A p)
        IsAdditive A' ∧
        (∀ p k : ℕ, p.Prime → 0 < k →
          A' (p ^ k) = if p ≤ y then A (p ^ k) else k • A p) ∧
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
                (∀ r, (q r).totalDegree ≤ D) ∧
                (∀ r v, evaluate (q r) v =
                  (Real.exp ⟪t, A' r⟫_ℝ : ℂ) * evaluate p (J v + A' r)) ∧
                (∀ n ∈ Finset.Icc 1 N, (Real.exp ⟪t, A' n⟫_ℝ : ℂ) * evaluate p (A' n) =
                  (Real.exp ⟪direction, Y n⟫_ℝ : ℂ) * evaluate (q (r n)) (Y n)) ∧
                ∃ bad : Finset ℕ, bad ⊆ Finset.Icc 1 N ∧ (bad.card : ℝ) < ε * N ∧
                  (∀ n ∈ Finset.Icc 1 N \ bad, ∀ u : Row data.d, ‖u‖ ≤ ρ →
                    ‖evaluate (q (r n)) (Y n + u) - evaluate (q (r n)) (Y n)‖ ≤
                      (‖u‖ / ρ) * ‖evaluate (q (r n)) (Y n)‖) ∧
                  (0 < data.d →
                    (∀ (l L : ℝ) (hl : 0 < l) (hlL : l < L), Cfixed l L hl hlL < ‖direction‖ →
                      proportion N r Y q direction l L < ε) ∧
                    (Cgrow < ‖direction‖ → ∀ γ : ℝ, 0 < γ → γ ≤ ηmin / 4 →
                      proportion N r Y q direction
                        (Real.exp (-γ * ‖direction‖)) (Real.exp (γ * ‖direction‖)) < ε))

end
end ArithmeticShiftLaws.PolyStabilitySpec
