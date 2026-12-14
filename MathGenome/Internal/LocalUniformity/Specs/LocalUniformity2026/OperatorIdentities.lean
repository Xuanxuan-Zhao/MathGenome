import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ops

open Filter MeasureTheory

namespace LocalUniformity.OperatorIdentitiesSpec

open DownSpec OpsSpec QuantSpec WeightMomSpec PairingSpec AtomExchangeSpec

noncomputable section

abbrev downExpression (primes : Finset ℕ) (ν : ℕ → ℝ) (α : ℕ → ℂ) :
    Expression → Expression :=
  applyTermwise (down primes ν α)

abbrev upExpression (Y P A B : ℝ) (U : ℕ → ℝ → GridArray → IntegerSequence)
    (α : ℕ → ℂ) (j : ℕ) : Expression → Expression :=
  applyTermwise (up (locationRange (levelScale Y P (j + 1)) (A / 4) (B * 4)) (U j) α)

/-- Pairing of representatives evaluated from formal lists of terms. -/
def expressionPairing (θ : ℝ) (W : ℤ → ℝ) (a b : Expression) : ℂ :=
  pairing θ W (evaluate a) (evaluate b)

def expressionNorm (θ : ℝ) (W : ℤ → ℝ) (a : Expression) : ℝ :=
  sampleNorm θ W (evaluate a)

/-- §7.1. The exchanges are selected simultaneously, before the expressions.
The selection range contains the locations reached in the two-step identities.
The common error can depend on the fixed support and coefficient budget. -/
def approximateIdentitiesStatement.{w} : Prop :=
  ∀ {ι : Type w} (l : Filter ι) (t h P X Y R : ι → ℝ)
    (band old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (α : ι → ℕ → ℂ) (A B : ℝ) (s : ℕ)
    {G : NilpotentLieGroup.{0,0}} {k d : ℕ} {M : FilteredNilmanifold G k}
    (basis : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable basis F →
    LocalScale l t h P X band ν →
    (useOld = true → PreviousPrimeBand l t h R old μ) →
    (∀ᶠ i in l, bandLaw (t i) (P i) (band i) (ν i) ∧ ∀ p ∈ band i, ‖α i p‖ ≤ 1) →
    0 < A → A ≤ B → 2 ≤ s →
    (∀ᶠ i in l, 0 < Y i) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l,
      X i * Real.log (X i) ^ (-C) ≤ Y i ∧ Y i ≤ X i * Real.log (X i) ^ C) →
    ∃ (e : ι → ℕ → ℝ → ℝ) (U : ι → ℕ → ℝ → GridArray → IntegerSequence),
      (∀ᶠ i in l, ∀ j, 1 ≤ j → j ≤ s + 1 →
        IsExchangeSelection F
          (locationRange (levelScale (Y i) (P i) (j + 1)) (A / 4) (B * 4))
          (window (h i / Y i)) (band i) (ν i)
          (previousGridWeight (oldLaw useOld old μ i)) (e i j) (U i j)) ∧
      (∀ j, 1 ≤ j → j ≤ s + 1 →
        Negligible l t (fun i =>
          ∫ z in locationRange (levelScale (Y i) (P i) (j + 1)) (A / 4) (B * 4),
            e i j z ∂locationMeasure)) ∧
      ∀ C : ℝ, 0 ≤ C → ∃ δ : ι → ℝ, Negligible l t δ ∧
        ∀ᶠ i in l,
          let θ := h i / Y i
          let W := previousGridWeight (oldLaw useOld old μ i)
          let D := downExpression (band i) (ν i) (α i)
          let V := upExpression (Y i) (P i) A B (U i) (α i)
          let ip := expressionPairing θ W
          let norm := expressionNorm θ W
          let test := fun j (a : Expression) =>
            cost a ≤ Real.exp (C * wordBudget (t i)) ∧
              ∀ term ∈ a, isUnitTest F θ (Y i) (P i) j A B term.2
          ∀ j, 1 ≤ j → j ≤ s + 1 → ∀ a, test j a →
            (∀ c, test (j + 1) c → ‖ip a (D c) - ip (V j a) c‖ ≤ δ i) ∧
            (∀ b, test j b → ‖ip (D a) (D b) - ip (V j a) (V j b)‖ ≤ δ i) ∧
            norm (D a) ^ 2 ≤ norm a ^ 2 + δ i ∧
            norm (V j a) ^ 2 ≤ norm a ^ 2 + δ i ∧
            (2 ≤ j →
              sampleNorm θ W (evaluate (V (j - 1) (D a)) - evaluate (D (V j a))) ≤ δ i)

end
end LocalUniformity.OperatorIdentitiesSpec
