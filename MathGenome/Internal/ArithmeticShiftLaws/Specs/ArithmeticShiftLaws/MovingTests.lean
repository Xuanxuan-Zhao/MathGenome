import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PolyStability
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MarkTests

namespace ArithmeticShiftLaws.MovingTestsSpec

open CoreSpec MaxDetScaleSpec PhaseClassSpec AffineSignCount

/-- The two indicators retain strict positivity and exact equality, respectively. -/
noncomputable def positiveIndicator (x : ℝ) : ℂ := by
  classical
  exact if 0 < x then 1 else 0

noncomputable def zeroIndicator (x : ℝ) : ℂ := by
  classical
  exact if x = 0 then 1 else 0

/-- Evaluation uses the real coordinates of the additive vector. -/
noncomputable def value {m : ℕ} (p : MvPolynomial (Fin m) ℝ) (x : Row m) : ℝ :=
  MvPolynomial.eval (fun i => x i) p

/-- A fixed bound on the degree suffices for either comparison, even when both
the additive vector and the polynomial vary with the cutoff. -/
def movingComparisonsStatement : Prop :=
  ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (m D : ℕ)
    (A : ℕ → ℕ → Row m) (P : ℕ → MvPolynomial (Fin m) ℝ),
    (∀ j, IsAdditive (A j)) → (∀ j, (P j).totalDegree ≤ D) →
    ∀ test : Bool,
      let T := fun j n => (if test then positiveIndicator else zeroIndicator) (value (P j) (A j n))
      IsPhaseApproximable N T ∧ InPhaseApproximationClass N hN T

/-- A fixed Boolean rule may use the three-way signs of a fixed finite family.
In particular it can use the strict-positivity and equality bits of each
polynomial. The joint comparisons need no bounds on the polynomial values. -/
def movingBooleanTestsStatement : Prop :=
  ∀ (N : ℕ → ℕ) (hN : IsCutoffSequence N) (m D k : ℕ)
    (A : ℕ → ℕ → Row m) (P : Fin k → ℕ → MvPolynomial (Fin m) ℝ),
    (∀ j, IsAdditive (A j)) → (∀ i j, (P i j).totalDegree ≤ D) →
    ∀ rule : (Fin k → Bool × Bool) → Bool,
      let T := fun j n => if rule (fun i => threeWaySign (value (P i j) (A j n))) then
        (1 : ℂ) else 0
      IsPhaseApproximable N T ∧ InPhaseApproximationClass N hN T

end ArithmeticShiftLaws.MovingTestsSpec
