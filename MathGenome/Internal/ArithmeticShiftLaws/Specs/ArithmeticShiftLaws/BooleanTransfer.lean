import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ApproxB
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MovingTests
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseTransfer

open Filter MeasureTheory

namespace ArithmeticShiftLaws.BooleanTransferSpec

open CoreSpec ShiftLawSpec FixedProblemSpec PhaseClassSpec ResidueSpecs
open MovingTestsSpec MaxDetScaleSpec AffineSignCount

universe u
noncomputable section

/-- Indicators are scalar, and an algebraic observation retains its full vector. -/
abbrev Alphabet : Option ℕ → Type
  | none => ℂ
  | some r => Fin r → ℂ

instance (s : Option ℕ) : NormedAddCommGroup (Alphabet s) := by
  cases s with
  | none => exact inferInstanceAs (NormedAddCommGroup ℂ)
  | some r => exact inferInstanceAs (NormedAddCommGroup (Fin r → ℂ))

instance (s : Option ℕ) : NormedSpace ℂ (Alphabet s) := by
  cases s with
  | none => exact inferInstanceAs (NormedSpace ℂ ℂ)
  | some r => exact inferInstanceAs (NormedSpace ℂ (Fin r → ℂ))

instance (s : Option ℕ) : FiniteDimensional ℂ (Alphabet s) := by
  cases s with
  | none => exact inferInstanceAs (FiniteDimensional ℂ ℂ)
  | some r => exact inferInstanceAs (FiniteDimensional ℂ (Fin r → ℂ))

instance (s : Option ℕ) : MeasurableSpace (Alphabet s) := by
  cases s with
  | none => exact inferInstanceAs (MeasurableSpace ℂ)
  | some r => exact inferInstanceAs (MeasurableSpace (Fin r → ℂ))

instance (s : Option ℕ) : BorelSpace (Alphabet s) := by
  cases s with
  | none => exact inferInstanceAs (BorelSpace ℂ)
  | some r => exact inferInstanceAs (BorelSpace (Fin r → ℂ))

instance (s : Option ℕ) : SecondCountableTopology (Alphabet s) := by
  cases s with
  | none => exact inferInstanceAs (SecondCountableTopology ℂ)
  | some r => exact inferInstanceAs (SecondCountableTopology (Fin r → ℂ))

/-- The allowed rows share a cutoff sequence. Each algebra, multiplicative map,
output dimension, additive dimension, degree bound and Boolean rule is fixed
within its own row. The observing forms and polynomials may vary with the cutoff. -/
inductive IsMixedRow (N : ℕ → ℕ) (hN : IsCutoffSequence N) :
    (s : Option ℕ) → (ℕ → ℕ → Alphabet s) → Prop
  | algebraic {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
      (V : ℕ → A) (hV : IsMultiplicative V) (r : ℕ)
      (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
      (hL : IsTight N hN (fun j => observe V (L j))) :
      IsMixedRow N hN (some r) (fun j => observe V (L j))
  | comparison (m D : ℕ) (A : ℕ → ℕ → Row m)
      (P : ℕ → MvPolynomial (Fin m) ℝ)
      (hA : ∀ j, IsAdditive (A j)) (hP : ∀ j, (P j).totalDegree ≤ D) (test : Bool) :
      IsMixedRow N hN none
        (fun j n => (if test then positiveIndicator else zeroIndicator) (value (P j) (A j n)))
  | boolean (m D k : ℕ) (A : ℕ → ℕ → Row m)
      (P : Fin k → ℕ → MvPolynomial (Fin m) ℝ)
      (hA : ∀ j, IsAdditive (A j)) (hP : ∀ i j, (P i j).totalDegree ≤ D)
      (rule : (Fin k → Bool × Bool) → Bool) :
      IsMixedRow N hN none
        (fun j n => if rule (fun i => threeWaySign (value (P i j) (A j n))) then (1 : ℂ) else 0)

/-- Index the requested readings by any finite or countable set. Repeating the
same row at several indices allows any selection of fixed lifts, including
the unlifted row at divisor one. The marks use the same sample as every reading. -/
def mixedMarkedTransferStatement : Prop :=
  fixedPhaseProductValue →
  ∀ {ι : Type} [Countable ι] (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (s : ι → Option ℕ) (F : ℕ → (i : ι) → ℕ → Alphabet (s i)) (D : ι → ℕ+),
    (∀ i, IsMixedRow.{u} (fun j => (N j : ℕ)) ⟨fun j => (N j).pos, hN⟩
      (s i) (fun j => F j i)) →
    ∀ (default : (i : ι) → Alphabet (s i))
      (μ : ProcessLaw (profiniteIntValue × ℝ × ((i : ι) → Alphabet (s i)))),
    IsExpandedMarkedShiftLimit default
      (fun j n i => divisibilityLift (D i) (F j i) n) N μ →
    ConditionalLawSpec.hasConditionalProductValue.{0, 0} μ

/-- The same joint conclusion for limits taken without recording the marks. -/
def mixedOrdinaryTransferStatement : Prop :=
  fixedPhaseProductValue →
  ∀ {ι : Type} [Countable ι] (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (s : ι → Option ℕ) (F : ℕ → (i : ι) → ℕ → Alphabet (s i)) (D : ι → ℕ+),
    (∀ i, IsMixedRow.{u} (fun j => (N j : ℕ)) ⟨fun j => (N j).pos, hN⟩
      (s i) (fun j => F j i)) →
    ∀ (default : (i : ι) → Alphabet (s i))
      (μ : ProcessLaw ((i : ι) → Alphabet (s i))),
    IsOrdinaryShiftLimit default
      (fun j n i => divisibilityLift (D i) (F j i) n) N μ →
    ConditionalLawSpec.hasConditionalProductValue.{0, 0} μ

end

end ArithmeticShiftLaws.BooleanTransferSpec
