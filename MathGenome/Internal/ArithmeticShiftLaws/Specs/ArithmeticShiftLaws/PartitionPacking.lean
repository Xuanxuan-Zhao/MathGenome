import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AffineSignCount
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Floor.Semiring

open scoped BigOperators

namespace ArithmeticShiftLaws.PartitionPacking

abbrev Point (a : ℕ) := Fin a → ℝ
abbrev OtherPoints (n a : ℕ) (j : Fin n) := {i : Fin n // i ≠ j} → Point a

/-- A Boolean rule on the signs of the polynomial differences. Each pair
records strict negativity and strict positivity, so it also determines equality. -/
noncomputable def booleanSection {n a r : ℕ} (j : Fin n)
    (p : Fin r → MvPolynomial (Fin n × Fin a) ℝ)
    (rule : (Fin r → Bool × Bool) → Bool) (x : Point a) (y : OtherPoints n a j) :
    Bool := by
  classical
  exact rule fun k => AffineSignCount.threeWaySign
    (MvPolynomial.eval (fun i => if h : i.1 = j then x i.2 else y ⟨i.1, h⟩ i.2) (p k))

/-- The mass on which two Boolean sections disagree under a finite law. -/
def disagreement {Y : Type} [Fintype Y] (w : Y → ℝ) (f g : Y → Bool) : ℝ :=
  ∑ y, if f y ≠ g y then w y else 0

/-- Sample size for distinguishing a separated family of sections. -/
noncomputable def sampleSize (m : ℕ) (δ : ℝ) : ℕ :=
  ⌈3 * Real.log ((m : ℝ) + 1) / δ⌉₊

namespace Specs

/-- The bound holds even over all real values of the selected variable and
for repeated sample points, hence for every restriction to finite supports. -/
def PolynomialTraces : Prop :=
  ∀ n a r D : ℕ, ∃ C : ℕ, ∀ (j : Fin n)
    (p : Fin r → MvPolynomial (Fin n × Fin a) ℝ),
    (∀ k, (p k).totalDegree ≤ D) →
    ∀ (rule : (Fin r → Bool × Bool) → Bool) (q : ℕ) (ys : Fin q → OtherPoints n a j),
      (AffineSignCount.traces (fun _ => True)
        (fun x i => booleanSection j p rule x (ys i))).card ≤ C * (q + 1) ^ C

/-- A positive-mass independent sample distinguishes all members of a separated family. -/
def SeparatingSample : Prop :=
  ∀ {Y M : Type} [Fintype Y] [Fintype M] (w : Y → ℝ),
    (∀ y, 0 ≤ w y) → (∑ y, w y) = 1 →
    ∀ (δ : ℝ), 0 < δ → ∀ (f : M → Y → Bool),
      (∀ i j, i ≠ j → δ ≤ disagreement w (f i) (f j)) →
      ∃ ys : Fin (sampleSize (Fintype.card M) δ) → Y,
        0 < (∏ t, w (ys t)) ∧ Function.Injective (fun i t => f i (ys t))

/-- The packing bound is uniform in the polynomials, supports and finite law
of the other variables. The law can be an arbitrary joint law. -/
def PolynomialPacking : Prop :=
  ∀ (n a r D : ℕ) (δ : ℝ), 0 < δ → ∃ B : ℕ,
    ∀ (j : Fin n) (p : Fin r → MvPolynomial (Fin n × Fin a) ℝ),
      (∀ k, (p k).totalDegree ≤ D) →
      ∀ (rule : (Fin r → Bool × Bool) → Bool)
        {Y M : Type} [Fintype Y] [Fintype M]
        (w : Y → ℝ), (∀ y, 0 ≤ w y) → (∑ y, w y) = 1 →
        ∀ (y : Y → OtherPoints n a j) (x : M → Point a),
          (∀ i l, i ≠ l → δ ≤ disagreement w
            (fun t => booleanSection j p rule (x i) (y t))
            (fun t => booleanSection j p rule (x l) (y t))) →
          Fintype.card M ≤ B

end Specs
end ArithmeticShiftLaws.PartitionPacking
