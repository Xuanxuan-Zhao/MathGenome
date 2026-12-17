import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PartitionPacking

open scoped BigOperators

namespace ArithmeticShiftLaws.SeparatePartitions

open PartitionPacking (Point)

/-- Evaluation of a Boolean combination of polynomial comparisons by the
signs of the polynomial differences. -/
noncomputable def polynomialTest {n a r : ℕ}
    (p : Fin r → MvPolynomial (Fin n × Fin a) ℝ)
    (rule : (Fin r → Bool × Bool) → Bool) (x : Fin n → Point a) : Bool :=
  rule fun k => AffineSignCount.threeWaySign (MvPolynomial.eval (fun i => x i.1 i.2) (p k))

/-- The probability mass of a tuple under independent finite laws. -/
def productWeight {n : ℕ} {X : Fin n → Type} (w : ∀ j, X j → ℝ)
    (x : ∀ j, X j) : ℝ :=
  ∏ j, w j (x j)

namespace Specs

/-- A single test admits a bounded partition of each support and a Boolean table
of the corresponding cell indices. The support types carry their real marks. -/
def SingleTest : Prop :=
  ∀ (n a r D : ℕ) (δ : ℝ), 0 < δ → ∃ K : ℕ,
    ∀ (X : Fin n → Type) [∀ j, Fintype (X j)]
      (mark : ∀ j, X j → Point a) (w : ∀ j, X j → ℝ),
      (∀ j x, 0 ≤ w j x) → (∀ j, ∑ x, w j x = 1) →
      ∀ (p : Fin r → MvPolynomial (Fin n × Fin a) ℝ),
        (∀ k, (p k).totalDegree ≤ D) →
        ∀ (rule : (Fin r → Bool × Bool) → Bool),
          ∃ (cell : ∀ j, X j → Fin K) (table : (Fin n → Fin K) → Bool),
            PartitionPacking.disagreement (productWeight w)
              (fun x => polynomialTest p rule (fun j => mark j (x j)))
              (fun x => table (fun j => cell j (x j))) < δ

/-- One collection of separate partitions suffices for a whole list.
The error is the probability that any table gives a wrong answer. -/
def SimultaneousPartitions : Prop :=
  ∀ (n a r D L : ℕ) (δ : ℝ), 0 < δ → ∃ K : ℕ,
    ∀ (X : Fin n → Type) [∀ j, Fintype (X j)]
      (mark : ∀ j, X j → Point a) (w : ∀ j, X j → ℝ),
      (∀ j x, 0 ≤ w j x) → (∀ j, ∑ x, w j x = 1) →
      ∀ (p : Fin L → Fin r → MvPolynomial (Fin n × Fin a) ℝ),
        (∀ l k, (p l k).totalDegree ≤ D) →
        ∀ (rule : Fin L → (Fin r → Bool × Bool) → Bool),
          ∃ (cell : ∀ j, X j → Fin K) (table : (Fin n → Fin K) → Fin L → Bool),
            (∑ x : (∀ j, X j), if ∃ l, polynomialTest (p l) (rule l)
                (fun j => mark j (x j)) ≠ table (fun j => cell j (x j)) l
              then productWeight w x else 0) < δ

end Specs
end ArithmeticShiftLaws.SeparatePartitions
