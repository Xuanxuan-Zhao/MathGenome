import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MarkTables
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseClass

open Filter
open scoped BigOperators

namespace ArithmeticShiftLaws.MarkTestsSpec

open CoreSpec MarkTables

/-- A finite family of tests of the marked exact prime powers in a prefix.
The bounds on the number and degree of the comparisons may depend on the count.
A decoder allows arbitrary functions of the complete comparison signs. -/
structure TestFamily (N : ℕ) (Q : Finset ℕ) (a L : ℕ) (r D : ℕ → ℕ)
    (T : Fin L → ℕ → ℂ) where
  mark : Label N Q → PartitionPacking.Point a
  polynomial : (k : ℕ) → Fin L → Fin (r k) → MvPolynomial (Fin k × Fin a) ℝ
  degree_le : ∀ k l i, (polynomial k l i).totalDegree ≤ D k
  decode : (k : ℕ) → Fin L → (Fin (r k) → Bool × Bool) → ℂ
  symmetric : ∀ k l (x : Fin k → Label N Q), Function.Injective (fun i => (x i).val.1) →
    ∀ σ : Equiv.Perm (Fin k),
      evaluate (polynomial k l) (decode k l) (mark ∘ x ∘ σ) =
        evaluate (polynomial k l) (decode k l) (mark ∘ x)
  reads : ∀ l n, n ∈ Finset.Icc 1 N →
    T l n = evaluate (polynomial (active N Q n).card l) (decode (active N Q n).card l)
      (mark ∘ ordered (show (active N Q n).card = (active N Q n).card from rfl))

/-- Uniform finite-prefix phase approximation with shared phases for the whole family. -/
def finiteApproximationStatement : Prop :=
  ∀ (a L : ℕ) (r D : ℕ → ℕ) (R B ε : ℝ), 0 ≤ R → 0 ≤ B → 0 < ε →
  ∃ M : ℕ, ∀ (N : ℕ) (Q : Finset ℕ), 0 < N → IsPrimeSet Q →
    (∑ p ∈ Q, (p : ℝ)⁻¹) ≤ R →
    ∀ (T : Fin L → ℕ → ℂ), TestFamily N Q a L r D T →
    (∀ l n, n ∈ Finset.Icc 1 N → ‖T l n‖ ≤ B) →
    ∃ (c : Fin L → Fin M → ℂ) (v : Fin M → Phase),
      (∀ l i, ‖c l i‖ ≤ (M : ℝ)) ∧
      (∀ i, IsMultiplicative (v i)) ∧
      (∀ i n, Avoids n Q → v i n = 1) ∧
      (∀ l n, ‖∑ i, c l i * (v i n : ℂ)‖ ≤ B) ∧
      ∀ l, prefixAverage N (fun n => ‖T l n - ∑ i, c l i * (v i n : ℂ)‖) ≤ ε

/-- Reading exceptional marks along arbitrary cutoffs for a fixed finite family. -/
def phaseApproximationStatement : Prop :=
  ∀ (N : ℕ → ℕ), IsCutoffSequence N →
    ∀ (a L : ℕ) (r D : ℕ → ℕ) (R B : ℝ), 0 ≤ R → 0 ≤ B →
    ∀ (Q : ℕ → Finset ℕ), (∀ j, IsPrimeSet (Q j)) →
      (∀ j, (∑ p ∈ Q j, (p : ℝ)⁻¹) ≤ R) →
    ∀ (T : Fin L → ℕ → ℕ → ℂ),
      (∀ j, TestFamily (N j) (Q j) a L r D (fun l => T l j)) →
      (∀ l j n, 0 < n → ‖T l j n‖ ≤ B) →
      ∀ l, PhaseClassSpec.IsPhaseApproximable N (T l)

end ArithmeticShiftLaws.MarkTestsSpec
