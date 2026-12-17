import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SeparatePartitions
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ValuationLaw

open MeasureTheory
open scoped BigOperators

namespace ArithmeticShiftLaws.MarkTables

/-- A label records the prime and the positive exponent of a power at most the cutoff. -/
def labels (N : ℕ) (Q : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Q ×ˢ Finset.Icc 1 N).filter fun b => b.1 ^ b.2 ≤ N

abbrev Label (N : ℕ) (Q : Finset ℕ) := ↥(labels N Q)

noncomputable def weight {N : ℕ} {Q : Finset ℕ} (b : Label N Q) : ℝ :=
  ((b.val.1 : ℝ) ^ b.val.2)⁻¹

def active (N : ℕ) (Q : Finset ℕ) (n : ℕ) : Finset (Label N Q) :=
  Finset.univ.filter fun b => CoreSpec.primeExponent b.val.1 n = b.val.2

/-- An arbitrary ordering of the exact powers present. Symmetric tests are independent
of the choice of ordering. -/
noncomputable def ordered {N : ℕ} {Q : Finset ℕ} {n j : ℕ}
    (h : (active N Q n).card = j) : Fin j → Label N Q :=
  fun i => ((Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h)).symm i :
    ↥(active N Q n)).val

/-- Use the complete three-way signs, including zero, as input to a finite-valued test. -/
noncomputable def evaluate {j a r : ℕ}
    (p : Fin r → MvPolynomial (Fin j × Fin a) ℝ)
    (rule : (Fin r → Bool × Bool) → ℂ) (x : Fin j → PartitionPacking.Point a) : ℂ :=
  rule fun k => AffineSignCount.threeWaySign (MvPolynomial.eval (fun i => x i.1 i.2) (p k))

abbrev labelsType := type_of% @labels
abbrev weightType := type_of% @weight
abbrev activeType := type_of% @active
abbrev orderedType := type_of% @ordered
abbrev evaluateType := type_of% @evaluate

namespace Specs

open CoreSpec

def expectedCount : Prop :=
  ∀ (N : ℕ) (Q : Finset ℕ), IsPrimeSet Q → 0 < N →
    ∀ R : ℝ, (∑ p ∈ Q, (p : ℝ)⁻¹) ≤ R →
    prefixAverage N (fun n => ((active N Q n).card : ℝ)) ≤ R

def totalWeight : Prop :=
  ∀ (N : ℕ) (Q : Finset ℕ), IsPrimeSet Q →
    ∀ R : ℝ, (∑ p ∈ Q, (p : ℝ)⁻¹) ≤ R → (∑ b : Label N Q, weight b) ≤ 2 * R

def tupleBound : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (Q : Finset ℕ), IsPrimeSet Q →
    ∀ (j : ℕ) (x : Fin j → Label N Q), Function.Injective (fun i => (x i).val.1) →
      (uniformPrefix N hN : Measure ℕ).real {n | ∀ i, x i ∈ active N Q n} ≤
        ∏ i, weight (x i)

/-- Bounds and symmetry of the test need only hold on distinct-prime tuples.
The size of the common partition depends on the complexity and error tolerance,
uniformly over cutoffs, mark values and coefficients. -/
def commonTables : Prop :=
  ∀ (J a r D L : ℕ) (δ : ℝ), 0 < δ → ∃ K : ℕ,
    ∀ (N : ℕ) (Q : Finset ℕ), IsPrimeSet Q → 0 < N →
    ∀ (R M : ℝ), (∑ p ∈ Q, (p : ℝ)⁻¹) ≤ R → 0 ≤ M →
    ∀ (mark : Label N Q → PartitionPacking.Point a)
      (p : (j : Fin (J + 1)) → Fin L → Fin r → MvPolynomial (Fin j.val × Fin a) ℝ),
      (∀ j l k, (p j l k).totalDegree ≤ D) →
    ∀ (decode : Fin (J + 1) → Fin L → (Fin r → Bool × Bool) → ℂ),
      (∀ j l (x : Fin j.val → Label N Q), Function.Injective (fun i => (x i).val.1) →
        ‖evaluate (p j l) (decode j l) (mark ∘ x)‖ ≤ M) →
      (∀ j l (x : Fin j.val → Label N Q), Function.Injective (fun i => (x i).val.1) →
        ∀ σ : Equiv.Perm (Fin j.val),
          evaluate (p j l) (decode j l) (mark ∘ x ∘ σ) =
            evaluate (p j l) (decode j l) (mark ∘ x)) →
      ∃ (cell : Label N Q → Fin K)
        (table : (j : Fin (J + 1)) → (Fin j.val → Fin K) → Fin L → ℂ),
        (∀ j x l, ‖table j x l‖ ≤ M) ∧
        (∀ j x l (σ : Equiv.Perm (Fin j.val)), table j (x ∘ σ) l = table j x l) ∧
        ∀ j l, prefixAverage N (fun n =>
          if h : (active N Q n).card = j.val then
            ‖evaluate (p j l) (decode j l) (mark ∘ ordered h) -
              table j (cell ∘ ordered h) l‖
          else 0) ≤ 2 * M * (2 * R) ^ j.val * δ

end Specs
end ArithmeticShiftLaws.MarkTables
