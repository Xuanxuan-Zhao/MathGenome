import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MarkTests
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeParts
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Support

open Filter
open scoped BigOperators

namespace ArithmeticShiftLaws.MarkedPolynomialsSpec

open CoreSpec MarkTables

/-- The data in the marked expression after fixing a grid representative. -/
structure Row (a d : ℕ) where
  J : (Fin d → ℝ) →ₗ[ℝ] (Fin a → ℝ)
  b : Fin d → ℝ
  z : ℕ → Fin d → ℝ
  E : Set ℕ
  A : ℕ → Fin a → ℝ
  t : (Fin a → ℝ) →ₗ[ℝ] ℝ
  P : MvPolynomial (Fin a) ℂ

noncomputable def markedPrimes {a d : ℕ} (F : Row a d) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter fun p => p.Prime ∧ (p ∈ F.E ∨ F.z p ≠ 0)

noncomputable def contribution {a d : ℕ} (F : Row a d) (p k : ℕ) : Fin a → ℝ := by
  classical
  exact F.J ((k : ℝ) • F.z p) + if p ∈ F.E then F.A (p ^ k) else 0

/-- The last mark is the exponential of the linear functional on the vector mark. -/
noncomputable def marks {a d N : ℕ} (F : Row a d) (q : Label N (markedPrimes F N)) :
    PartitionPacking.Point (a + 1) :=
  Fin.snoc (contribution F q.val.1 q.val.2)
    (Real.exp (F.t (contribution F q.val.1 q.val.2)))

noncomputable def reconstructed {a d : ℕ} (F : Row a d) (w : Fin d → ℝ) (n : ℕ) :
    Fin a → ℝ := by
  classical
  exact F.J (F.b + w) + ∑ p ∈ n.primeFactors.filter (fun p => p ∈ F.E ∨ F.z p ≠ 0),
    contribution F p (primeExponent p n)

noncomputable def observation {a d : ℕ} (F : Row a d) (w : Fin d → ℝ) (n : ℕ) : ℂ :=
  let x := reconstructed F w n
  Real.exp (F.t x) * MvPolynomial.eval (fun i => (x i : ℂ)) F.P

/-- Formula valid for arbitrary marks, with one variable for each of their coordinates. -/
noncomputable def markedValue {a k : ℕ} (t : (Fin a → ℝ) →ₗ[ℝ] ℝ)
    (P : MvPolynomial (Fin a) ℂ) (c : Fin a → ℝ)
    (x : Fin k → PartitionPacking.Point (a + 1)) : ℂ :=
  (↑(Real.exp (t c) * ∏ j, x j (Fin.last a)) : ℂ) *
    MvPolynomial.eval (fun i => (↑(c i + ∑ j, x j i.castSucc) : ℂ)) P

def reconstructionStatement : Prop :=
  ∀ {a d N : ℕ} (F : Row a d) (w : Fin d → ℝ) {n : ℕ}, n ∈ Finset.Icc 1 N →
    reconstructed F w n = F.J (F.b + w) +
      (∑ j, fun i => marks F (N := N) (ordered (n := n) rfl j) i.castSucc) ∧
    observation F w n =
      markedValue F.t F.P (F.J (F.b + w)) (marks F (N := N) ∘ ordered (n := n) rfl)

def symmetricPolynomialsStatement : Prop :=
  ∀ {a k : ℕ} (t : (Fin a → ℝ) →ₗ[ℝ] ℝ) (P : MvPolynomial (Fin a) ℂ)
    (c : Fin a → ℝ),
    ∃ re im : MvPolynomial (Fin k × Fin (a + 1)) ℝ,
      re.totalDegree ≤ P.totalDegree + k ∧ im.totalDegree ≤ P.totalDegree + k ∧
      (∀ x : Fin k → PartitionPacking.Point (a + 1),
        re.eval (fun i => x i.1 i.2) = (markedValue t P c x).re ∧
        im.eval (fun i => x i.1 i.2) = (markedValue t P c x).im) ∧
      ∀ (x : Fin k → PartitionPacking.Point (a + 1)) (σ : Equiv.Perm (Fin k)),
        re.eval (fun i => x (σ i.1) i.2) = re.eval (fun i => x i.1 i.2) ∧
        im.eval (fun i => x (σ i.1) i.2) = im.eval (fun i => x i.1 i.2)

/-- Uniform approximation for any fixed number of representatives of the same row.
The phases are shared across the representatives and depend only on the designated
primes up to the row's cutoff. -/
def finiteApproximationStatement : Prop :=
  ∀ (a d D L : ℕ) (R B : ℝ) (φ : ℂ → ℂ),
    0 ≤ R → 0 ≤ B → Continuous φ → HasCompactSupport φ → (∀ z, ‖φ z‖ ≤ B) →
    ∀ ε : ℝ, 0 < ε →
    ∃ M : ℕ, ∀ (N : ℕ) (F : Row a d), 0 < N → IsAdditive F.A →
      F.P.totalDegree ≤ D → (∑ p ∈ markedPrimes F N, (p : ℝ)⁻¹) ≤ R →
      ∀ w : Fin L → Fin d → ℝ,
      ∃ (c : Fin L → Fin M → ℂ) (v : Fin M → Phase),
        (∀ l i, ‖c l i‖ ≤ (M : ℝ)) ∧
        (∀ i, IsMultiplicative (v i)) ∧
        (∀ i n, Avoids n (markedPrimes F N) → v i n = 1) ∧
        (∀ l n, ‖∑ i, c l i * (v i n : ℂ)‖ ≤ B) ∧
        ∀ l, prefixAverage N (fun n =>
          ‖φ (observation F (w l) n) - ∑ i, c l i * (v i n : ℂ)‖) ≤ ε

def phaseApproximationStatement : Prop :=
  ∀ (N : ℕ → ℕ), IsCutoffSequence N →
    ∀ (a d D L : ℕ) (R : ℝ) (φ : ℂ → ℂ), 0 ≤ R →
      Continuous φ → HasCompactSupport φ →
      ∀ (F : ℕ → Row a d), (∀ j, IsAdditive (F j).A) →
        (∀ j, (F j).P.totalDegree ≤ D) →
        (∀ j, (∑ p ∈ markedPrimes (F j) (N j), (p : ℝ)⁻¹) ≤ R) →
        ∀ w : ℕ → Fin L → Fin d → ℝ, ∀ l,
          PhaseClassSpec.IsPhaseApproximable N (fun j n => φ (observation (F j) (w j l) n))

end ArithmeticShiftLaws.MarkedPolynomialsSpec
