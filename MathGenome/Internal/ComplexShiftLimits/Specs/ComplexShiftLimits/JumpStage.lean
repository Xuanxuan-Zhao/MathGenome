import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PoissonPrimes
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.OldPrimes
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel
import Mathlib.Topology.ContinuousMap.Bounded.Normed

open MeasureTheory
open scoped BigOperators NNReal

namespace ComplexShiftLimits.JumpStageSpec

open ShiftSpec ResidueSpec PolynomialSpec PoissonPrimesSpec OldPrimesSpec

noncomputable section
open Classical

abbrev WindowSample (H : Finset ℤ) := ProfiniteInt × ℝ × (H → Circle)

def windowSample (H : Finset ℤ) (N : Positive) (f : Phase) (n : ℕ) : WindowSample H :=
  ((n : ProfiniteInt), (n : ℝ) / (N : ℕ), fun h => f.circleExtend ((n : ℤ) + h.val))

/-- Apply the finite list of jump angles to the independent counts in the window. -/
def jumpWord {ι : Type} [Fintype ι] (H : Finset ℤ) (u : ι → ℝ)
    (x : EuclideanSpace ℝ (ι × H)) : H → Circle :=
  fun h => Circle.exp (∑ i, u i * x (i, h))

/-- The same draw of the residue and position is retained in the test window.
The Poisson vector, the residue, and the position with its polynomial word
are sampled independently. -/
def modelWindow {ι : Type} [Fintype ι] (H : Finset ℤ)
    (χ : ModelCharacter) (w : Phase) (d : Positive) (β : ℝ)
    (u : ι → ℝ) (b : ι → ℝ≥0) : ProbabilityMeasure (WindowSample H) :=
  let μ : ProbabilityMeasure (ProfiniteInt ×
      ((ℝ × Path Circle) × EuclideanSpace ℝ (ι × H))) :=
    ⟨residueHaar.prod ((polynomialPhasePositionLaw d β : Measure _).prod
      (poissonVector H b : Measure _)), inferInstance⟩
  μ.map fun x => (x.1, x.2.1.1, fun h =>
    localFactorPath χ w x.1 h.val * x.2.1.2 h.val * jumpWord H u x.2.2 h)

/-- The mark at an unmarked prime is one. -/
def primeMark {ι : Type} [Fintype ι] (u : ι → ℝ) (B : ι → Finset Nat.Primes)
    (p : ℕ) : Circle :=
  ∏ i, if hp : p.Prime then
    if (⟨p, hp⟩ : Nat.Primes) ∈ B i then Circle.exp (u i) else 1
  else 1

def stageStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (u : ι → ℝ) (b : ι → ℝ≥0)
    (χ : ModelCharacter) (w : Phase), AdmissiblePhase w →
    ∀ (d : Positive) (β : ℝ) (B₀ K : ℕ) (old : ℕ → Circle)
      (H : Finset ℤ) (s : ℕ) (test : Fin s → BoundedContinuousFunction (WindowSample H) ℂ) (ε : ℝ), 0 < ε →
    ∃ (B : ι → Finset Nat.Primes) (L : ℝ) (N₀ : Positive),
      0 < L ∧ B₀ ≤ (N₀ : ℕ) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i p, p ∈ B i → max B₀ K < p.val ∧ p.val ≤ (N₀ : ℕ) ∧ Separated H p) ∧
      (∀ i, |(∑ p ∈ B i, (p.val : ℝ)⁻¹) - (b i : ℝ)| < ε) ∧
      ∀ (N : Positive), (N₀ : ℕ) ≤ (N : ℕ) →
        ∃ t : ℝ, targetTime d β (1 / 2) N - L < t ∧ t ≤ targetTime d β (1 / 2) N ∧
          ∀ future : ℕ → Circle, ∃ f : Phase,
            (∀ p : ℕ, p.Prime → p ≤ B₀ → f p = old p) ∧
            (∀ p : ℕ, p.Prime → B₀ < p → p ≤ (N : ℕ) →
              f p = characterStar χ p * w p * twist t p * primeMark u B p) ∧
            (∀ p : ℕ, p.Prime → (N : ℕ) < p → f p = future p) ∧
            ∀ j, ‖(∫ n, test j (windowSample H N f n) ∂(uniformPrefix N : Measure ℕ)) -
              ∫ x, test j x ∂(modelWindow H χ w d β u b : Measure (WindowSample H))‖ < ε

end

end ComplexShiftLimits.JumpStageSpec
