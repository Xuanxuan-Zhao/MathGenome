import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CombinationSums

namespace ArithmeticShiftLaws.FrequencyCancellation.Specs

open Filter
open ComplexShiftLimits

/-- Uniform cancellation for the log and inverse-power combination on fixed progressions.
The coefficient norm on `Fin (D + 1) → ℝ` is the maximum absolute coefficient. -/
def combinationCancellationProp : Prop :=
  ∀ (D q : ℕ) (r : ℤ) (δ B P : ℝ) (N : ℕ → ℝ) (b : ℕ → Fin (D + 1) → ℝ),
    0 < q → 0 < δ → 0 < B →
    Tendsto N atTop atTop →
    Tendsto (fun i => ‖b i‖) atTop atTop →
    (∀ᶠ i in atTop, ‖b i‖ ≤ B * (N i) ^ P) →
    OscillationSpec.UniformCancellation q r N
      (fun i x => ComplexShiftLimits.Specs.combinationPhaseValue D (b i) (x / N i))
      (fun i => Set.Icc (δ * N i) (N i))

/-- The normalized sum tends uniformly to zero for intervals of length at most `N`
and monotone derivatives in the given range. Here `s` lists the consecutive integer
points of a subinterval. -/
def derivativeCancellationProp : Prop :=
  ∀ (k : ℕ) (C a : ℝ), 1 ≤ k → 0 < a → a < 1 / 4 →
    ∀ η > (0 : ℝ), ∃ N₀ > (0 : ℝ),
      ∀ (N lam : ℝ) (I : Set ℝ) (F : ℕ → ℝ → ℝ), N₀ ≤ N →
        N ^ (-(k : ℝ) + a) ≤ lam → lam ≤ N ^ (-a) →
        Set.OrdConnected I → (∀ x ∈ I, ∀ y ∈ I, y - x ≤ N) →
        DerivativeSpec.HasPhaseDerivatives F I k →
        (MonotoneOn (F k) (interior I) ∨ AntitoneOn (F k) (interior I)) →
        ((∀ x ∈ interior I, 0 ≤ F k x) ∨ (∀ x ∈ interior I, F k x ≤ 0)) →
        (∀ x ∈ interior I, lam ≤ |F k x| ∧ |F k x| ≤ C * lam) →
        ∀ s : Finset ℤ, Set.OrdConnected (s : Set ℤ) →
          (∀ n ∈ s, (n : ℝ) ∈ I) →
          ‖∑ n ∈ s, Complex.exp ((F 0 (n : ℝ) : ℂ) * Complex.I)‖ / N < η

end ArithmeticShiftLaws.FrequencyCancellation.Specs
