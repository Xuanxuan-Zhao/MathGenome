import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Derivative
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ComplexShiftLimits.OscillationSpec

open Filter
open scoped Topology

/-- The progression of step q and representative r, parametrized by integer indices. -/
def progression (q : ℕ) (r : ℤ) (x : ℝ) : ℝ := (q : ℝ) * x + r

/-- Consecutive progression indices whose images lie in the test interval. -/
def Admissible (q : ℕ) (r : ℤ) (J : Set ℝ) (s : Finset ℤ) : Prop :=
  Set.OrdConnected (s : Set ℤ) ∧ ∀ n ∈ s, progression q r n ∈ J

noncomputable def normalizedSum (q : ℕ) (r : ℤ) (N : ℝ) (F : ℝ → ℝ) (s : Finset ℤ) : ℝ :=
  ‖∑ n ∈ s, Complex.exp ((F (progression q r n) : ℂ) * Complex.I)‖ / N

/-- The convergence is uniform in the choice of subinterval inside J. -/
def UniformCancellation (q : ℕ) (r : ℤ) (N : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ) (J : ℕ → Set ℝ) : Prop :=
  ∀ η > 0, ∀ᶠ i in atTop, ∀ s : Finset ℤ,
    Admissible q r (J i) s → normalizedSum q r (N i) (F i) s < η

def DerivativeBounds (D : ℕ → ℝ → ℝ) (J : Set ℝ) (N T c C : ℝ) (j : ℕ) : Prop :=
  (MonotoneOn (D j) (interior J) ∨ AntitoneOn (D j) (interior J)) ∧
    ∀ x ∈ interior J, c * (T / N ^ j) ≤ |D j x| ∧ |D j x| ≤ C * (T / N ^ j)

/-- A low-order estimate for small frequencies and a fixed higher-order estimate
for large frequencies. The underlying interval can vary inside [εN,N]. -/
def cancellation : Prop :=
  ∀ (q : ℕ) (r : ℤ) (ε B P c C : ℝ) (k : ℕ)
    (N T : ℕ → ℝ) (D : ℕ → ℕ → ℝ → ℝ) (J : ℕ → Set ℝ),
    0 < q → 0 < ε → 0 < B → 0 < c → c ≤ C →
    1 ≤ k → P + 2 < (k : ℝ) →
    Tendsto N atTop atTop → Tendsto T atTop atTop →
    (∀ᶠ i in atTop, T i ≤ B * N i ^ P ∧
      Set.OrdConnected (J i) ∧ J i ⊆ Set.Icc (ε * N i) (N i) ∧
      DerivativeSpec.HasPhaseDerivatives (D i) (J i) k ∧
      DerivativeBounds (D i) (J i) (N i) (T i) c C 1 ∧
      DerivativeBounds (D i) (J i) (N i) (T i) c C k) →
    UniformCancellation q r N (fun i => D i 0) J

/-- The phase of an integer Fourier test of the lower Taylor coefficients. -/
noncomputable def taylorPhase (d : ℕ) (m : ℕ → ℤ) (t x : ℝ) : ℝ :=
  t * ((m 0 : ℝ) * Real.log x +
    ∑ a ∈ (Finset.range d).erase 0,
      (-1 : ℝ) ^ (a - 1) * (m a : ℝ) / ((a : ℝ) * x ^ a))

/-- a₀ is the first nonzero coefficient among indices 0 through d−1. -/
def taylorCancellation : Prop :=
  ∀ (q : ℕ) (r : ℤ) (ε B P : ℝ) (d a₀ : ℕ) (m : ℕ → ℤ) (N t : ℕ → ℝ),
    0 < q → 0 < ε → 0 < B → a₀ < d → m a₀ ≠ 0 → (∀ a < a₀, m a = 0) →
    Tendsto N atTop atTop → (∀ᶠ i in atTop, |t i| ≤ B * N i ^ P) →
    Tendsto (fun i => |t i| / N i ^ a₀) atTop atTop →
    UniformCancellation q r N (fun i => taylorPhase d m (t i))
      (fun i => Set.Icc (ε * N i) (N i))

end ComplexShiftLimits.OscillationSpec
