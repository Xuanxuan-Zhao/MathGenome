import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompactFlow
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D02_03

noncomputable section
open scoped ContDiff
namespace JointExpansions.AN19.Transport
variable {d : ℕ}

def coefficient (p : Phase d → ℝ) (j : ℕ) (b : Phase d → ℂ) (z : Phase d) : ℂ :=
  let n := 2*j+1
  2 * Complex.I * ((n.factorial : ℂ)⁻¹ * (1 / (2 * Complex.I)) ^ n *
    weylLambdaPower n (fun w => (p w : ℂ)) b z)

def forcing (p : Phase d → ℝ) (b : ℕ → ℝ → Phase d → ℂ) (j : ℕ)
    (t : ℝ) (z : Phase d) : ℂ :=
  ∑ i ∈ Finset.range j, coefficient p (i+1) (b (j-1-i) t) z

def boundedOnSlabs (b : ℝ → Phase d → ℂ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry b) ∧ ∀ (T : ℝ) (k : ℕ), ∃ C : ℝ,
    ∀ t : ℝ, |t| ≤ T → ∀ z, ‖iteratedFDeriv ℝ k (b t) z‖ ≤ C

def evolves (b v : ℝ → Phase d → ℂ) : Prop :=
  boundedOnSlabs b ∧ boundedOnSlabs v ∧
  (∀ t z, HasDerivAt (fun s => b s z) (v t z) t) ∧
  ∀ (t : ℝ) (k : ℕ), ∃ C : ℝ, ∀ s : ℝ, |s| ≤ 1 → ∀ z,
    ‖iteratedFDeriv ℝ k (fun w => b (t+s) w - b t w - s • v t w) z‖ ≤ C * s^2

def Expected.symbols : Prop :=
  ∀ {d : ℕ} (p : Phase d → ℝ), ContDiff ℝ ∞ p → HasCompactSupport p →
  ∀ Φ, IsCompactHamiltonFlow p Φ → ∀ a : Phase d → ℂ, IsSemiSymbol (fun _ => a) →
  ∃ b : ℕ → ℝ → Phase d → ℂ, (∀ t z, b 0 t z = a (Φ t z)) ∧
    (∀ j z, b (j+1) 0 z = 0) ∧
    (∀ j t, tsupport (b j t) ⊆ Φ (-t) '' tsupport a) ∧
    ∀ j, evolves (b j) (fun t z => coefficient p 0 (b j t) z + forcing p b j t z)

end JointExpansions.AN19.Transport
