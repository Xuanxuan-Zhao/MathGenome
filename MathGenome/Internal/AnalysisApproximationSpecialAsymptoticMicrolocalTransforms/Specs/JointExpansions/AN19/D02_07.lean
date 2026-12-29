import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TransportSymbols
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
open scoped ContDiff
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19.D02_07
variable {d : ℕ}
abbrev Op (d : ℕ) := L2 d →L[ℂ] L2 d

def H (p : Phase d → ℝ) (h : SemiParam) : Op d :=
  boundedWeyl h (fun z => (p z : ℂ))

def U (p : Phase d → ℝ) (h : SemiParam) (t : ℝ) : Op d :=
  NormedSpace.exp (t • (-(Complex.I / (h.val : ℂ)) • H p h))

def partialOp (b : ℕ → ℝ → Phase d → ℂ) (J : ℕ) (h : SemiParam) (t : ℝ) : Op d :=
  boundedWeyl h (∑ j ∈ Finset.range J, (h.val : ℂ)^(2*j) • b j t)

def Expected.unitarity : Prop :=
  ∀ {d : ℕ} (p : Phase d → ℝ), ContDiff ℝ ∞ p → HasCompactSupport p →
    ∀ h t, U p h t ∈ unitary (Op d)

def Expected.egorov : Prop :=
  ∀ {d : ℕ} (p : Phase d → ℝ), ContDiff ℝ ∞ p → HasCompactSupport p →
  ∀ Φ, IsCompactHamiltonFlow p Φ → ∀ a : Phase d → ℂ, IsSemiSymbol (fun _ => a) →
  ∃ b : ℕ → ℝ → Phase d → ℂ, (∀ t z, b 0 t z = a (Φ t z)) ∧
    (∀ j, Transport.boundedOnSlabs (b j)) ∧
    (∀ j t, tsupport (b j t) ⊆ Φ (-t) '' tsupport a) ∧
    ∀ (J : ℕ), 1 ≤ J → ∀ T : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ h : SemiParam, ∀ t : ℝ, |t| ≤ T →
      (∃ D : Op d, HasDerivAt (partialOp b J h) D t ∧
        ‖D - (Complex.I / (h.val : ℂ)) •
          (H p h * partialOp b J h t - partialOp b J h t * H p h)‖ ≤ C * h.val^(2*J)) ∧
      ‖star (U p h t) * boundedWeyl h a * U p h t - partialOp b J h t‖ ≤ C * h.val^(2*J)

end JointExpansions.AN19.D02_07
