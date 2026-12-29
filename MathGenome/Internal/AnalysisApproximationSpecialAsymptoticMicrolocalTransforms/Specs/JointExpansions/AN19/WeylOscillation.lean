import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SemiData

noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.WeylOscillation

variable {d : ℕ}

def phaseDot (v w : Phase d) : ℝ := dot v.1 w.1 + dot v.2 w.2

def Jt (w : Phase d) : Phase d := (w.2, -w.1)

abbrev PairSpace (d : ℕ) := Phase d × Phase d

/-- Joint cutoffs, including products of independent cutoffs in the two variables. -/
def IsCutoff (χ : ℝ → PairSpace d → ℂ) : Prop :=
  (∀ R ≥ 1, ContDiff ℝ ∞ (χ R) ∧ HasCompactSupport (χ R)) ∧
  (∀ k : ℕ, ∃ C : ℝ, ∀ R ≥ 1, ∀ p, ‖iteratedFDeriv ℝ k (χ R) p‖ ≤ C) ∧
  ∀ k : ℕ, ∀ p, Tendsto (fun R => iteratedFDeriv ℝ k (χ R) p) atTop
    (𝓝 (iteratedFDeriv ℝ k (fun _ : PairSpace d => (1 : ℂ)) p))

def kernel (a b : Phase d → ℂ) (h : SemiParam) (z : Phase d) (p : PairSpace d) : ℂ :=
  Complex.exp (-Complex.I * (phaseDot p.1 p.2 : ℂ)) *
    a (z + p.1) * b (z + (h.val / 2) • Jt p.2)

def truncated (a b : Phase d → ℂ) (h : SemiParam) (z : Phase d)
    (χ : PairSpace d → ℂ) : ℂ :=
  ((2 * (Real.pi : ℂ)) ^ (2 * d))⁻¹ *
    ∫ p : PairSpace d, χ p * kernel a b h z p ∂volume.prod volume

abbrev Family (d : ℕ) := SemiParam → Phase d → ℂ

def HasProduct (a b c : Family d) : Prop :=
  ∀ χ : ℝ → PairSpace d → ℂ, IsCutoff χ → ∀ h z,
    Tendsto (fun R => truncated (a h) (b h) h z (χ R)) atTop (𝓝 (c h z))

def product (a b : Family d) : Family d := Classical.epsilon (HasProduct a b)

def polynomial (J : ℕ) (a b : Family d) : Family d := fun h z =>
  ∑ j ∈ Finset.range J, (j.factorial : ℂ)⁻¹ * ((h.val : ℂ) / (2 * Complex.I)) ^ j *
    weylLambdaPower j (a h) (b h) z

def remainder (J : ℕ) (a b : Family d) : Family d := fun h z =>
  (product a b h z - polynomial J a b h z) / (h.val : ℂ) ^ J

def BoundedThrough (N : ℕ) (a : Family d) (A : ℝ) : Prop :=
  ∀ k ≤ N, ∀ h z, ‖iteratedFDeriv ℝ k (a h) z‖ ≤ A

namespace Expected

def productType := {d : ℕ} → Family d → Family d → Family d

def convergence : Prop := ∀ d : ℕ,
  (∃ χ : ℝ → PairSpace d → ℂ, IsCutoff χ) ∧
  ∀ a b : Family d, IsSemiSymbol a → IsSemiSymbol b →
    HasProduct a b (product a b) ∧ IsSemiSymbol (product a b)

def expansion : Prop := ∀ {d : ℕ} (a b : Family d), IsSemiSymbol a → IsSemiSymbol b →
  ∀ J : ℕ, 1 ≤ J → IsSemiSymbol (remainder J a b) ∧
    ∀ h z, product a b h z = polynomial J a b h z + (h.val : ℂ) ^ J * remainder J a b h z

/-- J = 0 includes the uniform product estimate. -/
def estimate : Prop := ∀ d J k : ℕ, ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
  ∀ a b : Family d, IsSemiSymbol a → IsSemiSymbol b →
    ∀ A B : ℝ, BoundedThrough N a A → BoundedThrough N b B →
    ∀ h z, ‖iteratedFDeriv ℝ k (remainder J a b h) z‖ ≤ C * A * B

end Expected
end JointExpansions.AN19.WeylOscillation
