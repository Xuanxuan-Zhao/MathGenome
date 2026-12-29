import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TraceTail
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_QUADRATIC_STATIONARY

noncomputable section
open Complex MeasureTheory
open scoped Real ContDiff
namespace JointExpansions.AN19.PeriodicTrace
open AN15 TraceTail
open Specs.AN06.Fourier.PoissonSummation (latticePoint)
variable {n : ℕ}

def center (L t : ℝ) (j : Fin n → ℤ) : E n :=
  (-L / (2*t)) • latticePoint j

def phase (L v t h : ℝ) (j : Fin n → ℤ) :=
  exp (I * ↑((‖L • latticePoint j‖^2 / (4*t) - t*v) / h : ℝ))

def factor (n : ℕ) (t h : ℝ) : ℂ :=
  ↑((π*h/|t|) ^ ((n : ℝ)/2) : ℝ) * exp (-I * π * n * (Real.sign t : ℂ) / 4)

/-- Contracting with the identity gives the ordinary Laplacian.
Translation places its evaluation point at the origin. -/
def series (a : E n → ℂ) (J : ℕ) (t h : ℝ) (x : E n) :=
  ∑ k ∈ Finset.range J, (-I * h / (4*t))^k / k.factorial *
    quadraticOpIterate 1 k (fun y => a (y+x)) 0

def expansion (a : E n → ℂ) (J : ℕ) (L v t h : ℝ) :=
  (scale n L h : ℂ) * factor n t h *
    ∑' j, phase L v t h j * series a J t h (center L t j)

def Expected.periodicTrace : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ a : E n → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
  ∀ L v : ℝ, 0 < L → ∀ T : Set ℝ, IsCompact T → 0 ∉ T →
    (∀ t ∈ T, ∀ x : E n, (∃ j : Fin n → ℤ, (2*t) • x = L • latticePoint j) ↔
      ∃ j, x = center L t j) ∧
    (∀ J : ℕ, 1 ≤ J → ∃ C : ℝ, 0 < C ∧ ∀ t ∈ T, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ‖trace a L v t h - expansion a J L v t h‖ ≤ C * h ^ ((J : ℝ) - n/2)) ∧
    (∀ t ∈ T, ∀ h : ℝ, expansion a 1 L v t h =
      (scale n L h : ℂ) * factor n t h * ∑' j, phase L v t h j * a (center L t j)) ∧
    ((∀ t ∈ T, ∀ x ∈ tsupport a, ∀ j : Fin n → ℤ, (2*t) • x ≠ L • latticePoint j) →
      ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ T, ∀ h : ℝ, 0 < h → h ≤ 1 →
        ‖trace a L v t h‖ ≤ C * h^N)

end JointExpansions.AN19.PeriodicTrace
