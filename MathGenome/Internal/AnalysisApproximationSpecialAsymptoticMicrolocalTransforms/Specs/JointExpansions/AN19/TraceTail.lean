import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PoissonScale
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TorusEmbedding
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open MeasureTheory Complex
open scoped ContDiff
namespace JointExpansions.AN19.TraceTail
open Specs.AN06.Fourier.PoissonSummation (latticePoint)
open Spectral Spectral.TorusEmbedding
variable {n : ℕ}

def mode (a : E n → ℂ) (L v t h : ℝ) (k : Fin n → ℤ) :=
  a ((2 * Real.pi * h / L) • latticePoint k) *
    exp (-I * ↑(t * (v + h^2 * squareFreq L k) / h))

def trace (a : E n → ℂ) (L v t h : ℝ) := ∑' k, mode a L v t h k

def term (a : E n → ℂ) (L v t h : ℝ) (j : Fin n → ℤ) :=
  ∫ x, exp (-I * ↑((t * ‖x‖^2 + L * dot x (latticePoint j) + t*v) / h)) * a x

def scale (n : ℕ) (L h : ℝ) := (L / (2 * Real.pi * h)) ^ n

def Expected.identity : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (a : E n → ℂ), ContDiff ℝ ∞ a → HasCompactSupport a →
  ∀ (L v t h : ℝ) (hL : 0 < L) (hh : 0 < h),
    let P := torus hn L h hL hh (fun _ => v) continuous_const (by intro x k; rfl)
    (∃ b : Basis P, FourierGraph P L b ∧ ∀ k,
      operatorGraph P (b k) (((v + h^2 * squareFreq L k : ℝ) : ℂ) • b k)) ∧
    (Function.support (mode a L v t h)).Finite ∧
    Summable (fun j => ‖term a L v t h j‖) ∧
    trace a L v t h = scale n L h • ∑' j, term a L v t h j

def Expected.tail : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (a : E n → ℂ), ContDiff ℝ ∞ a → HasCompactSupport a →
  ∀ (L v : ℝ), 0 < L → ∀ T : Set ℝ, IsCompact T → 0 ∉ T →
    ∃ R : ℝ, 0 < R ∧ {j : Fin n → ℤ | ‖latticePoint j‖ ≤ R}.Finite ∧
    (∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ T, ∀ h : ℝ, 0 < h →
      ∀ j : Fin n → ℤ, R < ‖latticePoint j‖ →
        ‖term a L v t h j‖ ≤ C * (h / (1 + ‖latticePoint j‖)) ^ K) ∧
    ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ T, ∀ h : ℝ, 0 < h → h ≤ 1 →
      scale n L h * (∑' j : {j : Fin n → ℤ // R < ‖latticePoint j‖},
        ‖term a L v t h j.val‖) ≤ C * h^N

end JointExpansions.AN19.TraceTail
