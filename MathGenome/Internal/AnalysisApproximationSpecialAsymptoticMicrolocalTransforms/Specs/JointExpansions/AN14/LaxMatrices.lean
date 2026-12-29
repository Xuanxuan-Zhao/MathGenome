import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.HamiltonianI
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Specs.JointExpansions.AN14
noncomputable section

def laxRIType := (ℂ → ℂ) → ℂ → ℂ → ℂ
def laxRI (q : ℂ → ℂ) (x t : ℂ) := x - q t

def laxQIType := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ → ℂ
def laxQI (q p : ℂ → ℂ) (x t : ℂ) :=
  4 * x ^ 3 + 2 * t * x + 2 * hamiltonianI t (q t) (p t)

def laxAIType := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
def laxAI (q p : ℂ → ℂ) (x t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; laxQI q p x t - p t / laxRI q x t, 1 / laxRI q x t]

def laxBIType := laxAIType
def laxBI (q p : ℂ → ℂ) (x t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-p t / (2 * laxRI q x t), 1 / (2 * laxRI q x t);
    laxQI q p x t / (2 * laxRI q x t), -p t / (2 * laxRI q x t)]

/-- Discrepancy in the order B_x - A_t + BA - AB. -/
def laxCurvatureIType := laxAIType
def laxCurvatureI (q p : ℂ → ℂ) (x t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    deriv (fun y => laxBI q p y t i j) x - deriv (fun s => laxAI q p x s i j) t +
    (laxBI q p x t * laxAI q p x t) i j - (laxAI q p x t * laxBI q p x t) i j

def laxQI_at_qType : Prop :=
  ∀ (q p : ℂ → ℂ) (t : ℂ), laxQI q p (q t) t = p t ^ 2

def laxCurvatureI_formulaType : Prop :=
  ∀ {q p : ℂ → ℂ} {x t : ℂ}, DifferentiableAt ℂ q t → DifferentiableAt ℂ p t →
    laxRI q x t ≠ 0 →
    laxCurvatureI q p x t =
      !![0, 0; (p t * deriv q t - p t ^ 2) / laxRI q x t ^ 2 +
        (deriv p t - (6 * q t ^ 2 + t)) / laxRI q x t -
        2 * (deriv (fun s => hamiltonianI s (q s) (p s)) t + q t),
        (p t - deriv q t) / laxRI q x t ^ 2]

def laxFlatI_iffType : Prop :=
  ∀ {q p : ℂ → ℂ} {t : ℂ}, DifferentiableAt ℂ q t → DifferentiableAt ℂ p t →
    ((∀ x, laxRI q x t ≠ 0 → laxCurvatureI q p x t = 0) ↔
      HasDerivAt q (p t) t ∧ HasDerivAt p (6 * q t ^ 2 + t) t)

end
end Specs.JointExpansions.AN14
