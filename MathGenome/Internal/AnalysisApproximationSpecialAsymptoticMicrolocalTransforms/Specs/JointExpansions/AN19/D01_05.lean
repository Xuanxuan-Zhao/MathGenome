import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Filter Set MeasureTheory
namespace JointExpansions.AN19.Boundary
variable {n : ℕ}

abbrev Principal (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ
def a (A : Principal n) := A (Fin.last n) (Fin.last n)
def b (A : Principal n) (η : E n) :=
  ∑ j : Fin n, A (Fin.last n) j.castSucc * η j
def c (A : Principal n) (η : E n) :=
  ∑ j : Fin n, ∑ k : Fin n, A j.castSucc k.castSucc * η j * η k

/-- Quadratic form in tangential and normal coordinates for a symmetric matrix. -/
def Q (A : Principal n) (η : E n) (t : ℝ) :=
  c A η + 2 * b A η * t + a A * t^2

def Positive (A : Principal n) : Prop :=
  A.IsSymm ∧ ∀ η t, η ≠ 0 ∨ t ≠ 0 → 0 < Q A η t

def sigma (A : Principal n) (η : E n) :=
  Real.sqrt (a A * c A η - b A η ^ 2)
def root (A : Principal n) (η : E n) : ℂ :=
  (Complex.I * b A η + sigma A η) / a A
def mode (l z : ℂ) (t : ℝ) := z * Complex.exp (-l * t)
def conormal (a b : ℝ) (z v : ℂ) := -(a : ℂ) * v - Complex.I * b * z
def normal (a b c : ℝ) (u v w : ℂ) :=
  -(a : ℂ) * w - 2 * Complex.I * b * v + c * u

/-- Classical jet on the closed half-line, with one-sided boundary derivatives. -/
def Solves (a b c : ℝ) (u v : ℝ → ℂ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (v t) (Ici 0) t ∧
    ∃ w, HasDerivWithinAt v w (Ici 0) t ∧ normal a b c (u t) (v t) w = 0

def Expected : Prop :=
  (∀ (n : ℕ) (A : Principal n) (η : E n), Positive A → η ≠ 0 →
    0 < sigma A η ∧ 0 < (root A η).re ∧
    (∀ u v : ℝ → ℂ,
      (Solves (a A) (b A η) (c A η) u v ∧
        (Tendsto u atTop (nhds 0) ∨ IntegrableOn (fun t => ‖u t‖ ^ 2) (Ioi (0 : ℝ)))) ↔
      ∃ z, EqOn u (mode (root A η) z) (Ici 0) ∧
        EqOn v (fun t => -root A η * mode (root A η) z t) (Ici 0)) ∧
    (∀ z, Tendsto (mode (root A η) z) atTop (nhds 0) ∧
      IntegrableOn (fun t => ‖mode (root A η) z t‖ ^ 2) (Ioi (0 : ℝ))) ∧
    (∃ D N : ℂ ≃ₗ[ℂ] ℂ, ∀ z, D z = mode (root A η) z 0 ∧ D z = z ∧
      N z = conormal (a A) (b A η) (mode (root A η) z 0)
        (-root A η * mode (root A η) z 0) ∧ N z = (sigma A η : ℂ) * z) ∧
    (∀ k : ℝ, 0 < k → (∀ ξ t, k * (‖ξ‖^2 + t^2) ≤ Q A ξ t) →
      ‖η‖ = 1 → k ≤ sigma A η)) ∧
  (∀ (n : ℕ) (A : Principal n) (η : E n) (z v r : ℂ),
    Tendsto (fun s : ℝ => (conormal (a A) (b A (s • η)) z (s * v) + r * z) / s)
      atTop (nhds (conormal (a A) (b A η) z v))) ∧
  (∀ (n : ℕ) (η : E n), root 1 η = (‖η‖ : ℂ) ∧
    ∀ u v w, conormal (a (1 : Principal n)) (b 1 η) u v = -v ∧
      normal (a (1 : Principal n)) (b 1 η) (c 1 η) u v w = -w + (‖η‖ : ℂ)^2 * u)
end JointExpansions.AN19.Boundary
