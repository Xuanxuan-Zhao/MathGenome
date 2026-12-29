import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
namespace FourVolumes.EQ01.Viscosity.Spec
open Spatial.Spec Set

abbrev Point (n : ℕ) := WithLp 2 (Space n × ℝ)
abbrev Jet (n : ℕ) := Point n →L[ℝ] ℝ
abbrev Hamiltonian (n : ℕ) := Point n × Space n → ℝ
variable {n : ℕ}

/-- Spatial coordinates of the total differential, followed separately by time. -/
def spatialPart (p : Jet n) : Space n :=
  WithLp.toLp 2 fun i => p (WithLp.toLp 2 (EuclideanSpace.single i 1, 0))

def residual (H : Hamiltonian n) (z : Point n) (p : Jet n) : ℝ :=
  p (WithLp.toLp 2 (0, 1)) + H (z, spatialPart p)

abbrev SolutionType := {n : ℕ} → Set (Point n) → Hamiltonian n → (Point n → ℝ) → Prop

def BUC (Q : Set (Point n)) (u : Point n → ℝ) : Prop :=
  Bornology.IsBounded (u '' Q) ∧ UniformContinuousOn u Q

def Subsolution : SolutionType := fun Q H u =>
  BUC Q u ∧ ∀ z ∈ interior Q, ∀ φ : Point _ → ℝ, ContDiffAt ℝ 1 φ z →
    IsLocalMax (u - φ) z → residual H z (fderiv ℝ φ z) ≤ 0

def Supersolution : SolutionType := fun Q H u =>
  BUC Q u ∧ ∀ z ∈ interior Q, ∀ φ : Point _ → ℝ, ContDiffAt ℝ 1 φ z →
    IsLocalMin (u - φ) z → 0 ≤ residual H z (fderiv ℝ φ z)

def Solution : SolutionType := fun Q H u => Subsolution Q H u ∧ Supersolution Q H u

/-- Any cylinder Q is allowed, with the equation imposed only in its interior. -/
def classicalType : Prop :=
  ∀ {n : ℕ} {Q : Set (Point n)} {H : Hamiltonian n} {u : Point n → ℝ},
    BUC Q u → ContDiffOn ℝ 1 u (interior Q) →
    (∀ z ∈ interior Q, residual H z (fderiv ℝ u z) = 0) → Solution Q H u

def differentiableType : Prop :=
  ∀ {n : ℕ} {Q : Set (Point n)} {H : Hamiltonian n} {u : Point n → ℝ},
    ContinuousOn H (interior Q ×ˢ univ) → Solution Q H u →
    ∀ z ∈ interior Q, DifferentiableAt ℝ u z → residual H z (fderiv ℝ u z) = 0

end FourVolumes.EQ01.Viscosity.Spec
