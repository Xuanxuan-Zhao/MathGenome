import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.RayLaplace

namespace JointExpansions.AN15.EulerSpec
open SectorSpec GevreySpec Complex Set
noncomputable section

def coeff (n : ℕ) : ℂ := n.factorial
def B (s : ℂ) := (1 - s)⁻¹
def F (θ : ℝ) := directionalSum B θ
def jump (z : ℂ) := 2 * Real.pi * I / z * exp (-1 / z)
def ode (f : ℂ → ℂ) (z : ℂ) := f z - z * f z - z ^ 2 * deriv f z

def side (θ : ℝ) : Prop :=
  (∀ δ : ℝ, 0 < δ → δ < Real.pi / 2 →
    UniformGevreyOne (closedSector univ θ (Real.pi / 2 - δ)) (F θ) coeff) ∧
  ∀ z : ℂ, z ≠ 0 → 0 < (exp (I * θ) / z).re →
    DirectionalSumConverges B θ z ∧ DifferentiableAt ℂ (F θ) z ∧ ode (F θ) z = 1

def statement : Prop :=
  HasBorelGerm coeff B ∧
  (∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → side θ ∧ side (-θ) ∧
    ∀ z ∈ openSector univ 0 (Real.pi / 2 - θ),
      ode (F θ) z = 1 ∧ ode (F (-θ)) z = 1 ∧ F θ z - F (-θ) z = jump z) ∧
  ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ jump z ∧ ode jump z = 0
end
end JointExpansions.AN15.EulerSpec
