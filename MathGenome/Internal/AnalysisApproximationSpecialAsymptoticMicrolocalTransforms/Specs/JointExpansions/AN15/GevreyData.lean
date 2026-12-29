import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.SectorData
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory
open scoped Topology

namespace JointExpansions.AN15.GevreySpec
noncomputable section

/-- A single radius and pair of constants work for all positive truncation orders. -/
def UniformGevreyOne (S : Set ℂ) (F : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∃ C D r : ℝ, 0 < C ∧ 0 < D ∧ 0 < r ∧
    ∀ N : ℕ, 1 ≤ N → ∀ z ∈ S, 0 < ‖z‖ → ‖z‖ < r →
      ‖F z - ∑ n ∈ Finset.range N, a n * z ^ n‖ ≤
        C * D ^ N * (N.factorial : ℝ) * ‖z‖ ^ N

def UniformGevreyOneType := Set ℂ → (ℂ → ℂ) → (ℕ → ℂ) → Prop

/-- Power series representative, used within its disk of convergence. -/
def borelGerm (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, a n / (n.factorial : ℂ) * s ^ n

def borelGermType := (ℕ → ℂ) → ℂ → ℂ

/-- The continuation agrees with the convergent series near the origin. -/
def HasBorelGerm (a : ℕ → ℂ) (B : ℂ → ℂ) : Prop :=
  ∀ᶠ s in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => a n / (n.factorial : ℂ) * s ^ n) (B s)

def HasBorelGermType := (ℕ → ℂ) → (ℂ → ℂ) → Prop

def directionalKernel (B : ℂ → ℂ) (θ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(SectorSpec.polarPoint t θ) / z) * B (SectorSpec.polarPoint t θ)

def directionalKernelType := (ℂ → ℂ) → ℝ → ℂ → ℝ → ℂ

/-- Absolute convergence on the ray, with the singular parameter excluded. -/
def DirectionalSumConverges (B : ℂ → ℂ) (θ : ℝ) (z : ℂ) : Prop :=
  z ≠ 0 ∧ IntegrableOn (directionalKernel B θ z) (Set.Ici (0 : ℝ)) volume

def DirectionalSumConvergesType := (ℂ → ℂ) → ℝ → ℂ → Prop

/-- The constant ray derivative is outside the integral. Use with DirectionalSumConverges. -/
def directionalSum (B : ℂ → ℂ) (θ : ℝ) (z : ℂ) : ℂ :=
  z⁻¹ * Complex.exp (Complex.I * θ) *
    ∫ t in Set.Ici (0 : ℝ), directionalKernel B θ z t ∂volume

def directionalSumType := (ℂ → ℂ) → ℝ → ℂ → ℂ

end
end JointExpansions.AN15.GevreySpec
