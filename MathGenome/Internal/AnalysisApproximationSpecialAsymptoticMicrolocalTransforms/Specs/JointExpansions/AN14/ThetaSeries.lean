import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

noncomputable section
open Complex
open scoped Real
namespace JointExpansions.AN14

def nome (τ : ℂ) := exp (π * I * τ)
def quarterNome (τ : ℂ) := exp (π * I * τ / 4)

def theta3Term (τ z : ℂ) (j : ℤ) :=
  nome τ ^ (j ^ 2) * exp (2 * I * j * z)
def theta1Term (τ z : ℂ) (j : ℤ) :=
  (-1 : ℂ) ^ j * exp (π * I * τ * (j + 1 / 2 : ℂ) ^ 2) *
    exp (I * (2 * j + 1) * z)

def theta3 (τ z : ℂ) := ∑' j, theta3Term τ z j
def theta1 (τ z : ℂ) := -I * ∑' j, theta1Term τ z j
def theta2 (τ z : ℂ) := theta1 τ (z + π / 2)
def theta4 (τ z : ℂ) := theta3 τ (z + π / 2)

/-- Normal convergence on compact subsets in the variables (τ,z). -/
def ThetaNormal (f : ℂ → ℂ → ℤ → ℂ) : Prop :=
  ∀ K : Set (ℂ × ℂ), IsCompact K → (∀ p ∈ K, 0 < p.1.im) →
    ∃ b : ℤ → ℝ, Summable b ∧ ∀ p ∈ K, ∀ j, ‖f p.1 p.2 j‖ ≤ b j

namespace Specs
def normal : Prop :=
  ThetaNormal theta1Term ∧ ThetaNormal (fun τ z => theta1Term τ (z + π / 2)) ∧
  ThetaNormal theta3Term ∧ ThetaNormal (fun τ z => theta3Term τ (z + π / 2))

def parity : Prop := ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
  theta1 τ (-z) = -theta1 τ z ∧ theta2 τ (-z) = theta2 τ z ∧
  theta3 τ (-z) = theta3 τ z ∧ theta4 τ (-z) = theta4 τ z

def realPeriod : Prop := ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
  theta1 τ (z + π) = -theta1 τ z ∧ theta2 τ (z + π) = -theta2 τ z ∧
  theta3 τ (z + π) = theta3 τ z ∧ theta4 τ (z + π) = theta4 τ z

def tauPeriod : Prop := ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
  let a := (nome τ)⁻¹ * exp (-2 * I * z)
  theta1 τ (z + π * τ) = -a * theta1 τ z ∧ theta2 τ (z + π * τ) = a * theta2 τ z ∧
  theta3 τ (z + π * τ) = a * theta3 τ z ∧ theta4 τ (z + π * τ) = -a * theta4 τ z

def halfShift : Prop := ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
  let a := I * (quarterNome τ)⁻¹ * exp (-I * z)
  theta1 τ (z + π * τ / 2) = a * theta4 τ z ∧ theta4 τ (z + π * τ / 2) = a * theta1 τ z

end Specs
end JointExpansions.AN14
