import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Meromorphic.Complex

open Complex Filter Set
open scoped Topology Real
namespace JointExpansions.AN14.Specs

def Gamma_reflection : Prop :=
  Meromorphic (fun z : ℂ => Gamma z * Gamma (1 - z)) ∧
  Meromorphic (fun z : ℂ => π / sin (π * z)) ∧
  ∀ a : ℂ, ∀ᶠ z in 𝓝[≠] a, Gamma z * Gamma (1 - z) = π / sin (π * z)

def Gamma_reciprocal : Prop :=
  (∀ z : ℂ, (∀ n : ℕ, z ≠ -(n : ℂ)) → Gamma z ≠ 0) ∧
  Differentiable ℂ (fun z : ℂ => (Gamma z)⁻¹) ∧
  (∀ z : ℂ, (Gamma z)⁻¹ = 0 ↔ ∃ n : ℕ, z = -(n : ℂ)) ∧
  ∀ n : ℕ, meromorphicOrderAt (fun z : ℂ => (Gamma z)⁻¹) (-(n : ℂ)) = 1

def beta_continuation : Prop :=
  (∀ a b : ℂ, 0 < a.re → 0 < b.re →
    betaIntegral a b = Gamma a * Gamma b / Gamma (a + b)) ∧
  ∃ f g : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ f univ ∧ AnalyticOnNhd ℂ g univ ∧
    (∀ p, ∃ᶠ q in 𝓝 p, g q ≠ 0) ∧
    (∀ p, 0 < p.1.re → 0 < p.2.re → g p ≠ 0) ∧
    ∀ p, Gamma p.1 * Gamma p.2 / Gamma (p.1 + p.2) = f p / g p

end JointExpansions.AN14.Specs
