import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.CubicData
import Mathlib.Analysis.Real.Sqrt

open Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace Specs.JointExpansions.AN15

def foldReal (φ : ℂ × ℂ → ℂ) (c : ℂ) : Prop :=
  conj c = c ∧ ∀ᶠ p in 𝓝 (0,0), conj p.1 = p.1 → conj p.2 = p.2 → conj (φ p) = φ p

def foldOdd (φ : ℂ × ℂ → ℂ) : Prop :=
  ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), φ (-p.1,p.2) = -φ p

def mixedFold (φ : ℂ × ℂ → ℂ) : ℂ :=
  deriv (fun s => deriv (fun x => φ (x,s)) 0) 0

/-- Both signed real roots are evaluated in the original variable. -/
def realFoldValues (φ : ℂ × ℂ → ℂ) (A ζ : ℂ → ℂ) (X : ℂ × ℂ → ℂ) : Prop :=
  ∀ᶠ s : ℂ in 𝓝 0, conj s = s → 0 < (ζ s).re →
    ∀ u : ℝ, u = Real.sqrt (ζ s).re ∨ u = -Real.sqrt (ζ s).re →
      let x := X (u,s)
      conj x = x ∧ φ (x,s) = A s - 2 * (u : ℂ)^3 / 3 ∧
      0 < u * iteratedDeriv 2 (fun y : ℝ => (φ (y,s)).re) x.re

def analyticFoldType : Prop :=
  ∀ (φ : ℂ × ℂ → ℂ) (c : ℂ), foldInput φ c →
    ∃ (A ζ : ℂ → ℂ) (t X : ℂ × ℂ → ℂ),
      normalizedFoldChart φ c A ζ t X ∧
      HasDerivAt ζ (-mixedFold φ / c) 0 ∧
      (mixedFold φ ≠ 0 → ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
        (∀ᶠ s in 𝓝 0, g (ζ s) = s) ∧ ∀ᶠ u in 𝓝 0, ζ (g u) = u) ∧
      (∀ᶠ p : ℂ × ℂ in 𝓝 (0,0),
        deriv (fun x => φ (x,p.2)) p.1 = 0 ↔ t p ^ 2 = ζ p.2) ∧
      (∀ᶠ s : ℂ in 𝓝 0, ∀ u : ℂ, u^2 = ζ s →
        t (X (u,s),s) = u ∧ deriv (fun x => φ (x,s)) (X (u,s)) = 0) ∧
      (foldReal φ c →
        (∀ᶠ s in 𝓝 0, conj s = s → conj (A s) = A s ∧ conj (ζ s) = ζ s) ∧
        (∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), conj p.1 = p.1 → conj p.2 = p.2 →
          conj (t p) = t p ∧ conj (X p) = X p) ∧ realFoldValues φ A ζ X) ∧
      (foldOdd φ → (∀ᶠ s in 𝓝 0, A s = 0) ∧
        ∀ᶠ p : ℂ × ℂ in 𝓝 (0,0), t (-p.1,p.2) = -t p)
end Specs.JointExpansions.AN15
