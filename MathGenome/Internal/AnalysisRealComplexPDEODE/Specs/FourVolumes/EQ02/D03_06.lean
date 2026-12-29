import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Eigenframe
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_05

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.Operator
namespace FourVolumes.EQ02.D03_06
open Eigenframe D02_08 D03_05 Levinson
private abbrev ce (E : Type) [NormedAddCommGroup E] : ContinuousENorm E := inferInstance
scoped instance {n : ℕ} : ContinuousENorm (Mat n) := ce (Mat n)

def Test {n : ℕ} (L : Fin n → ℝ → ℂ) (k : Fin n) : Prop :=
  ∃ b C J, 0 ≤ C ∧ Separation L k b C J

def Leading {n : ℕ} (B : ℝ → Mat n) (P : Mat n) (L : Fin n → ℝ → ℂ)
    (a T : ℝ) (k : Fin n) (x : ℝ → Vec n) : Prop :=
  ACSolution univ (fun t v => B t *ᵥ v) (Ici a) x ∧
  Tendsto (fun t => Complex.exp (-(∫ u in T..t, L k u)) • x t)
    atTop (𝓝 (P.col k))

namespace Spec
def slow : Prop :=
  ∀ {n : ℕ} (A P : Mat n) (μ : Vec n), Function.Injective μ →
  (∀ j, Module.End.HasEigenvector (toLin' A) (μ j) (P.col j)) →
  ∀ (a : ℝ) (V R : ℝ → Mat n), ContDiffOn ℝ 1 V (Ici a) →
  Tendsto V atTop (𝓝 0) → IntegrableOn (deriv V) (Ici a) → IntegrableOn R (Ici a) →
  ∀ L : Fin n → ℝ → ℂ, (∀ j, Tendsto (L j) atTop (𝓝 (μ j))) →
  (∀ᶠ t in atTop, ∀ j, Module.End.HasEigenvalue (toLin' (A + V t)) (L j t)) →
  let B := fun t => A + V t + R t
  (∀ k, Test L k → ∀ᶠ T in atTop, ∃ x, Leading B P L a T k x) ∧
  ((∀ k, Test L k) → ∀ᶠ T in atTop, ∃ x : Fin n → ℝ → Vec n,
    (∀ k, Leading B P L a T k (x k)) ∧ Fundamental (Ici a) B (columns x))

def drift : Prop :=
  (∀ T : ℝ, -1 < T → Tendsto (fun t => Real.exp (∫ u in T..t, 1 / (1 + u))) atTop atTop) ∧
  ∀ T t : ℝ, -1 < T → -1 < t →
    Real.exp (∫ u in T..t, 1 / (1 + u)) = (1 + t) / (1 + T)
end Spec
end FourVolumes.EQ02.D03_06
