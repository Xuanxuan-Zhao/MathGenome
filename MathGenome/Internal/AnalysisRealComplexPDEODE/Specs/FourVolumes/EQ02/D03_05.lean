import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.NormalizedColumn
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_08

noncomputable section
open Set Filter MeasureTheory Topology
open scoped Matrix
namespace FourVolumes.EQ02.D03_05
open Levinson D02_08
variable {n : ℕ}

abbrev Perturbation (n : ℕ) := ℝ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))

/-- Write the perturbation operator in the standard basis. -/
def coefficient (L : Fin n → ℝ → ℂ) (R : Perturbation n) (t : ℝ) :=
  Matrix.diagonal (fun j => L j t) + LinearMap.toMatrix' (R t).toLinearMap

def Matched (L : Fin n → ℝ → ℂ) (R : Perturbation n) (a : ℝ)
    (k : Fin n) (y : ℝ → Fin n → ℂ) : Prop :=
  ACSolution univ (fun t v => coefficient L R t *ᵥ v) (Ici a) y ∧
  Tendsto (fun t => Complex.exp (-(∫ u in a..t, L k u)) • y t)
    atTop (𝓝 (fun j => if j = k then 1 else 0))

def columns (y : Fin n → ℝ → Fin n → ℂ) (t : ℝ) :=
  Matrix.of (fun i k => y k t i)

namespace Spec
def separatedColumn : Prop :=
  ∀ {n : ℕ} (L : Fin n → ℝ → ℂ) (R : Perturbation n) (a : ℝ),
    (∀ j, ContinuousOn (L j) (Ici a)) → IntegrableOn R (Ici a) →
    ∀ (k : Fin n) (C : ℝ) (S : Set (Fin n)), 0 ≤ C → Separation L k a C S →
    ∃ y, Matched L R a k y

def fundamentalColumns : Prop :=
  ∀ {n : ℕ} (L : Fin n → ℝ → ℂ) (R : Perturbation n) (a : ℝ),
    (∀ j, ContinuousOn (L j) (Ici a)) → IntegrableOn R (Ici a) →
    (∀ k, ∃ C S, 0 ≤ C ∧ Separation L k a C S) →
    (∃ y : Fin n → ℝ → Fin n → ℂ, ∀ k, Matched L R a k (y k)) ∧
    ∀ y : Fin n → ℝ → Fin n → ℂ, (∀ k, Matched L R a k (y k)) →
      Fundamental (Ici a) (coefficient L R) (columns y)
end Spec
end FourVolumes.EQ02.D03_05
