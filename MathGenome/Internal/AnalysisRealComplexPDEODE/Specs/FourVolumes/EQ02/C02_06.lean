import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Set Filter FourVolumes.EQ02
open scoped Topology
namespace Specs.FourVolumes.EQ02
universe u

def pathVelocityConvergenceType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {g : ℕ → ℝ → E → E}
    {s : ℝ} {ξ : E} {σ : ℕ → ℝ} {η : ℕ → E} {I : Set ℝ} {x : ℝ → E},
    IsOpen U → ContinuousOn (Function.uncurry f) U →
    (∀ j, ContinuousOn (Function.uncurry (g j)) U) →
    (∀ K ⊆ U, IsCompact K →
      TendstoUniformlyOn (fun j => Function.uncurry (g j)) (Function.uncurry f) atTop K) →
    LocalStateLipschitzOnTime univ U f →
    Tendsto σ atTop (𝓝 s) → Tendsto η atTop (𝓝 ξ) →
    MaximalClassicalSolution U f I x → BasedAt I x s ξ →
    ∀ J ⊆ I, IsCompact J → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop, (∃ D y, MaximalClassicalSolution U (g j) D y ∧ BasedAt D y (σ j) (η j)) ∧
        ∀ D y, MaximalClassicalSolution U (g j) D y → BasedAt D y (σ j) (η j) →
        J ⊆ D ∧ ∀ t ∈ J, ‖y t - x t‖ < ε ∧ ‖deriv y t - deriv x t‖ < ε

def primitiveDefectExampleType : Prop :=
  let y := fun (j : ℕ) (t : ℝ) => Real.sin (j * t) / j
  (∀ j : ℕ, 0 < j → Continuous (deriv (y j)) ∧ deriv (y j) 0 = 1) ∧
  TendstoUniformly (fun j t => ∫ r in (0 : ℝ)..t, deriv (y j) r - (0 : ℝ))
    (fun _ => 0) atTop

end Specs.FourVolumes.EQ02
