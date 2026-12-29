import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpaceComparison

open ExpandedFA.Semigroups MeasureTheory Set Filter Topology
open scoped NNReal
namespace FourVolumes.EQ01.D03_05.Expected
open SpaceComparison.Expected Evolution.Expected

/-- Integrable representatives on the slab, with convergence in the L¹ norm.
Continuity and uniform convergence express convergence in C([0,b];X). -/
def stability : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (U : ℕ → C0Semigroup 𝕜 X)
    (M ω lam : ℝ), CommonBoundAtValue (Y := fun _ => X) T U M ω lam →
    (∀ y : X, Tendsto (fun n => RValue (U n) lam y) atTop (𝓝 (RValue T lam y))) →
    ∀ (b : ℝ≥0), 0 < b → ∀ (x : X) (y : ℕ → X) (f : ℝ → X) (g : ℕ → ℝ → X),
    Tendsto y atTop (𝓝 x) →
    IntegrableOn f (Icc 0 (b : ℝ)) →
    (∀ n, IntegrableOn (g n) (Icc 0 (b : ℝ))) →
    Tendsto (fun n => ∫ s in (0 : ℝ)..(b : ℝ), ‖g n s - f s‖) atTop (𝓝 0) →
    (∀ n, ContinuousOn (mildSolutionValue (U n) (y n) (g n)) (Icc 0 (b : ℝ))) ∧
    ContinuousOn (mildSolutionValue T x f) (Icc 0 (b : ℝ)) ∧
    TendstoUniformlyOn (fun n => mildSolutionValue (U n) (y n) (g n))
      (mildSolutionValue T x f) atTop (Icc 0 (b : ℝ))

end FourVolumes.EQ01.D03_05.Expected
