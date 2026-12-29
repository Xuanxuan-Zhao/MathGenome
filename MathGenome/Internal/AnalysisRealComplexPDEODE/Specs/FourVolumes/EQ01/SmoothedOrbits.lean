import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpaceComparison

open ExpandedFA.Semigroups Filter Topology
open scoped NNReal
namespace FourVolumes.EQ01.SmoothedOrbits.Expected
open SpaceComparison.Expected

def smoothed_orbits : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)]
    (T : C0Semigroup 𝕜 X) (U : ∀ n, C0Semigroup 𝕜 (Y n))
    (P : ∀ n, X →L[𝕜] Y n) (M ω lam : ℝ),
    CommonBoundAtValue T U M ω lam → (∃ C : ℝ, ∀ n, ‖P n‖ ≤ C) →
    StrongResolventComparisonValue T U P lam →
    ∀ (x : X) (b : ℝ≥0), 0 < b →
      TendstoUniformlyOn (fun n t => ‖DValue T U P n t (RValue T lam (RValue T lam x))‖)
        (fun _ => 0) atTop (Set.Icc 0 b)

end FourVolumes.EQ01.SmoothedOrbits.Expected
