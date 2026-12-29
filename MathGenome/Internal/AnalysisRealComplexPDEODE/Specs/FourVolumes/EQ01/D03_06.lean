import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpaceComparison

open ExpandedFA.Semigroups Filter Topology
open scoped NNReal
namespace FourVolumes.EQ01.D03_06.Expected
open SpaceComparison.Expected

def approximation : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {Y : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)]
    [∀ n, NormedSpace 𝕜 (Y n)] [∀ n, CompleteSpace (Y n)]
    (T : C0Semigroup 𝕜 X) (U : ∀ n, C0Semigroup 𝕜 (Y n))
    (P : ∀ n, X →L[𝕜] Y n) (J : ∀ n, Y n →L[𝕜] X) (M ω lam : ℝ),
    CommonBoundAtValue T U M ω lam → ComparisonMapsValue P J →
    DenseRange (fun x => RValue T lam (RValue T lam x)) ∧
    (StrongResolventComparisonValue T U P lam ↔ StrongOrbitComparisonValue T U P) ∧
    (StrongOrbitComparisonValue T U P ↔
      ∀ (x : X) (b : ℝ≥0), 0 < b →
        TendstoUniformlyOn (fun n t => J n ((U n).operators t (P n x)))
          (fun t => T.operators t x) atTop (Set.Icc 0 b))

end FourVolumes.EQ01.D03_06.Expected
