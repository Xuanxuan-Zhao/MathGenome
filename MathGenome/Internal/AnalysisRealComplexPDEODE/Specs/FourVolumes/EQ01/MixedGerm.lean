import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Series

open FourVolumes.EQ01.Series.Spec
namespace FourVolumes.EQ01.MixedGerm.Spec

def mixedGermType : Prop :=
  ∀ {d N : ℕ} (q : Fin N → ℕ) (x : Fin d → ℝ)
    (F : MixedRhs d q ℝ) (g : MixedData d q ℝ),
    MixedAnalytic q x F g →
    ∃ u, MixedSolution q x F g u ∧
      ∀ v, MixedSolution q x F g v →
        SameGerm (fun i : Option (Fin d) => i.elim 0 x) v u

def holomorphicMixedGermType : Prop :=
  ∀ {d N : ℕ} (q : Fin N → ℕ) (x : Fin d → ℂ)
    (F : MixedRhs d q ℂ) (g : MixedData d q ℂ),
    MixedAnalytic q x F g →
    ∃ u, MixedSolution q x F g u ∧
      ∀ v, MixedSolution q x F g v →
        SameGerm (fun i : Option (Fin d) => i.elim 0 x) v u

end FourVolumes.EQ01.MixedGerm.Spec
