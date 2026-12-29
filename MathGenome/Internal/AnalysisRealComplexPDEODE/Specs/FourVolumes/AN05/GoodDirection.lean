import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Germs
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

open Filter Topology
namespace FourVolumes.AN05.Expected

/-- In coordinates centered at a, all the given germs become regular
along the same last axis. Units may have order zero. -/
def goodDirection : Prop :=
  ∀ {n : ℕ} {ι : Type} [Finite ι] {a : Cn (n+1)}
    (f : ι → germRing a), (∀ i, f i ≠ 0) →
    ∃ L : Cn (n+1) ≃L[ℂ] Cn (n+1), ∀ i, ∃ g : Rn (n+1),
      g.val = (f i).val.compTendsto (fun z => a + L z)
        (by simpa only [Pi.add_apply, map_zero, add_zero] using! (continuous_const.add L.continuous :
          Continuous (fun z => a + L z)).tendsto 0) ∧
      ∃ d : ℕ, RegularInLast g d

end FourVolumes.AN05.Expected
