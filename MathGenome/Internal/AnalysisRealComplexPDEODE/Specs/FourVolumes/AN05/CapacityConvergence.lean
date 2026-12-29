import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Capacity
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.WeightedConvergence

open TopologicalSpace Filter
open scoped Topology
namespace FourVolumes.AN05.Expected

def capacityConvergence : Prop :=
  ∀ {n : ℕ} (hn : 1 ≤ n) (B D : Opens (Cn n)) (a : Cn n) (R : ℝ)
    (hR : 0 < R) (hB : (B : Set _) = euclideanBall a R),
    euclideanClosedBall a R ⊆ D →
    ∀ u : PotentialSequence n, DecreasingPSH D u →
    ∀ K : Set (Cn n), IsCompact K → ∀ hK : K ⊆ B, ∀ η : ℝ, 0 < η →
      let E := fun j => K ∩ {z | η < u.1 j z - u.2 z}
      ∃ h : ∀ j, MeasurableSet (E j),
        Tendsto (fun j => relativeCapacity hn B ⟨a,R,hR,hB⟩ (E j) (h j)
          (Set.inter_subset_left.trans hK)) atTop (𝓝 0)
end FourVolumes.AN05.Expected
