import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C01_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C06_05

namespace JointAnalysis.AN08.C01_02

open Filter ExpandedFA.P1.EberleinSmulian.Spec
open scoped Topology
universe u v

theorem eberleinSmulian : Spec.eberleinSmulian.{u,v} := by
  intro 𝕜 X _ _ _ _ A
  obtain ⟨hcompact, hcluster⟩ := AN07.C06_05.relativeEquivalences 𝕜 X A
  let weak : TopologicalSpace X := weakTopology 𝕜 X
  refine ⟨hcompact, hcluster.trans ?_, ?_⟩
  · unfold HasWeakClusterPoints
    simp only [clusterPt_iff_frequently, frequently_map]
  · intro hA s hs x
    constructor
    · intro r _ hr
      exact hA.mem_of_tendsto hr (Eventually.of_forall fun n => hs (r n))
    · intro hx
      by_contra h
      exact hx Aᶜ (hA.isOpen_compl.mem_nhds h)
        (Eventually.of_forall fun n hn => hn (hs n))

end JointAnalysis.AN08.C01_02
