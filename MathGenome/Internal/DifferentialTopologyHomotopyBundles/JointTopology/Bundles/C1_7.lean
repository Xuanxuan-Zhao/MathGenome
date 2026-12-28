import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BJoinChart
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDisjoint
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLie

namespace JointTopology.Bundles

/-- Milnor's numerable universal bundle (TOP06-1.7). -/
theorem milnor : Expected.milnor := by
  intro n G grp top S L
  let : IsTopologicalGroup G := BLie.underlyingGroup S L
  let : T2Space G := S.topologicalManifold.hausdorff
  obtain ⟨_, _, hE, hB, _, _, _, bundle⟩ := joinChart G
  refine ⟨hE, hB, bundle, API.contractibleJoin G, ?_⟩
  intro X inst A _ _ _ f g hf hg
  exact API.equivariantJoinHomotopy G G id X A f g hf hg

end JointTopology.Bundles
