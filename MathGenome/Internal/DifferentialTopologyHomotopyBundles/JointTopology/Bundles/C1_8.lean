import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_8
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BClassify
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFibration

namespace JointTopology.Bundles
open P202Specs.Topology P202.Topology
universe u

/-- Transport along the trace of a contraction sends every cube class
to the same constant class, even when the contraction moves the basepoint. -/
theorem BFibration.weak_of_contractible (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] : BFibration.weak X := by
  refine ⟨inferInstance, ?_⟩
  intro n x
  obtain ⟨y, ⟨H⟩⟩ := id_nullhomotopic X
  obtain ⟨E, hE⟩ := higherBasepointTransport n X x y (H.evalAt x)
  have hc (a : CubeMap (n+1) x) :
      E (cubeClass a) = cubeClass (GenLoop.const : CubeMap (n+1) y) :=
    hE a GenLoop.const ⟨cubeUnbasedHomotopy _ _ H x a⟩
  constructor
  intro a b
  obtain ⟨a,rfl⟩ := cubeClass_surjective a
  obtain ⟨b,rfl⟩ := cubeClass_surjective b
  exact E.injective ((hc a).trans (hc b).symm)

/-- Classification and homotopy groups of Milnor's classifying space (TOP06-1.8). -/
theorem classificationAndGroups : Expected.classificationAndGroups.{u} := by
  intro d G grp top S L
  let : T2Space G := S.topologicalManifold.hausdorff
  obtain ⟨_, _, ⟨U, hp, ha, hn⟩, hE, _⟩ := milnor.{u,u} G S L
  let := U.group_topology
  have hw := BFibration.weak_of_contractible (EG G)
  refine ⟨U, hp, ha, hn, ?_, ?_, ?_⟩
  · intro X t sep
    obtain ⟨num, iffIso, onto, nat⟩ := Classification.classification G U hp ha hn X
    refine ⟨num, iffIso, ?_, nat⟩
    intro P tP B hB
    obtain ⟨f, _, e, _⟩ := onto B hB
    exact ⟨f, ⟨e⟩⟩
  · exact (Classification.surj U).pathConnectedSpace U.continuous_proj
  · intro b
    obtain ⟨e, rfl⟩ := Classification.surj U b
    obtain ⟨D, h⟩ := BFibration.boundary U hn e
    obtain ⟨_, high, low⟩ := h hw
    exact ⟨fun n => ⟨MulEquiv.ofBijective (D.high n) (high n)⟩,
      ⟨MulEquiv.ofBijective D.low low⟩⟩

end JointTopology.Bundles
