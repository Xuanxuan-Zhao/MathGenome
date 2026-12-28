import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_13
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_14

namespace JointTopology.Whitney
universe u v t

theorem depthOneCenters : depthOneCentersType.{u,v} := by
  intro n k M _ S X ι D depth
  refine ⟨?_, fun _ _ _ _ h => D.disjoint h⟩
  rintro i ⟨j, hij⟩
  have inside : X ∩ closure (D.piece i).carrier ⊆ (D.piece i).carrier := by
    rintro x ⟨hx, hc⟩
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (D.cover.ge hx)
    by_contra hout
    have hri : Incident X (D.piece r) (D.piece i) :=
      ⟨fun eq => hout (eq ▸ hr), x, hr, hx, hc⟩
    have lt := lt_trans (D.frontier r i hri).2 (D.frontier i j hij).2
    exact depth r i j (fun eq => lt.ne (congrArg (fun a => (D.piece a).dim) eq)) hri hij
  constructor
  · have eq : {x : X | x.val ∈ (D.piece i).carrier} =
        (Subtype.val : X → M) ⁻¹' closure (D.piece i).carrier :=
      Set.ext fun x => ⟨fun h => subset_closure h, fun h => inside ⟨x.property, h⟩⟩
    rw [eq]
    exact isClosed_closure.preimage continuous_subtype_val
  · intro hX
    have sub : (D.piece i).carrier ⊆ X :=
      fun _ hx => D.cover.le (Set.mem_iUnion.mpr ⟨i, hx⟩)
    exact isClosed_of_closure_subset fun _ hx => inside ⟨closure_minimal sub hX hx, hx⟩

theorem depthOneIsotopy : depthOneIsotopyType.{u,v,t} := by
  intro n m k l M _ P _ S X ι D hX hw _ Q hQ f hf hs g hp
  have h := firstIsotopy D hX hw Q hQ f hf hs hp
  exact ⟨h.1, h.2.1⟩

end JointTopology.Whitney
