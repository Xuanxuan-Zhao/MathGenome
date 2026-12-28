import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAmbientTubes

namespace JointTopology.Surgery.SAmbientTubes
open JointTopology.AmbientTubeContracts
noncomputable section
universe u v w z t

abbrev LowerSet : LowerSetType.{u,v} := @JointTopology.AmbientTubes.LowerSet.{u,v}

abbrev PartialSystem : PartialSystemType.{u,v,w,z} := @JointTopology.AmbientTubes.PartialSystem.{u,v,w,z}

abbrev FullSystem : FullSystemType.{u,v,w,z} := @JointTopology.AmbientTubes.FullSystem.{u,v,w,z}

abbrev allTubes : allTubesType.{u,v,w,z} := @JointTopology.AmbientTubes.allTubes.{u,v,w,z}

abbrev toControl : toControlType.{u,v,w,z} := @JointTopology.AmbientTubes.toControl.{u,v,w,z}

abbrev restrict : restrictType.{u,v,w,z} := @JointTopology.AmbientTubes.restrict.{u,v,w,z}

abbrev Preserves : PreservesType.{u,v,w,z,t} := @JointTopology.AmbientTubes.Preserves.{u,v,w,z,t}

abbrev ProjectionCommutes : ProjectionCommutesType.{u,v,w,z} := @JointTopology.AmbientTubes.ProjectionCommutes.{u,v,w,z}

abbrev RadiusCommutes : RadiusCommutesType.{u,v,w,z} := @JointTopology.AmbientTubes.RadiusCommutes.{u,v,w,z}

abbrev Incidence : IncidenceType.{u,v,w,z} := @JointTopology.AmbientTubes.Incidence.{u,v,w,z}

abbrev Rank : RankType.{u,v,w,z} := @JointTopology.AmbientTubes.Rank.{u,v,w,z}

end
end JointTopology.Surgery.SAmbientTubes

namespace JointTopology.AmbientTubes
open Whitney Control SmoothManifolds ModelData
universe u v w z t

/-- Forget maximal tubes and restrict the ambient equations to X (8.9). -/
theorem compatibleOnSet {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type v}
    {D : Stratification S X ι} {T : FullSystem.{u,v,w,z} D}
    {P : Type t} {f : M → P}
    (hi : Incidence D T) (hr : Rank D T) (hf : Preserves D T f)
    (hp : ProjectionCommutes D T) (hq : RadiusCommutes D T) :
    Compatible D (toControl D T) (fun x => f x.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i _ j hne x h
    have hij := hi i (Set.mem_univ i) j hne x h
    exact ⟨hij, hr i (Set.mem_univ i) j hij x h⟩
  · intro i _ x h
    exact (hf i (Set.mem_univ i) x.val h).symm
  · intro i _ j _ hij x ha hb h
    exact ⟨hp i (Set.mem_univ i) j (Set.mem_univ j) hij x.val ha hb h,
      hq i (Set.mem_univ i) j (Set.mem_univ j) hij x.val ha hb h⟩

end JointTopology.AmbientTubes
