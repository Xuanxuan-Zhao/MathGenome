import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrames

noncomputable section
namespace JointTopology.Bundles.Grass
namespace API
abbrev Stiefel : Expected.StiefelType := @JointTopology.Bundles.Grass.Stiefel
abbrev columns : Expected.columnsType := @JointTopology.Bundles.Grass.columns
abbrev extend : Expected.extendType := @JointTopology.Bundles.Grass.extend
abbrev right : Expected.rightType := @JointTopology.Bundles.Grass.right
abbrev Plane : Expected.PlaneType := @JointTopology.Bundles.Grass.Plane
abbrev spanMap : Expected.spanMapType := @JointTopology.Bundles.Grass.spanMap
abbrev extendPlane : Expected.extendPlaneType := @JointTopology.Bundles.Grass.extendPlane
abbrev rotationGroup : Expected.rotationGroupType := @JointTopology.Bundles.Grass.rotationGroup
abbrev rotationRel : Expected.rotationRelType := @JointTopology.Bundles.Grass.rotationRel
abbrev Oriented : Expected.OrientedType := @JointTopology.Bundles.Grass.Oriented
abbrev orientedSpan : Expected.orientedSpanType := @JointTopology.Bundles.Grass.orientedSpan
abbrev extendOriented : Expected.extendOrientedType := @JointTopology.Bundles.Grass.extendOriented
abbrev forget : Expected.forgetType := @JointTopology.Bundles.Grass.forget
abbrev finiteFrames : Expected.finiteFramesType := @JointTopology.Bundles.Grass.finiteFrames
abbrev finitePlanes : Expected.finitePlanesType := @JointTopology.Bundles.Grass.finitePlanes
abbrev finiteOriented : Expected.finiteOrientedType := @JointTopology.Bundles.Grass.finiteOriented
abbrev unionFrames : Expected.unionFramesType := @JointTopology.Bundles.Grass.unionFrames
abbrev unionPlanes : Expected.unionPlanesType := @JointTopology.Bundles.Grass.unionPlanes
abbrev unionOriented : Expected.unionOrientedType := @JointTopology.Bundles.Grass.unionOriented
abbrev fiberEquiv : Expected.fiberEquivType := @JointTopology.Bundles.Grass.fiberEquiv
abbrev Tautological : Expected.TautologicalType := @JointTopology.Bundles.Grass.Tautological
abbrev OrientedTautological : Expected.OrientedTautologicalType := @JointTopology.Bundles.Grass.OrientedTautological
abbrev evaluate : Expected.evaluateType := @JointTopology.Bundles.Grass.evaluate
abbrev evaluateOriented : Expected.evaluateOrientedType := @JointTopology.Bundles.Grass.evaluateOriented
abbrev tautTopology : Expected.tautTopologyType := @JointTopology.Bundles.Grass.tautTopology
abbrev orientedTautTopology : Expected.orientedTautTopologyType := @JointTopology.Bundles.Grass.orientedTautTopology
end API

theorem injectiveStiefel : Expected.injectiveStiefelType := by
  rintro 𝕜 _ r s t h ⟨a, ha, hfa⟩ ⟨b, hb, hfb⟩ e
  have eq : a = b := congrArg Stiefel.eval e
  subst b
  rfl

theorem exhaustStiefel : Expected.exhaustStiefelType := by
  intro 𝕜 _ r a
  obtain ⟨N, _, hz, hp⟩ := a.orth
  exact ⟨N, ⟨a.eval, a.inj, N, le_rfl, hz, hp⟩, rfl⟩

theorem injectivePlane : Expected.injectivePlaneType := by
  rintro 𝕜 _ r s t h ⟨a, ha⟩ ⟨b, hb⟩ e
  have eq : a = b := congrArg Plane.space e
  subst b
  rfl

theorem exhaustPlane : Expected.exhaustPlaneType := by
  rintro 𝕜 _ r ⟨w, ⟨a, rfl⟩⟩
  obtain ⟨N, b, rfl⟩ := exhaustStiefel a
  exact ⟨N, spanMap b, rfl⟩

theorem injectiveOriented : Expected.injectiveOrientedType := by
  intro r s t h x y
  refine Quotient.inductionOn₂ (s₁ := rotationRel r s) (s₂ := rotationRel r s) x y ?_
  intro a b e
  change orientedSpan (extend h a) = orientedSpan (extend h b) at e
  obtain ⟨g, hg⟩ := Quotient.exact e
  exact Quotient.sound (s := rotationRel r s) ⟨g, injectiveStiefel h hg⟩

theorem exhaustOriented : Expected.exhaustOrientedType := by
  intro r x
  refine Quotient.inductionOn (s := rotationRel r ⊤) x ?_
  intro a
  obtain ⟨N, b, rfl⟩ := exhaustStiefel a
  exact ⟨N, orientedSpan b, rfl⟩

end JointTopology.Bundles.Grass
