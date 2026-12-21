import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverDefinitions
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringLifting

namespace GeoEleven.D02

universe u v w

/-- A surjective covering projection sending the chosen point to the basepoint. -/
abbrev BasedCover := @GeoElevenSpecs.D02.BasedCover

/-- A pointed homeomorphism over the common base of two based covers. -/
abbrev BasedCoverEquiv {E : Type u} {D : Type w} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace D] [TopologicalSpace B]
    (p : E → B) (q : D → B) (e : E) (d : D) : Prop :=
  GeoElevenSpecs.D02.BasedCoverEquiv p q e d

/-- A based covering projection with simply connected total space. -/
abbrev BasedUniversalCover := @GeoElevenSpecs.D02.BasedUniversalCover

/-- The fundamental group with multiplication in traversal order. -/
abbrev Pi1 := GeoElevenSpecs.D02.Pi1

theorem basedCover_iff_covering {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) (e : E) (b : B) :
    BasedCover p e b ↔ P202Specs.Topology.Covering p ∧ p e = b := by
  constructor
  · rintro ⟨hp, hs, he⟩
    exact ⟨(P202.Topology.coveringBridge E B p).mpr ⟨hp, hs⟩, he⟩
  · rintro ⟨hp, he⟩
    obtain ⟨hcover, hs⟩ := (P202.Topology.coveringBridge E B p).mp hp
    exact ⟨hcover, hs, he⟩

/-- A product of loop classes traverses the first loop, then the second. -/
theorem loopClass_trans (B : Type*) [TopologicalSpace B] (b : B) (a c : Path b b) :
    P202Specs.Topology.loopClass (a.trans c) =
      P202Specs.Topology.loopClass a * P202Specs.Topology.loopClass c := rfl

/-- Passing to Mathlib's fundamental group keeps the paths and reverses the factors. -/
theorem pi1_unop_mul (B : Type*) [TopologicalSpace B] (b : B) (a c : Pi1 B b) :
    (a * c).unop = (c.unop : FundamentalGroup B b) * a.unop := rfl

end GeoEleven.D02
