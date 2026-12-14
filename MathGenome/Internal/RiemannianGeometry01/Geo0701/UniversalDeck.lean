import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.UniversalDeck
import MathGenome.TopologyRiemannianGeometry.Topics.P202.Topology
import MathGenome.TopologyRiemannianGeometry.Topics.P202.Geometry

namespace Geo0701.UniversalDeck

open P202Specs.Topology
open P202.Topology
open Geo0701.Specs.UniversalDeck (Total projection distinguished)

universe u

private theorem trivialNormalizerQuotient {G : Type u} [Group G]
    {H : Subgroup G} (h : H = ⊥) :
    ∃ i : G ≃* NormalizerQuotient H,
      ∀ g : G, ∃ n : Subgroup.normalizer (H : Set G),
        n.val = g ∧ i g = QuotientGroup.mk n := by
  subst H
  let N := Subgroup.normalizer ((⊥ : Subgroup G) : Set G)
  have hN : N = ⊤ := Subgroup.normalizer_eq_top (⊥ : Subgroup G)
  let j : N ≃* G := MulEquiv.ofBijective N.subtype
    ⟨Subtype.val_injective, fun g => ⟨⟨g, hN.symm ▸ Subgroup.mem_top g⟩, rfl⟩⟩
  let k : NormalizerQuotient (⊥ : Subgroup G) ≃* N :=
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf (H := N))).trans
      QuotientGroup.quotientBot
  refine ⟨j.symm.trans k.symm, fun g => ⟨j.symm g, j.apply_symm_apply g, ?_⟩⟩
  apply k.injective
  change k (k.symm (j.symm g)) = k (QuotientGroup.mk (j.symm g))
  rw [k.apply_symm_apply]
  simp only [k, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

/-- The given path-class topology makes the endpoint projection a surjective
covering with simply connected total space. -/
theorem universalCover : Specs.UniversalDeck.UniversalCover.{u} := by
  intro n M _ _ S b
  let : LocallyPathConnectedSpace M :=
    SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hs := P202.Geometry.BonnetMyers.manifold_semilocallySimplyConnected S
  exact ⟨SubgroupCoverConstruction.covering M hs b ⊥,
    SubgroupCoverConstruction.simplyConnected M hs b⟩

/-- The classification isomorphism for the trivial subgroup, with multiplication
given by first-path-first concatenation on loops and composition on deck maps. -/
theorem deckEquivalence : Specs.UniversalDeck.DeckEquivalence.{u} := by
  intro n M _ _ S b
  let : LocallyPathConnectedSpace M :=
    SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hs := P202.Geometry.BonnetMyers.manifold_semilocallySimplyConnected S
  obtain ⟨hp, hsc⟩ := universalCover S b
  let : SimplyConnectedSpace (Total b) := hsc
  let p : C(Total b, M) := ⟨projection b, (covering_to_library hp).continuous⟩
  let e := distinguished b
  have hH : fiberSubgroup p b e = ⊥ :=
    SubgroupCoverConstruction.imageSubgroup M hs b ⊥ p.continuous
  obtain ⟨i, hi⟩ := trivialNormalizerQuotient hH
  obtain ⟨D, hD⟩ := DeckGroup.deckGroup (Total b) M hs p hp b e
  have hpoint (a : Pi1 M b) :
      deckFiber p b (D (i a)) e = fiberAction p b e a := by
    obtain ⟨m, hm, hclass⟩ := hi a
    rw [hclass, ← hm]
    exact hD m
  refine ⟨i.trans D, hpoint, fun c => ?_⟩
  obtain ⟨hcont, hzero, hone, hover⟩ := SubgroupCoverConstruction.prefixLift M hs b b ⊥ c
  let L : C(unitInterval, Total b) := ⟨SubgroupCover.prefixClasses ⊥ c, hcont⟩
  have hLift := monodromyEndpointFormula (Total b) M p hp b e c L hover hzero
  exact (congrArg Subtype.val (hpoint (loopClass c))).trans (hLift.trans hone)

/-- A deck transformation fixing any point of the cover is the identity. -/
theorem deckFree : Specs.UniversalDeck.DeckFree.{u} := by
  intro n M _ _ S b F x hx
  obtain ⟨hp, hsc⟩ := universalCover S b
  let : SimplyConnectedSpace (Total b) := hsc
  let p : C(Total b, M) := ⟨projection b, (covering_to_library hp).continuous⟩
  let e : Fiber p (p x) := ⟨x, rfl⟩
  exact DeckGroup.free (Total b) M p hp (p x) e F (Subtype.ext hx)

/-- Every fiber has the discrete subspace topology. -/
theorem discreteFiber : Specs.UniversalDeck.DiscreteFiber.{u} := by
  intro n M _ _ S b y
  exact (covering_to_library (universalCover S b).1 y).discreteTopology_fiber

end Geo0701.UniversalDeck
