import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.DeckAction
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SurfaceTopology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.DeckGroup

open D12Complex.Surfaces P202Specs.Topology
universe u v
namespace FourVolumeAnalysis.AN04

private theorem trivialNormalizerQuotient {G : Type*} [Group G] (H : Subgroup G)
    (h : H = ⊥) :
    ∃ i : G ≃* NormalizerQuotient H, ∀ g : G,
      ∃ n : Subgroup.normalizer H, n.val = g ∧ i g = QuotientGroup.mk n := by
  subst H
  let K := Subgroup.normalizer (↑(⊥ : Subgroup G) : Set G)
  have ht : K = ⊤ := Subgroup.normalizer_eq_top_iff.mpr inferInstance
  let j : G →* K := (MonoidHom.id G).codRestrict K (by intro g; rw [ht]; trivial)
  have hj : Function.Bijective j :=
    ⟨fun _ _ h => congrArg Subtype.val h, fun k => ⟨k.val, Subtype.ext rfl⟩⟩
  let q := QuotientGroup.mk' ((⊥ : Subgroup G).subgroupOf K)
  have hq : Function.Bijective q := by
    refine ⟨?_, QuotientGroup.mk'_surjective _⟩
    intro a b hab
    obtain ⟨z, hz, rfl⟩ := (QuotientGroup.mk'_eq_mk' _).mp hab
    have hz' : z = 1 := Subtype.ext (show z.val = 1 from hz)
    rw [hz', mul_one]
  exact ⟨(MulEquiv.ofBijective j hj).trans (MulEquiv.ofBijective q hq),
    fun g => ⟨j g, rfl, rfl⟩⟩

private theorem fiberSubgroup_bot {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [SimplyConnectedSpace X]
    (p : C(X, Y)) (y : Y) (x : Fiber p y) : fiberSubgroup p y x = ⊥ := by
  apply bot_unique
  rintro _ ⟨g, rfl⟩
  rw [Subsingleton.elim g 1, map_one]
  exact Subgroup.one_mem _

private noncomputable def holomorphicDeckEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {S : RiemannSurface X}
    {T : RiemannSurface Y} {p : X → Y} (hp : HolomorphicCovering S T p) :
    DeckGroup p ≃* deckGroup S p := by
  let f : DeckGroup p →* deckGroup S p :=
    { toFun := fun F => ⟨F.val.toEquiv, comparisonBiholomorphic hp hp F.val F.property,
        F.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  apply MulEquiv.ofBijective f
  constructor
  · intro F G h
    exact Subtype.ext (Homeomorph.ext fun x => congrArg (fun g : deckGroup S p => g.val x) h)
  · rintro ⟨g, hg⟩
    rw [deckGroup_eq hp] at hg
    obtain ⟨e, he, heq⟩ := hg
    exact ⟨⟨e, he⟩, Subtype.ext heq⟩

theorem deckAction : Specs.FourVolumeAnalysis.AN04.deckAction_type.{u,v} := by
  intro X Y _ _ S T p x y hp
  have hc := hp.1.1.1
  let q : C(X, Y) := ⟨p, P202.Topology.coveringContinuous X Y p hc⟩
  have : SimplyConnectedSpace X := hp.1.2
  have := S.connected
  obtain ⟨hl, hpath, hs⟩ := surfaceConnectivity T
  let d := holomorphicDeckEquiv hp.1.1
  let e : Fiber q y := ⟨x, hp.2⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Φ, hΦ⟩ := P202.Topology.DeckGroup.deckGroup X Y hs q hc y e
    obtain ⟨i, hi⟩ := trivialNormalizerQuotient _ (fiberSubgroup_bot q y e)
    refine ⟨(i.trans Φ).trans d, fun g => ?_⟩
    obtain ⟨n, rfl, hn⟩ := hi g
    change (Φ (i n.val)).val x = _
    rw [hn]
    exact congrArg Subtype.val (hΦ n)
  · intro a F
    obtain ⟨G, rfl⟩ := d.surjective F
    intro ha
    have hG := P202.Topology.DeckGroup.free X Y q hc (p a) ⟨a, rfl⟩ G (Subtype.ext ha)
    rw [hG, map_one]
  · intro a b hab
    let u : Fiber q (p b) := ⟨a, hab⟩
    have hn : (fiberSubgroup q (p b) u).Normal := by
      rw [fiberSubgroup_bot]
      infer_instance
    obtain ⟨F, hF⟩ := (P202.Topology.DeckGroup.regularity X Y hs q hc (p b) u).mpr hn
      u ⟨b, rfl⟩
    exact ⟨d F, congrArg Subtype.val hF⟩

end FourVolumeAnalysis.AN04
