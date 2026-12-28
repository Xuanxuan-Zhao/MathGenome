import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameTwisted

noncomputable section
namespace JointTopology.Bundles.FrameNatural.Twisted
open P202.Cellular P202Specs.Topology CategoryTheory P202Specs.SingularChains
open Loop Loop.Obstruction Naturality JointTopology.Homotopy Stages.FirstGroup
open Components Top03Specs.LocalSingular
attribute [local instance] Components.cw Components.conn
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000
universe u
variable {X : Type u} [TopologicalSpace X] [CWStructure X]
    {j n : ℕ} {V : VBundle ℝ X} {m : V.Metric}

def inside (i : Components.Part X) : CellularMap (part i) X where
  map := (inclusion i).hom
  skeletal k _ h := by rw [Components.skeleton] at h; exact h

def partialOn (s : Section (inc V m j) n) (i : Components.Part X) :
    Section (pullInc (inc V m j) (inside i).map) n := by
  let u : skeletonLT (part i) (n+1) → skeletonLT X (n+1) := fun z =>
    ⟨z.val.val,(inside i).skeletal _ z.property⟩
  have hu : Continuous u := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact ⟨fun z => s.val (u z),continuous_subtype_val.prodMk (s.cont.comp hu)⟩

def chartOn (i : Components.Part X) (c : Cell (part i) n)
    (T : Chart (inc V m j) (characteristic X n c.val)) :
    Chart (pullInc (inc V m j) (inside i).map) (characteristic (part i) n c) where
  e := T.e
  normalized := T.normalized
  forward z v h := T.forward z v h.snd
  backward z v := ((characteristic (part i) n c).continuous.comp z.continuous).prodMk
    (T.backward z v)

lemma glue_cycles {L : LocalSystems.integral.{0,u} X} (z : ∀ i : Components.Part X, Z (Components.coeff L i) n) :
    ∃ w : Z L n, ∀ i, res w.val i = (z i).val := by
  obtain ⟨w,hw⟩ := glue_co (L:=L) (fun i => (z i).val)
  refine ⟨⟨w,?_⟩,hw⟩
  change δ L n w = 0
  apply res_ext
  intro i
  rw [res_d,hw]
  exact (z i).property

lemma glue_same {L : LocalSystems.integral.{0,u} X} {v w : Co L (n+1)}
    (h : ∀ i : Components.Part X, Same _ (res v i) (res w i)) : Same L v w := by
  choose t ht using h
  obtain ⟨b,hb⟩ := glue_co (L:=L) t
  refine ⟨b,?_⟩
  apply res_ext
  intro i
  rw [res_d,hb,ht]
  rfl

lemma glue_vanish {L : LocalSystems.integral.{0,u} X} {w : Co L n}
    (h : ∀ i : Components.Part X, Vanishes (res w i)) : Vanishes w := by
  intro s hs
  obtain ⟨i,t,rfl⟩ := lift_simplex s
  apply h i t
  intro u
  rw [Components.skeleton]
  exact hs u

theorem realize (hr : V.rank = j+(n+3)) (L : TransportSystem V m j n)
    (a : ∀ x, D V m j x) [ParacompactSpace X] :
    ∃ z : Z (localSystem L a) (n+3), Realizes (higher L a) z := by
  obtain ⟨s₀⟩ := lowerFrames V m stiefel hr
  obtain ⟨P,_,q,hq,hb,hi,_⟩ := HCubeSphere.oriented (n+1)
  obtain ⟨frame⟩ := HDiffDisk.frames (n+2)
  choose z hz using fun i => connected_small L a (inside i) hr (partialOn s₀ i)
  obtain ⟨v,hv⟩ := glue_cycles (L:=localSystem L a) z
  refine ⟨v,⟨s₀⟩,⟨⟨frame,q,P OnePoint.infty,hq,hb,hi⟩⟩,?_⟩
  intro s
  choose w hw h0 hc using fun i => hz i (partialOn s i)
  obtain ⟨t,ht⟩ := glue_cycles (L:=localSystem L a) w
  refine ⟨t,glue_same ?_,glue_vanish ?_,?_⟩
  · intro i
    rw [ht,hv]
    exact hw i
  · intro i
    rw [ht]
    exact h0 i
  intro c T Q
  let i := tag (characteristic X _ c (Loop.center _))
  let d : Cell (part i) (n+3) := ⟨c,rfl⟩
  have h := hc i d (chartOn i d T) Q
  rw [←ht i] at h
  exact h

theorem existence : existenceType.{u} := by
  intro X _ _ V m j n hr
  let := CWParacompact.base X
  obtain ⟨L⟩ := coefficientSystem V m stiefel hr
  let data := fiberBase V m j (n+1) hr
  let a (x : X) := (data.1 x).2.1.some
  exact ⟨higher L a,realize hr L a⟩

end JointTopology.Bundles.FrameNatural.Twisted
end
