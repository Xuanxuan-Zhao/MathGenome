import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SLayerLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLayerRetract
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDeckAction
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace JointTopology.LayerLift
open HandleData SurgeryData CoreData LayerData Set Topology Surgery.SDeckAction.Spec
open JointTopology.Homotopy.HCover
universe u v w

theorem motion : LayerLiftSpec.motion.{u,v,w} := by
  intro B E Y _ _ _ p hp j hj A H hH
  let D := fullLift p (range j)
  have cov := P202.Topology.covering_to_library hp.1
  have hex : ∀ x : D, ∃ y, j y = p x.val := fun x => x.property
  choose r hr using hex
  have cr : Continuous r := hj.continuous_iff.mpr (by
    rw [show j ∘ r = p ∘ Subtype.val from funext hr]
    exact cov.continuous.comp continuous_subtype_val)
  let F : C(D × unitInterval, B) :=
    ⟨fun z => j (H (z.2,r z.1)), hj.continuous.comp
      (hH.1.comp (continuous_snd.prodMk (cr.comp continuous_fst)))⟩
  obtain ⟨L,⟨hL,h0⟩,_⟩ := homotopyLifting E B D p hp.1 F
    ⟨Subtype.val,continuous_subtype_val⟩ (fun x => by
      change p x.val = j (H (0,r x))
      rw [hH.2.1,hr])
  let K : unitInterval × D → D := fun z =>
    ⟨L (z.2,z.1),H (z.1,r z.2),(hL (z.2,z.1)).symm⟩
  have ck : Continuous K := (L.continuous.comp continuous_swap).subtype_mk _
  have proj (t : unitInterval) (x : D) : r (K (t,x)) = H (t,r x) :=
    hj.injective ((hr _).trans (hL (x,t)))
  have zero (x : D) : (K (0,x)).val = x.val := h0 x
  have path (x : D) : Continuous (fun t => (K (t,x)).val) :=
    continuous_subtype_val.comp (ck.comp (continuous_id.prodMk continuous_const))
  refine ⟨r,K,cr,hr,⟨ck,fun x => Subtype.ext (zero x),?_,?_⟩,proj,?_⟩
  · intro x
    exact ⟨_,hH.2.2.1 (r x),(hL (x,1)).symm⟩
  · rintro t x ⟨a,ha,e⟩
    have hx : r x ∈ A := (hj.injective ((hr x).trans e.symm)).symm ▸ ha
    apply Subtype.ext
    exact congrFun (cov.eq_of_comp_eq (path x) (continuous_const (y := x.val))
      (funext fun s => by
        change p (K (s,x)).val = p x.val
        rw [← hr, proj, hH.2.2.2 s _ hx,hr]) 0 (zero x)) t
  · intro g t x y e
    have eq : r x = r y := hj.injective (by rw [hr,hr,← e,g.property])
    exact congrFun (cov.eq_of_comp_eq (g.val.continuous.comp (path x)) (path y)
      (funext fun s => by
        change p (g.val (K (s,x)).val) = p (K (s,y)).val
        rw [g.property,← hr,← hr (K (s,y)),proj,proj,eq]) 0 (by
          change g.val (K (0,x)).val = (K (0,y)).val
          rw [zero,zero,e])) t

private theorem hausdorff {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    [T2Space B] {p : E → B} (cov : IsCoveringMap p) : T2Space E := by
  constructor
  intro x y h
  by_cases e : p x = p y
  · exact cov.isSeparatedMap x y e h
  obtain ⟨U,V,hU,hV,hx,hy,hd⟩ := t2_separation e
  exact ⟨_,_,hU.preimage cov.continuous,hV.preimage cov.continuous,hx,hy,
    hd.preimage p⟩

private theorem diskConvex (k : ℕ) : Convex ℝ {x : V k | ‖x‖ ≤ 1} := by
  simpa [Metric.closedBall,dist_zero_right] using! convex_closedBall (0 : V k) (1 : ℝ)

private theorem diskCompact (k : ℕ) : CompactSpace (Disk k) := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V k) 1

theorem copies : LayerLiftSpec.copies.{u,v} := by
  intro B E _ _ _ _ p hp k q b hb
  have cov := P202.Topology.covering_to_library hp.1
  let := hausdorff cov
  let := diskCompact k
  let := diskCompact q
  let : ContractibleSpace (Disk k) := (diskConvex k).contractibleSpace ⟨0,by simp⟩
  let : ContractibleSpace (Disk q) := (diskConvex q).contractibleSpace ⟨0,by simp⟩
  let : LocallyPathConnectedSpace (Disk k) := Convex.locallyPathConnectedSpace _ (diskConvex k)
  let : LocallyPathConnectedSpace (Disk q) := Convex.locallyPathConnectedSpace _ (diskConvex q)
  let z : Handle k q := (⟨0,by simp⟩,⟨0,by simp⟩)
  constructor
  · obtain ⟨e,he⟩ := hp.1.1 (b z)
    obtain ⟨a,⟨_,ha⟩,_⟩ := cov.existsUnique_continuousMap_lifts ⟨b,hb.continuous⟩ z e he
    exact ⟨a,a.continuous,ha⟩
  intro l hl pl
  let a := fun g : deckGroup p => g.val ∘ l
  have ca (g) : Continuous (a g) := g.val.continuous.comp hl
  have pa (g) (x) : p (a g x) = b x := (g.property _).trans (congrFun pl x)
  have free (g h : deckGroup p) (x : E) (e : g.val x = h.val x) : g = h :=
    Subtype.ext (Homeomorph.ext (congrFun (cov.eq_of_comp_eq g.val.continuous h.val.continuous
      (funext fun y => (g.property y).trans (h.property y).symm) x e)))
  have emb (g) : IsClosedEmbedding (a g) := (ca g).isClosedEmbedding (by
    intro x y h
    apply hb.injective
    rw [← pa g x,← pa g y,h])
  have one (y) (hy : y ∈ fullLift p (range b)) : ∃! g, y ∈ range (a g) := by
    obtain ⟨x,hx⟩ := hy
    obtain ⟨g,hg⟩ := hp.2 (l x) y ((congrFun pl x).trans hx)
    refine ⟨g,⟨x,hg⟩,?_⟩
    rintro h ⟨w,hw⟩
    have eq : w = x := hb.injective (by rw [← pa h w,hw,hx])
    subst w
    exact free h g (l x) (hw.trans hg.symm)
  have lf : LocallyFinite (fun g => range (a g)) := by
    intro y
    by_cases hy : y ∈ fullLift p (range b)
    · obtain ⟨g,⟨x,hx⟩,_⟩ := one y hy
      obtain ⟨U,hU,yU,inj⟩ := cov.isLocalHomeomorph.isLocallyInjective y
      obtain ⟨V,hV,eV⟩ := hb.isInducing.isOpen_iff.mp (hU.preimage (ca g))
      have yV : p y ∈ V := by
        rw [← hx,pa]
        change x ∈ b ⁻¹' V
        rw [eV]
        exact show a g x ∈ U from hx.symm ▸ yU
      refine ⟨U ∩ p ⁻¹' V,(hU.inter (hV.preimage cov.continuous)).mem_nhds ⟨yU,yV⟩,
        (finite_singleton g).subset ?_⟩
      rintro h ⟨_,⟨w,rfl⟩,hw,hv⟩
      have gw : a g w ∈ U := by
        change w ∈ a g ⁻¹' U
        rw [← eV]
        change b w ∈ V
        rw [← pa h]
        exact hv
      exact free h g (l w) (inj hw gw ((pa h w).trans (pa g w).symm))
    · have cl := (isCompact_range hb.continuous).isClosed.preimage cov.continuous
      refine ⟨_,cl.isOpen_compl.mem_nhds hy,(finite_empty).subset ?_⟩
      rintro g ⟨_,⟨x,rfl⟩,hn⟩
      exact (hn ⟨x,(pa g x).symm⟩).elim
  refine ⟨?_,emb,one,lf,?_⟩
  · intro f hf pf
    obtain ⟨g,hg⟩ := hp.2 (l z) (f z) ((congrFun pl z).trans (congrFun pf z).symm)
    refine ⟨g,cov.eq_of_comp_eq (ca g) hf ((funext (pa g)).trans pf.symm) z hg,?_⟩
    intro h hh
    exact free h g (l z) ((congrFun hh z).trans hg.symm)
  · intro T hT
    refine ⟨fun ht g => ht.preimage (ca g),fun ht => ?_⟩
    have e : T = ⋃ g, a g '' (a g ⁻¹' T) := by
      ext y
      constructor
      · intro hy
        obtain ⟨g,⟨x,rfl⟩,_⟩ := one y (hT hy)
        exact mem_iUnion.mpr ⟨g,x,hy,rfl⟩
      · intro hy
        obtain ⟨g,x,hx,rfl⟩ := mem_iUnion.mp hy
        exact hx
    rw [e]
    exact (lf.subset fun g => image_subset_range _ _).isClosed_iUnion
      (fun g => (emb g).isClosedMap _ (ht g))

theorem attachment : LayerLiftSpec.attachment.{u,v,w} := by
  intro B E _ _ _ _ p hp d k q L W Y F f ms hm j hj l hl
  let M := {m // m ∈ ms}
  let A := fullLift p (j '' range f)
  let D := fullLift p (range j)
  let R := fullLift p (j '' cells (W := W) f ms)
  let c := fun (m : M) (g : deckGroup p) => g.val ∘ l m ∘ axis k q
  have cov := P202.Topology.covering_to_library hp.1
  let := hausdorff cov
  let := diskCompact k
  have hs (m : M) := (copies hp
    (hj.comp (hm.2.1 m.val m.property).1.isEmbedding)).2 (l m) (hl m).1 (hl m).2
  have pc (m : M) (g : deckGroup p) (x) :
      p (c m g x) = j (m.val.2 (axis k q x)) :=
    (g.property _).trans (congrFun (hl m).2 _)
  have ec (m : M) (g : deckGroup p) : IsClosedEmbedding (c m g) := by
    have ha : Continuous (axis k q) := continuous_id.prodMk continuous_const
    exact (((hs m).2.1 g).continuous.comp ha).isClosedEmbedding
      (fun _ _ e => congrArg Prod.fst (((hs m).2.1 g).injective e))
  have ad : A ⊆ D := by
    rintro y ⟨x,_,hx⟩
    exact ⟨x,hx⟩
  have cd (m g x) : c m g x ∈ D := ⟨_,(pc m g x).symm⟩
  have cover (y) : y ∈ R ↔ y ∈ A ∨ ∃ m g, y ∈ range (c m g) := by
    constructor
    · rintro ⟨_,(h|⟨z,hz,⟨x,t⟩,ht,rfl⟩),e⟩
      · exact Or.inl ⟨_,h,e⟩
      have et : t = (axis k q x).2 := Subtype.ext ht
      subst t
      let m : M := ⟨z,hz⟩
      obtain ⟨g,⟨a,ha⟩,_⟩ := (hs m).2.2.1 y ⟨axis k q x,e⟩
      have ea : a = axis k q x := (hm.2.1 z hz).1.injective (hj.injective
        (((congrFun (hl m).2 a).symm.trans (g.property _).symm).trans
          ((congrArg p ha).trans e.symm)))
      subst a
      exact Or.inr ⟨m,g,x,ha⟩
    · rintro (⟨x,hx,e⟩|⟨m,g,x,rfl⟩)
      · exact ⟨x,Or.inl hx,e⟩
      exact ⟨_,Or.inr ⟨m.val,m.property,axis k q x,rfl,rfl⟩,(pc m g x).symm⟩
  refine ⟨?_,cover,?_⟩
  · intro m g x
    have meet := (LayerRetract.cellTopology hm).1 m.val m.property
    constructor
    · rintro ⟨_,⟨z,rfl⟩,e⟩
      obtain ⟨h,_⟩ := (meet.2 z x).mp (hj.injective (e.trans (pc m g x)))
      exact h
    · intro h
      refine ⟨_,⟨F.map (m.val.1.a (⟨x.val,h⟩,(axis k q x).2)),rfl⟩,?_⟩
      exact (congrArg j ((meet.2 _ x).mpr ⟨h,rfl⟩)).trans (pc m g x).symm
  intro T hT
  constructor
  · rintro ⟨U,hU,rfl⟩
    refine ⟨⟨U,hU,by rw [inter_assoc,inter_eq_self_of_subset_right ad]⟩,?_⟩
    intro m g
    have eq : c m g ⁻¹' (U ∩ D) = c m g ⁻¹' U :=
      Set.ext fun x => ⟨fun h => h.1,fun h => ⟨h,cd m g x⟩⟩
    rw [eq]
    exact hU.preimage (ec m g).continuous
  rintro ⟨⟨V,hV,eV⟩,ht⟩
  obtain ⟨S,hS,eS⟩ := hj.isInducing.isClosed_iff.mp hm.1.isClosed_range
  have old : A = (p ⁻¹' S) ∩ D := by
    ext y
    constructor
    · rintro ⟨x,hx,e⟩
      have h : x ∈ j ⁻¹' S := eS.symm ▸ hx
      exact ⟨show p y ∈ S from e ▸ (show j x ∈ S from h),x,e⟩
    · rintro ⟨hy,x,hx⟩
      refine ⟨x,?_,hx⟩
      rw [← eS]
      exact show j x ∈ S from hx.symm ▸ (show p y ∈ S from hy)
  let piece := fun (m : M) (g : deckGroup p) => c m g '' (c m g ⁻¹' T)
  have closed (m : M) : IsClosed (⋃ g, piece m g) := by
    have lf : LocallyFinite (piece m) := (hs m).2.2.2.1.subset (by
      rintro g _ ⟨x,_,rfl⟩
      exact ⟨axis k q x,rfl⟩)
    exact lf.isClosed_iUnion fun g => (ec m g).isClosedMap _ (ht m g)
  let : Finite M := ms.finite_toSet
  refine ⟨(V ∩ p ⁻¹' S) ∪ ⋃ m, ⋃ g, piece m g,
    (hV.inter (hS.preimage cov.continuous)).union (isClosed_iUnion_of_finite closed),?_⟩
  rw [union_inter_distrib_right,inter_assoc,← old,← eV]
  ext y
  constructor
  · intro hy
    rcases (cover y).mp (hT hy) with ha|⟨m,g,x,rfl⟩
    · exact Or.inl ⟨hy,ha⟩
    exact Or.inr ⟨mem_iUnion₂.mpr ⟨m,g,x,hy,rfl⟩,cd m g x⟩
  · rintro (⟨hy,_⟩|⟨h,_⟩)
    · exact hy
    obtain ⟨m,g,x,hx,rfl⟩ := mem_iUnion₂.mp h
    exact hx

end JointTopology.LayerLift
