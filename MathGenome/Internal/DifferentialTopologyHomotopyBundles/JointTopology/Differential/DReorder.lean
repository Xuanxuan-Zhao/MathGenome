import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderBatch
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderSort
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceMorse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderSort
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderBatch
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderInterchange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Maps.Proper.Basic

/-! Low-index handle ordering, TOP02-5.8-A1. Local motions on a level of
dimension `d = m - 1` move individual centers. The radial estimates and
the pullback apply to the entire parametrized wall, including its rim. -/

noncomputable section
namespace JointTopology.Reorder
open HandleData SurgeryData AttachTransport QuadraticData TraceMorse Set Filter Topology
open private MovePoints.nearby from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
universe u
variable {d k q : ℕ} {L M : Closed.{u} d}
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

private theorem beltDense {Z : Set L.X} (hz : BeltSet L Z) :
    IsOpen Zᶜ ∧ Dense Zᶜ := by
  let : T2Space L.X := L.smooth.topologicalManifold.hausdorff
  obtain ⟨k,q,a,hk,rfl⟩ := hz
  constructor
  · rw [isOpen_compl_iff]
    have hs : IsClosed (attachingSphere q k) :=
      isClosed_eq (f := fun p : Wall q k => p.2.val) (by fun_prop) continuous_const
    exact (hs.isCompact.image a.emb.continuous).isClosed
  intro x
  by_cases h : x ∈ attaching a
  · obtain ⟨⟨v,w⟩,hw,rfl⟩ := h
    change w.val = 0 at hw
    rw [mem_closure_iff]
    intro U ho hu
    have hU : (fun y : Disk k => a.a (v,y)) ⁻¹' U ∈ 𝓝 w :=
      (a.emb.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
        (ho.mem_nhds hu)
    obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hε zero_lt_one)
    let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    obtain ⟨z,hz⟩ := exists_norm_eq (V k) ht.le
    let y : Disk k := ⟨z,hz.le.trans (lt_min_iff.mp ht').2.le⟩
    refine ⟨a.a (v,y),hs ?_,?_⟩
    · change dist z w.val < ε
      rw [hw,dist_zero_right,hz]
      exact (lt_min_iff.mp ht').1
    · rintro ⟨p,hp,he⟩
      have e := a.emb.injective he
      subst p
      change z = 0 at hp
      simp [hp] at hz
      exact ht.ne hz
  exact subset_closure h

/-- The neighborhood of reachable points meets the dense complement even
in level dimension one. Use disjoint neighborhoods for the two centers. -/
theorem move_conditional : moveType.{u} := by
  intro d L _ Z hZ hz U ho x hx
  have hd : Dense (⋃₀ Z)ᶜ := by
    clear ho hx
    induction Z, hZ using Set.Finite.induction_on with
    | empty => simp
    | @insert z Z _ _ ih =>
      rw [sUnion_insert, compl_union]
      obtain ⟨op,dn⟩ := beltDense (L := L) (hz z (mem_insert _ _))
      exact dn.inter_of_isOpen_left (ih fun w hw => hz w (mem_insert_of_mem _ hw)) op
  obtain ⟨y,hy,hU,hm⟩ := hd.inter_nhds_nonempty (inter_mem (ho.mem_nhds hx)
    (MovePoints.nearby L.smooth L.closed.2 ho x hx))
  exact ⟨y,hU,hy,hm⟩

private theorem uniformBound {X : Type} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : Continuous f) (hp : ∀ x ∈ K, 0 < f x)
    {b : ℝ} (hb : 0 < b) : ∃ c ∈ Ioo (0:ℝ) b, ∀ x ∈ K, c < f x := by
  obtain ⟨v,hv,lower⟩ := hK.exists_forall_le' hf.continuousOn hp
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hb hv)
  obtain ⟨cb,cv⟩ := lt_min_iff.mp hc'
  exact ⟨c,⟨hc,cb⟩,fun x hx => cv.trans_le (lower x hx)⟩

theorem shrink_conditional : Reorder.shrinkType.{u} := by
  intro d k q L a U ho hs
  obtain ⟨c,hc,h⟩ := uniformBound (ho.isClosed_compl.preimage a.emb.continuous).isCompact
    (f := fun p => ‖p.2.val‖) (by fun_prop)
    (fun p hp => norm_pos_iff.mpr fun he => hp (hs ⟨p,he,rfl⟩)) zero_lt_one
  exact ⟨c,hc,Surgery.shrinkAttachment a c hc.1 hc.2.le,fun p hp =>
    Classical.byContradiction fun hn => (h p hn).not_ge hp⟩

/-- Add radius zero to compactify the radial part of the graph of Across. -/
private def closedRay {n : ℕ} (v : Sphere n) (s : unitInterval) : Disk n :=
  ⟨s.val • v.val, by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg s.property.1,
    v.property, mul_one]; exact s.property.2⟩

variable {a : Framing L k q}

private def radialPair (R : Replacement a M) (p : Rim k q × unitInterval) : L.X × M.X :=
  (a.a (p.1.1,closedRay p.1.2 p.2), R.insert (p.1.2,closedRay p.1.1 p.2))

/-- The extra pairs at radius zero end on the belt. Restricting to the
given feet therefore recovers exactly the graph of the pullback. -/
private theorem acrossContinuous (R : Replacement a M) (e : Framing M 1 d)
    (avoid : Disjoint (range e.a) (beltSphere R))
    (h : Wall 1 d → L.X) (hh : ∀ p, Across R (h p) (e.a p))
    (bij : bijectionType.{u}) : Continuous h := by
  let : T2Space L.X := L.smooth.topologicalManifold.hausdorff
  let : T2Space M.X := M.smooth.topologicalManifold.hausdorff
  let : CompactSpace L.X := L.closed.1
  let K := range (fun z : complement a => (z.val,R.keep z)) ∪ range (radialPair R)
  have hk : IsClosed K := by
    apply IsClosed.union
    · exact (isCompact_range (continuous_subtype_val.prodMk R.kept.continuous)).isClosed
    · have hc : Continuous (radialPair R) := by
        unfold radialPair closedRay
        exact (a.emb.continuous.comp (by fun_prop)).prodMk
          (R.inserted.continuous.comp (by fun_prop))
      exact (isCompact_range hc).isClosed
  have eq : Function.graph h = (fun z : Wall 1 d × L.X => (z.2,e.a z.1)) ⁻¹' K := by
    ext ⟨p,x⟩
    rw [Function.mem_graph]
    change h p = x ↔ (x,e.a p) ∈ K
    constructor
    · rintro rfl
      rcases hh p with ⟨z,hz,he⟩ | ⟨v,w,s,hx,he⟩
      · exact Or.inl ⟨z,Prod.ext hz he⟩
      exact Or.inr ⟨((v,w),⟨s.val,s.property.1.le,s.property.2⟩),Prod.ext hx he⟩
    · intro hx
      have ha : e.a p ∉ beltSphere R := Set.disjoint_left.mp avoid (mem_range_self p)
      apply (((bij R).2.1 _).mp ha).unique (hh p)
      rcases hx with ⟨z,hz⟩ | ⟨⟨⟨v,w⟩,s⟩,hs⟩
      · exact Or.inl ⟨z,congrArg Prod.fst hz,congrArg Prod.snd hz⟩
      rcases s.property.1.eq_or_lt with h0 | hp
      · exfalso
        apply ha
        exact ⟨(w,closedRay v s),⟨by change s.val • v.val = 0; rw [← h0,zero_smul],
          w.property⟩,congrArg Prod.snd hs⟩
      exact Or.inr ⟨v,w,⟨s.val,hp,s.property.2⟩,congrArg Prod.fst hs,congrArg Prod.snd hs⟩
  apply continuous_of_isClosed_graph
  rw [eq]
  exact hk.preimage (continuous_snd.prodMk (e.emb.continuous.comp continuous_fst))

private theorem cutBound {b : ℝ} (hb : 0 < b) (a : Framing L k q)
    (e : Framing L 1 d) (avoid : ∀ p, e.a p ∉ attaching a) :
    ∃ c ∈ Ioo (0:ℝ) b, ∀ p, a.a p ∈ range e.a → c < r (bottom b p) := by
  let : T2Space L.X := L.smooth.topologicalManifold.hausdorff
  have hc := (isCompact_range e.emb.continuous).isClosed.preimage a.emb.continuous
  apply uniformBound hc.isCompact _ _ hb
  · unfold r bottom
    fun_prop
  rintro p ⟨z,hz⟩
  have h : p.2.val ≠ 0 := fun hp => avoid z ⟨p,hp,hz.symm⟩
  have hr := Quadratic.radius_pos (-1) hb
  simp only [r,bottom,norm_smul,p.1.property,mul_one,Real.norm_eq_abs]
  have hp := norm_pos_iff.mpr h
  positivity

/-- Pull back a full foot, including for a cap where the belt is empty. -/
theorem pullFraming (bij : bijectionType.{u}) (R : Replacement a M)
    (prod : SmoothAcross R) (e : Framing M 1 d)
    (avoid : Disjoint (range e.a) (beltSphere R)) :
    ∃ H : Framing L 1 d, ∀ p, Across R (H.a p) (e.a p) := by
  let : T2Space L.X := L.smooth.topologicalManifold.hausdorff
  have ha (p) : e.a p ∉ beltSphere R := disjoint_left.mp avoid (mem_range_self p)
  choose h hh using fun p => (((bij R).2.1 _).mp (ha p)).exists
  have hi : Function.Injective h := by
    intro p z he
    apply e.emb.injective
    exact (((bij R).1 _).mp ((bij R).2.2 _ _ (hh p)).1).unique (hh p)
      (he.symm ▸ hh z : Across R (h p) (e.a z))
  have emb := ((acrossContinuous R e avoid h hh bij).isClosedEmbedding hi).isEmbedding
  have hs : ∀ z, matchesAt (wallPlots 1 d) (charts L.smooth) h z := by
    intro z n s f t ht
    exact (e.smooth z n s f t ht).trans
      (prod n s (h ∘ f) (e.a ∘ f) (fun y => hh (f y)) t).symm
  let H : Framing L 1 d := ⟨e.dim,h,emb,hs⟩
  exact ⟨H,hh⟩

/-- A common positive cutoff works on both compact footprints. In the upper
face the factors of the quadratic model are exchanged. -/
theorem pull_conditional (bij : bijectionType.{u}) (prod : productType.{u}) : pullType.{u} := by
  intro d k q L M a C b G e avoid
  let R := G.replacement
  obtain ⟨H,hh⟩ := pullFraming bij R (prod G) e avoid
  have ha (p) : e.a p ∉ beltSphere R := disjoint_left.mp avoid (mem_range_self p)
  have hb := G.small.1.trans G.small.2
  obtain ⟨c,hc,lc⟩ := cutBound hb a H (fun p => ((bij R).2.2 _ _ (hh p)).1)
  have off (p) : e.a p ∉ attaching (QuadraticTransport.exchanged R) := by
    rintro ⟨w,hw,he⟩
    exact ha p ⟨w,⟨hw,w.1.property⟩,he⟩
  obtain ⟨v,hv,lv⟩ := cutBound hb _ e off
  exact ⟨min c v,⟨lt_min hc.1 hv.1,(min_le_left _ _).trans_lt hc.2⟩,H,hh,
    fun p hp => (min_le_left _ _).trans_lt (lc p hp),
    fun p hp => (min_le_right _ _).trans_lt (lv p hp)⟩

theorem interchange_conditional : interchangeType.{u} :=
  disjointOrders.{u}

/-- First sort chronologically, then group the low-index prefix on the
same collared cobordism. Grouping uses the counts and high-index suffix
of the original list. -/
theorem reorder_conditional (sort : sortLowType.{u}) (group : groupLowType.{u})
    (bij : bijectionType.{u}) (prod : productType.{u}) : reorderType.{u} := by
  intro d A B C D ks hd presentation
  have pullWall : pullType.{u} := pull_conditional bij prod
  have sorted := sort move_conditional shrink_conditional pullWall D ks hd presentation
  exact ⟨group move_conditional shrink_conditional pullWall D ks hd sorted, sorted⟩

end JointTopology.Reorder

section
universe manual_level0
theorem _root_.«JointTopology».«Reorder».«move» : _root_.«JointTopology».«Reorder».«moveType».{manual_level0} :=
  @_root_.«JointTopology».«Reorder».«move_conditional».{manual_level0}
end

section
universe manual_level0
theorem _root_.«JointTopology».«Reorder».«shrink» : _root_.«JointTopology».«Reorder».«shrinkType».{manual_level0} :=
  @_root_.«JointTopology».«Reorder».«shrink_conditional».{manual_level0}
end

section
universe manual_level0
theorem _root_.«JointTopology».«Reorder».«pull» : _root_.«JointTopology».«Reorder».«pullType».{manual_level0} :=
  @_root_.«JointTopology».«Reorder».«pull_conditional».{manual_level0} (@_root_.«JointTopology».«TraceMorse».«bijection».{manual_level0}) (@_root_.«JointTopology».«TraceMorse».«product».{manual_level0})
end

section
universe manual_level0
theorem _root_.«JointTopology».«Reorder».«interchange» : _root_.«JointTopology».«Reorder».«interchangeType».{manual_level0} :=
  @_root_.«JointTopology».«Reorder».«interchange_conditional».{manual_level0}
end

section
universe manual_level0
theorem _root_.«JointTopology».«Reorder».«reorder» : _root_.«JointTopology».«Reorder».«reorderType».{manual_level0} :=
  @_root_.«JointTopology».«Reorder».«reorder_conditional».{manual_level0} (@_root_.«JointTopology».«Reorder».«sortLow».{manual_level0}) (@_root_.«JointTopology».«Reorder».«groupLow».{manual_level0}) (@_root_.«JointTopology».«TraceMorse».«bijection».{manual_level0}) (@_root_.«JointTopology».«TraceMorse».«product».{manual_level0})
end
