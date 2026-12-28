import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeProtectedSharp
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeUnique
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeRimAlign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeSignedSmooth
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar

noncomputable section
namespace JointTopology.BallTube
open HandleData SurgeryData Set SmoothManifolds Filter Topology Surgery Surgery.Remark
open RimAlignment CollarLift
universe u
set_option maxHeartbeats 1600000
attribute [local instance] Radial.sphereCompact Radial.ballCompact

namespace ProtectedFoot
variable {d : ℕ} {A M : Closed.{u} d} (D : Cobordism A M) (b : Framing M 1 d)

def region := range D.incoming.map ∪ range (D.outgoing.map ∘ b.a)

def fixes (l : D.W.X ≃ₜ D.W.X) :=
  Preserves (charts D.W.smooth) (charts D.W.smooth) l ∧
  ∃ U : Set D.W.X, IsOpen U ∧ region D b ⊆ U ∧ EqOn l id U

lemma compact : IsCompact (region D b) := by
  have := A.closed.1
  have hc : Continuous D.outgoing.map := continuous_subtype_val.comp
    (continuous_iff_continuousAt.mpr fun x => (D.outgoing.embedding.1 x).1)
  exact (isCompact_range (continuous_subtype_val.comp
    (continuous_iff_continuousAt.mpr fun x => (D.incoming.embedding.1 x).1))).union
      (isCompact_range (hc.comp b.emb.continuous))

lemma avoids {a : Framing M 1 d} (apart : Disjoint (range a.a) (range b.a)) :
    Disjoint (region D b) (range (D.outgoing.map ∘ a.a)) := by
  rw [disjoint_left]
  rintro _ h ⟨z,rfl⟩
  rcases h with ⟨x,hx⟩ | ⟨w,hw⟩
  · exact disjoint_left.mp D.separate ⟨x,Subtype.ext hx⟩ (mem_range_self (a.a z))
  · exact disjoint_left.mp apart (mem_range_self z)
      ⟨w,D.outgoing.embedding.2.1 (Subtype.ext hw)⟩

/-- Lift a shrink with support avoiding the second foot. The open cylinder
over the complement of the support is fixed for every collar time. -/
lemma contractFoot (a : Framing M 1 d) (apart : Disjoint (range a.a) (range b.a)) :
    ∃ l : D.W.X ≃ₜ D.W.X, fixes D b l ∧
      ∀ z : Wall 1 d, ∃ y : Disk d, y.val = (1/2 : ℝ) • z.2.val ∧
        l (D.outgoing.map (a.a z)) = D.outgoing.map (a.a (z.1,y)) := by
  have := M.smooth.topologicalManifold.hausdorff
  have := D.compact
  obtain ⟨p,hp,start,move⟩ := shrinkAttachment a (1/2) (by norm_num) (by norm_num)
  have inside (t z) : (p t).a z ∈ (range b.a)ᶜ := by
    obtain ⟨y,_,e⟩ := move t z
    exact disjoint_left.mp apart ⟨_,e.symm⟩
  obtain ⟨H,K,hH,hK,sub,out,track⟩ := extendAttachment p hp _
    (isCompact_range b.emb.continuous).isClosed.isOpen_compl inside
  obtain ⟨J,R,_⟩ := DCollar.disjoint D.incoming D.outgoing D.separate
  let c : Collared D := ⟨J,R⟩
  obtain ⟨F,χ,r,δ,hχ,hδ,_,hr,h1,h0,hj,hout,ε,hε,hfix⟩ := lift c hH
  obtain ⟨l,el,pl⟩ := lift_homeo c.right.product hH hχ F hj
    (off_collar c hH hr h0 hj hout)
  refine ⟨l,⟨pl, (J.j '' {q | q.2.val < ε}) ∪ (R.j '' (Kᶜ ×ˢ univ)),
    (J.product.1.isOpenMap _ (isOpen_lt continuous_snd.subtype_val continuous_const)).union
      (R.product.1.isOpenMap _ (hK.isClosed.isOpen_compl.prod isOpen_univ)),?_,?_⟩,?_⟩
  · rintro _ (⟨x,rfl⟩ | ⟨z,rfl⟩)
    · exact Or.inl ⟨(x,⟨0,le_rfl,J.pos⟩),hε,J.base x⟩
    · exact Or.inr ⟨(b.a z,⟨0,le_rfl,R.pos⟩),
        ⟨fun hk => sub hk (mem_range_self z),mem_univ _⟩,R.base _⟩
  · rintro _ (⟨⟨x,s⟩,hs,rfl⟩ | ⟨⟨x,s⟩,hs,rfl⟩)
    · rw [el]
      exact hfix x s hs
    · change l (c.right.j (x,s)) = c.right.j (x,s)
      rw [el,hj,out _ _ hs.1]
  · intro z
    obtain ⟨y,hy,ey⟩ := move 1 z
    have e := track 1 z
    rw [start,ey] at e
    refine ⟨y,by simpa using hy,?_⟩
    rw [el,← c.right.base (a.a z),hj,h1 0 hδ.le,e,c.right.base]

lemma extend (a : Framing M 1 d) (apart : Disjoint (range a.a) (range b.a))
    (φ : Wall 1 d ≃ₜ Wall 1 d) (pφ : Preserves (wallPlots 1 d) (wallPlots 1 d) φ)
    (inner : ∀ z, ‖z.2.val‖ ≤ 1/2 → φ z = z) :
    ∃ l : D.W.X ≃ₜ D.W.X, fixes D b l ∧
      ∀ z, l (D.outgoing.map (a.a z)) = D.outgoing.map (a.a (φ z)) := by
  let a' : Framing M 1 d := ⟨a.dim,a.a ∘ φ,a.emb.comp φ.isEmbedding,
    Preserves.comp a.smooth pφ⟩
  obtain ⟨l,⟨pl,U,ou,iu,eu⟩,el⟩ := contractFoot D b a apart
  obtain ⟨r,⟨pr,V,ov,iv,ev⟩,er⟩ := contractFoot D b a'
    (apart.mono_left (range_comp_subset_range (⇑φ) a.a))
  refine ⟨l.trans r.symm,⟨Preserves.comp (j := ⇑l) (l := ⇑r.symm)
    (Preserves.inv (e := r) pr) pl,U ∩ V,ou.inter ov,subset_inter iu iv,
    fun x hx => r.symm_apply_eq.mpr ((eu hx.1).trans (ev hx.2).symm)⟩,?_⟩
  intro z
  obtain ⟨y,hy,ey⟩ := el z
  obtain ⟨w,hw,ew⟩ := er z
  have small : ‖y.val‖ ≤ 1/2 := by
    rw [hy,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_of_le_one_right (by norm_num) z.2.property
  apply r.symm_apply_eq.mpr
  change l _ = r (D.outgoing.map (a'.a z))
  rw [ey,ew,show w = y from Subtype.ext (hw.trans hy.symm)]
  exact congrArg (D.outgoing.map ∘ a.a) (inner (z.1,y) small).symm
end ProtectedFoot

namespace ProtectedFoot
open SignedCorrection

/-- Away from the aligned square we need signed charts only on a compact
subset of the interior of the attaching wall. -/
lemma finish {d : ℕ} (hd : 0 < d) {W Y Z : Body.{u} (d+1)} {a : Wall 1 d → W.X}
    [CompactSpace W.X] [CompactSpace Y.X] [CompactSpace Z.X]
    (P : Attachment W Y a) (Q : Attachment W Z a)
    (φ : Wall 1 d ≃ₜ Wall 1 d) (I : Set W.X) (t : ℝ)
    (pφ : Preserves (wallPlots 1 d) (wallPlots 1 d) φ)
    (ci : IsCompact I) (di : Disjoint I (range a))
    (ht : 0 < t) (bound : t ≤ min P.rounding.radius Q.rounding.radius)
    (F : Y.X ≃ₜ Z.X) (hf : Admissible P Q φ I t F)
    (al : Sharp.Aligned P.rounding Q.rounding F t) :
    ∃ (G : Y.X ≃ₜ Z.X) (s : ℝ) (U : Set W.X),
      0 < s ∧ s ≤ min P.rounding.radius Q.rounding.radius ∧
      Sharp.Aligned P.rounding Q.rounding G s ∧
      (∀ y, matchesAt (Sharp.tests P.rounding id) (Sharp.tests Q.rounding id) G y) ∧
      IsOpen U ∧ I ⊆ U ∧ EqOn (G ∘ P.old) Q.old U := by
  let K := (P.old ∘ a) ⁻¹' (coreRegion P.rounding t)ᶜ
  have op : IsOpen (coreRegion P.rounding t) := by
    have h : IsOpen (square t) := (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
    exact (embedding P.rounding).isOpenMap _
      (h.preimage (continuous_subtype_val.comp continuous_snd))
  have ck : IsCompact K :=
    (op.isClosed_compl.preimage (P.oldEmb.continuous.comp P.foot.2.2.1.continuous)).isCompact
  obtain ⟨bp,bq⟩ := le_min_iff.mp bound
  have cor : CanCorrect P Q φ I t K := by
    apply compactCorrection P Q φ I t ck
    intro z hz
    have left := wallInterior (P := P) ht z hz
    have right : ‖(φ z).2.val‖ < 1 := by
      apply wallInterior (P := Q) ht
      rintro ⟨p,hp,ep⟩
      obtain ⟨w,_,ew,eq⟩ := inside _ _ (Sharp.aligned_symm _ _ al) bp hp
      apply hz
      refine ⟨w,?_,eq.symm.trans (F.symm_apply_eq.mpr (ep.trans (hf.wallMap z).symm))⟩
      exact show w.2.val ∈ square t from ew ▸ (show p.2.val ∈ square t from hp)
    obtain ⟨c⟩ := wallPanel P z left
    obtain ⟨e⟩ := wallPanel Q (φ z) right
    exact localCorrection hd P Q φ I t pφ ci di ht bound z left right c e
  obtain ⟨G,hg,keep,doneG⟩ := cor F hf
  obtain ⟨s,hs,st,ag⟩ := hg.aligned
  obtain ⟨U,ou,iu,eu⟩ := hg.relative
  refine ⟨G,s,U,hs,st.trans bound,ag,?_,ou,iu,eu⟩
  intro y
  by_cases h : y ∈ range (P.old ∘ a)
  · obtain ⟨z,rfl⟩ := h
    by_cases hz : z ∈ K
    · exact doneG z hz
    exact keep _ (alignedTest P Q bq al (not_not.mp hz))
  exact offWall P Q hg.halves h
end ProtectedFoot

open ProtectedFoot SignedCorrection

/-- Match the sharp models while preserving an open neighborhood of the
incoming face and of the unused framed disks. -/
theorem protectedSharp : protectedSharpType.{u} := by
  intro d hd A M N L D E C a b apart S B _ _
  have := D.compact
  have := E.compact
  have := C.compact
  have := D.W.smooth.topologicalManifold.hausdorff
  let P := S.glue
  let Q := B.glue
  let R := P.rounding
  let V := Q.rounding
  let I := region D b
  have ci : IsCompact I := ProtectedFoot.compact D b
  have di := avoids D b apart
  obtain ⟨i,_,_,ei,_⟩ := Sharp.edgeCollar P.rounding P.foot
  obtain ⟨j,pj,_,ej,_⟩ := Sharp.edgeCollar Q.rounding Q.foot
  obtain ⟨r,t,pr,wr,ir,ht,ar⟩ :=
    deployBlock S B (blockOfInterpolation S B (Transverse.interpolate d Prop))
  obtain ⟨φ,pφ,er⟩ := restrictBlock r pr wr
  obtain ⟨l,⟨pl,U,ou,iu,eu⟩,el⟩ := ProtectedFoot.extend D b a apart φ pφ
    (fun z hz => wallEmbedding.injective ((er z).symm.trans (ir z hz)))
  have edge : EdgeAligned S B l t := by
    intro z p v hp ev
    have sq : axis p ∈ square t := axisSquare (s := t) ⟨p.val,p.property.1,hp⟩
    have h := ar z (blockAxis p) (blockAxis v) sq (Prod.ext rfl ev)
    obtain ⟨ol,bl⟩ := axisFaces S (i := i) ei z p
    obtain ⟨ob,bb⟩ := axisFaces B (i := j) ej z v
    rw [bl,bb,er] at h
    rw [ol,ob,el,wallEmbedding.injective h]
  have old := oldOfInterpolation S B (Transverse.interpolate d _) (j := j) pj
    (fun z v => (axisFaces B (i := j) ej z v).1) l t
    ⟨pl,U,ou,fun _ hx => iu (Or.inl hx),eu⟩ ht edge
  have center (z) : V.left (corePoint (originL (V.pos.trans V.small)) z) ∈ Iᶜ := by
    rw [show V.left _ = _ from oldCenter B z]
    exact disjoint_left.mp di.symm (mem_range_self (rim z))
  obtain ⟨g,K,s,pg,ck,sub,out,mark,hs,ag⟩ :=
    deploy (bodyLocal D.W) V.leftProduct old ci.isClosed.isOpen_compl center
  let f := l.trans g
  have ef (z) : f ((D.outgoing.map ∘ a.a) z) = (D.outgoing.map ∘ a.a) (φ z) := by
    have m := Set.ext_iff.mp (mark (D.outgoing.map (a.a (φ z)))) (φ z)
    exact (congrArg g (el z)).trans (m.mpr rfl).symm
  obtain ⟨F,eo,eb⟩ := Sharp.descend P Q f r (Sharp.wallFibers φ ef er)
  let w := min (min s t) (min R.radius V.radius)
  have hw : 0 < w := lt_min (lt_min hs ht)
    (lt_min (R.pos.trans R.small) (V.pos.trans V.small))
  have al : Sharp.Aligned R V F w := by
    apply alignedOfSides (P := P) (Q := Q) (F := F) (l := f) (r := r) eo eb
    · intro z p v hp e
      have h : w ≤ s := (min_le_left _ _).trans (min_le_left _ _)
      exact ag z p v ⟨hp.1.trans_le h,hp.2.trans_le h⟩ e
    · intro z p v hp e
      have h : w ≤ t := (min_le_left _ _).trans (min_le_right _ _)
      exact ar z p v ⟨hp.1.trans_le h,hp.2.trans_le h⟩ e
  refine finish hd P Q φ I w pφ ci di hw (min_le_right _ _) F ?_ al
  have pf : Preserves (charts D.W.smooth) (charts D.W.smooth) f :=
    Preserves.comp (j := ⇑l) (l := ⇑g) pg pl
  refine ⟨piecewiseOfSides P Q F f r eo eb pf pr,
    fun z => (congrFun eo _).trans (congrArg Q.old (ef z)),
    fun x => ⟨f x,(congrFun eo x).symm⟩,fun x => ⟨r x,(congrFun eb x).symm⟩,
    ⟨w,hw,le_rfl,al⟩,U ∩ Kᶜ,ou.inter ck.isClosed.isOpen_compl,
    subset_inter iu (fun _ hx hk => sub hk hx),?_⟩
  intro x hx
  exact (congrFun eo x).trans (congrArg Q.old ((congrArg g (eu hx.1)).trans (out hx.2)))

end JointTopology.BallTube
