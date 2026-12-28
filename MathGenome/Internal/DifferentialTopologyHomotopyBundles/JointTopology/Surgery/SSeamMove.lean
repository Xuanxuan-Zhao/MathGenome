import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSeamInstall
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCompressCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SLevelIsotopy
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SIntervalCompress
noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open HandleData SurgeryData SmoothManifolds Domain Set Filter Topology
open CancelData (Point Width H P Y)
open FramedFilling Radial
open scoped ContDiff
universe u
set_option maxHeartbeats 800000

namespace Repair




open RimCoordinates FirstChart StepCompare.RimAlignment
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
  {C : Cobordism A L} {D : Cobordism A M}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {r : ℝ}



open ReorderData.Lower
open private convertCollar from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
open DCollar
variable {X : Type} [TopologicalSpace X] {P : Plots X}
abbrev Depth := Ico (0:ℝ) 1
def surfacePlots (P : Plots X) : Plots (X × Depth) :=
  pair P (ambient Subtype.val)
def zeroD : Depth := ⟨0,le_rfl,one_pos⟩

omit [NeZero k] [NeZero q] in
lemma move_in (S : Step C.outgoing D.outgoing a)
    (hi : S.glue.old ∘ C.incoming.map = D.incoming.map)
    (i : X → M.X) (h : openProduct P (charts M.smooth) i)
    (H : X × Depth ≃ₜ X × Depth)
    (hH : openProduct (surfacePlots P) (surfacePlots P) H)
    (level : ∀ x, (H (x,zeroD)).2 = zeroD)
    {K : Set (X × Depth)} (hc : IsCompact K) (fix : ∀ x ∉ K, H x = x) :
    ∃ Q : EndAdjustment S, (∀ x,
      Q.E (D.outgoing.map (i x)) = D.outgoing.map (i (H (x,zeroD)).1)) ∧
      ∀ y ∉ range i, Q.E (D.outgoing.map y) = D.outgoing.map y := by
  let := M.closed.1
  let := D.W.smooth.topologicalManifold.hausdorff
  obtain ⟨C₀⟩ := DCollar.allDimensions D.W
  obtain ⟨J,hw,_⟩ := DCollar.restrict (convertCollar C₀ D.outgoing.induced) M.toBody
    D.outgoing.incl D.outgoing.embedding D.outgoing.components.isOpen
  change J.width = 1 at hw
  let e : Depth ≃ₜ Ico (0:ℝ) J.width := Homeomorph.setCongr (by rw [hw])
  let j : X × Depth → D.W.X := J.j ∘ Prod.map i e
  have o : IsOpenEmbedding (Prod.map i e) := h.1.prodMap e.isOpenEmbedding
  have hj : openProduct (surfacePlots P) (charts D.W.smooth) j := by
    refine ⟨J.product.1.comp o,?_⟩
    intro x n V f z hz
    exact (and_congr (h.2 _ n V (Prod.fst ∘ f) z rfl) (Iff.rfl)).trans
      (J.product.2 _ n V (Prod.map i e ∘ f) z rfl)
  have at0 (x : X) : j (x,zeroD) = D.outgoing.map (i x) := J.base _
  obtain ⟨E,hE,onJ,off⟩ := extendMotion (chartGerms D.W) hj H hH hc fix
  have disj (x : A.X) : S.glue.old (C.incoming.map x) ∉ range j := by
    rw [show S.glue.old _ = D.incoming.map x from congrFun hi x]
    rintro ⟨⟨u,y⟩,hy⟩
    have hmem : j (u,y) ∈ boundary D.W.smooth :=
      hy.symm ▸ (D.incoming.incl x).property
    have hz : y = zeroD := Subtype.ext ((J.inward _).mp hmem)
    subst y
    exact Set.disjoint_left.mp D.separate ⟨x,rfl⟩ ⟨i u,Subtype.ext ((at0 u).symm.trans hy)⟩
  have ho (x : A.X) : ⇑E =ᶠ[𝓝 (S.glue.old (C.incoming.map x))] id := by
    filter_upwards [(hc.image hj.1.continuous).isClosed.isOpen_compl.eventually_mem
      (show S.glue.old (C.incoming.map x) ∈ (j '' K)ᶜ from
        fun h => disj x (image_subset_range _ _ h))] with y hy
    by_cases hm : y ∈ range j
    · obtain ⟨v,rfl⟩ := hm
      rw [onJ,fix v (fun h => hy ⟨v,h,rfl⟩)]
      rfl
    exact off y hm
  refine ⟨⟨E,hE.2,ho⟩,?_,?_⟩
  · intro x
    change E _ = _
    rw [← at0,onJ,← at0]
    exact congrArg j (Prod.ext rfl (level x))
  · intro y hy
    apply off
    rintro ⟨⟨v,t⟩,ht⟩
    have hmem : j (v,t) ∈ boundary D.W.smooth := ht.symm ▸ (D.outgoing.incl y).property
    have hz : t = zeroD := Subtype.ext ((J.inward _).mp hmem)
    subst t
    exact hy ⟨v,D.outgoing.embedding.2.1 (Subtype.ext ((at0 v).symm.trans ht))⟩



omit [NeZero k] [NeZero q] in
def EndAdjustment.inverse (Q : EndAdjustment S) : EndAdjustment S :=
  ⟨Q.E.symm,inv_match Q.E Q.test,fun x => inv_fix Q.E _ (Q.fixed x)⟩

omit [NeZero k] [NeZero q] in
def EndAdjustment.follow (Q Q' : EndAdjustment S) : EndAdjustment S where
  E := Q.E.trans Q'.E
  test x n s f z hz := (Q.test x n s f z hz).trans
    (Q'.test _ n s (Q.E ∘ f) z (congrArg Q.E hz))
  fixed x := ((Q.fixed x).fun_comp Q'.E).trans (Q'.fixed x)

omit [NeZero k] [NeZero q] in
lemma move_pair (S : Step C.outgoing D.outgoing a)
    (hi : S.glue.old ∘ C.incoming.map = D.incoming.map)
    (i j : X → M.X) (h : openProduct P (charts M.smooth) i) (g : openProduct P (charts M.smooth) j)
    (H : X × Depth ≃ₜ X × Depth)
    (hH : openProduct (surfacePlots P) (surfacePlots P) H)
    (level : ∀ x, (H (x,zeroD)).2 = zeroD)
    {K : Set (X × Depth)} (hc : IsCompact K) (fix : ∀ x ∉ K, H x = x) :
    ∃ Q : EndAdjustment S, (∀ x, i (H (x,zeroD)).1 = j (H (x,zeroD)).1 →
      Q.E (D.outgoing.map (i x)) = D.outgoing.map (j x)) ∧
      ∀ y ∉ range i, y ∉ range j → Q.E (D.outgoing.map y) = D.outgoing.map y := by
  obtain ⟨Q,f,u⟩ := move_in S hi i h H hH level hc fix
  obtain ⟨R,g,v⟩ := move_in S hi j g H hH level hc fix
  refine ⟨Q.follow R.inverse,fun x he => ?_,fun y hy hz => ?_⟩
  · exact R.E.symm_apply_eq.mpr ((f x).trans ((congrArg D.outgoing.map he).trans (g x).symm))
  · exact R.E.symm_apply_eq.mpr ((u y hy).trans (v y hz).symm)



open Surgery.TraceCharts Surgery.TraceCharts.Prepared
namespace Shift
variable {u v l c r h : ℝ}

abbrev Zone (X : Type) (u v : ℝ) := X × Ioo u v
def labels (P : Plots X) (u v : ℝ) : Plots (Zone X u v) :=
  pair P (ambient Subtype.val)

lemma compress [CompactSpace X] (P : Plots X) (hu : u < l) (hl : l < c)
    (hc : c ≤ r) (hr : r < h) (hv : h < v) (ε : ℝ) (he : 0 < ε) :
    ∃ (H : Zone X u v × Depth ≃ₜ Zone X u v × Depth) (K : Set (Zone X u v × Depth)),
      openProduct (surfacePlots (labels P u v)) (surfacePlots (labels P u v)) H ∧
      (∀ x, (H (x,zeroD)).2 = zeroD) ∧ IsCompact K ∧ (∀ x ∉ K, H x = x) ∧
      ∀ x, (H (x,zeroD)).1.1 = x.1 ∧
        (x.2.val ≤ r → (H (x,zeroD)).1.2.val < c+ε) := by
  obtain ⟨g,j,dg,dj,t⟩ := Surgery.intervalCompress l c r h (1/4) (1/2) ε hl hc hr
    (by norm_num) (by norm_num) he
  have ends (a : ℝ) (s : ℝ) (hs : s ≤ l ∨ h ≤ s) :
      g (a,s) = s ∧ j (a,s) = s := (t a).2.2.2.2.2.2.1 _ (.inr hs)
  have good (a : ℝ) (b : Ioo u v) : g (a,b.val) ∈ Ioo u v ∧ j (a,b.val) ∈ Ioo u v := by
    have L := ends a u (.inl hu.le)
    have R := ends a v (.inr hv.le)
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact L.1.symm.trans_lt ((t a).1 b.property.1)
    · exact ((t a).1 b.property.2).trans_eq R.1
    · exact L.2.symm.trans_lt ((t a).2.1 b.property.1)
    · exact ((t a).2.1 b.property.2).trans_eq R.2
  let H : Zone X u v × Depth ≃ₜ Zone X u v × Depth := {
    toFun x := ((x.1.1,⟨g (x.2.val,x.1.2.val),(good _ _).1⟩),x.2)
    invFun x := ((x.1.1,⟨j (x.2.val,x.1.2.val),(good _ _).2⟩),x.2)
    left_inv x := Prod.ext (Prod.ext rfl (Subtype.ext ((t x.2.val).2.2.2.2.1 _))) rfl
    right_inv x := Prod.ext (Prod.ext rfl (Subtype.ext ((t x.2.val).2.2.2.2.2.1 _))) rfl
    continuous_toFun := by have := dg.continuous; fun_prop
    continuous_invFun := by have := dj.continuous; fun_prop }
  let a : Ioo u v := ⟨l,hu,lt_trans (hl.trans_le hc) (hr.trans hv)⟩
  let b : Ioo u v := ⟨h,lt_trans (hu.trans hl) (hc.trans_lt hr),hv⟩
  let z : Depth := ⟨1/2,by norm_num,by norm_num⟩
  have hw : IsCompact (Icc a b) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have e : Subtype.val '' Icc a b = Icc a.val b.val := by
      ext s
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx
      exact fun hs => ⟨⟨s,a.property.1.trans_le hs.1,hs.2.trans_lt b.property.2⟩,hs,rfl⟩
    rw [e]
    exact isCompact_Icc
  have hz : IsCompact (Icc zeroD z) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have e : Subtype.val '' Icc zeroD z = Icc zeroD.val z.val := by
      ext s
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx
      exact fun hs => ⟨⟨s,zeroD.property.1.trans hs.1,hs.2.trans_lt z.property.2⟩,hs,rfl⟩
    rw [e]
    exact isCompact_Icc
  refine ⟨H,_,⟨H.isOpenEmbedding,?_⟩,fun _ => rfl,(isCompact_univ.prod hw).prod hz,?_,?_⟩
  · intro x n V f z hf
    constructor
    · rintro ⟨⟨u₁,u₂⟩,u₃⟩
      exact ⟨⟨u₁,germMap (germPair u₃ u₂) g dg⟩,u₃⟩
    · rintro ⟨⟨u₁,u₂⟩,u₃⟩
      have hx : surfacePlots (labels P u v) V (H.symm ∘ H ∘ f) z :=
        ⟨⟨u₁,germMap (germPair u₃ u₂) j dj⟩,u₃⟩
      rw [show (⇑H.symm ∘ ⇑H ∘ f) = f from funext fun y => H.symm_apply_apply _] at hx
      exact hx
  · intro x hx
    refine Prod.ext (Prod.ext rfl (Subtype.ext ((t x.2.val).2.2.2.2.2.2.1 x.1.2.val ?_).1)) rfl
    by_contra! hn
    exact hx ⟨⟨mem_univ _,hn.2.1.le,hn.2.2.le⟩,x.2.property.1,
      (le_abs_self x.2.val).trans hn.1.le⟩
  intro x
  refine ⟨rfl,fun hs => ?_⟩
  change g (0,x.2.val) < c + ε
  rcases le_total c x.2.val with h0|h0
  · exact (t 0).2.2.2.2.2.2.2 _ (by norm_num) h0 hs
  exact (((t 0).1.monotone h0).trans_eq (t 0).2.2.1).trans_lt (lt_add_of_pos_right _ he)
end Shift



namespace Shift
variable {u v : ℝ}
omit [NeZero k] [NeZero q] in
lemma stretch [CompactSpace X] (S : Step C.outgoing D.outgoing a)
    (hi : S.glue.old ∘ C.incoming.map = D.incoming.map)
    {i j : Zone X u v → M.X}
    (f : openProduct (labels P u v) (charts M.smooth) i)
    (g : openProduct (labels P u v) (charts M.smooth) j)
    {c r : ℝ} (hc : u < c) (hcr : c < r) (hr : r < v)
    (eq : ∀ x, x.2.val < c → i x = j x) :
    ∃ Q : EndAdjustment S, (∀ x, x.2.val ≤ r →
      Q.E (D.outgoing.map (i x)) = D.outgoing.map (j x)) ∧
      ∀ y ∉ range i, y ∉ range j → Q.E (D.outgoing.map y) = D.outgoing.map y := by
  obtain ⟨m,hm,hm'⟩ := exists_between hc
  obtain ⟨l,hl,hl'⟩ := exists_between hm
  obtain ⟨n,hn,hn'⟩ := exists_between hr
  obtain ⟨H,K,d,z,cpt,fx,cut⟩ := compress P hl hl' (hm'.trans hcr).le hn hn' (c-m)
    (sub_pos.mpr hm')
  obtain ⟨Q,hQ,off⟩ := move_pair S hi i j f g H d z cpt fx
  refine ⟨Q,fun x hx => hQ x (eq _ ?_),off⟩
  exact ((cut x).2 hx).trans_eq (add_sub_cancel _ _)
end Shift





section Edge
open CollarMotion
variable {G : UnionSpace w.transition} {c : Collared C} {e : Width}
  (R : Relative S p G c e) (hi : S.glue.old ∘ C.incoming.map = D.incoming.map)
include hi in
lemma trace_out (x : region G e) :
    R.put x.val ∈ range D.outgoing.map ↔ x.val ∈ frontier (region G e) := by
  obtain ⟨u,hu⟩ := FaceTest.chart_exists G x.val
  have away : R.put x.val ∉ range D.incoming.map := by
    rintro ⟨z,hz⟩
    have hh : R.push.old (C.incoming.map z) = R.put x.val :=
      (R.fixed z).eq_of_nhds.trans ((congrFun hi z).trans hz)
    exact Comparison.incoming_away c z ((collarBlock_old c R.push _).mp
      (by rw [hh,← R.image];exact ⟨_,x.property,rfl⟩))
  rw [StepCompare.outgoing_iff,and_iff_left away]
  exact FaceTest.face (Y:=D.W) R.emb x u hu

include hi in
lemma trace_chart (i : X → region G e) (ie : IsEmbedding i)
    (fr : ∀ x, (i x).val ∈ frontier (region G e))
    (neighborhood : ∃ V : Set (region G e), IsOpen V ∧
      ∀ t, t ∈ range i ↔ t ∈ V ∧ t.val ∈ frontier (region G e))
    (smooth : ∀ x, matchesAt P (charts D.W.smooth) (R.put ∘ Subtype.val ∘ i) x) :
    ∃ j : X → M.X, openProduct P (charts M.smooth) j ∧
      ∀ x, D.outgoing.map (j x) = R.put (i x).val := by
  choose j hj using fun x => (trace_out R hi (i x)).mpr (fr x)
  let F := (region G e).domRestrict R.put
  have eq : D.outgoing.map ∘ j = F ∘ i := funext hj
  have emb := faceEmbedding D.outgoing
  have je : IsEmbedding j := emb.of_comp_iff.mp (by rw [eq];exact R.emb.isEmbedding.comp ie)
  obtain ⟨V,o,hv⟩ := neighborhood
  have re : range j = D.outgoing.map ⁻¹' (F '' V) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨i x,((hv _).mp (mem_range_self _)).1,(hj x).symm⟩
    rintro ⟨t,ht,hy⟩
    obtain ⟨x,rfl⟩ := (hv t).mpr ⟨ht,(trace_out R hi t).mp ⟨y,hy.symm⟩⟩
    exact ⟨x,emb.injective ((hj x).trans hy)⟩
  refine ⟨j,⟨⟨je,by rw [re];exact (R.emb.isOpenMap _ o).preimage emb.continuous⟩,?_⟩,hj⟩
  intro x n U f z hz
  have hm := facePlots D.outgoing _ n U (j ∘ f) z (congrArg j hz)
  rw [← Function.comp_assoc,eq] at hm
  exact (smooth x n U f z hz).trans hm.symm
end Edge

end Repair
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
