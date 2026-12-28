import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceAtlas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceOrient
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_1
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceAtlas
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceOrient
/-! TOP02-6.1. Construct the collared cobordism and its marked replacement
from the prepared quotient and a smooth atlas on that quotient. -/

noncomputable section
namespace JointTopology.Surgery
open HandleData Topology Set SmoothManifolds ModelData
open Filter hiding join
universe u
variable {d k q : ℕ} {L : Closed.{u} d}
attribute [local instance] Radial.sphereCompact Radial.ballCompact
open SurgeryData Radial
set_option maxHeartbeats 600000

open private discreteZero from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue

private theorem noSphere (x : HandleData.Sphere 0) : False := by
  have h := x.property
  rw [Subsingleton.elim x.val 0, norm_zero] at h
  exact zero_ne_one h

private lemma oneNorm (v : V 1) : ‖v‖ = |v 0| := by
  simp [PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]

/-- The empty attaching sphere, the empty free sphere, and the two points
of the attaching sphere for a one-dimensional cap. -/
theorem endpoints_conditional : TraceData.endpointsType.{u} := by
  refine ⟨?_,?_,?_⟩
  · intro d q L a
    refine ⟨eq_univ_of_forall fun x hx => ?_, ⟨fun z => noSphere z.1⟩⟩
    obtain ⟨z,_,_⟩ := hx
    exact noSphere z.1
  · intro d k L a
    have e : {z : Wall k 0 | ‖z.2.val‖ < 1} = univ := by
      ext z
      simp [Subsingleton.elim z.2.val 0]
    have h := open_foot a
    rw [e,image_univ] at h
    let := L.smooth.topologicalManifold.hausdorff
    exact ⟨⟨(isCompact_range a.emb.continuous).isClosed,h⟩,
      by unfold complement; rw [e,image_univ],⟨fun z => noSphere z.2⟩⟩
  · intro L a
    let := discreteZero L.smooth
    let z : Disk 0 := ⟨0,by simp⟩
    let p : Wall 1 0 := (⟨WithLp.toLp 2 (fun _ => (1 : ℝ)),by simp [oneNorm]⟩,z)
    let m : Wall 1 0 := (⟨WithLp.toLp 2 (fun _ => (-1 : ℝ)),by simp [oneNorm]⟩,z)
    refine ⟨a.a p,a.a m,?_,?_,⟨isClosed_discrete _,isOpen_discrete _⟩,
      ⟨isClosed_discrete _,isOpen_discrete _⟩⟩
    · intro h
      have := congrArg (fun w : Wall 1 0 => w.1.val 0) (a.emb.injective h)
      norm_num [p,m] at this
    · ext x
      constructor
      · rintro ⟨w,rfl⟩
        have h := w.1.property
        rw [oneNorm,abs_eq (by norm_num : (0:ℝ) ≤ 1)] at h
        rcases h with h|h
        · left
          exact congrArg a.a (Prod.ext (Subtype.ext (PiLp.ext fun i => by
            rw [Subsingleton.elim i 0]; exact h)) (Subsingleton.elim _ _))
        · right
          exact congrArg a.a (Prod.ext (Subtype.ext (PiLp.ext fun i => by
            rw [Subsingleton.elim i 0]; exact h)) (Subsingleton.elim _ _))
      · rintro (rfl|h)
        · exact mem_range_self _
        · exact ⟨m,(mem_singleton_iff.mp h).symm⟩

open TopologicalSpace Corners RimData
open scoped ContDiff

namespace TraceCharts

/-! The smooth cylinder with its prescribed top face. -/

open C3_1
open C3_1.Time

theorem cylPlots {B : Base d L.X} {S : Bulk d L.X} (hc : Covers B S)
    (hB : IsDiffeomorphism L.smooth B id) {m : ℕ} (s : Set (ModelData.Euclidean m))
    (f : s → L.X × unitInterval) (x : s) :
    cyl L s f x ↔ charts S s f x := by
  obtain ⟨c,hc',b,hp⟩ := patches B (f x)
  have hx := ((patch_source _ _ _).mp hp).1
  have test : charts S s f x ↔ ContinuousAt f x ∧
      Good x (fun t => (Time.patch c b (f t)).val) := DGlue.testChart S (hc c hc' b) s f x hp
  have base : charts L.smooth s (Prod.fst ∘ f) x ↔ ContinuousAt (Prod.fst ∘ f) x ∧
      Good x (fun t => (c (f t).1).val) :=
    (DGlue.diffeoPlots hB (Prod.fst ∘ f) x).trans (DGlue.testChart B hc' s _ x hx)
  have time : Good x (fun t => (Time.patch c b (f t)).val (Fin.last d)) ↔
      Good x (fun t => (f t).2.val) := by
    simp only [Time.last]
    cases b
    · exact Iff.rfl
    · exact goodOneSub
  change charts L.smooth s (Prod.fst ∘ f) x ∧ Good x (fun t => (f t).2.val) ↔ _
  rw [test,base,goodPi,goodPi]
  constructor
  · rintro ⟨⟨hfst,h⟩,ht⟩
    have ct : ContinuousAt (Prod.snd ∘ f) x := by
      obtain ⟨V,hV,hv,g,hg,eg⟩ := ht
      exact IsInducing.subtypeVal.continuousAt_iff.mpr
        (((hg.contDiffAt (hV.mem_nhds hv)).continuousAt.comp continuous_subtype_val.continuousAt).congr eg)
    refine ⟨hfst.prodMk_nhds ct,fun i => Fin.lastCases (time.mpr ht) ?_ i⟩
    intro j
    simpa only [Time.first] using h j
  · rintro ⟨cf,h⟩
    exact ⟨⟨cf.fst,fun i => by simpa only [Time.first] using h i.castSucc⟩,
      time.mp (h (Fin.last d))⟩

structure ProductCylinder (L : Closed.{u} d) where
  S : Bulk d L.X
  product : ∀ {m : ℕ} (s : Set (ModelData.Euclidean m)) (f : s → L.X × unitInterval) (x : s),
    cyl L s f x ↔ charts S s f x
  bd : boundary S = range (Time.slice 0) ∪ range (Time.slice 1)
  top : Face (bulkBody S) L
  level : top.map = Time.slice 1

theorem productCylinder (L : Closed.{u} d) : Nonempty (ProductCylinder L) := by
  obtain ⟨B,hf,hg⟩ := exists_boundaryless_euclidean_smoothManifold L.smooth L.closed.2
  obtain ⟨S,hc⟩ := covers_exists B
  have hd : IsDiffeomorphism L.smooth B id := ⟨hf,id,hg,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨F,dF,_⟩ := OrientationProducts.identity_differential_equiv L.smooth B hf hg
  have hp : Param L.smooth B id := ⟨hf,Function.injective_id,fun x =>
    (MapClasses.smooth_tangent_invariants L.smooth B id hf x _ (dF x)).2.1.mpr (F x).injective⟩
  obtain ⟨_,G,_,eg,_,_⟩ := makeEnds (A := L) (B := L) (bulkBody S)
    (Time.slice 0) (Time.slice 1) (hp.comp (slice_param hc 0)) (hp.comp (slice_param hc 1))
    (fun _ _ e => zero_ne_one (congrArg Prod.snd e)) (Time.boundary_eq hc)
  exact ⟨⟨S,cylPlots hc hd,Time.boundary_eq hc,G,eg⟩⟩

namespace ProductCylinder
variable (W : ProductCylinder L)

lemma initial : initialProduct L (bulkBody W.S) id :=
  ⟨⟨IsOpenEmbedding.id,fun _ _ s f x _ => W.product s f x⟩,Function.surjective_id⟩

lemma framedTop (a : Framing L k q) : framed (bulkBody W.S) (topFoot a) := by
  refine ⟨a.dim,?_,(isEmbedding_prodMkLeft (1 : unitInterval)).comp a.emb,?_⟩
  · rintro _ ⟨p,rfl⟩
    change topFoot a p ∈ boundary W.S
    rw [W.bd]
    exact Or.inr ⟨a.a p,rfl⟩
  · intro z n s f x hx
    refine Iff.trans ?_ (W.product s (topFoot a ∘ f) x)
    have eq := a.smooth z n s f x hx
    exact ⟨fun h => ⟨eq.mp h,univ,isOpen_univ,mem_univ _,fun _ => (1 : ℝ),contDiffOn_const,
      Eventually.of_forall (fun _ => rfl)⟩,fun h => eq.mpr h.1⟩

lemma transfer {X : Type} [TopologicalSpace X] {Q : Plots X} {f : X → L.X × unitInterval}
    (h : openProduct Q (cyl L) f) : openProduct Q (charts W.S) f :=
  ⟨h.1,fun z n s g x hx => (h.2 z n s g x hx).trans (W.product s (f ∘ g) x)⟩
end ProductCylinder

namespace Prepared.Atlas
variable {a : Framing L k q} {P : Joined (topFoot a)} {D : Prepared P}
  (A : Atlas D) (W : ProductCylinder L)

def pushout : Pushout (bulkBody W.S) A.body (topFoot a) :=
  ⟨P.old,P.block,P.left,P.right,P.meet,P.quotient⟩

def rounding : Rounding (A.pushout W) where
  radius := D.r
  support := D.s
  pos := D.spos
  small := D.smaller
  graph := D.g
  smooth := D.smooth
  domain := rounded D.g D.r
  shape := rfl
  change := D.change
  fixed := fun p hp => D.fixed p (fun h => hp
    ⟨h.1.trans (half_lt_self D.spos),h.2.trans (half_lt_self D.spos)⟩)
  chart := D.chart
  product := ⟨D.chartOpen,A.patchPlot⟩
  left := left (L := L) D.small D.bound D.b
  right := right D.small
  leftProduct := W.transfer (leftProduct D.small D.bound D.full D.opens)
  rightProduct := rightProduct D.small
  leftFace := by
    intro p
    change left (L := L) D.small D.bound D.b p ∈ boundary W.S ↔ _
    rw [W.bd,← leftLevel (L := L) D.small D.bound D.b p]
    constructor
    · rintro (⟨x,hx⟩|⟨x,hx⟩)
      · have e : 0 = 1 - p.2.val.1 := congrArg (fun y : L.X × unitInterval => y.2.val) hx
        linarith [(abs_lt.mp p.2.property.1.1).2,D.small]
      · exact (congrArg Prod.snd hx).symm
    · intro h
      exact Or.inr ⟨_,Prod.ext rfl h.symm⟩
  rightWall := rightWall D.small
  rightFree := rightFree D.small
  center := rightCenter D.small
  oldChart := fun p => ((D.chart_eq p.1 (il p.2)).trans (D.old p)).symm
  blockChart := fun p => ((D.chart_eq p.1 (ir p.2)).trans (D.block p)).symm

def attach : Attachment (bulkBody W.S) A.body (topFoot a) where
  toPushout := A.pushout W
  foot := W.framedTop a
  rounding := A.rounding W
  original := fun z hz he n s f x hx =>
    (W.product s f x).symm.trans (A.original z hz he n s f x hx)
  added := A.added
  glue := by
    intro z hz
    have ht := insideSub (k := k) (q := q) (half_pos D.spos)
    have ho := insideOpen (k := k) (q := q) (D.s/2)
    refine ⟨_,D.r,ho,not_not.mp (fun h => hz (D.zone_foot z h)),D.pos,ht,
      D.band,cylinderBand a D.small,diskBand D.small,⟨D.bandOpen,A.bandPlot⟩,
      W.transfer (cylinderBandProduct a D.small ho ht),diskBandProduct D.small ho,
      bandBase a D.small,?_⟩
    intro p t ht
    refine ⟨?_,?_⟩
    · rw [show t = plus p.2 from Subtype.ext ht.symm]
      exact D.plusEq p
    · intro s hs
      rw [show s = minus p.2 from Subtype.ext (hs.trans (congrArg Neg.neg ht.symm))]
      exact D.minusEq p

end Prepared.Atlas

end TraceCharts

namespace TraceCharts
variable {r : ℝ} {a : Framing L k q} {P : Joined (topFoot a)}

/-! Parametrize the unrounded edge by the difference of the two normal
coordinates. Rounding preserves this difference, giving a smooth parameter
on the graph and a common collar coordinate for the two outgoing pieces. -/

def edgePoint (t : Both r) : angle r :=
  ⟨(min t.val 0,min (-t.val) 0),by
    have h := abs_lt.mpr t.property
    have hr := (abs_nonneg _).trans_lt h
    rcases le_total t.val 0 with ht|ht
    · simp [angle,square,min_eq_left ht,min_eq_right (neg_nonneg.mpr ht),hr,h]
    · simp [angle,square,min_eq_right ht,min_eq_left (neg_nonpos.mpr ht),hr,h]⟩

lemma edgePoint_eq (t : Both r) :
    (edgePoint t).val.1 - (edgePoint t).val.2 = t.val ∧
    (edgePoint t).val.1 + (edgePoint t).val.2 = -|t.val| := by
  rcases le_total t.val 0 with ht|ht
  · simp [edgePoint,min_eq_left ht,min_eq_right (neg_nonneg.mpr ht),abs_of_nonpos ht]
  · simp [edgePoint,min_eq_right ht,min_eq_left (neg_nonpos.mpr ht),abs_of_nonneg ht]

lemma edgeEmbedding : IsEmbedding (edgePoint (r := r)) := by
  have h : (fun p : angle r => p.val.1 - p.val.2) ∘ edgePoint =
      (Subtype.val : Both r → ℝ) := funext fun t => (edgePoint_eq t).1
  refine .of_comp (by unfold edgePoint; fun_prop)
    (continuous_subtype_val.fst.sub continuous_subtype_val.snd) ?_
  change IsEmbedding ((fun p : angle r => p.val.1 - p.val.2) ∘ edgePoint)
  rw [h]
  exact .subtypeVal

lemma edgeRange (p : angle r) (hp : p.val.1 + p.val.2 = -|p.val.1-p.val.2|) :
    p ∈ range edgePoint := by
  obtain ⟨hu,hv⟩ := p.property.1
  rcases le_total p.val.1 p.val.2 with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hp
    have e : p.val.2 = 0 := by linarith
    have hl := h.trans e.le
    refine ⟨⟨p.val.1,abs_lt.mp hu⟩,Subtype.ext (Prod.ext (min_eq_left hl) ?_)⟩
    exact (min_eq_right (neg_nonneg.mpr hl)).trans e.symm
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hp
    have e : p.val.1 = 0 := by linarith
    have hl := h.trans e.le
    refine ⟨⟨-p.val.2,abs_lt.mp (by rwa [abs_neg])⟩,Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (min_eq_right (neg_nonneg.mpr hl)).trans e.symm
    · change min (- -p.val.2) 0 = _
      rw [neg_neg,min_eq_left hl]

namespace Prepared
variable (D : Prepared P)

def seam (p : Rim k q × Both D.r) : P.outgoing :=
  ⟨D.j (p.1,edgePoint p.2),by
    rw [D.toCorner.end_iff]
    exact (edgePoint_eq p.2).2.trans (congrArg (fun t => -|t|) (edgePoint_eq p.2).1.symm)⟩

lemma seamOpen : IsOpenEmbedding D.seam := by
  have hi := D.patch.isEmbedding.comp (IsEmbedding.id.prodMap edgeEmbedding)
  refine ⟨.of_comp (hi.continuous.subtype_mk _) continuous_subtype_val hi,?_⟩
  have e : range D.seam = Subtype.val ⁻¹' range D.j := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(x.1,edgePoint x.2),rfl⟩
    · rintro ⟨p,hp⟩
      have he := (D.toCorner.end_iff p).mp (hp.symm ▸ z.property)
      obtain ⟨t,ht⟩ := edgeRange p.2 he
      exact ⟨(p.1,t),Subtype.ext ((congrArg D.j (show (p.1,edgePoint t) = p from Prod.ext rfl ht)).trans hp)⟩
  rw [e]
  exact D.patch.isOpen_range.preimage continuous_subtype_val

lemma seamCenter (p : Rim k q × Both D.r) (h : p.2.val = 0) :
    D.seam p = P.insert (rim p.1.swap) := by
  have hh : (edgePoint p.2).val = (0,0) := by simp [edgePoint,h]
  let y : Rim k q × quadrant D.r := (p.1,⟨(edgePoint p.2).val,
    (edgePoint p.2).property.1,by rw [hh],by rw [hh]⟩)
  exact Subtype.ext ((D.block y).trans (congrArg P.block (rightCenter D.small y hh)))

lemma seamSides (p : Rim k q × Both D.r) :
    (D.seam p ∈ range P.keep ↔ 0 ≤ p.2.val) ∧
    (D.seam p ∈ range P.insert ↔ p.2.val ≤ 0) := by
  let u := edgePoint p.2
  rcases le_total 0 p.2.val with h|h
  · have e : u.val = (0,-p.2.val) := by
      simp [u,edgePoint,min_eq_right h,min_eq_left (neg_nonpos.mpr h)]
    let x : Rim k q × leftHalf D.r := (p.1,⟨u.val,u.property.1,by rw [e]⟩)
    have hx : (D.seam p).val = P.old (left (L := L) D.small D.bound D.b x) := D.old x
    obtain ⟨ht,hc⟩ := (oldEnd P _).mp (hx ▸ (D.seam p).property)
    refine ⟨iff_of_true ⟨⟨_,hc⟩,Subtype.ext ((congrArg P.old (show (_,1) = left (L := L) D.small D.bound D.b x from Prod.ext rfl ht.symm)).trans hx.symm)⟩ h,?_⟩
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,hz,_⟩ := (P.meet _ _).mp (hx.symm.trans (congrArg Subtype.val hy.symm))
      have hv := (D.sides (stripPoint D.small D.bound x)).2.mp ⟨z,congrArg Prod.fst hz⟩
      rw [leftNorm] at hv
      change 1 - u.val.2 ≤ 1 at hv
      rw [e] at hv
      dsimp at hv
      linarith
    · intro h'
      exact ⟨_,(D.seamCenter p (le_antisymm h' h)).symm⟩
  · have e : u.val = (p.2.val,0) := by
      simp [u,edgePoint,min_eq_left h,min_eq_right (neg_nonneg.mpr h)]
    let y : Rim k q × quadrant D.r := (p.1,⟨u.val,u.property.1,by rw [e]; exact h,
      by rw [e]⟩)
    have hy : (D.seam p).val = P.block (right D.small y) := D.block y
    have hf := (blockEnd P _).mp (hy ▸ (D.seam p).property)
    have hi : D.seam p ∈ range P.insert :=
      ⟨(⟨_,hf⟩,(right D.small y).1),Subtype.ext hy.symm⟩
    refine ⟨?_,iff_of_true hi h⟩
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨z,_,hz⟩ := (P.meet _ _).mp ((congrArg Subtype.val hx).trans hy)
      have ht : u.val.1 = 0 := (rightWall D.small y).mp ⟨z,hz⟩
      rw [e] at ht
      exact ht.ge
    · intro h'
      have he := D.seamCenter p (le_antisymm h h')
      have ha : a.a (rim p.1) ∈ complement a := by
        rintro ⟨z,hz,hz'⟩
        rw [a.emb.injective hz'] at hz
        exact (not_lt.mpr p.1.2.property.ge) hz
      exact ⟨⟨_,ha⟩,Subtype.ext (((P.topMeet _ _).mpr ⟨p.1,rfl,rfl⟩).trans
        (congrArg Subtype.val he.symm))⟩

def smoothLine (t : ℝ) : Plane := ((D.g t + t)/2,(D.g t - t)/2)

theorem line_eq (t : Both D.r) :
    (D.change (edgePoint t)).val = D.smoothLine t.val := by
  obtain ⟨h₁,h₂⟩ := D.graph (edgePoint t)
  rw [(edgePoint_eq t).1] at h₁ h₂
  have h := h₂.mpr (edgePoint_eq t).2
  unfold smoothLine
  exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)

theorem seamPlots_iff {m : ℕ} {s : Set (ModelData.Euclidean m)}
    (f : s → Rim k q × Both D.r) (x : s) :
    seamPlots k q (rounded D.g D.r) s (fun t => ((f t).1,D.change (edgePoint (f t).2))) x ↔
    ambient (fun p : Rim k q × Both D.r => (p.1.1.val,p.1.2.val,p.2.val)) s f x := by
  change Good x (fun t => ((f t).1.1.val,(f t).1.2.val,(D.change (edgePoint (f t).2)).val)) ↔
    Good x (fun t => ((f t).1.1.val,(f t).1.2.val,(f t).2.val))
  simp only [line_eq]
  rw [goodPair,goodPair]
  refine Iff.trans ?_ goodPair.symm
  refine Iff.trans ?_ (and_congr Iff.rfl goodPair.symm)
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    have he : (fun t => (f t).2.val) = fun t =>
        (D.smoothLine (f t).2.val).1 - (D.smoothLine (f t).2.val).2 := by
      funext t; unfold smoothLine; dsimp; ring
    rw [he]
    exact ambient_comp (i := id) h isOpen_univ (mem_univ _)
      (g := fun z : Plane => z.1-z.2) (contDiff_fst.sub contDiff_snd).contDiffOn
  · intro h
    have hg : ContDiff ℝ ∞ D.smoothLine :=
      ((D.smooth.add contDiff_id).div_const _).prodMk ((D.smooth.sub contDiff_id).div_const _)
    exact ambient_comp (i := id) h isOpen_univ (mem_univ _) hg.contDiffOn

theorem seamTest (A : Atlas D) {m : ℕ} {s : Set (ModelData.Euclidean m)}
    (f : s → Rim k q × Both D.r) (x : s) :
    ambient (fun p : Rim k q × Both D.r => (p.1.1.val,p.1.2.val,p.2.val)) s f x ↔
      charts A.S s (Subtype.val ∘ D.seam ∘ f) x := by
  have e : Subtype.val ∘ D.seam ∘ f =
      D.chart ∘ (fun t => ((f t).1,D.change (edgePoint (f t).2))) :=
    funext fun t => (D.chart_eq _ _).symm
  rw [e]
  exact (D.seamPlots_iff f x).symm.trans (A.patchPlot _ m s _ x rfl)

lemma keepSide (p : Rim k q × Both D.r) (h : 0 ≤ p.2.val) :
    ∃ x : Rim k q × leftHalf D.r,
      x.1 = p.1 ∧ x.2.val = (0,-p.2.val) ∧
      (D.seam p).val = P.old (left (L := L) D.small D.bound D.b x) := by
  have e : (edgePoint p.2).val = (0,-p.2.val) := by
    simp [edgePoint,min_eq_right h,min_eq_left (neg_nonpos.mpr h)]
  let x : Rim k q × leftHalf D.r := (p.1,⟨(edgePoint p.2).val,
    (edgePoint p.2).property.1,by rw [e]⟩)
  exact ⟨x,rfl,e,D.old x⟩

lemma insertSide (p : Rim k q × Both D.r) (h : p.2.val ≤ 0) :
    ∃ y : Rim k q × quadrant D.r,
      y.1 = p.1 ∧ y.2.val = (p.2.val,0) ∧ (D.seam p).val = P.block (right D.small y) := by
  have e : (edgePoint p.2).val = (p.2.val,0) := by
    simp [edgePoint,min_eq_left h,min_eq_right (neg_nonneg.mpr h)]
  let y : Rim k q × quadrant D.r := (p.1,⟨(edgePoint p.2).val,
    (edgePoint p.2).property.1,by rw [e]; exact h,by rw [e]⟩)
  exact ⟨y,rfl,e,D.block y⟩

lemma outside_keep (x : complement a) (hx : P.keep x ∉ range D.seam) :
    P.topKeep x ∉ D.zone ∧ (x.val,(1 : unitInterval)) ∉ range (topFoot a) := by
  have hn : P.topKeep x ∉ range D.j := by
    rintro ⟨p,hp⟩
    have he := (D.toCorner.end_iff p).mp (hp.symm ▸ (P.keep x).property)
    obtain ⟨t,ht⟩ := edgeRange p.2 he
    exact hx ⟨(p.1,t),Subtype.ext ((congrArg D.j (show (p.1,edgePoint t) = p from
      Prod.ext rfl ht)).trans hp)⟩
  refine ⟨fun h => hn (D.zone_sub h),?_⟩
  rintro ⟨z,hz⟩
  apply hn
  change P.old (x.val,1) ∈ _
  rw [← hz]
  apply D.zone_sub
  apply D.zone_foot
  exact fun h => x.property ⟨z,insideSub (half_pos D.spos) h,congrArg Prod.fst hz⟩

lemma outside_insert (p : Wall q k) (hp : P.insert p ∉ range D.seam) :
    P.topInsert p ∉ D.zone ∧ free p ∉ range wall := by
  have hn : P.topInsert p ∉ range D.j := by
    rintro ⟨z,hz⟩
    have he := (D.toCorner.end_iff z).mp (hz.symm ▸ (P.insert p).property)
    obtain ⟨t,ht⟩ := edgeRange z.2 he
    exact hp ⟨(z.1,t),Subtype.ext ((congrArg D.j (show (z.1,edgePoint t) = z from
      Prod.ext rfl ht)).trans hz)⟩
  refine ⟨fun h => hn (D.zone_sub h),?_⟩
  rintro ⟨z,hz⟩
  apply hn
  change P.block (free p) ∈ _
  rw [← hz,← (P.meet (topFoot a z) (wall z)).mpr ⟨z,rfl,rfl⟩]
  apply D.zone_sub
  apply D.zone_foot
  have e : z.2.val = p.1.val := congrArg (fun y : Handle k q => y.2.val) hz
  intro h
  have ht : ‖z.2.val‖ < 1 := insideSub (half_pos D.spos) h
  rw [e,p.1.property] at ht
  exact (lt_irrefl _ ht)

section
variable {n : ℕ} {s : Set (ModelData.Euclidean n)} {x : s}

lemma liftSide {X : Type*} [TopologicalSpace X] (f : s → X) (i : X → P.outgoing)
    (hi : Continuous i) (h : ContinuousAt f x) (hx : i (f x) ∈ range D.seam) :
    ∃ g : s → Rim k q × Both D.r, (∀ t, D.seam (g t) ∈ range i) ∧
      (D.seam ∘ g) =ᶠ[𝓝 x] i ∘ f := by
  classical
  obtain ⟨p,hp⟩ := hx
  have H (t : s) : ∃ z, D.seam z ∈ range i ∧
      (i (f t) ∈ range D.seam → D.seam z = i (f t)) := by
    by_cases ht : i (f t) ∈ range D.seam
    · obtain ⟨z,hz⟩ := ht
      exact ⟨z,⟨_,hz.symm⟩,fun _ => hz⟩
    exact ⟨p,⟨_,hp.symm⟩,fun hh => (ht hh).elim⟩
  choose g hg he using H
  exact ⟨g,hg,((hi.continuousAt.comp h).eventually
    (D.seamOpen.isOpen_range.eventually_mem ⟨p,hp⟩)).mono he⟩

lemma cylinderSlice (f : s → L.X × unitInterval) (h : ∀ t, (f t).2.val = 1) :
    cyl L s f x ↔ charts L.smooth s (Prod.fst ∘ f) x :=
  ⟨And.left,fun hf => ⟨hf,univ,isOpen_univ,mem_univ _,fun _ => (1 : ℝ),
    contDiffOn_const,Eventually.of_forall fun t => (h t).symm⟩⟩

lemma goodZero : Good x (fun _ => (0 : ℝ)) :=
  ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩

theorem keepNear (A : Atlas D) (f : s → complement a)
    (hf : ContinuousAt f x) (hx : P.keep (f x) ∈ range D.seam) :
    charts L.smooth s (Subtype.val ∘ f) x ↔ charts A.S s (P.topKeep ∘ f) x := by
  obtain ⟨g,hg,eg⟩ := D.liftSide f P.keep P.endTopology.1.continuous hf hx
  choose l hl hl' el using fun t => D.keepSide (g t) ((D.seamSides _).1.mp (hg t))
  let j := left (L := L) D.small D.bound D.b
  have ej : (Prod.fst ∘ j ∘ l) =ᶠ[𝓝 x] Subtype.val ∘ f := by
    filter_upwards [eg] with t ht
    exact congrArg Prod.fst (P.left.injective ((el t).symm.trans (congrArg Subtype.val ht)))
  have eh (t : s) : (j (l t)).2.val = 1 := by
    change 1 - (l t).2.val.1 = 1
    rw [hl']; simp
  refine (DGlue.chartsCongr L.smooth ej).symm.trans ((cylinderSlice (j ∘ l) eh).symm.trans ?_)
  refine ((leftProduct D.small D.bound D.full D.opens).2 _ n s l x rfl).symm.trans ?_
  refine Iff.trans ?_ ((D.seamTest A g x).trans (DGlue.chartsCongr A.S (eg.fun_comp Subtype.val)))
  refine (goodSeam l).trans ?_
  change _ ↔ Good x (fun t => ((g t).1.1.val,(g t).1.2.val,(g t).2.val))
  simp only [hl,hl',goodPair,goodNeg]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨And.right,fun h => ⟨goodZero,h⟩⟩

theorem keepTest (A : Atlas D) (f : s → complement a) (x : s) :
    charts L.smooth s (Subtype.val ∘ f) x ↔ charts A.S s (P.topKeep ∘ f) x := by
  by_cases hx : P.keep (f x) ∈ range D.seam
  · by_cases hf : ContinuousAt f x
    · exact D.keepNear A f hf hx
    refine iff_of_false (fun h => hf (IsInducing.subtypeVal.continuousAt_iff.mpr h.1)) ?_
    have hi : IsEmbedding P.topKeep :=
      IsEmbedding.subtypeVal.comp P.endTopology.1
    exact fun h => hf (hi.isInducing.continuousAt_iff.mpr h.1)
  obtain ⟨hz,ha⟩ := D.outside_keep _ hx
  let j := fun t => ((f t).val,(1 : unitInterval))
  exact (cylinderSlice j (x := x) (fun _ => rfl)).symm.trans
    (A.original _ hz ha n s j x rfl)

lemma handleSwap (f : s → Wall q k) :
    handlePlots k q s (free ∘ f) x ↔ wallPlots q k s f x := by
  change Good x (fun t => ((f t).2.val,(f t).1.val)) ↔
    Good x (fun t => ((f t).1.val,(f t).2.val))
  rw [goodPair,goodPair,and_comm]

lemma handleCongr {f g : s → Handle k q} (e : f =ᶠ[𝓝 x] g) :
    handlePlots k q s f x ↔ handlePlots k q s g x := by
  constructor
  · rintro ⟨U,ho,hx,G,hG,he⟩
    exact ⟨U,ho,hx,G,hG,he.trans (e.fun_comp _)⟩
  · rintro ⟨U,ho,hx,G,hG,he⟩
    exact ⟨U,ho,hx,G,hG,he.trans (e.symm.fun_comp _)⟩

theorem insertNear (A : Atlas D) (f : s → Wall q k)
    (hf : ContinuousAt f x) (hx : P.insert (f x) ∈ range D.seam) :
    wallPlots q k s f x ↔ charts A.S s (P.topInsert ∘ f) x := by
  obtain ⟨g,hg,eg⟩ := D.liftSide f P.insert P.endTopology.2.1.continuous hf hx
  choose l hl hl' el using fun t => D.insertSide (g t) ((D.seamSides _).2.mp (hg t))
  have ej : right D.small ∘ l =ᶠ[𝓝 x] free ∘ f := by
    filter_upwards [eg] with t ht
    exact P.right.injective ((el t).symm.trans (congrArg Subtype.val ht))
  refine (handleSwap f).symm.trans ((handleCongr ej).symm.trans ?_)
  refine ((rightProduct D.small).2 _ n s l x rfl).symm.trans ?_
  refine Iff.trans ?_ ((D.seamTest A g x).trans (DGlue.chartsCongr A.S (eg.fun_comp Subtype.val)))
  refine (goodSeam l).trans ?_
  change _ ↔ Good x (fun t => ((g t).1.1.val,(g t).1.2.val,(g t).2.val))
  simp only [hl,hl',goodPair]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨And.left,fun h => ⟨h,goodZero⟩⟩

theorem insertTest (A : Atlas D) (f : s → Wall q k) (x : s) :
    wallPlots q k s f x ↔ charts A.S s (P.topInsert ∘ f) x := by
  by_cases hx : P.insert (f x) ∈ range D.seam
  · by_cases hf : ContinuousAt f x
    · exact D.insertNear A f hf hx
    have hi : IsEmbedding P.topInsert := IsEmbedding.subtypeVal.comp P.endTopology.2.1
    refine iff_of_false ?_ (fun h => hf (hi.isInducing.continuousAt_iff.mpr h.1))
    rintro ⟨U,ho,hx,G,hG,he⟩
    have ee : IsEmbedding (fun p : Wall q k => (p.1.val,p.2.val)) :=
      IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
    exact hf (ee.isInducing.continuousAt_iff.mpr
      (((hG.contDiffAt (ho.mem_nhds hx)).continuousAt.comp continuous_subtype_val.continuousAt).congr he))
  obtain ⟨hz,ha⟩ := D.outside_insert _ hx
  exact (handleSwap f).symm.trans (A.added _ hz ha n s (free ∘ f) x rfl)
end

/-! Use the intrinsic boundary to give both ends their smooth structures. -/

open C3_1 BoundaryOrientationData
open private push from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar

theorem paramPlots {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {n m : ℕ} {b c : ModelKind} {S : Manifold n b X} {T : Manifold m c Y}
    {j : X → Y} (h : Param S T j) (hj : IsEmbedding j) {k : ℕ}
    {s : Set (ModelData.Euclidean k)} (f : s → X) (x : s) :
    charts S s f x ↔ charts T s (j ∘ f) x := by
  refine ⟨DGlue.smoothPlots h.sm,fun hg => ?_⟩
  have hf := hj.isInducing.continuousAt_iff.mpr hg.1
  refine ⟨hf,fun u hu hx => ?_⟩
  obtain ⟨v,hv,hy⟩ := T.smoothStructure.property.1.1 (j (f x))
  exact push hf (i := fun y => (v (j y)).val) (hg.2 v hv hy)
    (SubmanifoldRestrictions.immersion_coordinate_recovery S T j h.sm h.imm (f x) u v hu hv hx hy)

namespace Atlas
variable {D} (A : Atlas D)

def incoming (x : L.X) : boundary A.S :=
  ⟨P.bottom x,by rw [A.boundary_eq]; exact Or.inl (mem_range_self x)⟩

lemma incomingParam {B : Manifold d .euclidean (boundary A.S)} (hB : IsNaturalBoundary A.S B) :
    Param L.smooth B A.incoming := by
  have hi : IsEmbedding A.incoming := by
    have e := P.left.comp (isEmbedding_prodMkLeft (0 : unitInterval))
    exact .of_comp (e.continuous.subtype_mk _) continuous_subtype_val e
  have hm (z) : matchesAt (charts L.smooth) (charts B) A.incoming z := by
    intro n s f x hx
    have hz : P.bottom z ∉ D.zone := disjoint_left.mp D.away.1 (mem_range_self z)
    have ht : (z,(0 : unitInterval)) ∉ range (topFoot a) := by
      rintro ⟨p,h⟩
      exact one_ne_zero (congrArg Prod.snd h)
    let i := fun t => (f t,(0 : unitInterval))
    have h := A.original _ hz ht n s i x (Prod.ext hx rfl)
    refine Iff.trans ?_ (paramPlots (boundaryParam (W := A.body) hB)
      IsEmbedding.subtypeVal (A.incoming ∘ f) x).symm
    exact Iff.trans ⟨fun hf => ⟨hf,univ,isOpen_univ,mem_univ _,fun _ => (0 : ℝ),
      contDiffOn_const,Eventually.of_forall (fun _ => rfl)⟩,And.left⟩ h
  exact paramEmb (DGlue.embeddingOfMatches hi (DGlue.smoothOfMatches hi.continuous hm) hm)

def upper : Set (boundary A.S) := Subtype.val ⁻¹' P.outgoing

lemma upper_open : IsOpen A.upper := by
  have := L.closed.1
  have := P.sep
  have h : A.upper = (Subtype.val ⁻¹' range P.bottom)ᶜ := by
    ext x
    have hx : x.val ∈ range P.bottom ∪ P.outgoing := (Set.ext_iff.mp A.boundary_eq x.val).mp x.property
    exact ⟨fun hu hb => disjoint_left.mp P.distinct hb hu,fun hb => hx.resolve_left hb⟩
  rw [h]
  have hc : Continuous P.bottom := P.left.continuous.comp (continuous_id.prodMk continuous_const)
  exact ((isCompact_range hc).isClosed.preimage continuous_subtype_val).isOpen_compl

def upperHomeo : P.outgoing ≃ₜ A.upper where
  toFun x := ⟨⟨x.val,by rw [A.boundary_eq]; exact Or.inr x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma outgoingCompact : CompactSpace P.outgoing := by
  have := L.closed.1
  have : CompactSpace (complement a) :=
    isCompact_iff_compactSpace.mp (open_foot a).isClosed_compl.isCompact
  exact P.endTopology.2.2.surjective.compactSpace P.endTopology.2.2.continuous

lemma upperParam {B : Manifold d .euclidean (boundary A.S)} (hB : IsNaturalBoundary A.S B) :
    ∃ M : Closed.{u} d, ∃ e : P.outgoing ≃ₜ M.X,
      ∃ j : M.X → P.Z, Param M.smooth A.S j ∧ ∀ z, j (e z) = z.val := by
  obtain ⟨R,_,hr,hi⟩ := exists_openSubset_smoothManifold B A.upper A.upper_open
  have hm (z) : matchesAt (charts R) (charts B) Subtype.val z := by
    intro n s f x _
    refine ⟨DGlue.smoothPlots hi,fun h => ?_⟩
    obtain ⟨c,hc,hx⟩ := B.smoothStructure.property.1.1 (f x).val
    let u := c.subtypeRestr (s := ⟨A.upper,A.upper_open⟩) ⟨f x⟩
    have hu : u ∈ R.smoothStructure.val := by
      rw [hr]
      exact subset_maximalExtension (openSubsetAtlas_isContDiffAtlas _ _ B.smoothStructure.property.1
        A.upper A.upper_open) ⟨⟨f x⟩,c,hc,rfl⟩
    exact (DGlue.testChart R hu s f x (by simpa [u] using hx)).mpr
      ⟨IsInducing.subtypeVal.continuousAt_iff.mpr h.1,h.2 c hc hx⟩
  have hp := paramEmb (DGlue.embeddingOfMatches IsEmbedding.subtypeVal hi hm)
  have := outgoingCompact (P := P)
  let M : Closed.{u} d := ⟨⟨A.upper,.euclidean,R⟩,
    A.upperHomeo.compactSpace,intrinsicBoundary_euclidean R⟩
  exact ⟨M,A.upperHomeo,_,hp.comp (boundaryParam (W := A.body) hB),fun _ => rfl⟩

structure Ends (A : Atlas D) where
  M : Closed.{u} d
  e : P.outgoing ≃ₜ M.X
  F : Face A.body L
  G : Face A.body M
  first : F.map = P.bottom
  last : ∀ z, G.map (e z) = z.val
  separate : Disjoint (range F.incl) (range G.incl)
  cover : range F.incl ∪ range G.incl = univ

theorem ends : Nonempty A.Ends := by
  obtain ⟨B,hB,_⟩ := DCollar.full A.body
  obtain ⟨M,e,j,hj,he⟩ := A.upperParam hB
  have ej : range j = P.outgoing := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨t,rfl⟩ := e.surjective x
      rw [he]
      exact t.property
    · exact fun h => ⟨e ⟨z,h⟩,he _⟩
  have sep : ∀ x y, P.bottom x ≠ j y := by
    intro x y h
    exact disjoint_left.mp P.distinct (mem_range_self x) (ej ▸ (show P.bottom x ∈ range j from ⟨y,h.symm⟩))
  have h := (A.incomingParam hB).comp (boundaryParam (W := A.body) hB)
  obtain ⟨F,G,hf,hg,hs,hc⟩ := makeEnds (A := L) (B := M) A.body P.bottom j h hj sep
    (A.boundary_eq.trans (congrArg (range P.bottom ∪ ·) ej.symm))
  exact ⟨⟨M,e,F,G,hf,fun z => by rw [hg,he],hs,hc⟩⟩

namespace Ends
variable {A : Atlas D} (E : A.Ends)

def cob : Cobordism L E.M := ⟨A.body,P.compact,E.F,E.G,E.separate,E.cover⟩

lemma collars : Nonempty (Collared E.cob) := by
  obtain ⟨J,K,_⟩ := DCollar.disjoint E.F E.G E.separate
  exact ⟨⟨J,K⟩⟩

lemma test {n : ℕ} {s : Set (ModelData.Euclidean n)} (f : s → P.outgoing) (x : s) :
    charts E.M.smooth s (E.e ∘ f) x ↔ charts A.S s (Subtype.val ∘ f) x := by
  have eq : E.G.map ∘ E.e = (Subtype.val : P.outgoing → P.Z) := funext E.last
  have hi : IsEmbedding E.G.map := by
    have := E.M.closed.1
    have : T2Space A.body.X := P.sep
    have h := faceParam E.G
    exact ((continuous_iff_continuousAt.mpr fun x => (h.sm x).1).isClosedEmbedding h.inj).isEmbedding
  have h := paramPlots (faceParam E.G) hi (E.e ∘ f) x
  rw [← Function.comp_assoc,eq] at h
  exact h

def replacement : Replacement a E.M where
  keep := E.e ∘ P.keep
  insert := E.e ∘ P.insert
  kept := E.e.isEmbedding.comp P.endTopology.1
  inserted := E.e.isEmbedding.comp P.endTopology.2.1
  keepSmooth := fun _ _ _ f x _ => (D.keepTest A f x).trans (E.test (P.keep ∘ f) x).symm
  insertSmooth := fun _ _ _ f x _ => (D.insertTest A f x).trans (E.test (P.insert ∘ f) x).symm
  meet := by
    intro x y
    rw [Function.comp_apply,Function.comp_apply,E.e.injective.eq_iff,Subtype.ext_iff]
    exact P.topMeet x y
  quotientMap := by
    rw [show Sum.elim (E.e ∘ P.keep) (E.e ∘ P.insert) =
      E.e ∘ Sum.elim P.keep P.insert by funext z; cases z <;> rfl]
    exact E.e.isQuotientMap.comp P.endTopology.2.2
  width := D.r
  pos := D.pos
  seam := E.e ∘ D.seam
  product := ⟨E.e.isOpenEmbedding.comp D.seamOpen,fun _ _ _ f x _ =>
    (D.seamTest A f x).trans (E.test (D.seam ∘ f) x).symm⟩
  center := fun p h => congrArg E.e (D.seamCenter p h)
  sides := by
    intro p
    simpa only [Function.comp_apply,range_comp,E.e.injective.mem_set_image] using D.seamSides p

theorem glued (W : ProductCylinder L) (j : L.X → L.X × unitInterval)
    (hj : j = Time.slice 1) :
    ∃ H : Attachment (Time.bulkBody W.S) A.body (j ∘ a.a),
      H.old = P.old ∧ H.block = P.block ∧ H.rounding.zone = D.zone := by
  subst j
  exact ⟨A.attach W,rfl,rfl,rfl⟩

theorem traceData (W : ProductCylinder L) :
    ∃ T : Trace a E.cob, T.step.glue.block = P.block ∧ T.step.glue.rounding.zone = D.zone := by
  obtain ⟨H,h₁,h₂,h₃⟩ := glued (A := A) W W.top.map W.level
  obtain ⟨J⟩ := E.collars
  have hk (x : complement a) : E.G.map (E.replacement.keep x) = H.old (W.top.map x.val) := by
    rw [h₁,W.level]
    exact E.last (P.keep x)
  have hi (p : Wall q k) : E.G.map (E.replacement.insert p) = H.block (free p) := by
    rw [h₂]
    exact E.last (P.insert p)
  let step : Step W.top E.G a := ⟨H,E.replacement,hk,hi⟩
  have hb (x : L.X) : H.old (x,0) = E.F.map x := by rw [h₁,E.first]; rfl
  exact ⟨⟨J,Time.bulkBody W.S,id,W.initial,W.top,congrFun W.level,step,hb⟩,h₂,h₃⟩
end Ends
end Atlas

end Prepared
end TraceCharts

/-- Assemble the trace on the prepared quotient. The same trace and
markings work for every choice of compatible orientation data. -/
theorem trace_conditional (hatlas : TraceCharts.Prepared.atlasType.{u})
    (horient : TraceCharts.orientTraceType.{u}) : TraceData.traceType.{u} := by
  intro d k q L a
  obtain ⟨P⟩ := topologicalTrace a
  obtain ⟨D⟩ := TraceCharts.prepare P
  obtain ⟨A⟩ := hatlas D
  obtain ⟨W⟩ := TraceCharts.productCylinder L
  obtain ⟨E⟩ := A.ends
  obtain ⟨T,hblock,hzone⟩ := E.traceData W
  refine ⟨E.M,E.cob,T,?_,?_,?_,?_⟩
  · change Disjoint (range E.F.map) T.step.glue.rounding.zone
    rw [E.first,hzone]
    exact D.away.1
  · rw [hblock,hzone]
    exact D.away.2.1
  · rw [hblock,hzone]
    exact D.away.2.2
  · exact horient A E.F E.G E.separate E.cover T E.first hblock hzone

end JointTopology.Surgery

universe v8_closure_5c50ef3c313573da_u0
theorem _root_.«JointTopology».«Surgery».«endpoints» : _root_.«JointTopology».«TraceData».«endpointsType».{v8_closure_5c50ef3c313573da_u0} :=
  @_root_.«JointTopology».«Surgery».«endpoints_conditional».{v8_closure_5c50ef3c313573da_u0}
theorem _root_.«JointTopology».«Surgery».«trace» : _root_.«JointTopology».«TraceData».«traceType».{v8_closure_5c50ef3c313573da_u0} :=
  @_root_.«JointTopology».«Surgery».«trace_conditional».{v8_closure_5c50ef3c313573da_u0} (@_root_.«JointTopology».«Surgery».«TraceCharts».«Prepared».«atlas».{v8_closure_5c50ef3c313573da_u0}) (@_root_.«JointTopology».«Surgery».«TraceCharts».«orientTrace».{v8_closure_5c50ef3c313573da_u0})
