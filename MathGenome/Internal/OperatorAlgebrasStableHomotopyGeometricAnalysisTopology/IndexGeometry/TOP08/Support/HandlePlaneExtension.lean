import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimSmoothing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleRimLocal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandlePlaneDisk
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandlePlaneStrip
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandlePlaneExtension

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
open JointTopology HandleData SurgeryData Topology Set Filter Surgery.TraceCharts
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}

open Classical SmoothManifolds.ModelData JointTopology.RelativeTrace.Graph
open private interior_map from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualRimReduction

variable {H : T.Replacement} {i : Fin m} (R : T.RimChart H i)

lemma edge_iff (p : angle R.radius) :
    (R.change p).val.2 = 0 ↔ p.val.1 ≤ 0 ∧ p.val.2 ≤ 0 := by
  refine ⟨fun h => ?_, fun h => edge R p h.1 h.2⟩
  by_contra bad
  push Not at bad
  have pos : 0 < p.val.1 ∨ 0 < p.val.2 := (le_or_gt p.val.1 0).imp_left
    (fun u => bad u) |>.symm
  have op : IsOpen (square R.radius) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have inside : p.val ∈ interior (angle R.radius) :=
    interior_maximal (inter_subset_inter (Subset.refl _) (union_subset_union
      (fun _ h => le_of_lt h) (fun _ h => le_of_lt h)))
      (op.inter ((isOpen_lt continuous_const continuous_fst).union
        (isOpen_lt continuous_const continuous_snd))) ⟨p.property.1,pos⟩
  have m := interior_map R.change p inside
  let g := fun t : ℝ => ((R.change p).val.1,t)
  have c : Continuous g := continuous_const.prodMk continuous_id
  have near : g ⁻¹' R.domain ∈ 𝓝 (0:ℝ) :=
    c.continuousAt.preimage_mem_nhds (by
      rw [show g 0 = (R.change p).val from Prod.ext rfl h.symm]
      exact mem_interior_iff_mem_nhds.mp m)
  obtain ⟨t,ht,lt⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds near)
      (show Iio 0 ∈ 𝓝[<] (0:ℝ) from self_mem_nhdsWithin))
  exact (not_lt.mpr (show 0 ≤ t from R.half ht)) lt

variable {B D F : Set Plane}

private lemma ambient_cont {n : ℕ} {s : Set (Euclidean n)} {x : s} {f : s → B}
    (h : ambient Subtype.val s f x) : ContinuousAt f x := by
  obtain ⟨U,o,m,g,d,e⟩ := h
  exact IsEmbedding.subtypeVal.continuousAt_iff.mpr
    ((continuousAt_congr e).mp ((d.continuousOn.continuousAt (o.mem_nhds m)).comp
      continuous_subtype_val.continuousAt))

private lemma ambient_congr {n : ℕ} {s : Set (Euclidean n)} {x : s} {f g : s → B}
    (h : f =ᶠ[𝓝 x] g) : ambient Subtype.val s f x ↔ ambient Subtype.val s g x :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => (h.fun_comp Subtype.val).congr_right

/-- Only continuous test maps are needed before global injectivity is known. -/
def testsContinuous (g : B → D) (p : B) : Prop :=
  ∀ n (s : Set (Euclidean n)) (f : s → B) (x : s), f x = p → ContinuousAt f x →
    (ambient Subtype.val s f x ↔ ambient Subtype.val s (g ∘ f) x)

lemma testsContinuous.matches {g : B → D} {p : B} (h : testsContinuous g p)
    (e : IsEmbedding g) : matchesAt (ambient Subtype.val) (ambient Subtype.val) g p := by
  intro n s f x hx
  by_cases c : ContinuousAt f x
  · exact h n s f x hx c
  exact iff_of_false (fun a => c (ambient_cont a))
    (fun a => c (e.continuousAt_iff.mpr (ambient_cont a)))

lemma testsContinuous.congr {g g' : B → D} {p : B} (h : testsContinuous g p)
    (e : g =ᶠ[𝓝 p] g') : testsContinuous g' p := by
  intro n s f x hx c
  subst p
  exact (h n s f x rfl c).trans (ambient_congr (e.comp_tendsto c))

lemma vertex_test {r : ℝ} {V : angle r → D} {p : B} (hp : ‖p.val‖ < r)
    (ne : p.val ≠ 0) (v : ∀ u : angle r, u.val ≠ 0 →
      matchesAt (ambient Subtype.val) (ambient Subtype.val) V u)
    (g : B → D) (sub : ∀ x : B, 0 ≤ x.val.1 ∨ 0 ≤ x.val.2)
    (eq : ∀ x : B, ∀ u : angle r, x.val = u.val → g x = V u) :
    testsContinuous g p := by
  intro n s f x hx c
  let a : angle r := ⟨p.val,(norm_square _ _).mpr hp,sub p⟩
  let w : s → angle r := fun y => if h : ‖(f y).val‖ < r then
    ⟨(f y).val,(norm_square _ _).mpr h,sub _⟩ else a
  have ev : ∀ᶠ y in 𝓝 x, (f y).val = (w y).val := by
    filter_upwards [(continuous_subtype_val.continuousAt.comp c).norm.eventually
      (gt_mem_nhds (show ‖(f x).val‖ < r by rwa [hx]))] with y hy
    simp [w,show ‖(f y).val‖ < r from hy]
  have e : Subtype.val ∘ f =ᶠ[𝓝 x] Subtype.val ∘ w := ev
  have e' : g ∘ f =ᶠ[𝓝 x] V ∘ w := ev.mono fun y hy => eq _ _ hy
  have wx : w x = a := Subtype.ext (ev.self_of_nhds.symm.trans (congrArg Subtype.val hx))
  refine Iff.trans ?_ ((v a ne n s w x wx).trans (ambient_congr e'.symm))
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => e.congr_right

private lemma local_congr {U : Set B} {f g : B → D} (o : IsOpen U)
    (h : IsLocalHomeomorphOn g U) (e : EqOn f g U) : IsLocalHomeomorphOn f U := by
  have j := o.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn (s := univ)
  have a : IsLocalHomeomorphOn (f ∘ (Subtype.val : U → B)) univ := by
    rw [show f ∘ (Subtype.val : U → B) = g ∘ Subtype.val from funext fun x => e x.property]
    exact h.comp j (fun x _ => x.property)
  simpa using a.of_comp_right j

private lemma vertex_local {r : ℝ} (hr : r < R.radius) {V : angle r → R.domain}
    (v : IsOpenEmbedding V) {f : angle R.radius → R.domain}
    (eq : ∀ (x : angle R.radius) (u : angle r), x.val = u.val → f x = V u) :
    IsLocalHomeomorphOn f {x | ‖x.val‖ < r} := by
  have sub : angle r ⊆ angle R.radius :=
    fun _ h => ⟨⟨h.1.1.trans hr,h.1.2.trans hr⟩,h.2⟩
  have ran : range (inclusion sub) = {x | ‖x.val‖ < r} := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact (norm_square _ _).mp u.property.1
    exact fun h => ⟨⟨x.val,(norm_square _ _).mpr h,x.property.2⟩,rfl⟩
  have op : IsOpenEmbedding (inclusion sub) :=
    ⟨.inclusion sub,ran.symm ▸ (isOpen_lt continuous_subtype_val.norm continuous_const)⟩
  have a : IsLocalHomeomorph (f ∘ inclusion sub) := by
    rw [show f ∘ inclusion sub = V from funext fun u => eq _ u rfl]
    exact v.isLocalHomeomorph
  simpa [ran] using (a.isLocalHomeomorphOn (s := univ)).of_comp_right op.isLocalHomeomorph.isLocalHomeomorphOn

/-- The interpolation is needed only on this open region. The values of a
candidate away from it have no effect on the construction. -/
def transition {a : ℝ} (K : Set (angle a)) (r : ℝ) : Set (angle a) :=
  interior K ∩ {p | r/2 < ‖p.val‖}

structure Interpolation (K L : Set (angle R.radius)) (r : ℝ) (V : angle r → R.domain) where
  map : angle R.radius → R.domain
  localMap : IsLocalHomeomorphOn map (transition K r)
  inner : ∀ p ∈ transition K r, ∀ u : angle r, p.val = u.val → map p = V u
  outer : ∀ p ∈ transition K r, p ∉ L → map p = R.change p
  rays : ∀ p ∈ transition K r, p.val.1 ≤ 0 → p.val.2 ≤ 0 → map p = R.change p
  left : ∀ p : leftHalf R.radius, il p ∈ transition K r → testsContinuous (map ∘ il) p
  right : ∀ p : quadrant R.radius, ir p ∈ transition K r → testsContinuous (map ∘ ir) p

variable {R} {K L : Set (angle R.radius)} {r : ℝ} {V : angle r → R.domain}

namespace Interpolation
variable (b : Interpolation R K L r V)

def paste (x : angle R.radius) : R.domain :=
  if h : ‖x.val‖ < r then V ⟨x.val,(norm_square _ _).mpr h,x.property.2⟩
  else if x ∈ interior K then b.map x else R.change x

lemma on_vertex (x : angle R.radius) (u : angle r) (e : x.val = u.val) :
    b.paste x = V u := by
  have h : ‖x.val‖ < r := e.symm ▸ (norm_square _ _).mp u.property.1
  unfold paste
  rw [dite_eq_left h]
  exact congrArg V (Subtype.ext e)

lemma on_transition : EqOn b.paste b.map (transition K r) := by
  intro x hx
  unfold paste
  split
  · exact (b.inner x hx _ rfl).symm
  exact ite_eq_left hx.1

lemma fixed (hr : 0 < r) (small : ∀ x : angle R.radius, ‖x.val‖ < r → x ∈ L)
    (x : angle R.radius) (hx : x ∉ L) : b.paste x = R.change x := by
  have nr := mt (small x) hx
  unfold paste
  rw [dite_eq_right nr]
  split
  · rename_i m
    exact b.outer x ⟨m,(half_lt_self hr).trans_le (not_lt.mp nr)⟩ hx
  rfl

lemma cover (hr : 0 < r) (sub : L ⊆ interior K) (x : angle R.radius) :
    ‖x.val‖ < r ∨ x ∈ transition K r ∨ x ∉ L := by
  by_cases h : x ∈ L
  · exact (lt_or_ge ‖x.val‖ r).imp_right fun a =>
      Or.inl ⟨sub h,(half_lt_self hr).trans_le a⟩
  exact Or.inr (Or.inr h)

lemma open_transition : IsOpen (transition K r) :=
  isOpen_interior.inter (isOpen_lt continuous_const continuous_subtype_val.norm)

lemma local_paste (v : VertexModel R r V) (cl : IsClosed L) (sub : L ⊆ interior K)
    (small : ∀ x : angle R.radius, ‖x.val‖ < r → x ∈ L) :
    IsLocalHomeomorph b.paste := by
  intro x
  rcases cover v.1 sub x with h|h|h
  · exact vertex_local R (v.2.1.trans R.small) v.2.2.1 b.on_vertex x h
  · exact local_congr open_transition b.localMap b.on_transition x h
  · exact local_congr cl.isOpen_compl R.change.isLocalHomeomorph.isLocalHomeomorphOn
      (fun {p} hp => b.fixed v.1 small p hp) x h

lemma edge_paste (v : VertexModel R r V) (sub : L ⊆ interior K)
    (small : ∀ x : angle R.radius, ‖x.val‖ < r → x ∈ L)
    (x : angle R.radius) (e : (R.change x).val.2 = 0) : b.paste x = R.change x := by
  obtain ⟨a,d⟩ := (edge_iff R x).mp e
  rcases cover v.1 sub x with h|h|h
  · let u : angle r := ⟨x.val,(norm_square _ _).mpr h,x.property.2⟩
    exact (b.on_vertex x u rfl).trans (v.2.2.2.1 u a d x rfl)
  · exact (b.on_transition h).trans (b.rays x h a d)
  exact b.fixed v.1 small x h

lemma side (v : VertexModel R r V) (cl : IsClosed L) (sub : L ⊆ interior K)
    (small : ∀ x : angle R.radius, ‖x.val‖ < r → x ∈ L)
    (emb : IsEmbedding b.paste) (j : B → angle R.radius) (val : ∀ p, (j p).val = p.val)
    (inside : ∀ p, j p ∈ transition K r → testsContinuous (b.map ∘ j) p)
    (outside : ∀ p, j p ∈ K → j p ∉ L →
      matchesAt (ambient Subtype.val) (ambient Subtype.val) (R.change ∘ j) p)
    (p : B) (m : j p ∈ K) (ne : p.val ≠ 0) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (b.paste ∘ j) p := by
  have hj : IsEmbedding j := IsEmbedding.of_comp_iff IsEmbedding.subtypeVal |>.mp
    (show IsEmbedding (Subtype.val ∘ j) by
      rw [show Subtype.val ∘ j = Subtype.val from funext val]
      exact IsEmbedding.subtypeVal)
  apply testsContinuous.matches _ (emb.comp hj)
  rcases cover v.1 sub (j p) with h|h|h
  · rw [val] at h
    refine vertex_test h ne v.2.2.2.2.1 _ (fun x => ?_) (fun x u e =>
      b.on_vertex _ _ ((val x).trans e))
    rw [← val x]
    exact (j x).property.2
  · apply (inside _ h).congr
    filter_upwards [hj.continuous.continuousAt.preimage_mem_nhds
      (open_transition.mem_nhds h)] with y hy
    exact (b.on_transition hy).symm
  have a : testsContinuous (R.change ∘ j) p :=
    fun n s f x hx _ => outside p m h n s f x hx
  apply a.congr
  filter_upwards [hj.continuous.continuousAt.preimage_mem_nhds
    (cl.isOpen_compl.mem_nhds h)] with y hy
  exact (b.fixed v.1 small _ hy).symm

end Interpolation

lemma restrict_vertex (v : VertexModel R r V) {t : ℝ} (ht : 0 < t) (tr : t < r) :
    VertexModel R t (V ∘ inclusion (show angle t ⊆ angle r from
      fun _ h => ⟨⟨h.1.1.trans tr,h.1.2.trans tr⟩,h.2⟩)) := by
  let sub : angle t ⊆ angle r :=
    fun _ h => ⟨⟨h.1.1.trans tr,h.1.2.trans tr⟩,h.2⟩
  have op : IsOpenEmbedding (inclusion sub) := by
    refine ⟨.inclusion sub,?_⟩
    rw [Set.range_inclusion]
    have e : (Subtype.val : angle r → Plane) ⁻¹' angle t = {x | ‖x.val‖ < t} := by
      ext x
      exact ⟨fun h => (norm_square _ _).mp h.1,
        fun h => ⟨(norm_square _ _).mpr h,x.property.2⟩⟩
    change IsOpen ((Subtype.val : angle r → Plane) ⁻¹' angle t)
    rw [e]
    exact isOpen_lt continuous_subtype_val.norm continuous_const
  obtain ⟨_,rs,emb,edge',reg,a,b,ca,cb,za,zb,pos,eq⟩ := v
  exact ⟨ht,tr.trans rs,emb.comp op,fun p => edge' (inclusion sub p),
    fun p hn n s f x hx => reg (inclusion sub p) hn n s (inclusion sub ∘ f) x
      (congrArg (inclusion sub) hx),a,b,ca,cb,za,zb,
    fun u hu => pos u ⟨(neg_lt_neg tr).trans hu.1,hu.2.trans tr⟩,
    fun p => eq (inclusion sub p)⟩

lemma fit_vertex (v : VertexModel R r V) (o : IsOpen L)
    (center : ∀ x : angle R.radius, x.val = 0 → x ∈ L) :
    ∃ t W, VertexModel R t W ∧ (∀ x : angle R.radius, ‖x.val‖ < t → x ∈ L) ∧
      range W ⊆ R.change '' L := by
  let x : angle R.radius := ⟨0,by simp [angle,square,R.pos.trans R.small]⟩
  let y : angle r := ⟨0,by simp [angle,square,v.1]⟩
  have m := center x rfl
  have n : V y ∈ R.change '' L :=
    ⟨x,m,(v.2.2.2.1 y le_rfl le_rfl x rfl).symm⟩
  obtain ⟨a,ha,sa⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds m)
  obtain ⟨b,hb,sb⟩ := Metric.mem_nhds_iff.mp
    (v.2.2.1.continuous.continuousAt.preimage_mem_nhds ((R.change.isOpenMap L o).mem_nhds n))
  obtain ⟨t,ht,lt⟩ := exists_between (lt_min v.1 (lt_min ha hb))
  obtain ⟨tr,ta,tb⟩ := (lt_min_iff.mp lt).imp_right lt_min_iff.mp
  refine ⟨t,_,restrict_vertex v ht tr,fun p hp => sa ?_,?_⟩
  · rw [Metric.mem_ball,Subtype.dist_eq,show x.val = 0 from rfl,dist_zero_right]
    exact hp.trans ta
  rintro _ ⟨p,rfl⟩
  let u : angle r := ⟨p.val,⟨p.property.1.1.trans tr,p.property.1.2.trans tr⟩,p.property.2⟩
  apply sb (a := u)
  rw [Metric.mem_ball,Subtype.dist_eq,show y.val = 0 from rfl,dist_zero_right]
  exact ((norm_square _ _).mp p.property.1).trans tb

variable [T2Space X] (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m)

/-- Outer data extend past the boundary of the closed set L. The smaller
vertex patch and its image lie strictly inside the corresponding open sets. -/
structure Frame (R : T.RimChart H i) where
  K : Set (angle R.radius)
  L : Set (angle R.radius)
  compact : IsCompact K
  closed : IsClosed L
  nested : L ⊆ interior K
  outerRoom : ∃ ε : ℝ, 0 < ε ∧ R.support + ε < R.radius ∧
    (∀ x ∈ L, ‖x.val‖ < R.support + ε/2) ∧
    ∀ x : angle R.radius, -R.support - ε ≤ x.val.1 → x.val.1 ≤ ε →
      -ε ≤ x.val.2 → x.val.2 ≤ R.support + ε → x ∈ interior K
  quadrantRoom : ∃ ε : ℝ, 0 < ε ∧ R.support + ε < R.radius ∧
    ∀ x : angle R.radius, -R.support - ε ≤ x.val.1 → x.val.1 ≤ ε →
      -ε ≤ x.val.2 → x.val.2 ≤ R.support + ε → x ∈ interior L
  r : ℝ
  V : angle r → R.domain
  vertex : VertexModel R r V
  small : ∀ x : angle R.radius, ‖x.val‖ < r → x ∈ interior L
  target : range V ⊆ R.change '' interior L
  left : ∀ p : leftHalf R.radius, il p ∈ K → il p ∉ interior L →
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (R.change ∘ il) p
  right : ∀ p : quadrant R.radius, ir p ∈ K → ir p ∉ interior L →
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (R.change ∘ ir) p

/-- The entire closed quadrant through the support radius is available,
including a uniform margin on the other side of the joining line. -/
lemma quadrant_room {L : Set (angle (C.rimChart j).radius)}
    (inc : commonSupport C j ⊆ interior L) :
    let R := C.rimChart j
    ∃ ε : ℝ, 0 < ε ∧ R.support + ε < R.radius ∧
      ∀ x : angle R.radius, -R.support - ε ≤ x.val.1 → x.val.1 ≤ ε →
        -ε ≤ x.val.2 → x.val.2 ≤ R.support + ε → x ∈ interior L := by
  let R := C.rimChart j
  have c : IsCompact (commonSupport C j) := by
    rw [← support_eq]
    exact compact_support C j
  obtain ⟨δ,hd,hδ⟩ := c.exists_thickening_subset_open isOpen_interior inc
  obtain ⟨ε,he,lt⟩ := exists_between (lt_min hd (sub_pos.mpr R.small))
  obtain ⟨ed,er⟩ := lt_min_iff.mp lt
  refine ⟨ε,he,show R.support + ε < R.radius by linarith,?_⟩
  intro x a b d e
  change -R.support - ε ≤ x.val.1 at a
  change x.val.2 ≤ R.support + ε at e
  let y : Plane := (max (-R.support) (min x.val.1 0),min R.support (max x.val.2 0))
  have pos := R.pos
  have l : y.1 ≤ 0 := max_le (neg_nonpos.mpr pos.le) (min_le_right _ _)
  have u : 0 ≤ y.2 := le_min pos.le (le_max_right _ _)
  have bound : ‖y‖ ≤ R.support := by
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
    exact ⟨⟨le_max_left _ _,l.trans pos.le⟩,
      ⟨(neg_nonpos.mpr pos.le).trans u,min_le_left _ _⟩⟩
  let p : quadrant R.radius := ⟨y,(norm_square _ _).mpr (bound.trans_lt R.small),l,u⟩
  apply hδ
  refine Metric.mem_thickening_iff.mpr ⟨ir p,⟨bound,fun z =>
    Or.inr ⟨_,R.blockChart (z,p)⟩⟩,?_⟩
  rw [Subtype.dist_eq,dist_eq_norm]
  change ‖x.val - y‖ < δ
  rw [Prod.norm_def,max_lt_iff,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_lt,abs_lt]
  simp only [y]
  constructor
  · grind
  · grind

lemma frame_exists (hk : 0 < k) (hq : 0 < q) :
    ∃ P : Frame (C.rimChart j), AdmissibleSupport C E j P.K := by
  obtain ⟨δ,K,_,_,adm,bd,left,right,germ⟩ := local_plane_data C E j hk hq
  have c : IsCompact (commonSupport C j) := by
    rw [← support_eq]
    exact compact_support C j
  obtain ⟨ε,he,er,room⟩ := quadrant_room C j adm.2.1
  let R := C.rimChart j
  have op : IsOpen {p : angle R.radius | ‖p.val‖ < R.support + ε/2} :=
    isOpen_lt continuous_subtype_val.norm continuous_const
  obtain ⟨U,o,inc,sub⟩ := c.exists_isOpen_closure_subset
    ((isOpen_interior.inter op).mem_nhdsSet.mpr (fun p hp =>
      ⟨adm.2.1 hp,hp.1.trans_lt (lt_add_of_pos_right _ (half_pos he))⟩))
  have inc' := inc.trans (interior_maximal (subset_closure (s := U)) o)
  obtain ⟨r,V,v⟩ := germ.exists
  obtain ⟨t,W,w,small,tar⟩ := fit_vertex v (L := interior (closure U)) isOpen_interior (by
    intro x hx
    apply inc'
    refine ⟨by rw [hx,norm_zero]; exact (C.rimChart j).pos.le,fun z => Or.inr ?_⟩
    let u : quadrant (C.rimChart j).radius :=
      ⟨x.val,x.property.1,by rw [hx]; exact le_rfl,by rw [hx]; exact le_rfl⟩
    exact ⟨_,(C.rimChart j).blockChart (z,u)⟩)
  exact ⟨⟨K,closure U,adm.1,isClosed_closure,sub.trans inter_subset_left,
    ⟨ε,he,er,fun _ h => (sub h).2,room⟩,quadrant_room C j inc',t,W,w,small,tar,
    fun p h hn => left p (le_of_lt (bd h)) (mt (@inc' _) hn),
    fun p h hn => right p (le_of_lt (bd h)) (mt (@inc' _) hn)⟩,adm⟩

omit [T2Space X] in
/-- A transverse strip above the support square can be kept unchanged.
Both plot comparisons hold here, without a common normal derivative. -/
lemma Frame.strip (P : Frame R) :
    ∃ ε : ℝ, 0 < ε ∧ R.support + ε < R.radius ∧
      (∀ x ∈ P.L, x.val.2 < R.support + ε/2) ∧
      (∀ x : angle R.radius, x.val.1 = 0 → 0 ≤ x.val.2 → x.val.2 ≤ R.support + ε →
        x ∈ interior P.K) ∧
      ∀ x : angle R.radius, |x.val.1| ≤ ε →
        R.support + ε/2 ≤ x.val.2 → x.val.2 ≤ R.support + ε →
        x ∈ interior P.K ∧ x ∉ P.L := by
  obtain ⟨ε,h,lt,bd,box⟩ := P.outerRoom
  have := R.pos
  refine ⟨ε,h,lt,?_,?_,?_⟩
  · intro x hx
    have b := bd x hx
    rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs] at b
    exact (le_abs_self _).trans_lt b.2
  · intro x e l r
    exact box x (by linarith) (by linarith) (by linarith) r
  intro x hx lo hi
  obtain ⟨l,u⟩ := abs_le.mp hx
  refine ⟨box x (by linarith) u (by linarith) hi,fun m => ?_⟩
  have b := bd x m
  rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs] at b
  exact (not_lt.mpr (lo.trans (le_abs_self _))) b.2

omit [T2Space X] in
theorem normalized_of_interpolation (P : Frame (C.rimChart j))
    (adm : AdmissibleSupport C E j P.K)
    {t : ℝ} {W : angle t → (C.rimChart j).domain}
    (v : VertexModel (C.rimChart j) t W) (le : t ≤ P.r)
    (b : Interpolation (C.rimChart j) P.K P.L t W) : NormalizedPlane C E j := by
  have small := fun (x : angle (C.rimChart j).radius) (h : ‖x.val‖ < t) =>
    interior_subset (P.small x (h.trans_le le))
  have loc := b.local_paste v P.closed P.nested small
  have off : ∀ x ∉ P.K, b.paste x = (C.rimChart j).change x :=
    fun x hx => b.fixed v.1 small x (fun h => hx (interior_subset (P.nested h)))
  have bij := plane_bijective (C.rimChart j) P.compact loc off
  have emb := (loc.isOpenEmbedding_of_injective bij.1).isEmbedding
  exact ⟨P.K,loc.toHomeomorphOfBijective bij,adm,off,
    b.edge_paste v P.nested small,
    b.side v P.closed P.nested small emb il (fun _ => rfl) b.left
      (fun p m h => P.left p m (fun a => h (interior_subset a))),
    b.side v P.closed P.nested small emb ir (fun _ => rfl) b.right
      (fun p m h => P.right p m (fun a => h (interior_subset a))),
    t,W,v,fun p u e => b.on_vertex u p e⟩

/-- One may choose the transition after shrinking the vertex model further. -/
lemma reduce_extension (hk : 0 < k) (hq : 0 < q)
    (fill : ∀ P : Frame (C.rimChart j), AdmissibleSupport C E j P.K →
      ∃ (t : ℝ) (W : angle t → (C.rimChart j).domain),
        VertexModel (C.rimChart j) t W ∧ t ≤ P.r ∧
        Nonempty (Interpolation (C.rimChart j) P.K P.L t W)) :
    NormalizedPlane C E j := by
  obtain ⟨P,adm⟩ := frame_exists C E j hk hq
  obtain ⟨t,W,v,le,⟨b⟩⟩ := fill P adm
  exact normalized_of_interpolation C E j P adm v le b

open JointTopology.CollarComparison
namespace PlaneSeam
omit [T2Space X]

/-- On a compact rectangle, two-way tests give an ambient local
diffeomorphism including at the edges of the rectangle. -/
lemma extend_rectangle {S : Set Plane} (hc : IsCompact S) (ud : UniqueDiffOn ℝ S)
    (g : S → Plane) (cg : Continuous g) (ig : Function.Injective g)
    (h : ∀ n (s : Set (Euclidean n)) (p : s → S) (x : s),
      ambient Subtype.val s p x ↔ ambient g s p x) (z : S) :
    ∃ e : OpenPartialHomeomorph Plane Plane, z.val ∈ e.source ∧
      ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ ∀ x : S, e x.val = g x := by
  let := isCompact_iff_compactSpace.mp hc
  obtain ⟨f,df,ef⟩ := Surgery.Radial.extendPlot (Subtype.val : S → Plane)
    continuous_subtype_val Subtype.val_injective g (fun n s p x => (h n s p x).mp)
  obtain ⟨a,da,ea⟩ := Surgery.Radial.extendPlot g cg ig Subtype.val
    (fun n s p x => (h n s p x).mpr)
  have eq : EqOn (a ∘ f) id S := fun x hx => by
    rw [Function.comp_apply,ef ⟨x,hx⟩]
    exact ea ⟨x,hx⟩
  have chain := (da.differentiable (by simp) (f z.val)).hasFDerivAt.comp z.val
    (df.differentiable (by simp) z.val).hasFDerivAt
  have lin := (ud z.val z.property).eq chain.hasFDerivWithinAt
    ((hasFDerivAt_id (𝕜 := ℝ) z.val).hasFDerivWithinAt.congr eq (eq z.property))
  have inj : Function.Injective (fderiv ℝ f z.val) := by
    intro x y ex
    have w := congrArg (fderiv ℝ a (f z.val)) ex
    exact (DFunLike.congr_fun lin x).symm.trans (w.trans (DFunLike.congr_fun lin y))
  obtain ⟨e,m,b,c⟩ := Surgery.Radial.smoothInverse isOpen_univ df.contDiffOn
    (mem_univ _) inj
  exact ⟨e,m,b.symm ▸ df,c,fun x => (congrFun b _).trans (ef x)⟩

lemma swap_test {n : ℕ} {s : Set (Euclidean n)} {f : s → Plane} {x : s}
    (h : ambient id s f x) : ambient id s (Prod.swap ∘ f) x := by
  obtain ⟨U,o,m,g,d,e⟩ := h
  refine ⟨U,o,m,Prod.swap ∘ g,d.snd.prodMk d.fst,?_⟩
  exact e.fun_comp Prod.swap

/-- Coordinates are (longitudinal, transverse). Positive transverse
coordinate corresponds to the cylinder. -/
def readPlane (R : T.RimChart H i) (p : Plane) : Plane :=
  if h : p.swap ∈ angle R.radius then (R.change ⟨p.swap,h⟩).val else 0

lemma read_inj {x y : Plane} (hx : x.swap ∈ angle R.radius) (hy : y.swap ∈ angle R.radius)
    (he : readPlane R x = readPlane R y) : x = y := by
  simp only [readPlane,dite_eq_left hx,dite_eq_left hy] at he
  exact Prod.swap_injective (congrArg Subtype.val (R.change.injective (Subtype.ext he)))

lemma extend_side {S B : Set Plane} (hc : IsCompact S) (ud : UniqueDiffOn ℝ S)
    (j : B → angle R.radius) (val : ∀ p, (j p).val = p.val)
    (sub : ∀ x ∈ S, Prod.swap x ∈ B)
    (reg : ∀ p : B, p.val.swap ∈ S →
      matchesAt (ambient Subtype.val) (ambient Subtype.val) (R.change ∘ j) p)
    {z : Plane} (hz : z ∈ S) :
    ∃ e : OpenPartialHomeomorph Plane Plane, z ∈ e.source ∧
      ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ EqOn e (readPlane R) S := by
  let b : S → B := fun p => ⟨p.val.swap,sub _ p.property⟩
  have ej : IsEmbedding j := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    (show IsEmbedding (Subtype.val ∘ j) by
      rw [show Subtype.val ∘ j = Subtype.val from funext val]
      exact IsEmbedding.subtypeVal)
  have cb : Continuous b := (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _
  have ib : Function.Injective b := fun x y h =>
    Subtype.ext (Prod.swap_injective (congrArg Subtype.val h))
  let g := Subtype.val ∘ R.change ∘ j ∘ b
  have cg := continuous_subtype_val.comp (R.change.continuous.comp (ej.continuous.comp cb))
  have ig := Subtype.val_injective.comp (R.change.injective.comp (ej.injective.comp ib))
  have plots (n : ℕ) (s : Set (Euclidean n)) (p : s → S) (x : s) :
      ambient Subtype.val s p x ↔ ambient g s p x := by
    refine Iff.trans ?_ (reg (b (p x)) (p x).property n s (b ∘ p) x rfl)
    exact ⟨fun h => swap_test (f := Subtype.val ∘ p) h,
      fun h => swap_test (f := Prod.swap ∘ Subtype.val ∘ p) h⟩
  obtain ⟨e,m,d,a,w⟩ := extend_rectangle hc ud g cg ig plots ⟨z,hz⟩
  refine ⟨e,m,d,a,fun x hx => ?_⟩
  have eq : (j (b ⟨x,hx⟩)).val = x.swap := val _
  have mem : x.swap ∈ angle R.radius := eq ▸ (j (b ⟨x,hx⟩)).property
  unfold readPlane
  rw [dite_eq_left mem]
  exact (w ⟨x,hx⟩).trans (congrArg (Subtype.val ∘ R.change) (Subtype.ext eq))

structure Pair (R : T.RimChart H i) (c : ℝ) where
  pos : OpenPartialHomeomorph Plane Plane
  neg : OpenPartialHomeomorph Plane Plane
  psrc : (c,0) ∈ pos.source
  nsrc : (c,0) ∈ neg.source
  pd : ContDiff ℝ ∞ pos
  nd : ContDiff ℝ ∞ neg
  pi' : ContDiffOn ℝ ∞ pos.symm pos.target
  ni : ContDiffOn ℝ ∞ neg.symm neg.target
  near : ∀ᶠ x : Plane in 𝓝 (c,0), x.swap ∈ angle R.radius ∧
    (0 ≤ x.2 → pos x = readPlane R x) ∧ (x.2 ≤ 0 → neg x = readPlane R x)

structure Cut (P : Frame R) (c : ℝ) : Prop where
  lo : R.support < c
  hi : c < R.radius
  below : ∀ p ∈ P.L, p.val.2 < c
  axis : ∀ p : angle R.radius, p.val.1 = 0 → 0 ≤ p.val.2 → p.val.2 ≤ c → p ∈ interior P.K

lemma pair_exists (P : Frame R) :
    ∃ c : ℝ, Cut P c ∧ Nonempty (Pair R c) ∧
      ∀ᶠ x : Plane in 𝓝 (c,0), ∀ p : angle R.radius, p.val = x.swap →
        p ∈ interior P.K ∧ p ∉ P.L := by
  obtain ⟨ε,h,er,bd,axis,strip⟩ := P.strip
  let a := R.support + ε/2
  let b := R.support + ε
  have ab : a < b := add_lt_add_right (half_lt_self h) _
  obtain ⟨c,ac,cb⟩ := exists_between ab
  have ha : R.support < a := lt_add_of_pos_right _ (half_pos h)
  have pa := R.pos.trans ha
  have box : ∀ᶠ x : Plane in 𝓝 (c,0), x.1 ∈ Icc a b ∧ |x.2| ≤ ε := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ac cb),
      continuous_snd.abs.continuousAt.preimage_mem_nhds
        (gt_mem_nhds (show |(0:ℝ)| < ε by simpa))] with x hx hy
    exact ⟨Ioo_subset_Icc_self hx,le_of_lt hy⟩
  have sq (x : Plane) (hx : x.1 ∈ Icc a b) (hs : |x.2| ≤ ε) :
      x.swap ∈ square R.radius := by
    have hr : ε < R.radius := (lt_add_of_pos_left ε R.pos).trans er
    exact ⟨hs.trans_lt hr,by
      change |x.1| < R.radius
      rw [abs_of_pos (pa.trans_le hx.1)]
      exact hx.2.trans_lt er⟩
  have cut : Cut P c := ⟨ha.trans ac,cb.trans er,fun p h => (bd p h).trans ac,
    fun p e h t => axis p e h (t.trans cb.le)⟩
  refine ⟨c,cut,?_,?_⟩
  case refine_2 =>
    filter_upwards [box] with x hx p e
    apply strip p
    · rw [e]; exact hx.2
    · rw [e]; exact hx.1.1
    · rw [e]; exact hx.1.2
  have dp : UniqueDiffOn ℝ (Icc a b ×ˢ Icc 0 ε) :=
    (uniqueDiffOn_Icc ab).prod (uniqueDiffOn_Icc h)
  have dn : UniqueDiffOn ℝ (Icc a b ×ˢ Icc (-ε) 0) :=
    (uniqueDiffOn_Icc ab).prod (uniqueDiffOn_Icc (neg_lt_zero.mpr h))
  have ep {s : ℝ} (hs : s ∈ Icc 0 ε) : |s| ≤ ε := (abs_of_nonneg hs.1).le.trans hs.2
  have en {s : ℝ} (hs : s ∈ Icc (-ε) 0) : |s| ≤ ε := abs_le.mpr ⟨hs.1,hs.2.trans h.le⟩
  obtain ⟨f,mf,df,fi,ef⟩ := extend_side (R := R) (isCompact_Icc.prod isCompact_Icc) dp
    il (fun _ => rfl) (fun x hx => ⟨sq x hx.1 (ep hx.2),hx.2.1⟩) (by
      intro p hp
      obtain ⟨m,n⟩ := strip (il p) (ep hp.2) hp.1.1 hp.1.2
      exact P.left p (interior_subset m) (fun h => n (interior_subset h)))
    (z := (c,0)) ⟨⟨ac.le,cb.le⟩,le_rfl,h.le⟩
  obtain ⟨g,mg,dg,gi,eg⟩ := extend_side (R := R) (isCompact_Icc.prod isCompact_Icc) dn
    ir (fun _ => rfl) (fun x hx =>
      ⟨sq x hx.1 (en hx.2),hx.2.2,pa.le.trans hx.1.1⟩) (by
      intro p hp
      obtain ⟨m,n⟩ := strip (ir p) (en hp.2) hp.1.1 hp.1.2
      exact P.right p (interior_subset m) (fun h => n (interior_subset h)))
    (z := (c,0)) ⟨⟨ac.le,cb.le⟩,(neg_nonpos.mpr h.le),le_rfl⟩
  refine ⟨⟨f,g,mf,mg,df,dg,fi,gi,?_⟩⟩
  filter_upwards [box] with x hx
  exact ⟨⟨sq x hx.1 hx.2,Or.inr (pa.le.trans hx.1.1)⟩,
    fun u => ef ⟨hx.1,u,(abs_le.mp hx.2).2⟩,
    fun u => eg ⟨hx.1,(abs_le.mp hx.2).1,u⟩⟩

namespace Pair
variable {c : ℝ} (B : Pair R c)

/-- Composing this change with the positive extension
recovers the negative formula near the joining line. -/
def adjust : OpenPartialHomeomorph Plane Plane := B.neg.trans B.pos.symm

lemma axis : ∀ᶠ z in 𝓝 c, (z,0) ∈ B.adjust.source ∧ B.adjust (z,0) = (z,0) := by
  have h : Continuous (fun z : ℝ => (z,(0:ℝ))) := continuous_id.prodMk continuous_const
  filter_upwards [h.continuousAt.eventually B.near,
    h.continuousAt.eventually (B.pos.open_source.eventually_mem B.psrc),
    h.continuousAt.eventually (B.neg.open_source.eventually_mem B.nsrc)] with z hz hp hn
  have eq : B.neg (z,0) = B.pos (z,0) :=
    (hz.2.2 le_rfl).trans (hz.2.1 le_rfl).symm
  exact ⟨⟨hn,show B.neg (z,0) ∈ B.pos.target by rw [eq]; exact B.pos.map_source hp⟩,
    (congrArg B.pos.symm eq).trans (B.pos.left_inv hp)⟩

lemma nice {x : Plane} (hx : x ∈ B.adjust.source) : Nice B.adjust x :=
  (show Nice B.pos.symm (B.neg x) from
    ⟨B.pos.target,B.pos.open_target,hx.2,B.pi'⟩).comp (Nice.of_global B.nd)

lemma niceInv {x : Plane} (hx : x ∈ B.adjust.target) : Nice B.adjust.symm x :=
  (show Nice B.neg.symm (B.pos x) from
    ⟨B.neg.target,B.neg.open_target,hx.2,B.ni⟩).comp (Nice.of_global B.pd)

lemma preserves : ∀ᶠ x : Plane in 𝓝 (c,0), x ∈ B.adjust.source ∧
    (x.2 < 0 → (B.adjust x).2 < 0) := by
  obtain ⟨m,e⟩ := B.axis.self_of_nhds
  have a : ∀ᶠ y in 𝓝 (B.adjust (c,0)), y.swap ∈ angle R.radius ∧
      (0 ≤ y.2 → B.pos y = readPlane R y) ∧ (y.2 ≤ 0 → B.neg y = readPlane R y) := by
    rw [e]
    exact B.near
  filter_upwards [B.near,B.adjust.open_source.eventually_mem m,
    (B.nice m).diff.continuousAt.eventually a] with x hx hs hy
  refine ⟨hs,fun h => ?_⟩
  by_contra! bad
  have eq : B.pos (B.adjust x) = B.neg x := B.pos.right_inv hs.2
  have same := read_inj hx.1 hy.1
    ((hx.2.2 h.le).symm.trans (eq.symm.trans (hy.2.1 bad)))
  exact (not_le.mpr h) (same.symm ▸ bad)

lemma normal : ∀ᶠ z in 𝓝 c,
    0 < (fderiv ℝ B.adjust (z,0) (0,1)).2 := by
  have j : Continuous (fun z : ℝ => (z,(0:ℝ))) := continuous_id.prodMk continuous_const
  filter_upwards [eventually_eventually_nhds.mpr B.axis,
    j.continuousAt.eventually (eventually_eventually_nhds.mpr B.preserves)] with z hz sign
  obtain ⟨m,e⟩ := hz.self_of_nhds
  have t := B.adjust.map_source m
  rw [e] at t
  have path : Tendsto (fun s : ℝ => (z,-1*s)) (𝓝 0) (𝓝 (z,0)) := by
    simpa using (show Continuous (fun s : ℝ => (z,-1*s)) by fun_prop).continuousAt (x := 0)
      |>.tendsto
  apply Damping.normal_positive (G := ⇑B.adjust.symm) (show (-1:ℝ) ≠ 0 by norm_num)
    (B.nice m).diff (B.niceInv t).diff e
  · filter_upwards [hz] with y hy
    exact (congrArg B.adjust.symm hy.2.symm).trans (B.adjust.left_inv hy.1)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (path.eventually sign)] with s hs
    exact B.adjust.left_inv hs.1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (path.eventually sign)] with s hs hw
  exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    (hw.2 (show -1*s < 0 by rw [neg_one_mul]; exact neg_lt_zero.mpr hs)).le

end Pair

structure AxisGerm (c : ℝ) where
  adjust : OpenPartialHomeomorph Plane Plane
  nice : ∀ {x}, x ∈ adjust.source → Nice adjust x
  niceInv : ∀ {x}, x ∈ adjust.target → Nice adjust.symm x
  axis : ∀ᶠ z in 𝓝 c, (z,0) ∈ adjust.source ∧ adjust (z,0) = (z,0)
  normal : ∀ᶠ z in 𝓝 c, 0 < (fderiv ℝ adjust (z,0) (0,1)).2

def Pair.germ {c : ℝ} (B : Pair R c) : AxisGerm c :=
  ⟨B.adjust,B.nice,B.niceInv,B.axis,B.normal⟩

namespace AxisGerm
variable {c : ℝ} (B : AxisGerm c)
def factor (β : ℝ → ℝ) (a z : ℝ) := 1 - (1-a)*β z

def blend (β : ℝ → ℝ) (p : Damping.Space ℝ) : Plane :=
  (1 - factor β p.1 p.2.1) • p.2 + factor β p.1 p.2.1 • B.adjust p.2

lemma range_factor {β : ℝ → ℝ} (hb : ∀ z, β z ∈ Icc (0:ℝ) 1)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (z : ℝ) : factor β a z ∈ Icc (0:ℝ) 1 := by
  have u := sub_nonneg.mpr ha.2
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left (hb z).1 (by linarith [ha.1])).trans (hb z).2),
    sub_le_self _ (mul_nonneg u (hb z).1)⟩

lemma blend_regular : ∀ᶠ z in 𝓝 c, ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β →
    (∀ w, β w ∈ Icc (0:ℝ) 1) → ∀ a ∈ Icc (0:ℝ) 1, Damping.AtSeam (B.blend β) a z := by
  filter_upwards [B.normal,eventually_eventually_nhds.mpr B.axis] with z hp hz β db hb a ha
  have nice := B.nice hz.self_of_nhds.1
  apply Damping.of_interpolation (H := ⇑B.adjust) _ _ (range_factor hb ha z) nice.diff hp
  · exact Eventually.of_forall fun _ => rfl
  · have df : ContDiff ℝ ∞ (fun p : Damping.Space ℝ => factor β p.1 p.2.1) :=
      contDiff_const.sub ((contDiff_const.sub contDiff_fst).mul (db.comp
        (contDiff_fst.comp contDiff_snd)))
    obtain ⟨U,o,m,d⟩ := nice.comp (f := Prod.snd) (x := (a,z,(0:ℝ))) (Nice.of_global contDiff_snd)
    exact ⟨U,o,m,((contDiff_const.sub df).smul contDiff_snd).contDiffOn.add
      (df.contDiffOn.smul d)⟩
  filter_upwards [(continuous_snd.continuousAt (x := (a,z))).eventually hz] with p h
  unfold blend
  rw [h.2,← add_smul,sub_add_cancel,one_smul]

end AxisGerm

def Regular (f : Plane → Plane) (x : Plane) : Prop :=
  Nice f x ∧ Function.Injective (fderiv ℝ f x)

lemma regular_of_inverse {f g : Plane → Plane} {x : Plane} (d : Nice f x)
    (a : Nice g (f x)) (e : g ∘ f =ᶠ[𝓝 x] id) : Regular f x := by
  have eq := (a.diff.hasFDerivAt.comp x d.diff.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq e)
  exact ⟨d,fun u v h => (DFunLike.congr_fun eq u).symm.trans
    ((congrArg (fderiv ℝ g (f x)) h).trans (DFunLike.congr_fun eq v))⟩

lemma Regular.comp {f g : Plane → Plane} {x : Plane} (a : Regular g (f x))
    (b : Regular f x) : Regular (g ∘ f) x := by
  refine ⟨a.1.comp b.1,?_⟩
  rw [fderiv_comp x a.1.diff b.1.diff]
  exact a.2.comp b.2

lemma Regular.congr {f g : Plane → Plane} {x : Plane} (a : Regular f x)
    (e : g =ᶠ[𝓝 x] f) : Regular g x := by
  obtain ⟨⟨U,o,m,d⟩,inj⟩ := a
  obtain ⟨V,hv,ov,mv⟩ := mem_nhds_iff.mp e
  exact ⟨⟨U ∩ V,o.inter ov,⟨m,mv⟩,(d.mono inter_subset_left).congr
    (fun _ h => hv h.2)⟩,e.fderiv_eq (𝕜 := ℝ) ▸ inj⟩

lemma regular_id (x : Plane) : Regular id x :=
  regular_of_inverse (g := id) (Nice.of_global contDiff_id) (Nice.of_global contDiff_id)
    (Eventually.of_forall fun _ => rfl)

lemma Regular.chart {f : Plane → Plane} {x : Plane} (a : Regular f x) :
    ∃ e : OpenPartialHomeomorph Plane Plane, x ∈ e.source ∧ ⇑e = f ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨⟨U,o,m,d⟩,h⟩ := a
  exact Surgery.Radial.smoothInverse o d m h

open Metric
namespace AxisGerm
variable {c : ℝ} (B : AxisGerm c)

lemma inv_regular {x : Plane} (hx : x ∈ B.adjust.target) : Regular B.adjust.symm x := by
  refine regular_of_inverse (B.niceInv hx) (B.nice (B.adjust.map_target hx)) ?_
  filter_upwards [B.adjust.open_target.mem_nhds hx] with y hy
  exact B.adjust.right_inv hy

lemma safe : ∀ᶠ x : Plane in 𝓝 (c,0), x ∈ B.adjust.source ∧
    ∀ b ∈ Icc (0:ℝ) 1, (1-b) • x + b • B.adjust x ∈ B.adjust.target := by
  obtain ⟨m,e⟩ := B.axis.self_of_nhds
  have t := B.adjust.map_source m
  rw [e] at t
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (B.adjust.open_target.mem_nhds t)
  have n : ball (c,(0:ℝ)) r ∈ 𝓝 (B.adjust (c,0)) := by rw [e]; exact ball_mem_nhds _ hr
  filter_upwards [B.adjust.open_source.mem_nhds m,ball_mem_nhds _ hr,
    (B.nice m).diff.continuousAt.preimage_mem_nhds n] with p hp hu hv
  exact ⟨hp,fun b hb => sub (convex_ball _ _ hu hv (sub_nonneg.mpr hb.2) hb.1
    (sub_add_cancel 1 b))⟩

lemma damped {β : ℝ → ℝ}
    (hb : ∀ z, β z ∈ Icc (0:ℝ) 1) {K : Set ℝ} (hc : IsCompact K)
    (hk : ∀ z ∈ K, ∀ a ∈ Icc (0:ℝ) 1, Damping.AtSeam (B.blend β) a z)
    {r : ℝ} (hr : 0 < r) :
    ∃ g : Plane → Plane,
      (∀ z ∈ K, ∀ s : ℝ, |s| ≤ r → (z,s) ∈ B.adjust.source → Regular g (z,s)) ∧
      (∀ x, ∃ b ∈ Icc (0:ℝ) 1, g x = (1-b) • x + b • B.adjust x) ∧
      (∀ x, β x.1 = 0 ∨ r ≤ |x.2| → g x = B.adjust x) ∧
      ∀ᶠ x : Plane in 𝓝 (c,0), β x.1 = 1 → g x = x := by
  obtain ⟨ρ,χ,hρ,lt,d,bd,zero,one,reg⟩ :=
    Damping.common_weight hc (fun _ : Unit => B.blend β)
      (fun _ a ha z hz => hk z hz a ha) r hr
  let g := Damping.applyWeight (B.blend β) χ
  have eq (x : Plane) (h : β x.1 = 0 ∨ ρ ≤ |x.2|) : g x = B.adjust x := by
    rcases h with h|h
    · simp [g,Damping.applyWeight,blend,factor,h]
    simp [g,Damping.applyWeight,blend,factor,one _ h]
  refine ⟨g,?_,fun x => ⟨_,range_factor hb (bd x.2) x.1,rfl⟩,
    fun x h => eq x (h.imp_right (lt.le.trans ·)),?_⟩
  · intro z hz s _ hs
    by_cases h : |s| ≤ ρ
    · obtain ⟨n,e,m,w,a⟩ := reg () z hz s h
      change ⇑e = g at w
      apply regular_of_inverse n (g := ⇑e.symm)
      · change Nice e.symm (g (z,s))
        rw [← w]
        exact ⟨_,e.open_target,e.map_source m,a⟩
      filter_upwards [e.open_source.mem_nhds m] with x hx
      exact (congrArg e.symm (congrFun w x).symm).trans (e.left_inv hx)
    have base : Regular B.adjust (z,s) := by
      refine regular_of_inverse (B.nice hs) (B.niceInv (B.adjust.map_source hs)) ?_
      filter_upwards [B.adjust.open_source.mem_nhds hs] with x hx
      exact B.adjust.left_inv hx
    refine base.congr ?_
    filter_upwards [(continuous_snd.abs.continuousAt (x := (z,s))).eventually
      (lt_mem_nhds (not_le.mp h))] with x hx
    exact eq x (Or.inr (le_of_lt hx))
  filter_upwards [(continuous_snd.continuousAt (x := (c,(0:ℝ)))).eventually zero] with x hx h
  simp [g,Damping.applyWeight,blend,factor,h,hx]

lemma correction {U : Set Plane} (hu : U ∈ 𝓝 (c,0)) :
    ∃ (f : Plane → Plane) (K : Set Plane), IsCompact K ∧ K ⊆ U ∧
      (∀ x ∉ K, f x = x) ∧ (∀ x, Regular f x) ∧
      (∀ z, f (z,0) = (z,0)) ∧ f =ᶠ[𝓝 (c,0)] B.adjust.symm := by
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hu B.safe)
  obtain ⟨a,ha,hz⟩ := Metric.mem_nhds_iff.mp (B.blend_regular.and B.axis)
  obtain ⟨r,hr,rd⟩ := exists_between (lt_min hd ha)
  obtain ⟨dr,ar⟩ := lt_min_iff.mp rd
  let β : ContDiffBump c := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hb (z : ℝ) : β z ∈ Icc (0:ℝ) 1 := ⟨β.nonneg,β.le_one⟩
  have small {z : ℝ} (h : z ∈ closedBall c r) := hz (closedBall_subset_ball ar h)
  obtain ⟨g,reg,seg,eq,atC⟩ := B.damped hb (isCompact_closedBall c r)
    (fun z h => (small h).1 β β.contDiff hb) hr
  let p : Plane := (c,0)
  let f := fun x => if x ∈ ball p d then B.adjust.symm (g x) else x
  have outside (x : Plane) (h : x ∉ closedBall p r) : f x = x := by
    unfold f
    split
    · rename_i m
      have dist : r < max (dist x.1 c) |x.2| := by
        have t : r < dist x p := not_le.mp h
        simpa only [p,Prod.dist_eq,Real.dist_eq,sub_zero] using t
      rw [eq x ((lt_max_iff.mp dist).imp (fun e => β.zero_of_le_dist e.le) le_of_lt)]
      exact B.adjust.left_inv (sub m).2.1
    rfl
  refine ⟨f,closedBall p r,isCompact_closedBall _ _,fun _ h =>
    (sub (closedBall_subset_ball dr h)).1,outside,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ closedBall p r
    · have m : x ∈ ball p d := closedBall_subset_ball dr hx
      obtain ⟨b,hb',e⟩ := seg x
      have tar : g x ∈ B.adjust.target := e.symm ▸ (sub m).2.2 b hb'
      have h : dist x.1 c ≤ r ∧ |x.2| ≤ r := by
        simpa [p,Metric.mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq] using hx
      apply ((B.inv_regular tar).comp (reg x.1 h.1 x.2 h.2 (sub m).2.1)).congr
      filter_upwards [isOpen_ball.mem_nhds m] with y hy
      exact ite_eq_left hy
    apply (regular_id x).congr
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    exact outside y hy
  · intro z
    by_cases m : (z,(0:ℝ)) ∈ closedBall p r
    · have h : z ∈ closedBall c r := by
        have w := mem_closedBall.mp m
        rw [Prod.dist_eq] at w
        exact (max_le_iff.mp w).1
      obtain ⟨src,fix⟩ := (small h).2
      obtain ⟨b,_,e⟩ := seg (z,0)
      rw [fix,← add_smul,sub_add_cancel,one_smul] at e
      unfold f
      rw [ite_eq_left (closedBall_subset_ball dr m),e]
      exact (congrArg B.adjust.symm fix.symm).trans (B.adjust.left_inv src)
    exact outside _ m
  have one : ∀ᶠ x : Plane in 𝓝 p, β x.1 = 1 := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (closedBall_mem_nhds c β.rIn_pos)] with x hx
    exact β.one_of_mem_closedBall hx
  filter_upwards [one,atC,ball_mem_nhds p hd] with x hx g0 m
  unfold f
  rw [ite_eq_left m,g0 hx]

end AxisGerm

lemma far {K : Set Plane} (h : IsCompact K) : ∃ x : Plane, x ∉ K ∧ 0 < x.2 := by
  obtain ⟨r,b⟩ := h.isBounded.subset_ball 0
  let t := max r 0 + 1
  have ht : 0 < t := by unfold t; linarith [le_max_right r (0:ℝ)]
  refine ⟨(0,t),fun m => ?_,ht⟩
  have e := mem_ball.mp (b m)
  rw [dist_zero_right,Prod.norm_def,max_lt_iff] at e
  have a : ‖t‖ < r := e.2
  rw [Real.norm_eq_abs,abs_of_pos ht] at a
  unfold t at a
  linarith [le_max_left r (0:ℝ)]

lemma global_regular {f : Plane → Plane} {K : Set Plane} (hc : IsCompact K)
    (off : ∀ x ∉ K, f x = x) (reg : ∀ x, Regular f x) :
    ∃ e : Plane ≃ₜ Plane, ⇑e = f := by
  have loc : IsLocalHomeomorph f := by
    intro x
    obtain ⟨e,m,w,_⟩ := (reg x).chart
    exact ⟨e,m,w.symm⟩
  refine ⟨loc.toHomeomorphOfBijective (bijective_of_one_fiber loc
    (compact_change_closed (Homeomorph.refl _) loc.continuous hc off) ?_),rfl⟩
  obtain ⟨x,hx,_⟩ := far (hc.union (hc.image loc.continuous))
  refine ⟨x,fun y e => ?_⟩
  rw [off x (fun m => hx (Or.inl m))] at e
  exact (off y (fun m => hx (Or.inr ⟨y,m,e⟩))).symm.trans e

lemma positive {K : Set Plane} (hc : IsCompact K) (e : Plane ≃ₜ Plane)
    (off : ∀ x ∉ K, e x = x) (fix : ∀ z, e (z,0) = (z,0))
    {x : Plane} (h : 0 < x.2) : 0 < (e x).2 := by
  obtain ⟨y,hy,py⟩ := far hc
  have conn : IsPreconnected {p : Plane | 0 < p.2} :=
    (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0).isPreconnected
  by_contra! bad
  obtain ⟨z,hz,ez⟩ := conn.intermediate_value (a := x) (b := y) h py
    e.continuous.snd.continuousOn (show (0:ℝ) ∈ Icc (e x).2 (e y).2 from
      ⟨bad,by rw [off y hy]; exact py.le⟩)
  have w : z = ((e z).1,0) := e.injective
    ((show e z = ((e z).1,0) from Prod.ext rfl ez).trans (fix _).symm)
  exact (show 0 < z.2 from hz).ne (congrArg Prod.snd w).symm

def cut (e : Plane ≃ₜ Plane) (x : Plane) := if x.2 ≤ 0 then x else e x

lemma cut_cont (e : Plane ≃ₜ Plane) (fix : ∀ z, e (z,0) = (z,0)) :
    Continuous (cut e) := by
  apply continuous_if_le continuous_snd continuous_const continuous_id.continuousOn
    e.continuous.continuousOn
  rintro ⟨z,s⟩ (h : s = 0)
  subst s
  exact (fix _).symm

lemma cut_inv {K : Set Plane} (hc : IsCompact K) (e : Plane ≃ₜ Plane)
    (off : ∀ x ∉ K, e x = x) (fix : ∀ z, e (z,0) = (z,0)) :
    Function.LeftInverse (cut e.symm) (cut e) := by
  intro x
  by_cases h : x.2 ≤ 0
  · simp [cut,h]
  have n := positive hc e off fix (lt_of_not_ge h)
  simp [cut,h,not_le.mpr n]

def halfChange {K : Set Plane} (hc : IsCompact K) (e : Plane ≃ₜ Plane)
    (off : ∀ x ∉ K, e x = x) (fix : ∀ z, e (z,0) = (z,0)) : Plane ≃ₜ Plane :=
  let fix' := fun z => e.symm_apply_eq.mpr (fix z).symm
  { toFun := cut e
    invFun := cut e.symm
    left_inv := cut_inv hc e off fix
    right_inv := cut_inv hc e.symm (fun x hx => e.symm_apply_eq.mpr (off x hx).symm) fix'
    continuous_toFun := cut_cont e fix
    continuous_invFun := cut_cont e.symm fix' }

lemma nice_inverse (e : Plane ≃ₜ Plane) (h : ∀ x, Regular e x) (y : Plane) :
    Nice e.symm y := by
  obtain ⟨j,m,eq,d⟩ := (h (e.symm y)).chart
  have n := j.map_source m
  rw [eq,e.apply_symm_apply] at n
  refine ⟨j.target,j.open_target,n,d.congr ?_⟩
  intro x hx
  apply e.injective
  rw [e.apply_symm_apply,← eq]
  exact (j.right_inv hx).symm

structure Modification (P : Frame R) (c : ℝ) where
  e : Plane ≃ₜ Plane
  K : Set Plane
  hc : IsCompact K
  inside : ∀ x ∈ K, x.swap ∈ angle R.radius ∧ 0 < x.1 ∧
    ∀ p : angle R.radius, p.val = x.swap → p ∈ interior P.K ∧ p ∉ P.L
  off : ∀ x ∉ K, e x = x
  fix : ∀ z, e (z,0) = (z,0)
  smooth : ∀ x, Nice e x
  inv : ∀ y, Nice e.symm y
  across : ∃ g : Plane → Plane, Regular g (c,0) ∧
    ∀ᶠ x : Plane in 𝓝 (c,0), readPlane R (cut e x) = g x

lemma modify (P : Frame R) :
    ∃ c, Cut P c ∧ Nonempty (Modification P c) := by
  obtain ⟨c,hcut,⟨B⟩,room⟩ := pair_exists P
  let U : Set Plane := {x | x.swap ∈ angle R.radius ∧ 0 < x.1 ∧
    ∀ p : angle R.radius, p.val = x.swap → p ∈ interior P.K ∧ p ∉ P.L}
  have hu : U ∈ 𝓝 (c,0) := by
    filter_upwards [room,B.near,(continuous_fst.continuousAt (x := (c,(0:ℝ)))).eventually
      (lt_mem_nhds (R.pos.trans hcut.lo))] with x h m p
    exact ⟨m.1,p,h⟩
  obtain ⟨f,K,hk,sub,off,reg,fix,localEq⟩ := B.germ.correction hu
  obtain ⟨a,ea⟩ := global_regular hk off reg
  subst f
  let e := a.symm
  have oe : ∀ x ∉ K, e x = x := fun x h => a.symm_apply_eq.mpr (off x h).symm
  have fe : ∀ z, e (z,0) = (z,0) := fun z => a.symm_apply_eq.mpr (fix z).symm
  refine ⟨c,hcut,⟨⟨e,K,hk,fun _ m => sub m,oe,fe,nice_inverse a reg,
    fun y => (reg y).1,B.neg,?_,?_⟩⟩⟩
  · refine regular_of_inverse (Nice.of_global B.nd)
      (show Nice B.neg.symm (B.neg (c,0)) from
        ⟨_,B.neg.open_target,B.neg.map_source B.nsrc,B.ni⟩) ?_
    filter_upwards [B.neg.open_source.mem_nhds B.nsrc] with x hx
    exact B.neg.left_inv hx
  have n : ∀ᶠ x : Plane in 𝓝 (e (c,0)), x.swap ∈ angle R.radius ∧
      (0 ≤ x.2 → B.pos x = readPlane R x) ∧ (x.2 ≤ 0 → B.neg x = readPlane R x) := by
    rw [fe]
    exact B.near
  obtain ⟨m,w⟩ := B.axis.self_of_nhds
  have y : (⇑a) =ᶠ[𝓝 (B.adjust (c,0))] B.adjust.symm := by rw [w]; exact localEq
  filter_upwards [B.near,e.continuous.continuousAt.eventually n,
    (B.nice m).diff.continuousAt.eventually y,B.adjust.open_source.mem_nhds m]
      with x hx hy hz hs
  unfold cut
  split
  · exact (hx.2.2 ‹_›).symm
  rename_i h
  have eq : e x = B.adjust x := a.symm_apply_eq.mpr (hz.trans (B.adjust.left_inv hs)).symm
  exact (hy.2.1 (positive hk e oe fe (not_le.mp h)).le).symm.trans
    ((congrArg B.pos eq).trans (B.pos.right_inv hs.2))

namespace Modification
variable {P : Frame R} {c : ℝ} (M : Modification P c)

lemma stays {x : Plane} (h : x ∈ M.K) : M.e x ∈ M.K := by
  by_contra n
  exact n ((M.e.injective (M.off _ n)).symm ▸ h)

def turn : Plane ≃ₜ Plane :=
  (Homeomorph.prodComm ℝ ℝ).trans ((halfChange M.hc M.e M.off M.fix).trans
    (Homeomorph.prodComm ℝ ℝ))

lemma turn_eq (p : Plane) : M.turn p = (cut M.e p.swap).swap := rfl

lemma fixed (p : Plane) (h : p.swap ∉ M.K) : M.turn p = p := by
  simp [turn_eq,cut,M.off _ h]

lemma turn_mem (p : Plane) : p ∈ angle R.radius ↔ M.turn p ∈ angle R.radius := by
  by_cases m : p.swap ∈ M.K
  · have n : p ∈ angle R.radius := (M.inside _ m).1
    rw [M.turn_eq]
    unfold cut
    split
    · exact Iff.rfl
    exact iff_of_true n (M.inside _ (M.stays m)).1
  rw [M.fixed _ m]

def reparam : angle R.radius ≃ₜ angle R.radius := M.turn.subtype M.turn_mem

def corrected : angle R.radius ≃ₜ R.domain := M.reparam.trans R.change

lemma corrected_fixed (p : angle R.radius) (h : p.val.swap ∉ M.K) :
    M.corrected p = R.change p :=
  congrArg R.change (show M.reparam p = p from Subtype.ext (M.fixed _ h))

lemma fixed_outside (p : angle R.radius)
    (h : p ∉ interior P.K ∨ p ∈ P.L ∨ (R.change p).val.2 = 0) :
    M.corrected p = R.change p := by
  apply M.corrected_fixed
  intro m
  obtain ⟨_,pos,room⟩ := M.inside _ m
  obtain ⟨a,b⟩ := room p rfl
  rcases h with h|h|h
  · exact h a
  · exact b h
  exact (not_le.mpr pos) ((edge_iff R p).mp h).2

lemma right_eq (p : quadrant R.radius) : M.corrected (ir p) = R.change (ir p) := by
  apply congrArg R.change
  apply Subtype.ext
  change M.turn p.val = p.val
  rw [turn_eq,cut,ite_eq_left (show p.val.swap.2 ≤ 0 from p.property.2.1)]
  rfl

lemma right (p : quadrant R.radius) (m : ir p ∈ P.K) (h : ir p ∉ interior P.L) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (M.corrected ∘ ir) p := by
  rw [show M.corrected ∘ ir = R.change ∘ ir from funext M.right_eq]
  exact P.right p m h

lemma on_pos (p : leftHalf R.radius) :
    (M.reparam (il p)).val = (M.e p.val.swap).swap := by
  change M.turn p.val = _
  rw [turn_eq,cut]
  split
  · rename_i h
    have u : p.val.swap = (p.val.2,0) := Prod.ext rfl (le_antisymm h p.property.2)
    rw [u,M.fix]
  rfl

def onLeft (p : leftHalf R.radius) : leftHalf R.radius :=
  ⟨(M.reparam (il p)).val,(M.reparam (il p)).property.1,by
    rw [M.on_pos]
    rcases p.property.2.eq_or_lt with a|a
    · have u : p.val.swap = (p.val.2,0) := Prod.ext rfl a.symm
      rw [u,M.fix]
      exact le_rfl
    exact (positive M.hc M.e M.off M.fix (x := p.val.swap) a).le⟩

lemma onLeft_plot (p : leftHalf R.radius) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) M.onLeft p := by
  intro n s f x _
  let w := Prod.swap ∘ Subtype.val ∘ f
  have eq : Subtype.val ∘ M.onLeft ∘ f = Prod.swap ∘ M.e ∘ w :=
    funext fun y => M.on_pos (f y)
  have turn : ambient Subtype.val s (M.onLeft ∘ f) x ↔ ambient id s (M.e ∘ w) x := by
    constructor
    · intro h
      have u := swap_test (f := Subtype.val ∘ M.onLeft ∘ f) h
      rw [eq] at u
      exact u
    intro h
    have u := swap_test (f := M.e ∘ w) h
    rw [← eq] at u
    exact u
  refine Iff.trans ?_ turn.symm
  constructor
  · intro h
    obtain ⟨U,o,m,d⟩ := M.smooth (w x)
    exact Surgery.Radial.ambient_comp (swap_test (f := Subtype.val ∘ f) h) o m d
  intro h
  obtain ⟨U,o,m,d⟩ := M.inv (M.e (w x))
  have a : ambient id s (M.e.symm ∘ M.e ∘ w) x :=
    Surgery.Radial.ambient_comp h o m d
  rw [show M.e.symm ∘ M.e ∘ w = w from funext fun _ => M.e.symm_apply_apply _] at a
  exact swap_test a

lemma left (p : leftHalf R.radius) (m : il p ∈ P.K) (h : il p ∉ interior P.L) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (M.corrected ∘ il) p := by
  have hr : il (M.onLeft p) ∈ P.K ∧ il (M.onLeft p) ∉ interior P.L := by
    by_cases t : p.val.swap ∈ M.K
    · obtain ⟨a,b⟩ := (M.inside _ (M.stays t)).2.2 (il (M.onLeft p)) (M.on_pos p)
      exact ⟨interior_subset a,fun n => b (interior_subset n)⟩
    rw [show il (M.onLeft p) = il p from Subtype.ext (M.fixed _ t)]
    exact ⟨m,h⟩
  intro n s f x hx
  exact (M.onLeft_plot p n s f x hx).trans
    (P.left _ hr.1 hr.2 n s (M.onLeft ∘ f) x (congrArg M.onLeft hx))

lemma across_eq :
    ∃ g : Plane → Plane, Regular g (c,0) ∧
      ∀ᶠ x : Plane in 𝓝 (c,0), ∀ p : angle R.radius, p.val = x.swap →
        (M.corrected p).val = g x := by
  obtain ⟨g,h,a⟩ := M.across
  refine ⟨g,h,?_⟩
  filter_upwards [a] with x hx p hp
  have e : (M.reparam p).val = (cut M.e x).swap := by
    change M.turn p.val = _
    rw [hp,turn_eq,Prod.swap_swap]
  have m : (cut M.e x).swap ∈ angle R.radius := e ▸ (M.reparam p).property
  rw [← hx,readPlane,dite_eq_left m]
  exact congrArg (Subtype.val ∘ R.change) (Subtype.ext e)

end Modification

lemma full_of_side {D B U : Set Plane} (e : D ≃ₜ U) (j : B → D)
    (val : ∀ y, (j y).val = y.val) (p : D) (m : ∀ᶠ q in 𝓝 p, q.val ∈ B)
    (h : ∀ y, j y = p →
      matchesAt (ambient Subtype.val) (ambient Subtype.val) (e ∘ j) y) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) e p := by
  apply testsContinuous.matches _ e.isEmbedding
  intro n s f x hx hc
  subst p
  let y : B := ⟨(f x).val,m.self_of_nhds⟩
  let g : s → B := fun a => if t : (f a).val ∈ B then ⟨(f a).val,t⟩ else y
  have eq : j ∘ g =ᶠ[𝓝 x] f := by
    filter_upwards [hc.eventually m] with a ha
    apply Subtype.ext
    rw [Function.comp_apply,val]
    simp [g,ha]
  refine (ambient_congr eq).symm.trans (Iff.trans ?_
    (ambient_congr (eq.fun_comp e)))
  have r := h (g x) eq.eq_of_nhds n s g x rfl
  have k : Subtype.val ∘ (j ∘ g) = Subtype.val ∘ g := funext fun _ => val _
  unfold ambient at r ⊢
  rw [k]
  exact r

lemma Regular.eventually {g : Plane → Plane} {x : Plane} (h : Regular g x) :
    ∀ᶠ y in 𝓝 x, Regular g y := by
  obtain ⟨e,m,w,d⟩ := h.chart
  subst g
  filter_upwards [e.open_source.mem_nhds m,h.1.near] with y hy hd
  apply regular_of_inverse hd (show Nice e.symm (e y) from
    ⟨_,e.open_target,e.map_source hy,d⟩)
  filter_upwards [e.open_source.mem_nhds hy] with z hz
  exact e.left_inv hz

lemma Regular.test {g : Plane → Plane} {n : ℕ} {s : Set (Euclidean n)}
    {f : s → Plane} {x : s} (h : Regular g (f x)) (c : ContinuousAt f x) :
    ambient id s f x ↔ ambient id s (g ∘ f) x := by
  obtain ⟨e,m,w,d⟩ := h.chart
  subst g
  constructor
  · intro a
    obtain ⟨U,o,u,b⟩ := h.1
    exact Surgery.Radial.ambient_comp a o u b
  intro a
  obtain ⟨U,o,u,b,hb,eq⟩ := Surgery.Radial.ambient_comp a e.open_target (e.map_source m) d
  refine ⟨U,o,u,b,hb,eq.trans ?_⟩
  filter_upwards [c.preimage_mem_nhds (e.open_source.mem_nhds m)] with y hy
  exact e.left_inv hy

namespace Modification
variable {P : Frame R} {c : ℝ} (M : Modification P c)

lemma across_test : ∀ᶠ x : Plane in 𝓝 (c,0), ∀ p : angle R.radius, p.val = x.swap →
    matchesAt (ambient Subtype.val) (ambient Subtype.val) M.corrected p := by
  obtain ⟨g,reg,eq⟩ := M.across_eq
  filter_upwards [reg.eventually,eventually_eventually_nhds.mpr eq] with x r h p hp
  apply testsContinuous.matches _ M.corrected.isEmbedding
  intro n s f y hy cf
  let w : s → Plane := Prod.swap ∘ Subtype.val ∘ f
  have cw : ContinuousAt w y :=
    (continuous_subtype_val.continuousAt.comp cf).snd.prodMk
      (continuous_subtype_val.continuousAt.comp cf).fst
  have wx : w y = x := by simp [w,hy,hp]
  rw [← wx] at h r
  have q : g ∘ w =ᶠ[𝓝 y] Subtype.val ∘ M.corrected ∘ f := by
    filter_upwards [cw.eventually h] with t ht
    exact (ht (f t) rfl).symm
  have sw : ambient Subtype.val s f y ↔ ambient id s w y :=
    ⟨fun a => swap_test (f := Subtype.val ∘ f) a,fun a => swap_test a⟩
  refine sw.trans ((r.test cw).trans ?_)
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => q.congr_right

lemma off_axis (p : angle R.radius) (m : p ∈ P.K) (h : p ∉ interior P.L)
    (ne : ¬ (p.val.1 = 0 ∧ 0 ≤ p.val.2)) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) M.corrected p := by
  have ca : Continuous (fun q : angle R.radius => q.val.1) := continuous_subtype_val.fst
  have cb : Continuous (fun q : angle R.radius => q.val.2) := continuous_subtype_val.snd
  by_cases hp : p.val.2 < 0
  · apply full_of_side M.corrected il (fun _ => rfl) p
    · filter_upwards [cb.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      exact ⟨q.property.1,q.property.2.resolve_right (not_le.mpr hq)⟩
    exact fun y e => M.left y (e.symm ▸ m) (e.symm ▸ h)
  rcases lt_or_gt_of_ne (show p.val.1 ≠ 0 from fun e => ne ⟨e,not_lt.mp hp⟩) with l|l
  · apply full_of_side M.corrected ir (fun _ => rfl) p
    · filter_upwards [ca.continuousAt.eventually (gt_mem_nhds l)] with q hq
      exact ⟨q.property.1,le_of_lt hq,q.property.2.resolve_left (not_le.mpr hq)⟩
    exact fun y e => M.right y (e.symm ▸ m) (e.symm ▸ h)
  apply full_of_side M.corrected il (fun _ => rfl) p
  · filter_upwards [ca.continuousAt.eventually (lt_mem_nhds l)] with q hq
    exact ⟨q.property.1,le_of_lt hq⟩
  exact fun y e => M.left y (e.symm ▸ m) (e.symm ▸ h)

end Modification

def region (P : Frame R) (c : ℝ) : Set (angle R.radius) :=
  interior P.K ∩ {x | x.val.2 < c}

lemma region_open (P : Frame R) (c : ℝ) : IsOpen (region P c) :=
  isOpen_interior.inter (isOpen_lt continuous_subtype_val.snd continuous_const)

variable {P : Frame R} {c : ℝ}

lemma Cut.contains (b : Cut P c) : P.L ⊆ region P c :=
  fun p hp => ⟨P.nested hp,b.below p hp⟩

lemma Modification.compact_exception (M : Modification P c) (b : Cut P c) :
    ∃ S : Set (angle R.radius), IsCompact S ∧ P.L ⊆ S ∧ S ⊆ region P c ∧
      ∀ x ∈ region P c, x ∉ S →
        matchesAt (ambient Subtype.val) (ambient Subtype.val) M.corrected x := by
  obtain ⟨U,hu,o,m⟩ := _root_.mem_nhds_iff.mp M.across_test
  let V := (fun p : angle R.radius => p.val.swap) ⁻¹' U
  have v : IsOpen V := o.preimage (continuous_subtype_val.snd.prodMk continuous_subtype_val.fst)
  let A := {p : angle R.radius | p.val.1 = 0 ∧ 0 ≤ p.val.2 ∧ p.val.2 ≤ c}
  have cl : IsClosed A :=
    (isClosed_eq continuous_subtype_val.fst continuous_const).inter
      (isClosed_Icc.preimage continuous_subtype_val.snd)
  have co : IsCompact P.L :=
    P.compact.of_isClosed_subset P.closed (P.nested.trans interior_subset)
  refine ⟨P.L ∪ (P.K ∩ A ∩ Vᶜ),co.union ((P.compact.inter_right cl).inter_right
    v.isClosed_compl),subset_union_left,union_subset b.contains ?_,?_⟩
  · rintro p ⟨⟨_,e,l,r⟩,n⟩
    refine ⟨b.axis p e l r,r.lt_of_ne ?_⟩
    intro eq
    apply n
    change p.val.swap ∈ U
    rw [show p.val.swap = (c,0) from Prod.ext eq e]
    exact m
  intro x h n
  by_cases a : x ∈ V
  · exact hu a x rfl
  exact M.off_axis x (interior_subset h.1) (fun u => n (Or.inl (interior_subset u)))
    (fun u => n (Or.inr ⟨⟨interior_subset h.1,u.1,u.2,le_of_lt h.2⟩,a⟩))

/-- A smooth replacement on the ordinary surface region only. A compact
subset can be chosen freely inside the region, with equality to the given
map off that subset. -/
structure Filling (P : Frame R) (c : ℝ) (base : angle R.radius ≃ₜ R.domain) where
  Q : Set (angle R.radius)
  compact : IsCompact Q
  inside : Q ⊆ region P c
  map : angle R.radius → R.domain
  localMap : IsLocalHomeomorphOn map (region P c)
  off : ∀ p ∉ Q, map p = base p
  edge : ∀ p, p.val.1 ≤ 0 → p.val.2 ≤ 0 → map p = base p
  regular : ∀ p ∈ region P c, p.val ≠ 0 → testsContinuous map p
  vertex : ∃ t W, VertexModel R t W ∧
    ∀ (p : angle t) (u : angle R.radius), u.val = p.val → map u = W p

lemma Filling.side {base : angle R.radius ≃ₜ R.domain} (F : Filling P c base)
    (b : Cut P c) (emb : IsEmbedding F.map) {D : Set Plane} (j : D → angle R.radius)
    (val : ∀ p, (j p).val = p.val)
    (h : ∀ p, j p ∈ P.K → j p ∉ interior P.L →
      matchesAt (ambient Subtype.val) (ambient Subtype.val) (base ∘ j) p)
    (p : D) (m : j p ∈ P.K) (ne : p.val ≠ 0) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) (F.map ∘ j) p := by
  by_cases a : j p ∈ region P c
  · have n : (j p).val ≠ 0 := (val p).symm ▸ ne
    intro d s f x hx
    refine Iff.trans ?_ ((F.regular _ a n).matches emb d s (j ∘ f) x (congrArg j hx))
    have e : Subtype.val ∘ (j ∘ f) = Subtype.val ∘ f := funext fun _ => val _
    simp only [ambient]
    rw [e]
  have hj : IsEmbedding j := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    (show IsEmbedding (Subtype.val ∘ j) by
      rw [show Subtype.val ∘ j = Subtype.val from funext val]
      exact IsEmbedding.subtypeVal)
  have q : j p ∉ F.Q := fun u => a (F.inside u)
  have w : testsContinuous (base ∘ j) p :=
    fun d s f x hx _ => h p m (fun u => a (b.contains (interior_subset u))) d s f x hx
  apply testsContinuous.matches _ (emb.comp hj)
  apply w.congr
  filter_upwards [hj.continuous.continuousAt.preimage_mem_nhds
    (F.compact.isClosed.isOpen_compl.mem_nhds q)] with y hy
  exact (F.off _ hy).symm

lemma finish (C : AttachmentCharts T) (E : T.Enlargement) (i : Fin m)
    {P : Frame (C.rimChart i)} (adm : AdmissibleSupport C E i P.K)
    (b : Cut P c) (M : Modification P c) (F : Filling P c M.corrected) :
    NormalizedPlane C E i := by
  have loc : IsLocalHomeomorph F.map := by
    intro p
    by_cases h : p ∈ region P c
    · exact F.localMap p h
    exact local_congr F.compact.isClosed.isOpen_compl
      M.corrected.isLocalHomeomorph.isLocalHomeomorphOn
      (fun {x} hx => F.off x hx) p (fun m => h (F.inside m))
  have off : ∀ p ∉ P.K, F.map p = (C.rimChart i).change p := by
    intro p h
    exact (F.off p (fun u => h (interior_subset (F.inside u).1))).trans
      (M.fixed_outside p (Or.inl (fun u => h (interior_subset u))))
  have bij := plane_bijective (C.rimChart i) P.compact loc off
  have emb := (loc.isOpenEmbedding_of_injective bij.1).isEmbedding
  refine ⟨P.K,loc.toHomeomorphOfBijective bij,adm,off,?_,
    F.side b emb il (fun _ => rfl) M.left,F.side b emb ir (fun _ => rfl) M.right,F.vertex⟩
  intro p h
  obtain ⟨l,r⟩ := (edge_iff (C.rimChart i) p).mp h
  exact (F.edge p l r).trans (M.fixed_outside p (Or.inr (Or.inr h)))

end PlaneSeam

open PlaneSeam
/-- Reduction to relative smoothing on a surface with boundary. The
comparison is already two-way smooth across the whole complement of S
in the open region, including the joining line there. -/
theorem reduce_to_surface (hk : 0 < k) (hq : 0 < q)
    (smooth : ∀ (P : Frame (C.rimChart j)) (c : ℝ), Cut P c →
      ∀ (base : angle (C.rimChart j).radius ≃ₜ (C.rimChart j).domain)
        (S : Set (angle (C.rimChart j).radius)),
        IsCompact S → P.L ⊆ S → S ⊆ PlaneSeam.region P c →
        (∀ p, p ∈ P.L ∨ ((C.rimChart j).change p).val.2 = 0 →
          base p = (C.rimChart j).change p) →
        (∀ p ∈ PlaneSeam.region P c, p ∉ S →
          matchesAt (ambient Subtype.val) (ambient Subtype.val) base p) →
        Nonempty (Filling P c base)) : NormalizedPlane C E j := by
  obtain ⟨P,adm⟩ := frame_exists C E j hk hq
  obtain ⟨c,b,⟨M⟩⟩ := modify P
  obtain ⟨S,co,sub,inc,reg⟩ := M.compact_exception b
  obtain ⟨F⟩ := smooth P c b M.corrected S co sub inc
    (fun p h => M.fixed_outside p (Or.inr h)) reg
  exact PlaneSeam.finish C E j adm b M F

namespace RayCoordinates
open RimPlane
omit [T2Space X]

/-- Continue a smooth increasing coordinate from a compact ray segment
with strictly positive derivative everywhere. -/
lemma global_axis {f : ℝ → ℝ} (df : ContDiff ℝ ∞ f) (z : f 0 = 0)
    {r : ℝ} (hr : 0 < r) (pos : ∀ x ∈ Icc (-r) 0, 0 < deriv f x) :
    ∃ a : Axis, a.j.source = univ ∧ (∀ t, 0 < deriv a.j t) ∧ EqOn a.j f (Icc (-r) 0) := by
  have dd := (contDiff_infty_iff_deriv.mp df).2
  obtain ⟨u,hu,minu⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (neg_nonpos.mpr hr.le)) dd.continuous.continuousOn
  let m := deriv f u
  have hm : 0 < m := pos u hu
  let a (x : ℝ) := Real.smoothTransition (deriv f x / m)
  let g (x : ℝ) := (1 - a x)*m + a x * deriv f x
  have da : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (dd.div_const _)
  have dg : ContDiff ℝ ∞ g :=
    ((contDiff_const.sub da).mul contDiff_const).add (da.mul dd)
  have eq : EqOn g (deriv f) (Icc (-r) 0) := by
    intro t ht
    have h : 1 ≤ deriv f t / m := (one_le_div hm).mpr (minu ht)
    simp [g,a,Real.smoothTransition.one_of_one_le h]
  have gp (t : ℝ) : 0 < g t := by
    by_cases h : deriv f t ≤ 0
    · simpa [g,a,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hm.le)]
        using hm
    rcases (show 0 ≤ a t from Real.smoothTransition.nonneg _).eq_or_lt with e|p
    · simpa [g,← e] using hm
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) hm.le)
      (mul_pos p (not_le.mp h))
  let w (t : ℝ) := ∫ x in (0:ℝ)..t, g x
  have dw (t : ℝ) : HasDerivAt w (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (dg.continuous.intervalIntegrable _ _)
      (dg.continuous.stronglyMeasurableAtFilter _ _) dg.continuous.continuousAt
  have d : ContDiff ℝ ∞ w := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (dw t).differentiableAt,by rw [show deriv w = g from funext fun t => (dw t).deriv]; exact dg⟩
  have pw (t : ℝ) : 0 < deriv w t := by rw [(dw t).deriv]; exact gp _
  have mono := strictMono_of_deriv_pos pw
  have localW : IsLocalHomeomorph w := by
    intro t
    have dh := ((d.hasStrictDerivAt (x := t) (by simp)).hasStrictFDerivAt_equiv
      (pw t).ne').hasFDerivAt
    have inj : Function.Injective (fderiv ℝ w t) := by
      rw [dh.fderiv]
      exact ContinuousLinearEquiv.injective _
    obtain ⟨e,m,h,_⟩ := Surgery.Radial.smoothInverse isOpen_univ d.contDiffOn (mem_univ _) inj
    exact ⟨e,m,h.symm⟩
  let j := (localW.isOpenEmbedding_of_injective mono.injective).toOpenPartialHomeomorph w
  have inv : ContDiffOn ℝ ∞ j.symm j.target := fun y hy =>
    (j.contDiffAt_symm_deriv (gp (j.symm y)).ne' hy (dw _) d.contDiffAt).contDiffWithinAt
  have wz : w 0 = 0 := by simp [w]
  have sign : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ w t ↔ 0 ≤ t := Eventually.of_forall fun t => by
    simpa [wz] using mono.le_iff_le (a := 0) (b := t)
  refine ⟨⟨j,wz,mem_univ _,d,inv,pw 0,sign⟩,rfl,pw,?_⟩
  intro t ht
  have sub : uIcc 0 t ⊆ Icc (-r) 0 := by
    rw [uIcc_of_ge ht.2]
    exact Icc_subset_Icc ht.1 le_rfl
  change (∫ x in (0:ℝ)..t, g x) = f t
  rw [intervalIntegral.integral_congr (eq.mono sub),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f)
      (fun x _ => (df.differentiable (by simp) x).hasDerivAt)
      (dd.continuous.intervalIntegrable _ _),z,sub_zero]

structure System (R : T.RimChart H i) (r : ℝ) where
  a : Axis
  b : Axis
  sa : a.j.source = univ
  sb : b.j.source = univ
  pa : ∀ t, 0 < deriv a.j t
  pb : ∀ t, 0 < deriv b.j t
  ea : ∀ t ∈ Icc (-r) 0, a.j t = coord R t
  eb : ∀ t ∈ Icc (-r) 0, b.j t = -coord R (-t)

lemma system_exists (z : Rim k q) {r : ℝ} (hr : 0 < r) (lt : r < R.radius) :
    Nonempty (System R r) := by
  have pr := R.pos.trans R.small
  obtain ⟨f,df,ef,pf⟩ := coord_extension R z (-r) 0 (neg_lt_zero.mpr hr)
    (neg_lt_neg lt) pr (Or.inl le_rfl)
  obtain ⟨g,dg,eg,pg⟩ := coord_extension R z 0 r hr (neg_lt_zero.mpr pr) lt (Or.inr le_rfl)
  obtain ⟨a,sa,pa,ea⟩ := global_axis df
    ((ef (right_mem_Icc.mpr (neg_nonpos.mpr hr.le))).trans (coord_zero R z)) hr pf
  have zz : -g (-0) = 0 := by rw [neg_zero,eg (left_mem_Icc.mpr hr.le),coord_zero R z,neg_zero]
  obtain ⟨b,sb,pb,eb⟩ := global_axis (f := fun t => -g (-t)) (by fun_prop) zz hr (by
    intro t ht
    have d := (dg.differentiable (by simp) (-t)).hasDerivAt.neg.comp t (hasDerivAt_id' t).neg
    rw [show deriv (fun t => -g (-t)) t = _ from d.deriv]
    simpa using pg (-t) ⟨neg_nonneg.mpr ht.2,neg_le.mp ht.1⟩)
  exact ⟨⟨a,b,sa,sb,pa,pb,fun _ h => (ea h).trans (ef h),
    fun _ h => (eb h).trans (congrArg Neg.neg (eg ⟨neg_nonneg.mpr h.2,neg_le.mp h.1⟩))⟩⟩

namespace System
variable {r : ℝ} (Y : System R r)

def axes := Y.a.plane Y.b
lemma src (p : Plane) : p ∈ Y.axes.source := by
  change p.1 ∈ Y.a.j.source ∧ p.2 ∈ Y.b.j.source
  rw [Y.sa,Y.sb]
  exact ⟨trivial,trivial⟩

lemma signs (p : Plane) :
    (0 ≤ (Y.axes p).1 ↔ 0 ≤ p.1) ∧ (0 ≤ (Y.axes p).2 ↔ 0 ≤ p.2) := by
  have a := (strictMono_of_deriv_pos Y.pa).le_iff_le (a := 0) (b := p.1)
  have b := (strictMono_of_deriv_pos Y.pb).le_iff_le (a := 0) (b := p.2)
  rw [Y.a.zero] at a
  rw [Y.b.zero] at b
  exact ⟨a,b⟩

def openSet := restore ⁻¹' (Y.axes '' square R.radius)
def domain := Y.openSet ∩ {p : Plane | 0 ≤ p.2}

lemma open_set : IsOpen Y.openSet :=
  (Y.axes.isOpen_image_of_subset_source
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)) (fun p _ => Y.src p)).preimage restore_cont

def chart : angle R.radius ≃ₜ Y.domain where
  toFun p := ⟨flatten (Y.axes p.val),⟨p.val,p.property.1,(restore_flatten _).symm⟩,
    (depth_iff _).mpr ((or_congr (Y.signs _).1 (Y.signs _).2).mpr p.property.2)⟩
  invFun p := ⟨Y.axes.symm (restore p.val),by
    obtain ⟨x,hx,e⟩ := (show restore p.val ∈ Y.axes '' square R.radius from p.property.1)
    rw [← e,Y.axes.left_inv (Y.src _)]
    have h : 0 ≤ (flatten (Y.axes x)).2 := by
      rw [e,flatten_restore _ p.property.2]
      exact p.property.2
    exact ⟨hx,(or_congr (Y.signs _).1 (Y.signs _).2).mp ((depth_iff _).mp h)⟩⟩
  left_inv p := Subtype.ext (by
    change Y.axes.symm (restore (flatten (Y.axes p.val))) = p.val
    rw [restore_flatten,Y.axes.left_inv (Y.src _)])
  right_inv p := Subtype.ext (by
    change flatten (Y.axes (Y.axes.symm (restore p.val))) = p.val
    obtain ⟨x,hx,e⟩ := (show restore p.val ∈ Y.axes '' square R.radius from p.property.1)
    have m : restore p.val ∈ Y.axes.target := e ▸ Y.axes.map_source (Y.src x)
    rw [Y.axes.right_inv m,flatten_restore _ p.property.2])
  continuous_toFun := (flatten_cont.comp
    ((Y.a.smooth_plane Y.b).continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := by
    have g : Continuous (fun x : Y.domain => restore x.val) :=
      restore_cont.comp continuous_subtype_val
    apply Continuous.subtype_mk
    apply Y.axes.continuousOn_invFun.comp_continuous g
    intro p
    obtain ⟨x,_,e⟩ := (show restore p.val ∈ Y.axes '' square R.radius from p.property.1)
    exact e ▸ Y.axes.map_source (Y.src x)

lemma zero (x : angle R.radius) : (Y.chart x).val = 0 ↔ x.val = 0 := by
  have z : flatten (Y.axes 0) = 0 := by
    rw [show Y.axes 0 = 0 from Y.a.plane_zero Y.b]
    simp [flatten]
  change flatten (Y.axes x.val) = 0 ↔ _
  exact ⟨fun h => Y.axes.injOn (Y.src _) (Y.src _)
    (Function.LeftInverse.injective restore_flatten (h.trans z.symm)),fun h => h.symm ▸ z⟩

lemma plots (p : angle R.radius) (h : p.val ≠ 0) :
    matchesAt (ambient Subtype.val) (ambient Subtype.val) Y.chart p := by
  intro n s f x hx
  subst p
  have ne : Y.axes (f x).val ≠ 0 := fun e =>
    h (Y.axes.injOn (Y.src _) (Y.src _) (e.trans (Y.a.plane_zero Y.b).symm))
  exact (Y.a.plane_test Y.b (Subtype.val ∘ f) x (fun _ => Y.src _)).trans
    (good_flatten x _ ne)

lemma edge (x : angle R.radius) :
    (Y.chart x).val.2 = 0 ↔ x.val.1 ≤ 0 ∧ x.val.2 ≤ 0 := by
  have a := (strictMono_of_deriv_pos Y.pa).le_iff_le (a := x.val.1) (b := 0)
  have b := (strictMono_of_deriv_pos Y.pb).le_iff_le (a := x.val.2) (b := 0)
  rw [Y.a.zero] at a
  rw [Y.b.zero] at b
  have h := (depth_iff (Y.axes x.val)).mpr
    ((or_congr (Y.signs _).1 (Y.signs _).2).mpr x.property.2)
  change (flatten (Y.axes x.val)).2 = 0 ↔ _
  rw [← a,← b]
  change _ ↔ (Y.axes x.val).1 ≤ 0 ∧ (Y.axes x.val).2 ≤ 0
  generalize Y.axes x.val = u at *
  change u.1 + u.2 + Real.sqrt (u.1^2+u.2^2) = 0 ↔ _
  have n := Real.sqrt_nonneg (u.1^2 + u.2^2)
  have sq := Real.sq_sqrt (show 0 ≤ u.1^2+u.2^2 by positivity)
  constructor
  · intro e
    constructor <;> by_contra! bad <;> nlinarith [sq_nonneg u.1,sq_nonneg u.2]
  rintro ⟨l,t⟩
  change 0 ≤ u.1 + u.2 + Real.sqrt (u.1^2+u.2^2) at h
  nlinarith [mul_nonneg_of_nonpos_of_nonpos l t]

lemma boundary (x : angle R.radius) (hx : ‖x.val‖ ≤ r)
    (a : x.val.1 ≤ 0) (b : x.val.2 ≤ 0) :
    (Y.chart x).val = (R.change x).val := by
  have ab := (Y.edge x).mpr ⟨a,b⟩
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hx
  apply Prod.ext _ (ab.trans (Original.edge R x a b).symm)
  change Y.a.j x.val.1 - Y.b.j x.val.2 = _
  rcases x.property.2 with h|h
  · have z := le_antisymm a h
    have m : |-x.val.2| < R.radius := by rw [abs_neg]; exact x.property.1.2
    have e : x = ray R (-x.val.2) m := Subtype.ext (by
      simp only [ray,min_eq_right (neg_nonneg.mpr b),neg_neg,min_eq_left b]
      exact Prod.ext z rfl)
    have w := (congrArg (fun y => (R.change y).val) e).trans (ray_eq R _ _)
    rw [w,z,Y.a.zero,Y.eb _ ⟨(abs_le.mp hx.2).1,b⟩,zero_sub,neg_neg]
  have z := le_antisymm b h
  have e : x = ray R x.val.1 x.property.1.1 := Subtype.ext (by
    simp only [ray,min_eq_left a,min_eq_right (neg_nonneg.mpr a)]
    exact Prod.ext rfl z)
  have w := (congrArg (fun y => (R.change y).val) e).trans (ray_eq R _ _)
  rw [w,z,Y.b.zero,Y.ea _ ⟨(abs_le.mp hx.1).1,a⟩,sub_zero]

lemma vertex_of_germ (p : angle R.radius) (hp : p.val = 0) (hr : 0 < r)
    (J : angle R.radius ≃ₜ R.domain)
    (eq : ∀ᶠ x in 𝓝 p, (J x).val = (Y.chart x).val) :
    ∃ t W, VertexModel R t W ∧
      ∀ (x : angle t) (u : angle R.radius), u.val = x.val → J u = W x := by
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp eq
  obtain ⟨t,ht,lt⟩ := exists_between (lt_min pos (lt_min R.pos hr))
  obtain ⟨td,ts,tr⟩ := (lt_min_iff.mp lt).imp_right lt_min_iff.mp
  let inc : angle t ⊆ angle R.radius := fun _ h =>
    ⟨(norm_square _ _).mpr (((norm_square _ _).mp h.1).trans (ts.trans R.small)),h.2⟩
  let W := J ∘ inclusion inc
  have w (x : angle t) : (W x).val = flatten (Y.axes x.val) := by
    apply sub (a := inclusion inc x)
    rw [Metric.mem_ball,Subtype.dist_eq,hp,dist_zero_right]
    exact ((norm_square _ _).mp x.property.1).trans td
  have op := vertex_open R Y.a Y.b (r := t) (fun u _ => Y.src u)
    (fun u _ => or_congr (Y.signs u).1 (Y.signs u).2) W w
  refine ⟨t,W,⟨ht,ts,op,?_,?_,Y.a.j,Y.b.j,Y.a.smooth,Y.b.smooth,Y.a.zero,Y.b.zero,
    fun s _ => ⟨Y.pa s,Y.pb s⟩,w⟩,fun x u h => congrArg J (Subtype.ext h)⟩
  · intro x l a u e
    apply Subtype.ext
    rw [w,← e]
    exact Y.boundary u (by rw [e]; exact (((norm_square _ _).mp x.property.1).trans tr).le)
      (e.symm ▸ l) (e.symm ▸ a)
  intro x h n s f y hy
  subst x
  have ne : Y.axes (f y).val ≠ 0 := fun e =>
    h (Y.axes.injOn (Y.src _) (Y.src _) (e.trans (Y.a.plane_zero Y.b).symm))
  have e : Subtype.val ∘ W ∘ f = flatten ∘ Y.axes ∘ Subtype.val ∘ f :=
    funext fun _ => w _
  refine ((Y.a.plane_test Y.b (Subtype.val ∘ f) y (fun _ => Y.src _)).trans
    (good_flatten y _ ne)).trans ?_
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ =>
      (Filter.EventuallyEq.of_eq e.symm).congr_right

end System

/-- A relative smoothing question entirely in the closed upper half-plane.
Only the open set U is to be smoothed. On its straight boundary the
given homeomorphism is already the identity. -/
def RelativeSmoothing : Prop :=
  ∀ (D B : Set Plane),
    (∃ O : Set Plane, IsOpen O ∧ D = O ∩ {x | 0 ≤ x.2}) →
    (∃ O : Set Plane, IsOpen O ∧ B = O ∩ {x | 0 ≤ x.2}) →
    ∀ (e : D ≃ₜ B) (U S : Set D) (p : D), p.val = 0 → p ∈ S →
      IsOpen U → IsCompact S → S ⊆ U →
      (∀ x ∈ U, x.val.2 = 0 → (e x).val = x.val) →
      (∀ x ∈ U, x ∉ S → matchesAt (ambient Subtype.val) (ambient Subtype.val) e x) →
      ∃ (K : Set D) (g : D ≃ₜ B), IsCompact K ∧ K ⊆ U ∧
        (∀ x ∉ K, g x = e x) ∧ (∀ x, x.val.2 = 0 → g x = e x) ∧
        (∀ x ∈ U, matchesAt (ambient Subtype.val) (ambient Subtype.val) g x) ∧
        ∀ᶠ x in 𝓝 p, (g x).val = x.val

lemma frame_bound (P : Frame R) :
    ∃ r, 0 < r ∧ r < R.radius ∧ ∀ p ∈ P.K, ‖p.val‖ ≤ r := by
  let p : angle R.radius := ⟨0,by simp [angle,square,R.pos.trans R.small]⟩
  have pm : p ∈ P.K := interior_subset (P.nested (interior_subset
    (P.small p (by simpa [p] using P.vertex.1))))
  obtain ⟨y,hy,m⟩ := P.compact.exists_isMaxOn ⟨p,pm⟩ continuous_subtype_val.norm.continuousOn
  obtain ⟨r,l,h⟩ := exists_between ((norm_square _ _).mp y.property.1)
  exact ⟨r,(norm_nonneg _).trans_lt l,h,fun x hx => (m hx).trans l.le⟩

lemma fill_of_smoothing (smoothing : RelativeSmoothing) (z : Rim k q)
    (P : Frame R) (c : ℝ) (_ : Cut P c)
    (base : angle R.radius ≃ₜ R.domain) (S : Set (angle R.radius))
    (co : IsCompact S) (sub : P.L ⊆ S) (inc : S ⊆ PlaneSeam.region P c)
    (fix : ∀ p, p ∈ P.L ∨ (R.change p).val.2 = 0 → base p = R.change p)
    (reg : ∀ p ∈ PlaneSeam.region P c, p ∉ S →
      matchesAt (ambient Subtype.val) (ambient Subtype.val) base p) :
    Nonempty (Filling P c base) := by
  obtain ⟨r,hr,lt,bd⟩ := frame_bound P
  obtain ⟨Y⟩ := system_exists z hr lt
  let p : angle R.radius := ⟨0,by simp [angle,square,R.pos.trans R.small]⟩
  have pm : p ∈ S := sub (interior_subset (P.small p (by simpa [p] using P.vertex.1)))
  let e := Y.chart.symm.trans base
  have act (x) : e (Y.chart x) = base x := by simp [e]
  let A := PlaneSeam.region P c
  have fixed (x) (m : x ∈ A) (h : (Y.chart x).val.2 = 0) :
      (e (Y.chart x)).val = (Y.chart x).val := by
    obtain ⟨a,b⟩ := (Y.edge x).mp h
    rw [act,fix x (Or.inr (Original.edge R x a b))]
    exact (Y.boundary _ (bd x (interior_subset m.1)) a b).symm
  have smooth (x) (m : x ∈ A) (n : x ∉ S) :
      matchesAt (ambient Subtype.val) (ambient Subtype.val) e (Y.chart x) := by
    have nz : x.val ≠ 0 := fun h => n ((show p = x from Subtype.ext h.symm) ▸ pm)
    intro d s f u h
    have a : (Y.chart.symm ∘ f) u = x := by simp [h]
    have w := (Y.plots x nz d s _ u a).symm.trans (reg _ m n d s _ u a)
    rw [show Y.chart ∘ Y.chart.symm ∘ f = f from funext fun y => Y.chart.apply_symm_apply _] at w
    exact w
  obtain ⟨K,g,hK,ks,off,edge',sm,id0⟩ := smoothing Y.domain R.domain
    ⟨_,Y.open_set,rfl⟩ R.openHalf e (Y.chart '' A) (Y.chart '' S) (Y.chart p)
    ((Y.zero p).mpr rfl) (mem_image_of_mem _ pm)
    (Y.chart.isOpenMap _ (region_open P c)) (co.image Y.chart.continuous)
    (image_mono inc) (by rintro _ ⟨x,hx,rfl⟩; exact fixed _ hx)
    (by
      rintro _ ⟨x,hx,rfl⟩ hn
      exact smooth _ hx (fun m => hn (mem_image_of_mem _ m)))
  let J := Y.chart.trans g
  refine ⟨⟨Y.chart.symm '' K,hK.image Y.chart.symm.continuous,?_,J,
    J.isLocalHomeomorph.isLocalHomeomorphOn,?_,?_,?_,
    Y.vertex_of_germ p rfl hr J (Y.chart.continuous.continuousAt.eventually id0)⟩⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := ks hy
    rwa [Y.chart.symm_apply_apply]
  · intro x n
    exact (off _ (fun h => n ⟨_,h,Y.chart.symm_apply_apply x⟩)).trans (act x)
  · intro x a b
    exact (edge' _ ((Y.edge x).mpr ⟨a,b⟩)).trans (act x)
  intro x hx ne d s f u hu _
  exact (Y.plots _ ne d s f u hu).trans
    (sm _ (mem_image_of_mem _ hx) d s (Y.chart ∘ f) u (congrArg Y.chart hu))

end RayCoordinates

theorem reduce_to_half_plane (hk : 0 < k) (hq : 0 < q)
    (smoothing : RayCoordinates.RelativeSmoothing) : NormalizedPlane C E j := by
  let z : Rim k q :=
    (⟨EuclideanSpace.single (⟨0,hk⟩ : Fin k) (1 : ℝ),by simp⟩,
      ⟨EuclideanSpace.single (⟨0,hq⟩ : Fin q) (1 : ℝ),by simp⟩)
  exact reduce_to_surface C E j hk hq (RayCoordinates.fill_of_smoothing smoothing z)

namespace PlaneSeam

omit [T2Space X]
variable {D B : Set Plane}

variable {c : ℝ}
lemma germ_of_boundary (g : D ≃ₜ B) (half : ∀ y ∈ B, 0 ≤ y.2)
    (U : Set D) (p : D) (zero : p.val = (c,0)) (m : p ∈ U)
    (o : IsOpen U) (od : ∃ V : Set Plane, IsOpen V ∧ D = V ∩ {x | 0 ≤ x.2})
    (fix : ∀ x ∈ U, x.val.2 = 0 → (g x).val = x.val)
    (reg : ∀ x ∈ U, matchesAt (ambient Subtype.val) (ambient Subtype.val) g x) :
    ∃ A : AxisGerm c, ∃ V ∈ 𝓝 (c,(0:ℝ)), ∀ x ∈ V, 0 ≤ x.2 →
      ∃ q ∈ U, q.val = x ∧ (g q).val = A.adjust x := by
  obtain ⟨V,vo,vd⟩ := od
  obtain ⟨W,wo,wu⟩ := isOpen_induced_iff.mp o
  have z : (c,(0:ℝ)) ∈ V ∩ W := by
    rw [← zero]
    exact ⟨(show p.val ∈ V ∩ {x | 0 ≤ x.2} by rw [← vd]; exact p.property).1,show p ∈ Subtype.val ⁻¹' W by rwa [wu]⟩
  obtain ⟨a,ha,sub⟩ := Metric.mem_nhds_iff.mp ((vo.inter wo).mem_nhds z)
  obtain ⟨r,hr,ra⟩ := exists_between ha
  let T := Icc (c-r) (c+r) ×ˢ Icc (0:ℝ) r
  have room (x : T) : x.val ∈ V ∩ W := by
    apply sub
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq, Real.dist_eq,sub_zero,abs_of_nonneg x.property.2.1]
    exact ⟨(abs_le.mpr ⟨by linarith [x.property.1.1], by linarith [x.property.1.2]⟩).trans_lt ra,x.property.2.2.trans_lt ra⟩
  let i : T → D := fun x => ⟨x.val,by rw [vd]; exact ⟨(room x).1,x.property.2.1⟩⟩
  have inU (x : T) : i x ∈ U := by
    rw [← wu]
    exact (room x).2
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have ii : Function.Injective i := fun _ _ e => Subtype.ext (congrArg (Subtype.val : D → Plane) e)
  let t : T := ⟨(c,0),⟨sub_le_self _ hr.le,le_add_of_nonneg_right hr.le⟩,le_rfl,hr.le⟩
  obtain ⟨j,mj,dj,ij,eq⟩ := extend_rectangle (isCompact_Icc.prod isCompact_Icc)
    ((uniqueDiffOn_Icc (show c-r < c+r by linarith)).prod (uniqueDiffOn_Icc hr))
    (Subtype.val ∘ g ∘ i) (continuous_subtype_val.comp (g.continuous.comp ci))
    (Subtype.val_injective.comp (g.injective.comp ii))
    (fun n s f x => reg _ (inU (f x)) n s (i ∘ f) x rfl) t
  have near : ∀ᶠ x : Plane in 𝓝 (c,0), x ∈ j.source ∧
      (0 ≤ x.2 → ∃ q ∈ U, q.val = x ∧ (g q).val = j x) := by
    filter_upwards [j.open_source.mem_nhds mj,Metric.ball_mem_nhds (c,(0:ℝ)) hr] with x hx h
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero] at h
    refine ⟨hx,fun u => ?_⟩
    let y : T := ⟨x,⟨by linarith [(abs_lt.mp h.1).1],by linarith [(abs_lt.mp h.1).2]⟩,u,(le_abs_self _).trans h.2.le⟩
    exact ⟨i y,inU y,rfl,(eq y).symm⟩
  have path : Continuous (fun z : ℝ => (z,(0:ℝ))) := continuous_id.prodMk continuous_const
  have axis : ∀ᶠ z in 𝓝 c, (z,0) ∈ j.source ∧ j (z,0) = (z,0) := by
    filter_upwards [path.continuousAt.eventually near] with z hz
    obtain ⟨q,hq,e,w⟩ := hz.2 le_rfl
    exact ⟨hz.1,w.symm.trans ((fix q hq (congrArg Prod.snd e)).trans e)⟩
  have inv (x) (hx : x ∈ j.target) : Nice j.symm x := ⟨_,j.open_target,hx,ij⟩
  refine ⟨⟨j,fun _ => Nice.of_global dj,fun h => inv _ h,axis,?_⟩,_,near,fun _ h => h.2⟩
  filter_upwards [eventually_eventually_nhds.mpr axis,
    path.continuousAt.eventually (eventually_eventually_nhds.mpr near)] with z h f
  obtain ⟨s,e⟩ := h.self_of_nhds
  have js := j.map_source s
  rw [e] at js
  have ray : Tendsto (fun t : ℝ => (z,1*t)) (𝓝 0) (𝓝 (z,0)) := by
    simpa using (show Continuous (fun t : ℝ => (z,1*t)) by fun_prop).continuousAt (x := 0)
      |>.tendsto
  apply Damping.normal_positive (G := ⇑j.symm) (show (1:ℝ) ≠ 0 by norm_num)
    (dj.differentiable (by simp) _) (inv _ js).diff e
  · filter_upwards [h] with y hy
    exact (congrArg j.symm hy.2.symm).trans (j.left_inv hy.1)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ray.eventually f)] with t ht
    exact j.left_inv ht.1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ray.eventually f)]
    with t ht hw
  obtain ⟨q,_,_,w⟩ := hw.2 (show 0 ≤ 1*t by simpa using (le_of_lt ht : 0 ≤ t))
  rw [one_mul,← w]
  exact half _ (g q).property

lemma axis_preserving {K : Set Plane} (hc : IsCompact K) (e : Plane ≃ₜ Plane)
    (off : ∀ x ∉ K, e x = x) (fix : ∀ z, e (z,0) = (z,0))
    (x : Plane) (h : 0 ≤ x.2) : 0 ≤ (e x).2 := by
  rcases h.eq_or_lt with a|a
  · rw [show x = (x.1,0) from Prod.ext rfl a.symm,fix]
  exact (positive hc e off fix a).le

lemma supported_axis {A : AxisGerm c} {U : Set D} {V : Set Plane}
    (n : V ∈ 𝓝 (c,(0:ℝ))) (d : ∀ x ∈ V, 0 ≤ x.2 → x ∈ D)
    (u : ∀ x : D, x.val ∈ V → x ∈ U)
    (half : ∀ x ∈ D, 0 ≤ x.2) :
    ∃ (K : Set D) (a : D ≃ₜ D), IsCompact K ∧ K ⊆ U ∧
      (∀ x ∉ K, a x = x) ∧ (∀ x, x.val.2 = 0 → a x = x) ∧
      (∀ x, matchesAt (ambient Subtype.val) (ambient Subtype.val) a x) ∧
      ∀ᶠ x : Plane in 𝓝 (c,0), ∀ y : D, y.val = x → (a y).val = A.adjust.symm x := by
  obtain ⟨f,K,hk,sub,off,reg,fix,agree⟩ := A.correction n
  obtain ⟨e,he⟩ := global_regular hk off reg
  subst f
  have oi : ∀ x ∉ K, e.symm x = x := fun x h => e.symm_apply_eq.mpr (off x h).symm
  have fi : ∀ z, e.symm (z,0) = (z,0) := fun z => e.symm_apply_eq.mpr (fix z).symm
  have lift (j : Plane ≃ₜ Plane) (o : ∀ x ∉ K, j x = x) (z : ∀ t, j (t,0) = (t,0))
      (x : Plane) (h : x ∈ D) : j x ∈ D := by
    by_cases m : j x ∈ K
    · exact d _ (sub m) (axis_preserving hk j o z x (half x h))
    exact (j.injective (o _ m)).symm ▸ h
  let a : D ≃ₜ D := e.subtype fun x =>
    ⟨lift e off fix x,fun h => (e.symm_apply_apply x) ▸ lift e.symm oi fi _ h⟩
  let S := K ∩ {x : Plane | 0 ≤ x.2}
  have sc : IsCompact S := hk.inter_right (isClosed_le continuous_const continuous_snd)
  have incl : S ⊆ range (Subtype.val : D → Plane) :=
    fun x hx => ⟨⟨x,d x (sub hx.1) hx.2⟩,rfl⟩
  refine ⟨Subtype.val ⁻¹' S,a,IsEmbedding.subtypeVal.isInducing.isCompact_preimage' sc incl,
    fun x hx => u x (sub hx.1),fun x hx =>
      Subtype.ext (off x.val (fun h => hx ⟨h,half _ x.property⟩)),?_,?_,?_⟩
  · intro x hx
    apply Subtype.ext
    change e x.val = x.val
    rw [show x.val = (x.val.1,0) from Prod.ext rfl hx,fix]
  · intro x k s p y h
    constructor
    · intro hp
      obtain ⟨W,o,m,g⟩ := (reg (p y).val).1
      exact Surgery.Radial.ambient_comp hp o m g
    intro hp
    obtain ⟨W,o,m,g⟩ := nice_inverse e reg (e (p y).val)
    have t : ambient (e.symm ∘ e ∘ Subtype.val) s p y := Surgery.Radial.ambient_comp hp o m g
    rw [show e.symm ∘ e ∘ (Subtype.val : D → Plane) = Subtype.val from
      funext fun _ => e.symm_apply_apply _] at t
    exact t
  filter_upwards [agree] with x hx y e'
  exact (congrArg e e').trans hx

lemma prescribe_boundary (g : D ≃ₜ B) (half : ∀ y ∈ B, 0 ≤ y.2)
    (U : Set D) (p : D) (zero : p.val = (c,0)) (m : p ∈ U)
    (o : IsOpen U) (od : ∃ V : Set Plane, IsOpen V ∧ D = V ∩ {x | 0 ≤ x.2})
    (fix : ∀ x ∈ U, x.val.2 = 0 → (g x).val = x.val)
    (reg : ∀ x ∈ U, matchesAt (ambient Subtype.val) (ambient Subtype.val) g x) :
    ∃ (K : Set D) (b : D ≃ₜ B), IsCompact K ∧ K ⊆ U ∧
      (∀ x ∉ K, b x = g x) ∧ (∀ x, x.val.2 = 0 → b x = g x) ∧
      (∀ x ∈ U, matchesAt (ambient Subtype.val) (ambient Subtype.val) b x) ∧
      ∀ᶠ x in 𝓝 p, (b x).val = x.val := by
  obtain ⟨A,V,n,h⟩ := germ_of_boundary g half U p zero m o od fix reg
  have hd (x : Plane) (hx : x ∈ D) : 0 ≤ x.2 := by
    obtain ⟨_,_,e⟩ := od
    rw [e] at hx
    exact hx.2
  obtain ⟨K,a,co,sub,off,axis,sm,eq⟩ := supported_axis (A := A) (U := U) n (by
    intro x hx l
    obtain ⟨y,_,e,_⟩ := h x hx l
    exact e ▸ y.property) (by
    intro x hx
    obtain ⟨y,hy,e,_⟩ := h x.val hx (hd _ x.property)
    exact (show y = x from Subtype.ext e) ▸ hy) hd
  refine ⟨K,a.trans g,co,sub,fun x hx => congrArg g (off x hx),
    fun x hx => congrArg g (axis x hx),?_,?_⟩
  · intro x hx k s f y hy
    have am : a x ∈ U := by
      by_contra bad
      have e := a.injective (off (a x) (fun u => bad (sub u)))
      exact bad (e.symm ▸ hx)
    exact (sm x k s f y hy).trans (reg _ am k s (a ∘ f) y (congrArg a hy))
  have fp : a p = p := axis p (congrArg Prod.snd zero)
  have ca : Tendsto (Subtype.val ∘ a) (𝓝 p) (𝓝 (c,(0:ℝ))) := by
    simpa [fp,zero] using (continuous_subtype_val.comp a.continuous).continuousAt (x := p)
      |>.tendsto
  have cp : Tendsto (Subtype.val : D → Plane) (𝓝 p) (𝓝 (c,(0:ℝ))) := by
    rw [← zero]; exact continuous_subtype_val.continuousAt
  have t := A.axis.self_of_nhds
  have tm := A.adjust.map_source t.1
  rw [t.2] at tm
  filter_upwards [ca n,cp.eventually eq,
    cp (A.adjust.open_target.mem_nhds tm)] with x hx ex tx
  obtain ⟨y,_,e,w⟩ := h (a x).val hx (hd _ (a x).property)
  have ye : y = a x := Subtype.ext e
  subst y
  exact w.trans ((congrArg A.adjust (ex _ rfl)).trans (A.adjust.right_inv tx))

end PlaneSeam

/-- Relative smooth approximation for planar homeomorphisms. The map
is only required to be regular on U after the modification. -/
def SmoothHalfPlane : Prop :=
  ∀ (D B : Set Plane),
    (∃ O : Set Plane, IsOpen O ∧ D = O ∩ {x | 0 ≤ x.2}) →
    (∃ O : Set Plane, IsOpen O ∧ B = O ∩ {x | 0 ≤ x.2}) →
    ∀ (e : D ≃ₜ B) (U S : Set D), IsOpen U → IsCompact S → S ⊆ U →
      (∀ x ∈ U, x.val.2 = 0 → (e x).val = x.val) →
      (∀ x ∈ U, x ∉ S → matchesAt (ambient Subtype.val) (ambient Subtype.val) e x) →
      ∃ (K : Set D) (g : D ≃ₜ B), IsCompact K ∧ K ⊆ U ∧
        (∀ x ∉ K, g x = e x) ∧ (∀ x, x.val.2 = 0 → g x = e x) ∧
        ∀ x ∈ U, matchesAt (ambient Subtype.val) (ambient Subtype.val) g x

lemma SmoothHalfPlane.prescribe (smooth : SmoothHalfPlane) :
    RayCoordinates.RelativeSmoothing := by
  intro D B od ob e U S p zp pm o co sub fix reg
  obtain ⟨K,g,hk,ku,off,edge,all⟩ := smooth D B od ob e U S o co sub fix reg
  have hb : ∀ y ∈ B, 0 ≤ y.2 := by
    obtain ⟨O,_,eq⟩ := ob
    rw [eq]
    exact fun _ h => h.2
  obtain ⟨L,b,hl,lu,same,bdy,sm,localId⟩ :=
    prescribe_boundary (c := 0) g hb U p zp (sub pm) o od
      (fun x hx h => (congrArg Subtype.val (edge _ h)).trans (fix x hx h)) all
  exact ⟨K ∪ L,b,hk.union hl,union_subset ku lu,
    fun x h => (same x (fun u => h (Or.inr u))).trans (off x (fun u => h (Or.inl u))),
    fun x h => (bdy x h).trans (edge x h),sm,localId⟩

theorem reduce_to_relative_smoothing (hk : 0 < k) (hq : 0 < q)
    (smooth : SmoothHalfPlane) : NormalizedPlane C E j :=
  reduce_to_half_plane C E j hk hq smooth.prescribe

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.Boundary
open JointTopology HandleData Topology Set Filter Metric
open Classical
open scoped ContDiff
variable {D B : Set Plane}

def HalfOpen (D : Set Plane) := ∃ V : Set Plane, IsOpen V ∧ D = V ∩ {x | 0 ≤ x.2}

lemma HalfOpen.nonneg (o : HalfOpen D) (x : D) : 0 ≤ x.val.2 := by
  obtain ⟨V,_,e⟩ := o
  exact ((congrArg (fun A : Set Plane => x.val ∈ A) e).mp x.property).2

lemma HalfOpen.lift (o : HalfOpen D) {U : Set D} (u : IsOpen U) :
    ∃ V : Set Plane, IsOpen V ∧ Subtype.val '' U = V ∩ {x | 0 ≤ x.2} := by
  obtain ⟨V,v,eq⟩ := o
  obtain ⟨W,w,rfl⟩ := isOpen_induced_iff.mp u
  refine ⟨W ∩ V,w.inter v,?_⟩
  rw [image_preimage_eq_inter_range,Subtype.range_val,eq,inter_assoc]

def RegularAt (e : D ≃ₜ B) (x : D) :=
  matchesAt (ambient Subtype.val) (ambient Subtype.val) e x

lemma regular_congr {e f : D ≃ₜ B} {x : D}
    (h : RegularAt e x) (n : e =ᶠ[𝓝 x] f) : RegularAt f x :=
  (testsContinuous.congr (g := e) (fun d s p y hy _ => h d s p y hy) n).matches f.isEmbedding

lemma regular_identity (e : D ≃ₜ B) (x : D)
    (h : ∀ᶠ y in 𝓝 x, (e y).val = y.val) : RegularAt e x := by
  apply testsContinuous.matches _ e.isEmbedding
  intro d s f y hy cf
  subst x
  have t : Subtype.val ∘ f =ᶠ[𝓝 y] Subtype.val ∘ e ∘ f :=
    (cf.eventually h).mono fun _ ht => ht.symm
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => t.congr_right

/-- Choose finitely many open intervals in the line, keeping their closed
rectangles inside the prescribed common neighborhood. -/
lemma cover_axis {A : Set ℝ} (co : IsCompact A) {V : Set Plane} (o : IsOpen V)
    (sub : ∀ t ∈ A, (t,(0:ℝ)) ∈ V) :
    ∃ (W : Set ℝ) (r : ℝ), IsOpen W ∧ IsCompact (closure W) ∧
      (frontier W).Finite ∧ A ⊆ W ∧ 0 < r ∧ closure W ×ˢ Icc 0 r ⊆ V := by
  have compact := co.image (show Continuous (fun t : ℝ => (t,(0:ℝ))) by fun_prop)
  obtain ⟨d,hd,room⟩ := compact.exists_thickening_subset_open o (by
    rintro _ ⟨t,h,rfl⟩; exact sub _ h)
  obtain ⟨r,hr,rd⟩ := exists_between hd
  let I := fun x : ℝ => Ioo (x-r) (x+r)
  obtain ⟨F,fa,ff,inc⟩ := co.elim_finite_subcover_image (b := A) (c := I)
    (fun _ _ => isOpen_Ioo) (fun x hx => mem_biUnion hx
      (show x ∈ I x from ⟨sub_lt_self _ hr,lt_add_of_pos_right _ hr⟩))
  let W := ⋃ i ∈ F, I i
  let L := ⋃ i ∈ F, Icc (i-r) (i+r)
  have lc : IsCompact L := ff.isCompact_biUnion (fun _ _ => isCompact_Icc)
  have ws : closure W ⊆ L := closure_minimal
    (iUnion₂_mono fun i _ => Ioo_subset_Icc_self) lc.isClosed
  have fw : (frontier W).Finite := by
    apply Set.Finite.subset _ (ff.frontier_biUnion_subset I)
    apply ff.biUnion
    intro i _
    rw [show frontier (I i) = {i-r,i+r} from frontier_Ioo (by linarith)]
    exact (finite_singleton _).insert _
  refine ⟨W,r,isOpen_biUnion (fun _ _ => isOpen_Ioo),lc.of_isClosed_subset isClosed_closure ws,
    fw,inc,hr,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  obtain ⟨t,ht,l,u⟩ := mem_iUnion₂.mp (ws hx)
  apply room
  refine Metric.mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ (fa ht),?_⟩
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hy.1,abs_lt]
  exact ⟨⟨by linarith,by linarith⟩,hy.2.trans_lt rd⟩

structure Strip where
  W : Set ℝ
  r : ℝ
  op : IsOpen W
  compact : IsCompact (closure W)
  finite : (frontier W).Finite
  pos : 0 < r

namespace Strip
variable (P : Strip)

def box : Set Plane := closure P.W ×ˢ Icc 0 P.r
lemma box_compact : IsCompact P.box := P.compact.prod isCompact_Icc

def height (x : ℝ) := min (P.r/2) (Metric.infDist x P.Wᶜ)

lemma cont : Continuous P.height := continuous_const.min (Metric.continuous_infDist_pt _)
lemma bounds (x : ℝ) : 0 ≤ P.height x ∧ P.height x < P.r :=
  ⟨le_min (half_pos P.pos).le Metric.infDist_nonneg,
    (min_le_left _ _).trans_lt (half_lt_self P.pos)⟩

lemma outside {x : ℝ} (h : x ∉ P.W) : P.height x = 0 := by
  rw [height,Metric.infDist_zero_of_mem (show x ∈ P.Wᶜ from h),min_eq_right (half_pos P.pos).le]

lemma positive {x : ℝ} (h : x ∈ P.W) : 0 < P.height x := by
  have ne : P.Wᶜ.Nonempty := by
    obtain ⟨r,b⟩ := P.compact.isBounded.subset_ball 0
    refine ⟨r,fun hr => ?_⟩
    have t := b (subset_closure hr)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at t
    exact (not_lt.mpr (le_abs_self r)) t
  apply lt_min (half_pos P.pos)
  apply (Metric.infDist_pos_iff_notMem_closure ne).mp
  rwa [P.op.isClosed_compl.closure_eq,notMem_compl_iff]

def up (p : Plane) : Plane :=
  (p.1, if p.2 ≤ P.r then P.height p.1 + p.2*(P.r-P.height p.1)/P.r else p.2)

def down (p : Plane) : Plane :=
  (p.1, if p.2 ≤ P.r then (p.2-P.height p.1)*P.r/(P.r-P.height p.1) else p.2)

lemma up_cont : Continuous P.up := by
  refine continuous_fst.prodMk (continuous_if_le continuous_snd continuous_const ?_
    continuous_snd.continuousOn ?_)
  · exact ((P.cont.comp continuous_fst).add ((continuous_snd.mul
      (continuous_const.sub (P.cont.comp continuous_fst))).div_const _)).continuousOn
  intro x e
  change x.2 = P.r at e
  rw [e]
  have := P.pos
  field_simp
  ring

lemma down_cont : Continuous P.down := by
  refine continuous_fst.prodMk (continuous_if_le continuous_snd continuous_const ?_
    continuous_snd.continuousOn ?_)
  · exact (((continuous_snd.sub (P.cont.comp continuous_fst)).mul continuous_const).div
      (continuous_const.sub (P.cont.comp continuous_fst))
      (fun p => sub_ne_zero.mpr (P.bounds p.1).2.ne')).continuousOn
  intro x e
  change x.2 = P.r at e
  rw [e]
  have h := sub_pos.mpr (P.bounds x.1).2
  field_simp

lemma up_le {p : Plane} (h : p.2 ≤ P.r) : (P.up p).2 ≤ P.r := by
  simp only [up,ite_eq_left h]
  rw [← le_sub_iff_add_le',div_le_iff₀ P.pos]
  exact (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (P.bounds p.1).2.le)).trans_eq
    (mul_comm _ _)

lemma down_le {p : Plane} (h : p.2 ≤ P.r) : (P.down p).2 ≤ P.r := by
  simp only [down,ite_eq_left h]
  rw [div_le_iff₀ (sub_pos.mpr (P.bounds p.1).2)]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right h _) P.pos.le).trans_eq (mul_comm _ _)

lemma left (p : Plane) : P.down (P.up p) = p := by
  by_cases h : p.2 ≤ P.r
  · refine Prod.ext rfl ?_
    rw [down,ite_eq_left (P.up_le h)]
    simp only [up,ite_eq_left h,add_sub_cancel_left]
    have := P.pos
    have := sub_pos.mpr (P.bounds p.1).2
    field_simp
  simp [down,up,h]

lemma right (p : Plane) : P.up (P.down p) = p := by
  by_cases h : p.2 ≤ P.r
  · refine Prod.ext rfl ?_
    rw [up,ite_eq_left (P.down_le h)]
    simp only [down,ite_eq_left h]
    have := P.pos
    have := sub_pos.mpr (P.bounds p.1).2
    field_simp
    ring
  simp [down,up,h]

lemma above (p : Plane) : P.height p.1 ≤ (P.up p).2 ↔ 0 ≤ p.2 := by
  have pos := sub_pos.mpr (P.bounds p.1).2
  by_cases h : p.2 ≤ P.r
  · simp only [up,ite_eq_left h,le_add_iff_nonneg_right]
    rw [le_div_iff₀ P.pos,zero_mul,mul_nonneg_iff_of_pos_right pos]
  simp only [up,ite_eq_right h]
  exact iff_of_true ((P.bounds p.1).2.trans (not_le.mp h)).le (P.pos.trans (not_le.mp h)).le

lemma pull_nonneg (p : Plane) (h : P.height p.1 ≤ p.2) : 0 ≤ (P.down p).2 :=
  (P.above _).mp (by rw [P.right]; exact h)

lemma up_zero {p : Plane} (h : p.2 = 0) : P.up p = (p.1,P.height p.1) := by
  simp [up,h,P.pos.le]

lemma down_graph (p : Plane) (h : p.2 = P.height p.1) : P.down p = (p.1,0) := by
  simp [down,h,(P.bounds p.1).2.le]

lemma same {p : Plane} (h : 0 ≤ p.2) (out : p ∉ P.box) : P.up p = p ∧ P.down p = p := by
  by_cases m : p.2 ≤ P.r
  · have z := P.outside (x := p.1) (fun t => out ⟨subset_closure t,h,m⟩)
    simp [up,down,m,z,P.pos.ne']
  simp [up,down,m]

lemma raise_box {p : Plane} (h : p ∈ P.box) : P.up p ∈ P.box :=
  ⟨h.1,(P.bounds _).1.trans ((P.above _).mpr h.2.1),P.up_le h.2.2⟩

lemma pull_box {p : Plane} (h : p ∈ P.box) (a : P.height p.1 ≤ p.2) :
    P.down p ∈ P.box := ⟨h.1,P.pull_nonneg _ a,P.down_le h.2.2⟩

end Strip

structure Patch (P : Strip) (e : D ≃ₜ B) : Prop where
  source : HalfOpen D
  target : HalfOpen B
  left : P.box ⊆ D
  right : P.box ⊆ B
  edge : ∀ p : D, p.val ∈ P.box → p.val.2 = 0 → (e p).val = p.val

namespace Patch
variable {P : Strip} {e : D ≃ₜ B} (L : Patch P e)

include L in
lemma reverse : Patch P e.symm := by
  refine ⟨L.target,L.source,L.right,L.left,?_⟩
  intro q m z
  let p : D := ⟨q.val,L.left m⟩
  have h : e p = q := Subtype.ext (L.edge p m z)
  exact congrArg Subtype.val (show e.symm q = p from e.symm_apply_eq.mpr h.symm)

def pull (x : D) : D :=
  if a : P.height x.val.1 ≤ x.val.2 then
    ⟨P.down x.val,by
      by_cases m : x.val ∈ P.box
      · exact L.left (P.pull_box m a)
      rw [(P.same (L.source.nonneg x) m).2]
      exact x.property⟩
  else x

lemma pull_eq (x : D) (h : P.height x.val.1 ≤ x.val.2) :
    (L.pull x).val = P.down x.val := by simp [pull,h]

def raised (x : D) : B :=
  ⟨P.up (e (L.pull x)).val,by
    by_cases m : (e (L.pull x)).val ∈ P.box
    · exact L.right (P.raise_box m)
    rw [(P.same (L.target.nonneg _) m).1]
    exact (e (L.pull x)).property⟩

include L in
lemma low {x : D} (h : x.val.2 < P.height x.val.1) : x.val ∈ P.box := by
  have t : x.val.1 ∈ P.W := by
    by_contra n
    rw [P.outside n] at h
    exact (not_lt.mpr (L.source.nonneg x)) h
  exact ⟨subset_closure t,L.source.nonneg x,(h.trans (P.bounds _).2).le⟩

def map (x : D) : B :=
  if h : P.height x.val.1 ≤ x.val.2 then L.raised x
  else ⟨x.val,L.right (L.low (not_le.mp h))⟩

lemma above (x : D) (h : P.height x.val.1 ≤ x.val.2) :
    (L.map x).val = P.up (e (L.pull x)).val := by simp [map,h,raised]

lemma below (x : D) (m : x.val ∈ P.box) (h : x.val.2 ≤ P.height x.val.1) :
    (L.map x).val = x.val := by
  rcases h.eq_or_lt with a|a
  · rw [L.above x a.ge]
    have t := (L.pull_eq x a.ge).trans (P.down_graph x.val a)
    have w : (L.pull x).val ∈ P.box := by
      rw [L.pull_eq x a.ge]
      exact P.pull_box m a.ge
    rw [L.edge _ w (congrArg Prod.snd t),L.pull_eq x a.ge,P.right]
  simp [map,not_le.mpr a]

lemma continuous_map : Continuous L.map := by
  let H := {x : D | P.height x.val.1 ≤ x.val.2}
  let A := {x : D | x.val ∈ P.box ∧ x.val.2 ≤ P.height x.val.1}
  have c : Continuous (fun x : D => P.height x.val.1) := P.cont.comp continuous_subtype_val.fst
  have hh : IsClosed H := isClosed_le c continuous_subtype_val.snd
  have ha : IsClosed A := (P.box_compact.isClosed.preimage continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val.snd c)
  have hu : H ∪ A = univ := eq_univ_of_forall fun x => by
    rcases le_or_gt (P.height x.val.1) x.val.2 with m|m
    · exact Or.inl m
    exact Or.inr ⟨L.low m,m.le⟩
  have pc : ContinuousOn L.pull H := by
    apply IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
    exact (P.down_cont.comp continuous_subtype_val).continuousOn.congr
      (fun x hx => L.pull_eq x hx)
  apply IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
  rw [← continuousOn_univ,← hu]
  apply ContinuousOn.union_of_isClosed _ _ hh ha
  · exact (P.up_cont.comp_continuousOn
      ((continuous_subtype_val.comp e.continuous).comp_continuousOn pc)).congr
        (fun x hx => L.above x hx)
  exact continuous_subtype_val.continuousOn.congr (fun x hx => L.below x hx.1 hx.2)

lemma inverse : Function.LeftInverse L.reverse.map L.map := by
  intro x
  apply Subtype.ext
  by_cases a : P.height x.val.1 ≤ x.val.2
  · have t := L.above x a
    have b : P.height (L.map x).val.1 ≤ (L.map x).val.2 := by
      rw [t]
      exact (P.above _).mpr (L.target.nonneg _)
    have w : L.reverse.pull (L.map x) = e (L.pull x) := by
      apply Subtype.ext
      rw [L.reverse.pull_eq _ b,t,P.left]
    rw [L.reverse.above _ b,w,e.symm_apply_apply,L.pull_eq _ a,P.right]
  have t := L.low (not_le.mp a)
  have h := L.below x t (not_le.mp a).le
  exact (L.reverse.below _ (by rw [h]; exact t) (by rw [h]; exact (not_le.mp a).le)).trans h

def homeo : D ≃ₜ B where
  toFun := L.map
  invFun := L.reverse.map
  left_inv := L.inverse
  right_inv := L.reverse.inverse
  continuous_toFun := L.continuous_map
  continuous_invFun := L.reverse.continuous_map

lemma off (x : D) (m : x.val ∉ P.box) (n : (e x).val ∉ P.box) :
    L.homeo x = e x := by
  have a : P.height x.val.1 ≤ x.val.2 := le_of_not_gt fun t => m (L.low t)
  have t : L.pull x = x := Subtype.ext ((L.pull_eq _ a).trans (P.same (L.source.nonneg x) m).2)
  apply Subtype.ext
  change (L.map x).val = _
  rw [L.above x a,t,(P.same (L.target.nonneg _) n).1]

lemma axis (x : D) (h : x.val.2 = 0) (hfix : (e x).val ∈ P.box → (e x).val = x.val) : L.homeo x = e x := by
  by_cases m : x.val ∈ P.box
  · exact Subtype.ext ((L.below x m (h.le.trans (P.bounds _).1)).trans (L.edge _ m h).symm)
  apply L.off x m
  intro n

  exact m ((hfix n) ▸ n)

lemma below_near (x : D) (h : x.val.2 < P.height x.val.1) :
    ∀ᶠ y in 𝓝 x, (L.homeo y).val = y.val := by
  have c : Continuous (fun y : D => P.height y.val.1) :=
    P.cont.comp continuous_subtype_val.fst
  filter_upwards [(isOpen_lt continuous_subtype_val.snd c).mem_nhds h] with y hy
  exact L.below y (L.low hy) (le_of_lt hy)

lemma along_near (x : D) (h : x.val.2 = 0) (t : x.val.1 ∉ P.W)
    (n : ∀ᶠ y in 𝓝 x, (e y).val = y.val) :
    ∀ᶠ y in 𝓝 x, (L.homeo y).val = y.val := by
  have m : P.down x.val = x.val := by
    rw [P.down_graph _ (h.trans (P.outside t).symm)]
    exact Prod.ext rfl h.symm
  rw [nhds_subtype_eq_comap] at n
  obtain ⟨V,hV,sub⟩ := Filter.mem_comap.mp n
  have u : V ∈ 𝓝 (P.down x.val) := by rwa [m]
  filter_upwards [(P.down_cont.comp continuous_subtype_val).continuousAt.preimage_mem_nhds u]
    with y hy
  rcases le_or_gt (P.height y.val.1) y.val.2 with b|b
  · have f := sub (a := L.pull y) (show (L.pull y).val ∈ V by rw [L.pull_eq y b]; exact hy)
    change (L.map y).val = _
    rw [L.above _ b,show (e (L.pull y)).val = _ from f,L.pull_eq _ b,P.right]
  exact L.below y (L.low b) b.le

end Patch

/-- A replacement confined to a compact subset of the indicated open set. -/
structure Replacement (e : D ≃ₜ B) (U : Set D) where
  g : D ≃ₜ B
  K : Set D
  compact : IsCompact K
  sub : K ⊆ U
  off : ∀ x ∉ K, g x = e x

variable {U S : Set D} {e : D ≃ₜ B}

lemma Replacement.near (G : Replacement e U) {x} (h : x ∉ G.K) : G.g =ᶠ[𝓝 x] e := by
  filter_upwards [G.compact.isClosed.isOpen_compl.mem_nhds h] with y hy
  exact G.off y hy

lemma Replacement.image (G : Replacement e U) : G.g '' U = e '' U := by
  have h : G.g '' Uᶜ = e '' Uᶜ := Set.EqOn.image_eq (fun x hx => G.off x (fun m => hx (G.sub m)))
  rw [Set.image_compl_eq G.g.bijective,Set.image_compl_eq e.bijective] at h
  exact compl_injective h

def Replacement.trans (G : Replacement e U) {V : Set D} (H : Replacement G.g V)
    (sub : V ⊆ U) : Replacement e U :=
  ⟨H.g,G.K ∪ H.K,G.compact.union H.compact,union_subset G.sub (H.sub.trans sub),
    fun _ n => (H.off _ (fun m => n (Or.inr m))).trans (G.off _ (fun m => n (Or.inl m)))⟩

lemma ends (od : HalfOpen D) (ob : HalfOpen B) (e : D ≃ₜ B) (u : IsOpen U)
    (edge : ∀ x ∈ U, x.val.2 = 0 → (e x).val = x.val)
    (reg : ∀ x ∈ U, RegularAt e x) (F : Set D) (fin : F.Finite)
    (sub : ∀ x ∈ F, x ∈ U ∧ x.val.2 = 0) :
    ∃ G : Replacement e U, (∀ x, x.val.2 = 0 → G.g x = e x) ∧
      (∀ x ∈ U, RegularAt G.g x) ∧
      ∀ p ∈ F, ∀ᶠ x in 𝓝 p, (G.g x).val = x.val := by
  induction F, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨⟨e,∅,isCompact_empty,empty_subset _,fun _ _ => rfl⟩,fun _ _ => rfl,reg,
      fun _ h => h.elim⟩
  | @insert p F np f ih =>
    obtain ⟨G,a,b,d⟩ := ih (fun y h => sub y (mem_insert_of_mem _ h))
    obtain ⟨pm,pz⟩ := sub p (mem_insert _ _)
    have fix (x) (m : x ∈ U) (h : x.val.2 = 0) : (G.g x).val = x.val :=
      (congrArg Subtype.val (a _ h)).trans (edge x m h)
    obtain ⟨K,g,hk,inc,off,axis,sm,idp⟩ := PlaneSeam.prescribe_boundary G.g
      (fun y hy => ob.nonneg ⟨y,hy⟩) (U \ F) p (c := p.val.1) (Prod.ext rfl pz)
      ⟨pm,np⟩ (u.sdiff f.isClosed) od (fun x h => fix x h.1) (fun x h => b x h.1)
    let H : Replacement G.g (U \ F) := ⟨g,K,hk,inc,off⟩
    refine ⟨G.trans H sdiff_subset,fun x h => (axis x h).trans (a x h),?_,?_⟩
    · intro x hx
      by_cases m : x ∈ F
      · exact regular_congr (b x hx) (H.near (fun h => (inc h).2 m)).symm
      exact sm x ⟨hx,m⟩
    intro x hx
    rcases hx with rfl|h
    · exact idp
    filter_upwards [d x h,H.near (fun m => (inc m).2 h)] with y hy he
    exact (congrArg Subtype.val he).trans hy

structure Cover (U S : Set D) (e : D ≃ₜ B) where
  strip : Strip
  left : strip.box ⊆ Subtype.val '' U
  right : strip.box ⊆ Subtype.val '' (e '' U)
  contains : ∀ p ∈ S, p.val.2 = 0 → p.val.1 ∈ strip.W

lemma make_cover (od : HalfOpen D) (ob : HalfOpen B) (e : D ≃ₜ B) (u : IsOpen U)
    (co : IsCompact S) (sub : S ⊆ U)
    (edge : ∀ x ∈ U, x.val.2 = 0 → (e x).val = x.val) :
    Nonempty (Cover U S e) := by
  obtain ⟨V,v,hv⟩ := od.lift u
  obtain ⟨W,w,hw⟩ := ob.lift (e.isOpenMap _ u)
  have cs := co.inter_right (isClosed_eq continuous_subtype_val.snd (continuous_const (y := (0:ℝ))))
  have ca := cs.image continuous_subtype_val.fst
  obtain ⟨I,r,o,c,f,m,pr,b⟩ := cover_axis ca (v.inter w) (by
    rintro _ ⟨x,⟨hx,hz⟩,rfl⟩
    have t := (show x.val ∈ Subtype.val '' U from mem_image_of_mem _ (sub hx))
    have s := (show (e x).val ∈ Subtype.val '' (e '' U) from
      mem_image_of_mem _ (mem_image_of_mem _ (sub hx)))
    rw [edge _ (sub hx) hz,hw] at s
    rw [hv] at t
    exact (show x.val = (x.val.1,0) from Prod.ext rfl hz) ▸
      (show x.val ∈ V ∩ W from ⟨t.1,s.1⟩))
  refine ⟨⟨⟨I,r,o,c,f,pr⟩,?_,?_,fun x hx hz => m ⟨x,⟨hx,hz⟩,rfl⟩⟩⟩
  · rw [hv]
    exact fun x h => ⟨(b h).1,h.2.1⟩
  rw [hw]
  exact fun x h => ⟨(b h).2,h.2.1⟩

namespace Cover
variable (C : Cover U S e)

def endsSet : Set D := {x | x.val.1 ∈ frontier C.strip.W ∧ x.val.2 = 0}

lemma finite : C.endsSet.Finite := by
  apply (C.strip.finite.image (fun t => (t,(0:ℝ)))).preimage
    (Subtype.val_injective.injOn (s := _)) |>.subset
  exact fun x hx => ⟨x.val.1,hx.1,Prod.ext rfl hx.2.symm⟩

lemma in_source (x : D) (h : x.val ∈ C.strip.box) : x ∈ U := by
  obtain ⟨y,m,w⟩ := C.left h
  exact (Subtype.ext w : y = x) ▸ m

lemma endpoints (x : D) (h : x ∈ C.endsSet) : x ∈ U \ S ∧ x.val.2 = 0 := by
  have k : x.val ∈ C.strip.box :=
    ⟨h.1.1,h.2.ge,h.2.le.trans C.strip.pos.le⟩
  exact ⟨⟨C.in_source x k,fun m => h.1.2
    (C.strip.op.interior_eq.symm ▸ C.contains x m h.2)⟩,h.2⟩
end Cover

lemma compact_part {V : Set Plane} (co : IsCompact V)
    (h : V ⊆ Subtype.val '' U) : IsCompact ((Subtype.val : D → Plane) ⁻¹' V) :=
  IsEmbedding.subtypeVal.isInducing.isCompact_preimage' co
    (h.trans (image_subset_range _ _))

lemma collar_replacement (od : HalfOpen D) (ob : HalfOpen B) (e : D ≃ₜ B) (u : IsOpen U)
    (co : IsCompact S) (sub : S ⊆ U)
    (edge : ∀ x ∈ U, x.val.2 = 0 → (e x).val = x.val)
    (reg : ∀ x ∈ U, x ∉ S → RegularAt e x) :
    ∃ (J : Replacement e U) (T : Set D), IsCompact T ∧ T ⊆ U ∧
      (∀ x ∈ T, 0 < x.val.2) ∧ (∀ x, x.val.2 = 0 → J.g x = e x) ∧
      ∀ x ∈ U, x ∉ T → RegularAt J.g x := by
  obtain ⟨C⟩ := make_cover od ob e u co sub edge
  obtain ⟨H,a,b,idEnds⟩ := ends od ob e (u.sdiff co.isClosed)
    (fun x h => edge x h.1) (fun x h => reg x h.1 h.2) C.endsSet C.finite C.endpoints
  let G : Replacement e U := ⟨H.g,H.K,H.compact,H.sub.trans sdiff_subset,H.off⟩
  have fix (x : D) (hx : x ∈ U) (z : x.val.2 = 0) : (G.g x).val = x.val :=
    (congrArg Subtype.val (a x z)).trans (edge x hx z)
  let P := C.strip
  have room : P.box ⊆ Subtype.val '' (G.g '' U) := by
    rw [G.image]
    exact C.right
  have pre (x : D) (m : (G.g x).val ∈ P.box) : x ∈ U := by
    obtain ⟨y,⟨t,ht,rfl⟩,eq⟩ := room m
    exact G.g.injective (Subtype.ext eq) ▸ ht
  let L : Patch P G.g := ⟨od,ob,fun _ h => by
      obtain ⟨x,_,rfl⟩ := C.left h
      exact x.property,
    fun _ h => by
      obtain ⟨y,_,rfl⟩ := room h
      exact y.property,
    fun x h => fix x (C.in_source _ h)⟩
  let Q := ((Subtype.val : D → Plane) ⁻¹' P.box) ∪
    G.g ⁻¹' ((Subtype.val : B → Plane) ⁻¹' P.box)
  have qc : IsCompact Q := (compact_part P.box_compact C.left).union
    (G.g.isCompact_preimage.mpr (compact_part P.box_compact room))
  have qu : Q ⊆ U := fun x hx => Or.elim hx (C.in_source x) (pre x)
  let R : Replacement G.g U := ⟨L.homeo,Q,qc,qu,fun x hx =>
    L.off x (fun m => hx (Or.inl m)) (fun m => hx (Or.inr m))⟩
  have clean (x : D) (hx : x ∈ U) (z : x.val.2 = 0) (m : x ∈ Q ∪ S) :
      x ∈ interior {y | RegularAt L.homeo y} := by
    have w : x.val.1 ∈ closure P.W := by
      rcases m with (m|m)|m
      · exact m.1
      · change (G.g x).val ∈ P.box at m
        rw [fix _ hx z] at m
        exact m.1
      exact subset_closure (C.contains _ m z)
    have same : ∀ᶠ y in 𝓝 x, (L.homeo y).val = y.val := by
      by_cases i : x.val.1 ∈ P.W
      · exact L.below_near x (z.trans_lt (P.positive i))
      have f : x.val.1 ∈ frontier P.W := ⟨w,fun k => i (interior_subset k)⟩
      exact L.along_near x z i (idEnds x ⟨f,z⟩)
    exact mem_interior_iff_mem_nhds.mpr ((eventually_eventually_nhds.mpr same).mono
      fun y hy => regular_identity L.homeo y hy)
  let T := (Q ∪ S) \ interior {y | RegularAt L.homeo y}
  refine ⟨G.trans R (Subset.rfl),T,(qc.union co).diff isOpen_interior,
    sdiff_subset.trans (union_subset qu sub),?_,?_,?_⟩
  · intro x hx
    exact lt_of_le_of_ne (od.nonneg _) fun h =>
      hx.2 (clean x (union_subset qu sub hx.1) h.symm hx.1)
  · intro x h
    exact (L.axis x h (fun n => fix x (pre x n) h)).trans (a x h)
  intro x hx n
  by_cases m : x ∈ Q ∪ S
  · exact interior_subset (show x ∈ interior {y | RegularAt L.homeo y} from
      by_contra fun bad => n ⟨m,bad⟩)
  exact regular_congr (e := G.g) (f := R.g) (b x ⟨hx,fun h => m (Or.inr h)⟩)
    (R.near (fun h => m (Or.inl h))).symm

/-- The open part of the source in which all changes are permitted. -/
abbrev over (D A : Set Plane) := (Subtype.val : D → Plane) ⁻¹' A

def Solvable (D B A : Set Plane) : Prop :=
  ∀ (e : D ≃ₜ B) (S : Set D), IsCompact S → S ⊆ over D A →
    (∀ x ∈ over D A, x ∉ S → RegularAt e x) →
    ∃ J : Replacement e (over D A), ∀ x ∈ over D A, RegularAt J.g x

def InteriorSmoothing : Prop :=
  ∀ (D B A : Set Plane), IsOpen A → A ⊆ D → Solvable D B A

lemma restore_boundary (solve : InteriorSmoothing) : SmoothHalfPlane := by
  intro D B d b e U S o co sub edge reg
  obtain ⟨J,T,ct,tu,pos,axis,r⟩ := collar_replacement d b e o co sub edge reg
  obtain ⟨V,v,w⟩ := HalfOpen.lift d o
  let A := V ∩ {x : Plane | 0 < x.2}
  have a : IsOpen A := v.inter (isOpen_lt continuous_const continuous_snd)
  have h : A ⊆ Subtype.val '' U := by
    rw [w]
    exact fun x hx => ⟨hx.1,(show 0 < x.2 from hx.2).le⟩
  have ad : A ⊆ D := fun x hx => by
    obtain ⟨y,_,rfl⟩ := h hx
    exact y.property
  have inc : over D A ⊆ U := by
    intro x hx
    obtain ⟨y,hy,w⟩ := h hx
    exact (Subtype.ext w : y = x) ▸ hy
  have ta : T ⊆ over D A := by
    intro x hx
    have n := mem_image_of_mem (Subtype.val : D → Plane) (tu hx)
    rw [w] at n
    exact ⟨n.1,pos x hx⟩
  obtain ⟨G,s⟩ := solve D B A a ad J.g T ct ta (fun x hx => r x (inc hx))
  let H := J.trans G inc
  refine ⟨H.K,H.g,H.compact,H.sub,H.off,?_,?_⟩
  · intro x hx
    exact (G.off x (fun m => (show 0 < x.val.2 from (G.sub m).2).ne hx.symm)).trans (axis x hx)
  intro x hx
  by_cases p : x ∈ over D A
  · exact s x p
  exact regular_congr (r x hx (fun m => p (ta m))) (G.near (fun m => p (G.sub m))).symm

def Replacement.same (e : D ≃ₜ B) (U : Set D) : Replacement e U :=
  ⟨e,∅,isCompact_empty,empty_subset _,fun _ _ => rfl⟩

lemma one_region {A : Set Plane} (solve : Solvable D B A) (_ao : IsOpen A)
    (sub : over D A ⊆ U) (reg : ∀ x ∈ U, x ∉ S → RegularAt e x)
    (co : IsCompact S) (cl : IsClosed (S ∩ over D A)) :
    ∃ J : Replacement e (over D A), ∀ x ∈ U, x ∉ S \ over D A → RegularAt J.g x := by
  obtain ⟨G,h⟩ := solve e (S ∩ over D A) (co.of_isClosed_subset cl inter_subset_left)
    inter_subset_right (fun x m n => reg x (sub m) (fun w => n ⟨w,m⟩))
  refine ⟨G,fun x hx n => ?_⟩
  by_cases m : x ∈ over D A
  · exact h _ m
  exact regular_congr (reg x hx (fun w => n ⟨w,m⟩)) (G.near (fun w => m (G.sub w))).symm

lemma pair_regions (e : D ≃ₜ B) {A C : Set Plane} (a : IsOpen A) (c : IsOpen C)
    (ha : Solvable D B A) (hc : Solvable D B C) (dis : Disjoint A C)
    (sa : over D A ⊆ U) (sc : over D C ⊆ U) (co : IsCompact S)
    (sub : S ⊆ over D A ∪ over D C) (reg : ∀ x ∈ U, x ∉ S → RegularAt e x) :
    ∃ J : Replacement e U, ∀ x ∈ U, RegularAt J.g x := by
  have cl : IsClosed (S ∩ over D A) := by
    have h : S ∩ over D A = S \ over D C := by
      ext x
      exact ⟨fun m => ⟨m.1,fun n => disjoint_left.mp dis m.2 n⟩,
        fun m => ⟨m.1,(sub m.1).resolve_right m.2⟩⟩
    rw [h]
    exact co.isClosed.sdiff (c.preimage continuous_subtype_val)
  obtain ⟨G,s⟩ := one_region ha a sa reg co cl
  have t := co.diff (a.preimage continuous_subtype_val)
  obtain ⟨F,m⟩ := hc G.g _ t (fun _ h => (sub h.1).resolve_left h.2)
    (fun x hx => s x (sc hx))
  refine ⟨((Replacement.same e U).trans G sa).trans F sc,fun x hx => ?_⟩
  by_cases n : x ∈ over D C
  · exact m _ n
  exact regular_congr (s _ hx (fun h => n ((sub h.1).resolve_left h.2)))
    (F.near (fun k => n (F.sub k))).symm

inductive Direction
| horizontal
| vertical

def Direction.proj : Direction → Plane → ℝ
  | .horizontal => Prod.snd
  | .vertical => Prod.fst

lemma Direction.cont (d : Direction) : Continuous d.proj := by
  cases d
  · exact continuous_snd
  · exact continuous_fst

/-- Only a compact part of a straight line needs attention. The
exceptional set after the change may be enlarged away from the line. -/
def LineStep : Prop :=
  ∀ (D B A : Set Plane), IsOpen A → A ⊆ D →
    ∀ (e : D ≃ₜ B) (S : Set D), IsCompact S → S ⊆ over D A →
    (∀ x ∈ over D A, x ∉ S → RegularAt e x) →
    ∀ (d : Direction) (t : ℝ), ∃ (J : Replacement e (over D A)) (T : Set D),
      IsCompact T ∧ T ⊆ over D A ∧ (∀ x ∈ T, d.proj x.val ≠ t) ∧
      ∀ x ∈ over D A, x ∉ T → RegularAt J.g x

lemma split_region (step : LineStep) {A : Set Plane} (o : IsOpen A) (sub : A ⊆ D)
    (d : Direction) (t : ℝ)
    (left : Solvable D B (A ∩ {x | d.proj x < t}))
    (right : Solvable D B (A ∩ {x | t < d.proj x})) : Solvable D B A := by
  intro e S co sa reg
  obtain ⟨J,T,c,s,n,r⟩ := step D B A o sub e S co sa reg d t
  obtain ⟨H,h⟩ := pair_regions J.g (o.inter (isOpen_lt d.cont continuous_const))
    (o.inter (isOpen_lt continuous_const d.cont)) left right
    (disjoint_left.mpr fun x h k => (not_lt.mpr (le_of_lt (show d.proj x < t from h.2))) k.2)
    (fun _ m => m.1) (fun _ m => m.1) c (by
      intro x hx
      rcases lt_or_gt_of_ne (n x hx) with a|a
      · exact Or.inl ⟨s hx,a⟩
      exact Or.inr ⟨s hx,a⟩) r
  exact ⟨J.trans H (Subset.rfl),h⟩

/-- The second planar ingredient concerns just one open rectangle. -/
def BoxStep : Prop :=
  ∀ (D B : Set Plane) (l r a b : ℝ),
    Ioo l r ×ˢ Ioo a b ⊆ D → Solvable D B (Ioo l r ×ˢ Ioo a b)

structure Rect where
  l : ℝ
  r : ℝ
  a : ℝ
  b : ℝ

namespace Rect
def area (R : Rect) := Ioo R.l R.r ×ˢ Ioo R.a R.b
lemma op (R : Rect) : IsOpen R.area := isOpen_Ioo.prod isOpen_Ioo

def squareAt (p : Plane) (r : ℝ) : Rect :=
  ⟨p.1-r,p.1+r,p.2-r,p.2+r⟩

lemma area_square (p : Plane) (r : ℝ) : (squareAt p r).area = ball p r := by
  ext x
  simp only [area,squareAt,mem_prod,mem_Ioo,Metric.mem_ball,Prod.dist_eq,
    Real.dist_eq,max_lt_iff,abs_lt]
  constructor <;> rintro ⟨⟨_,_⟩,_,_⟩ <;> constructor <;> constructor <;> linarith

def cuts (R : Rect) : Set (Direction × ℝ) :=
  {(.vertical,R.l),(.vertical,R.r),(.horizontal,R.a),(.horizontal,R.b)}

lemma finite (R : Rect) : R.cuts.Finite := by unfold cuts; simp

def left (R : Rect) : Direction → ℝ → Rect
  | .vertical,t => { R with r := min R.r t }
  | .horizontal,t => { R with b := min R.b t }

def right (R : Rect) : Direction → ℝ → Rect
  | .vertical,t => { R with l := max R.l t }
  | .horizontal,t => { R with a := max R.a t }

lemma left_eq (R : Rect) (d : Direction) (t : ℝ) :
    (R.left d t).area = R.area ∩ {x | d.proj x < t} := by
  ext x
  cases d <;> simp [area,left,Direction.proj] <;> tauto

lemma right_eq (R : Rect) (d : Direction) (t : ℝ) :
    (R.right d t).area = R.area ∩ {x | t < d.proj x} := by
  ext x
  cases d <;> simp [area,right,Direction.proj] <;> tauto

def SameSide (C : Rect) (s : Direction × ℝ) : Prop :=
  (∀ x ∈ C.area, s.1.proj x < s.2) ∨ (∀ x ∈ C.area, s.2 < s.1.proj x)

lemma SameSide.mono {R T : Rect} {s} (h : SameSide R s) (sub : T.area ⊆ R.area) :
    SameSide T s := h.imp (fun a x m => a x (sub m)) (fun a x m => a x (sub m))

lemma constant_side {R C : Rect} (h : ∀ s ∈ R.cuts, SameSide C s)
    (x : Plane) (m : x ∈ C.area) (u : x ∈ R.area) : C.area ⊆ R.area := by
  have l := (h (.vertical,R.l) (by simp [cuts])).resolve_left
    (fun n => (not_lt.mpr u.1.1.le) (n _ m))
  have r := (h (.vertical,R.r) (by simp [cuts])).resolve_right
    (fun n => (not_lt.mpr u.1.2.le) (n _ m))
  have a := (h (.horizontal,R.a) (by simp [cuts])).resolve_left
    (fun n => (not_lt.mpr u.2.1.le) (n _ m))
  have b := (h (.horizontal,R.b) (by simp [cuts])).resolve_right
    (fun n => (not_lt.mpr u.2.2.le) (n _ m))
  exact fun y hy => ⟨⟨l y hy,r y hy⟩,a y hy,b y hy⟩

lemma subdivision (step : LineStep) {A : Set Plane} (o : IsOpen A) (sub : A ⊆ D)
    {F : Set (Direction × ℝ)} (fin : F.Finite) (R : Rect)
    (base : ∀ C : Rect, C.area ⊆ R.area → (∀ s ∈ F, SameSide C s) →
      Solvable D B (A ∩ C.area)) : Solvable D B (A ∩ R.area) := by
  induction F, fin using Set.Finite.induction_on generalizing R with
  | empty => exact base R (Subset.rfl) (by simp)
  | @insert s F _ f ih =>
    rcases s with ⟨d,t⟩
    apply split_region step (o.inter R.op) (inter_subset_left.trans sub) d t
    · rw [inter_assoc,← left_eq]
      apply ih
      intro C h w
      rw [left_eq] at h
      apply base C (h.trans inter_subset_left)
      rintro s (rfl|m)
      · exact Or.inl (fun x hx => (h hx).2)
      exact w s m
    rw [inter_assoc,← right_eq]
    apply ih
    intro C h w
    rw [right_eq] at h
    apply base C (h.trans inter_subset_left)
    rintro s (rfl|m)
    · exact Or.inr (fun x hx => (h hx).2)
    exact w s m

lemma union_solvable (step : LineStep) (box : BoxStep) {I : Set Rect} (fin : I.Finite)
    (sub : (⋃ R ∈ I, R.area) ⊆ D) (T : Rect) :
    Solvable D B ((⋃ R ∈ I, R.area) ∩ T.area) := by
  apply subdivision step (isOpen_biUnion fun R _ => R.op) sub
    (fin.biUnion (fun R _ => R.finite)) T
  intro C _ h
  by_cases m : ((⋃ R ∈ I, R.area) ∩ C.area).Nonempty
  · obtain ⟨x,hx,xc⟩ := m
    obtain ⟨R,r,u⟩ := mem_iUnion₂.mp hx
    have inc : C.area ⊆ ⋃ R ∈ I, R.area := fun y hy =>
      mem_biUnion r (constant_side (fun s hs => h s (mem_biUnion r hs)) x xc u hy)
    rw [inter_eq_self_of_subset_right inc]
    exact box D B C.l C.r C.a C.b (inc.trans sub)
  rw [not_nonempty_iff_eq_empty.mp m]
  exact fun e _ _ _ _ => ⟨Replacement.same e _,fun _ h => False.elim h⟩
end Rect

lemma solve_of_steps (step : LineStep) (box : BoxStep) : InteriorSmoothing := by
  intro D B A o sub e S co inc reg
  have c := co.image (continuous_subtype_val (p := fun x => x ∈ D))
  have s : Subtype.val '' S ⊆ A := by rintro _ ⟨x,h,rfl⟩; exact inc h
  obtain ⟨r,hr,room⟩ := c.exists_thickening_subset_open o s
  obtain ⟨F,f,hf,cover⟩ := c.elim_finite_subcover_image (b := Subtype.val '' S)
    (c := fun x => ball x r) (fun _ _ => isOpen_ball)
    (fun x hx => mem_biUnion hx (mem_ball_self hr))
  let I := (fun x => Rect.squareAt x r) '' F
  let V := ⋃ R ∈ I, R.area
  have vs : V ⊆ A := by
    intro x hx
    obtain ⟨R,⟨t,h,rfl⟩,m⟩ := mem_iUnion₂.mp hx
    rw [Rect.area_square] at m
    exact room (Metric.mem_thickening_iff.mpr ⟨_,f h,m⟩)
  obtain ⟨d,bd⟩ := c.isBounded.subset_ball 0
  let T := Rect.squareAt 0 d
  have si : S ⊆ over D (V ∩ T.area) := by
    intro x hx
    have h := mem_image_of_mem (Subtype.val : D → Plane) hx
    obtain ⟨y,hy,m⟩ := mem_iUnion₂.mp (cover h)
    refine ⟨mem_biUnion (mem_image_of_mem _ hy) ?_,?_⟩
    · rw [Rect.area_square]; exact m
    unfold T
    rw [Rect.area_square]
    exact bd h
  have sa : over D (V ∩ T.area) ⊆ over D A := fun _ h => vs h.1
  obtain ⟨G,h⟩ := Rect.union_solvable (B := B) step box (I := I) (hf.image _)
    (vs.trans sub) T e S co si (fun x hx => reg x (sa hx))
  refine ⟨⟨G.g,G.K,G.compact,G.sub.trans sa,G.off⟩,fun x hx => ?_⟩
  by_cases m : x ∈ over D (V ∩ T.area)
  · exact h x m
  exact regular_congr (reg x hx (fun k => m (si k))) (G.near (fun k => m (G.sub k))).symm

lemma enclose {K I : Set ℝ} (c : IsCompact K) (o : IsOpen I) (sub : K ⊆ I)
    (x : ℝ) (h : x ∈ K) :
    ∃ a b : ℝ, x ∈ Ioo a b ∧ a ∉ K ∧ b ∉ K ∧ Icc a b ⊆ I := by
  obtain ⟨r,p,w⟩ := c.exists_thickening_subset_open o sub
  obtain ⟨R,b⟩ := c.isBounded.subset_ball x
  obtain ⟨n,hn⟩ := exists_nat_gt (R / (r/2))
  have large := (div_lt_iff₀ (by positivity : 0 < r/2)).mp hn
  have close : ∀ y ∈ K, ∀ z : ℝ, |z-y| < r → z ∈ I := by
    intro y m z l
    exact w (Metric.mem_thickening_iff.mpr ⟨y,m,by rwa [Real.dist_eq]⟩)
  have left : ∃ a : ℝ, a < x ∧ a ∉ K ∧ Icc a x ⊆ I := by
    by_contra! no
    have aux (i : ℕ) : x-i*(r/2) ∈ K ∧ Icc (x-i*(r/2)) x ⊆ I := by
      induction i with
      | zero => simpa using And.intro h (sub h)
      | succ i ih =>
        push_cast
        have s : Icc (x-(i+1:ℝ)*(r/2)) x ⊆ I := by
          intro z hz
          rcases le_total (x-i*(r/2)) z with g|g
          · exact ih.2 ⟨g,hz.2⟩
          exact close _ ih.1 _ (abs_lt.mpr (by constructor <;> linarith [hz.1]))
        refine ⟨?_,s⟩
        by_contra m
        exact no _ (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) m s
    have m := b (aux n).1
    rw [mem_ball,Real.dist_eq,abs_lt] at m
    linarith
  have right : ∃ a : ℝ, x < a ∧ a ∉ K ∧ Icc x a ⊆ I := by
    by_contra! no
    have aux (i : ℕ) : x+i*(r/2) ∈ K ∧ Icc x (x+i*(r/2)) ⊆ I := by
      induction i with
      | zero => simpa using And.intro h (sub h)
      | succ i ih =>
        push_cast
        have s : Icc x (x+(i+1:ℝ)*(r/2)) ⊆ I := by
          intro z hz
          rcases le_total z (x+i*(r/2)) with g|g
          · exact ih.2 ⟨hz.1,g⟩
          exact close _ ih.1 _ (abs_lt.mpr (by constructor <;> linarith [hz.2]))
        refine ⟨?_,s⟩
        by_contra m
        exact no _ (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) m s
    have m := b (aux n).1
    rw [mem_ball,Real.dist_eq,abs_lt] at m
    linarith
  obtain ⟨a,ha,na,sa⟩ := left
  obtain ⟨d,hd,nd,sd⟩ := right
  refine ⟨a,d,⟨ha,hd⟩,na,nd,fun z hz => ?_⟩
  rcases le_total z x with m|m
  · exact sa ⟨hz.1,m⟩
  exact sd ⟨m,hz.2⟩

def Direction.along : Direction → Plane → ℝ
  | .horizontal => Prod.fst
  | .vertical => Prod.snd

def Direction.point : Direction → ℝ → ℝ → Plane
  | .horizontal,t,s => (s,t)
  | .vertical,t,s => (t,s)

lemma Direction.back (d : Direction) {x : Plane} {t : ℝ} (m : d.proj x = t) :
    d.point t (d.along x) = x := by subst t; cases d <;> rfl

def Good (e : D ≃ₜ B) (x : D) := ∀ᶠ y in 𝓝 x, RegularAt e y

def ArcStep : Prop :=
  ∀ (D B A : Set Plane), IsOpen A → A ⊆ D →
    ∀ (e : D ≃ₜ B) (d : Direction) (t a b : ℝ), a < b →
    Icc a b ⊆ d.point t ⁻¹' A →
    (∀ x : D, d.proj x.val = t → d.along x.val = a ∨ d.along x.val = b → Good e x) →
    ∃ J : Replacement e (over D (A ∩ d.along ⁻¹' Ioo a b)),
      ∀ x : D, d.proj x.val = t → d.along x.val ∈ Icc a b → Good J.g x

lemma arcs (step : ArcStep) {A : Set Plane} (o : IsOpen A) (sub : A ⊆ D)
    (d : Direction) (t : ℝ) (K : Set ℝ)
    (reg : ∀ x ∈ over D A, d.proj x.val = t → d.along x.val ∉ K → Good e x)
    (F : Set Plane) (fin : F.Finite)
    (valid : ∀ p ∈ F, p.1 < p.2 ∧ p.1 ∉ K ∧ p.2 ∉ K ∧ Icc p.1 p.2 ⊆ d.point t ⁻¹' A) :
    ∃ J : Replacement e (over D A), ∀ x ∈ over D A, d.proj x.val = t →
      (d.along x.val ∉ K ∨ ∃ p ∈ F, d.along x.val ∈ Ioo p.1 p.2) → Good J.g x := by
  induction F, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨Replacement.same e _,fun x m z h => reg x m z
      (h.resolve_right (by simp))⟩
  | @insert p F np f ih =>
    obtain ⟨G,r⟩ := ih (fun _ h => valid _ (mem_insert_of_mem _ h))
    obtain ⟨l,a,b,s⟩ := valid p (mem_insert _ _)
    obtain ⟨H,h⟩ := step D B A o sub G.g d t p.1 p.2 l s (by
      intro x z m
      have i : d.along x.val ∈ Icc p.1 p.2 ∧ d.along x.val ∉ K := by
        rcases m with m|m
        · rw [m]; exact ⟨left_mem_Icc.mpr l.le,a⟩
        rw [m]; exact ⟨right_mem_Icc.mpr l.le,b⟩
      have q : d.point t (d.along x.val) ∈ A := s i.1
      rw [d.back z] at q
      exact r x q z (Or.inl i.2))
    refine ⟨G.trans H (fun _ m => m.1),fun x m z k => ?_⟩
    by_cases i : d.along x.val ∈ Ioo p.1 p.2
    · exact h x z (Ioo_subset_Icc_self i)
    have w : Good G.g x := by
      apply r x m z
      rcases k with n|⟨q,u,v⟩
      · exact Or.inl n
      rcases mem_insert_iff.mp u with rfl|u
      · exact (i v).elim
      exact Or.inr ⟨q,u,v⟩
    have n : x ∈ H.Kᶜ := fun j => i (H.sub j).2
    filter_upwards [w,H.compact.isClosed.isOpen_compl.mem_nhds n] with y g ny
    exact regular_congr g (H.near ny).symm

lemma line_of_arc (step : ArcStep) : LineStep := by
  intro D B A o sub e S co sa reg d t
  let K := (fun x : D => d.along x.val) '' (S ∩ {x | d.proj x.val = t})
  have c : IsCompact K := (co.inter_right
    (isClosed_eq (d.cont.comp continuous_subtype_val) continuous_const)).image
    ((show Continuous d.along by cases d; exact continuous_fst; exact continuous_snd).comp
      continuous_subtype_val)
  have w : IsOpen (d.point t ⁻¹' A) := o.preimage (by cases d <;> unfold Direction.point <;> fun_prop)
  have s : K ⊆ d.point t ⁻¹' A := by
    rintro _ ⟨x,⟨m,z⟩,rfl⟩
    change d.point t (d.along x.val) ∈ A
    rw [d.back z]
    exact sa m
  let L := {p : Plane | p.1 < p.2 ∧ p.1 ∉ K ∧ p.2 ∉ K ∧ Icc p.1 p.2 ⊆ d.point t ⁻¹' A}
  obtain ⟨F,sf,f,hf⟩ := c.elim_finite_subcover_image (b := L)
    (c := fun p => Ioo p.1 p.2) (fun _ _ => isOpen_Ioo) (by
      intro x hx
      obtain ⟨a,b,m,na,nb,u⟩ := enclose c w s x hx
      exact mem_biUnion (show (a,b) ∈ L from ⟨m.1.trans m.2,na,nb,u⟩) m)
  have ro (x : D) (m : x ∈ over D A) (z : d.proj x.val = t) (n : d.along x.val ∉ K) :
      Good e x := by
    have l : x ∈ Sᶜ := fun a => n ⟨x,⟨a,z⟩,rfl⟩
    filter_upwards [(o.preimage continuous_subtype_val).mem_nhds m,
      co.isClosed.isOpen_compl.mem_nhds l] with y i j
    exact reg y i j
  obtain ⟨J,r⟩ := arcs step o sub d t K ro F f (fun _ h => sf h)
  refine ⟨J,(S ∪ J.K) \ interior {x | RegularAt J.g x},
    (co.union J.compact).diff isOpen_interior,
    sdiff_subset.trans (union_subset sa J.sub),?_,?_⟩
  · intro x m z
    apply m.2
    apply mem_interior_iff_mem_nhds.mpr
    apply r x (union_subset sa J.sub m.1) z
    by_cases n : d.along x.val ∈ K
    · obtain ⟨p,hp,m⟩ := mem_iUnion₂.mp (hf n)
      exact Or.inr ⟨p,hp,m⟩
    exact Or.inl n
  intro x m n
  by_cases i : x ∈ S ∪ J.K
  · exact interior_subset (show x ∈ interior {x | RegularAt J.g x} from
      by_contra fun h => n ⟨i,h⟩)
  exact regular_congr (reg x m (fun h => i (Or.inl h))) (J.near (fun h => i (Or.inr h))).symm

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.Boundary

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
open JointTopology HandleData SurgeryData Topology Set Filter Surgery.TraceCharts

theorem reduce_to_handles {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
    {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
    (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m) (hk : 0 < k) (hq : 0 < q)
    (arc : Boundary.ArcStep) (box : Boundary.BoxStep) : NormalizedPlane C E j :=
  reduce_to_relative_smoothing C E j hk hq
    (Boundary.restore_boundary (Boundary.solve_of_steps (Boundary.line_of_arc arc) box))

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.Boundary
open JointTopology HandleData Topology Set Filter Metric
open Classical

namespace Slab
abbrev Band (r : ℝ) := ℝ × Ioo (-r) r

variable {r w : ℝ} {g : Band r ≃ₜ Band r}

def inside (p : Plane) (r : ℝ) := |p.2| < r
def lift (p : Plane) (h : inside p r) : Band r := (p.1,⟨p.2,abs_lt.mp h⟩)
def val (p : Band r) : Plane := (p.1,p.2.val)
@[simp] lemma val_lift (p : Plane) (h : inside p r) : val (lift p h) = p := rfl
lemma mem (p : Band r) : |p.2.val| < r := abs_lt.mpr p.2.property

def Fixed (g : Band r ≃ₜ Band r) (w : ℝ) :=
  ∀ p : Band r, w ≤ |p.1| → g p = p

lemma Fixed.inv (h : Fixed g w) : Fixed g.symm w :=
  fun p m => g.symm_apply_eq.mpr (h p m).symm

lemma Fixed.stay (h : Fixed g w) (p : Band r) (m : |p.1| < w) : |(g p).1| < w := by
  by_contra! n
  exact m.ne' (by rw [show g p = p from g.injective (h _ n)] at n; exact le_antisymm n m.le)

lemma compact_middle (d : ℝ) (dr : d < r) (w : ℝ) :
    IsCompact {p : Band r | |p.1| ≤ w ∧ |p.2.val| ≤ d} := by
  have c : Continuous (val (r := r)) := by unfold val; fun_prop
  have e : IsEmbedding (val (r := r)) :=
    IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  rw [e.isCompact_iff]
  convert (isCompact_Icc (a := -w) (b := w)).prod (isCompact_Icc (a := -d) (b := d)) using 1
  ext p
  constructor
  · rintro ⟨x,⟨h,k⟩,rfl⟩
    exact ⟨abs_le.mp h,abs_le.mp k⟩
  exact fun h => ⟨lift p (lt_of_le_of_lt (abs_le.mpr h.2) dr),
    ⟨abs_le.mpr h.1,abs_le.mpr h.2⟩,rfl⟩

lemma compact_bound {S : Set (Band r)} (co : IsCompact S) (pos : 0 < r) :
    ∃ d : ℝ, d < r ∧ ∀ p ∈ S, |p.2.val| ≤ d := by
  rcases S.eq_empty_or_nonempty with e|n
  · exact ⟨0,pos,by simp [e]⟩
  obtain ⟨p,_,m⟩ := co.exists_isMaxOn n
    (f := fun x => |x.2.val|) (by fun_prop)
  exact ⟨_,mem p,fun _ h => m h⟩

lemma ends (h : Fixed g w) {d : ℝ} (dp : 0 < d) (dr : d < r) :
    ∃ u : ℝ, u < r ∧ d ≤ u ∧ ∀ p : Band r, u < |p.2.val| →
      d < |(g p).2.val| ∧ |(g p).2.val - p.2.val| < r-d := by
  obtain ⟨u,ur,k⟩ := compact_bound ((compact_middle d dr w).image g.symm.continuous)
    (dp.trans dr)
  refine ⟨max u d,max_lt ur dr,le_max_right _ _,fun p m => ?_⟩
  let f := fun x : ℝ => (g (x,p.2)).2.val
  have c : Continuous f := by unfold f; fun_prop
  have z : f w = p.2.val := by
    unfold f
    rw [h _ (le_abs_self w)]
  have n (x : ℝ) : d < |f x| := by
    by_cases l : |x| < w
    · by_contra! b
      exact (max_lt_iff.mp m).1.not_ge (k (x,p.2)
        ⟨g (x,p.2),⟨(h.stay _ l).le,b⟩,g.symm_apply_apply _⟩)
    unfold f
    rw [h _ (not_lt.mp l)]
    exact (max_lt_iff.mp m).2
  refine ⟨n p.1,abs_lt.mpr ?_⟩
  have v := abs_lt.mp (mem (g p))
  have a := abs_lt.mp (mem p)
  rcases lt_abs.mp (max_lt_iff.mp m).2 with b|b
  · have l : d < (g p).2.val := by
      by_contra! y
      obtain ⟨x,e⟩ := intermediate_value_univ p.1 w c (show d ∈ Icc _ _ from ⟨y,by rw [z]; exact b.le⟩)
      exact (n x).ne (by rw [e,abs_of_pos dp])
    constructor <;> linarith
  have l : (g p).2.val < -d := by
    by_contra! y
    obtain ⟨x,e⟩ := intermediate_value_univ w p.1 c (show -d ∈ Icc _ _ from ⟨by rw [z]; linarith,y⟩)
    exact (n x).ne (by rw [e,abs_neg,abs_of_pos dp])
  constructor <;> linarith

def scale (r a y : ℝ) := min 1 ((r-|y|)/(r-a))

variable {a : ℝ}

lemma scale_pos (ar : a < r) (y : Ioo (-r) r) : 0 < scale r a y := by
  exact lt_min one_pos (div_pos (sub_pos.mpr (abs_lt.mpr y.property)) (sub_pos.mpr ar))

def squeeze (ar : a < r) : Band r ≃ₜ Band r where
  toFun p := (scale r a p.2 * p.1,p.2)
  invFun p := (p.1 / scale r a p.2,p.2)
  left_inv p := Prod.ext (mul_div_cancel_left₀ _ (scale_pos ar p.2).ne') rfl
  right_inv p := Prod.ext (mul_div_cancel₀ _ (scale_pos ar p.2).ne') rfl
  continuous_toFun := by unfold scale; fun_prop (disch := exact (sub_pos.mpr ar).ne')
  continuous_invFun := by
    have c : Continuous (fun p : Band r => scale r a p.2) := by
      unfold scale; fun_prop (disch := exact (sub_pos.mpr ar).ne')
    exact (continuous_fst.div c (fun p => (scale_pos ar p.2).ne')).prodMk continuous_snd

def conj (ar : a < r) (g : Band r ≃ₜ Band r) :=
  (squeeze ar).symm.trans (g.trans (squeeze ar))

lemma core (ar : a < r) (p : Band r) (m : |p.2.val| ≤ a) : squeeze ar p = p := by
  have s : scale r a p.2 = 1 :=
    min_eq_left ((one_le_div (sub_pos.mpr ar)).mpr (by linarith))
  exact Prod.ext (show scale r a p.2 * p.1 = p.1 by rw [s,one_mul]) rfl

lemma core_conj (ar : a < r) (p : Band r) (m : |p.2.val| ≤ a) (n : |(g p).2.val| ≤ a) :
    conj ar g p = g p := by
  change squeeze ar (g ((squeeze ar).symm p)) = _
  rw [(squeeze ar).symm_apply_eq.mpr (core ar p m).symm,core ar _ n]

lemma fixed_conj (ar : a < r) (h : Fixed g w) : Fixed (conj ar g) w := by
  intro p m
  let q := (squeeze ar).symm p
  have eq : squeeze ar q = p := (squeeze ar).apply_symm_apply p
  have k : w ≤ |q.1| := calc
    _ ≤ |p.1| := m
    _ = |scale r a q.2 * q.1| := congrArg (fun x : Band r => |x.1|) eq.symm
    _ ≤ |q.1| := by
      rw [abs_mul,abs_of_pos (scale_pos ar q.2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)
  change squeeze ar (g q) = p
  rw [h q k,eq]

lemma small (rp : 0 < r) (wp : 0 < w) (ar : a < r) (h : Fixed g w)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ u : ℝ, u < r ∧ ∀ p : Band r, u < |p.2.val| →
      dist (val (conj ar g p)) (val p) < ε := by
  have v : 0 < (ε/2/w)*(r-a) := mul_pos (by positivity) (sub_pos.mpr ar)
  obtain ⟨d,l,b⟩ := exists_between
    (max_lt (max_lt rp (show r-ε < r by linarith)) (show r-(ε/2/w)*(r-a) < r by linarith))
  obtain ⟨⟨dp,j⟩,k⟩ := (and_congr_left' (max_lt_iff)).mp (max_lt_iff.mp l)
  obtain ⟨u,ur,du,n⟩ := ends h dp b
  have t (q : Band r) (m : d < |q.2.val|) (z : |q.1| < w) :
      |(squeeze ar q).1| < ε/2 := by
    change |scale r a q.2 * q.1| < _
    rw [abs_mul,abs_of_pos (scale_pos ar q.2)]
    refine (mul_le_mul_of_nonneg_left z.le (scale_pos ar q.2).le).trans_lt ?_
    exact (lt_div_iff₀ wp).mp (lt_of_le_of_lt (min_le_right _ _)
      ((div_lt_iff₀ (sub_pos.mpr ar)).mpr (by linarith)))
  refine ⟨u,ur,fun p m => ?_⟩
  let q := (squeeze ar).symm p
  have eq : squeeze ar q = p := (squeeze ar).apply_symm_apply p
  change dist (val (squeeze ar (g q))) (val p) < ε
  rw [← eq]
  by_cases z : |q.1| < w
  · obtain ⟨i,s⟩ := n q m
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨(abs_sub _ _).trans_lt (by
      change |(squeeze ar (g q)).1| + |(squeeze ar q).1| < ε
      linarith [t _ i (h.stay _ z),t q (du.trans_lt m) z]),s.trans (by linarith)⟩
  rw [h q (not_lt.mp z),dist_self]
  exact ep

def extend (g : Band r ≃ₜ Band r) (p : Plane) : Plane :=
  if m : inside p r then val (g (lift p m)) else p

lemma left (g : Band r ≃ₜ Band r) (p : Plane) : extend g.symm (extend g p) = p := by
  by_cases m : inside p r
  · have n : inside (val (g (lift p m))) r := mem _
    unfold extend
    rw [dite_eq_left m,dite_eq_left n]
    change val (g.symm (g (lift p m))) = p
    rw [g.symm_apply_apply]; rfl
  unfold extend
  rw [dite_eq_right m,dite_eq_right m]

lemma lift_cont {p : Plane} (m : inside p r) :
    ∀ᶠ q in 𝓝 p, inside q r :=
  (continuous_snd.abs.continuousAt.eventually (gt_mem_nhds m))

lemma extend_cont (rp : 0 < r) (wp : 0 < w) (ar : a < r) (h : Fixed g w) :
    Continuous (extend (conj ar g)) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases m : inside p r
  · let f := fun q => if n : inside q r then lift q n else lift p m
    have c : ContinuousAt f p := by
      refine ContinuousAt.prodMk (f := fun q => (f q).1) (g := fun q => (f q).2) ?_ ?_
      · apply continuous_fst.continuousAt.congr
        filter_upwards [lift_cont m] with q n
        simp [f,n,lift]
      apply IsEmbedding.subtypeVal.continuousAt_iff.mpr
      apply continuous_snd.continuousAt.congr
      filter_upwards [lift_cont m] with q n
      simp [f,n,lift]
    have v : Continuous (val (r := r)) := by unfold val; fun_prop
    apply (v.continuousAt.comp ((conj ar g).continuous.continuousAt.comp c)).congr
    filter_upwards [lift_cont m] with q n
    simp [extend,f,n]
  rw [ContinuousAt,show extend (conj ar g) p = p from dite_eq_right m]
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨u,b,s⟩ := small rp wp ar h (half_pos ep)
  have l : u < |p.2| := b.trans_le (not_lt.mp m)
  filter_upwards [ball_mem_nhds p (half_pos ep),
    continuous_snd.abs.continuousAt.eventually (lt_mem_nhds l)] with q k n
  apply lt_of_le_of_lt (dist_triangle _ q _)
  have v : dist (extend (conj ar g) q) q < ε/2 := by
    unfold extend
    split
    next i => exact s (lift q i) n
    next => rw [dist_self]; exact half_pos ep
  exact (add_lt_add v (mem_ball.mp k)).trans_eq (add_halves ε)

def confined (rp : 0 < r) (wp : 0 < w) (ar : a < r) (h : Fixed g w) : Plane ≃ₜ Plane where
  toFun := extend (conj ar g)
  invFun := extend (conj ar g.symm)
  left_inv := left (conj ar g)
  right_inv := left (conj ar g.symm)
  continuous_toFun := extend_cont rp wp ar h
  continuous_invFun := extend_cont rp wp ar h.inv

def block (w r : ℝ) := Icc (-w) w ×ˢ Icc (-r) r

lemma confine (rp : 0 < r) (wp : 0 < w) (h : Fixed g w) :
    ∃ G : Plane ≃ₜ Plane, (∀ x ∉ block w r, G x = x) ∧
      ∀ p : Plane, p.2 = 0 → G =ᶠ[𝓝 p] extend g := by
  obtain ⟨u,b,l⟩ := compact_bound ((compact_middle 0 rp w).image g.continuous) rp
  obtain ⟨a,i,ar⟩ := exists_between (max_lt b rp)
  obtain ⟨ua,ap⟩ := max_lt_iff.mp i
  refine ⟨confined rp wp ar h,fun x n => ?_,fun p z => ?_⟩
  · change extend _ _ = _
    unfold extend
    split
    next m =>
      rw [fixed_conj ar h _ (show w ≤ |x.1| by
        by_contra! k
        exact n ⟨abs_le.mp k.le,abs_le.mp (le_of_lt m)⟩)]
      rfl
    next => rfl
  have m : inside p r := by unfold inside; rwa [z,abs_zero]
  have k : |(g (lift p m)).2.val| < a := by
    by_cases e : w ≤ |p.1|
    · rw [h _ e]
      change |p.2| < _
      rwa [z,abs_zero]
    exact (l _ ⟨lift p m,⟨(not_le.mp e).le,show |p.2| ≤ 0 by simp [z]⟩,rfl⟩).trans_lt ua
  have y : |(lift p m).2.val| < a := by change |p.2| < a; rwa [z,abs_zero]
  have t : ∀ᶠ q in 𝓝 (lift p m), |q.2.val| < a ∧ |(g q).2.val| < a :=
    ((show Continuous (fun q : Band r => |q.2.val|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds y)).and ((show Continuous (fun q : Band r => |(g q).2.val|) by
        fun_prop).continuousAt.eventually (gt_mem_nhds k))
  have v : Continuous (val (r := r)) := by unfold val; fun_prop
  have emb : IsEmbedding (val (r := r)) := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  obtain ⟨s,sub,o,ms⟩ := _root_.mem_nhds_iff.mp t
  obtain ⟨V,vo,eq⟩ := emb.isInducing.isOpen_iff.mp o
  rw [← eq] at ms sub
  filter_upwards [lift_cont m,vo.mem_nhds (show p ∈ V from ms)] with q n qv
  change extend (conj ar g) q = _
  have u := sub (show lift q n ∈ val ⁻¹' V from qv)
  unfold extend
  rw [dite_eq_left n,dite_eq_left n,core_conj ar _ u.1.le u.2.le]

end Slab

variable {D B U : Set Plane}

abbrev incl (s : U ⊆ D) : U → D := Set.inclusion s

lemma restrict_tests (s : U ⊆ D) {f : D → B} {x : U}
    (h : testsContinuous f (incl s x)) : testsContinuous (f ∘ incl s) x := by
  intro n A p z e c
  exact h n A (incl s ∘ p) z (congrArg (incl s) e)
    ((continuous_inclusion s).continuousAt.comp c)

lemma extend_tests (s : U ⊆ D) (o : IsOpen U) {f : D ≃ₜ B}
    {x : U} {l : U → B} (h : testsContinuous l x)
    (m : f ∘ incl s =ᶠ[𝓝 x] l) : RegularAt f (incl s x) := by
  apply testsContinuous.matches _ f.isEmbedding
  intro n A p z e c
  let t : A → U := fun y => if k : (p y).val ∈ U then ⟨(p y).val,k⟩ else x
  have ev : incl s ∘ t =ᶠ[𝓝 z] p := by
    filter_upwards [(continuous_subtype_val.continuousAt.comp c).eventually
      (o.mem_nhds (show (p z).val ∈ U by rw [e]; exact x.property))] with y hy
    exact Subtype.ext (by simp [t,show (p y).val ∈ U from hy,incl])
  have t0 : t z = x := Subtype.ext (congrArg (Subtype.val : D → Plane) (ev.self_of_nhds.trans e))
  have ct : ContinuousAt t z :=
    IsEmbedding.subtypeVal.continuousAt_iff.mpr
      (continuous_subtype_val (p := fun y => y ∈ D) |>.continuousAt.comp (c.congr ev.symm))
  have a : Subtype.val ∘ p =ᶠ[𝓝 z] Subtype.val ∘ t := ev.symm.fun_comp Subtype.val
  refine Iff.trans ?_ (((h.congr m.symm) n A t z t0 ct).trans (show ambient Subtype.val A ((f ∘ incl s) ∘ t) z ↔ ambient Subtype.val A (f ∘ p) z from
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun _ => ((ev.fun_comp f).fun_comp Subtype.val).congr_right))
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ => a.congr_right

namespace Insert
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {j : X → Y}

def useMap (j : X → Y) (g : X ≃ₜ X) (y : Y) :=
  if m : y ∈ range j then j (g (Classical.choose m)) else y

lemma onRange (e : IsOpenEmbedding j) (g : X ≃ₜ X) (x : X) :
    useMap j g (j x) = j (g x) := by
  have m := mem_range_self (f := j) x
  rw [useMap,dite_eq_left m,e.injective (Classical.choose_spec m)]

lemma inverse (e : IsOpenEmbedding j) (g : X ≃ₜ X) :
    Function.LeftInverse (useMap j g.symm) (useMap j g) := by
  intro y
  by_cases m : y ∈ range j
  · obtain ⟨x,rfl⟩ := m
    rw [onRange e,onRange e,g.symm_apply_apply]
  unfold useMap
  rw [dite_eq_right m,dite_eq_right m]

variable {K : Set Y} {g : X ≃ₜ X}

lemma outside (e : IsOpenEmbedding j) (h : ∀ x, j x ∉ K → g x = x) :
    ∀ y ∉ K, useMap j g y = y := by
  intro y n
  by_cases m : y ∈ range j
  · obtain ⟨x,rfl⟩ := m
    rw [onRange e,h _ n]
  exact dite_eq_right m

lemma cont (e : IsOpenEmbedding j) (k : IsClosed K) (s : K ⊆ range j)
    (h : ∀ x, j x ∉ K → g x = x) : Continuous (useMap j g) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases m : y ∈ K
  · obtain ⟨x,rfl⟩ := s m
    rw [ContinuousAt,← e.map_nhds_eq,Filter.tendsto_map'_iff]
    have a : useMap j g ∘ j = j ∘ g := funext (onRange e g)
    rw [a,onRange e]
    exact (e.continuous.comp g.continuous).continuousAt
  apply continuousAt_id.congr
  filter_upwards [k.isOpen_compl.mem_nhds m] with z n
  exact (outside e h _ n).symm

def homeo (e : IsOpenEmbedding j) (k : IsClosed K) (s : K ⊆ range j)
    (h : ∀ x, j x ∉ K → g x = x) : Y ≃ₜ Y where
  toFun := useMap j g
  invFun := useMap j g.symm
  left_inv := inverse e g
  right_inv := inverse e g.symm
  continuous_toFun := cont e k s h
  continuous_invFun := cont e k s fun x m => g.symm_apply_eq.mpr (h x m).symm

end Insert

lemma box_step : BoxStep := by
  intro D B l r a b s e S co inc reg
  let U := Ioo l r ×ˢ Ioo a b
  have o : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have im : Subtype.val '' S ⊆ U := by rintro _ ⟨x,h,rfl⟩; exact inc h
  by_cases ne : U.Nonempty
  swap
  · exact ⟨Replacement.same e _,fun x m => (ne ⟨x.val,m⟩).elim⟩
  obtain ⟨y,hy⟩ := ne
  have j := IsOpenEmbedding.inclusion s (o.preimage continuous_subtype_val)
  obtain ⟨g,K,ck,ku,h,t⟩ := plane_disk_smoothing l r a b
    (hy.1.1.trans hy.1.2) (hy.2.1.trans hy.2.2)
    B (e ∘ incl s) (e.isEmbedding.comp j.isEmbedding) _
    (co.image continuous_subtype_val) im (fun x n d A p z m =>
      reg (incl s x) x.property (fun q => n (mem_image_of_mem _ q))
        d A (incl s ∘ p) z (congrArg (incl s) m))
  have cp : IsCompact (over D K) := by
    rw [Subtype.isCompact_iff,over,image_preimage_eq_inter_range,Subtype.range_val,
      inter_eq_self_of_subset_left (ku.trans s)]
    exact ck
  have sub : over D K ⊆ range (incl s) :=
    fun x m => ⟨⟨x.val,ku m⟩,rfl⟩
  let G := Insert.homeo j cp.isClosed sub h
  refine ⟨⟨G.trans e,_,cp,fun _ m => ku m,fun x n =>
    congrArg e (Insert.outside j (K := over D K) h x n)⟩,fun x m => ?_⟩
  exact extend_tests s o (x := ⟨x.val,m⟩) (l := e ∘ incl s ∘ g)
    (fun d A p z a _ => t _ d A p z a) (Eventually.of_forall fun y =>
    congrArg e (Insert.onRange j g y))

namespace Slab

/-- Extend the change of a rectangle first over the infinite strip, then over
the plane. Its germ along the center line is unaltered. -/
lemma localize (F : Plane ≃ₜ Plane) (o : IsOpen U) {u v r : ℝ} (rp : 0 < r)
    (up : 0 < u) (uv : u < v)
    (desc : ∀ p, p ∈ U ↔ |(F p).1| < v ∧ |(F p).2| < r)
    (g : U ≃ₜ U) (fix : ∀ x : U, u ≤ |(F x.val).1| → g x = x) :
    ∃ G : Plane ≃ₜ Plane, (∀ x, F x ∉ block u r → G x = x) ∧
      ∀ x : U, (F x.val).2 = 0 → G ∘ Subtype.val =ᶠ[𝓝 x] Subtype.val ∘ g := by
  let j : U → Band r := fun x => lift (F x.val) ((desc _).mp x.property).2
  have ev : IsOpenEmbedding (val (r := r)) :=
    IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
  have ej : IsOpenEmbedding j := ev.of_comp j
    (F.isOpenEmbedding.comp o.isOpenEmbedding_subtypeVal)
  let K := {p : Band r | |p.1| ≤ u}
  have ck : IsClosed K := isClosed_le continuous_fst.abs continuous_const
  have sk : K ⊆ range j := by
    intro p hp
    have m : F.symm (val p) ∈ U := by
      rw [desc,F.apply_symm_apply]
      exact ⟨lt_of_le_of_lt hp uv,mem p⟩
    refine ⟨⟨_,m⟩,ev.injective ?_⟩
    exact F.apply_symm_apply _
  have h (x) (n : j x ∉ K) : g x = x :=
    fix x (le_of_not_ge n)
  let k := Insert.homeo ej ck sk h
  have z : Fixed k u := by
    intro p m
    by_cases q : p ∈ range j
    · obtain ⟨x,rfl⟩ := q
      change Insert.useMap j g (j x) = _
      rw [Insert.onRange ej,fix x m]
    exact dite_eq_right q
  obtain ⟨H,off,near⟩ := confine rp up z
  refine ⟨F.trans (H.trans F.symm),fun x n => ?_,fun x m => ?_⟩
  · change F.symm (H (F x)) = x
    rw [off _ n,F.symm_apply_apply]
  filter_upwards [((F.continuous.comp continuous_subtype_val).continuousAt
    (x := x)).eventually (near _ m)] with y hy
  change F.symm (H (F y.val)) = (g y).val
  change H (F y.val) = extend k (F y.val) at hy
  rw [hy,extend,dite_eq_left (show inside (F y.val) r from ((desc _).mp y.property).2)]
  change F.symm (val (Insert.useMap j g (j y))) = _
  rw [Insert.onRange ej]
  exact F.symm_apply_apply _

end Slab

namespace Direction

def coords (d : Direction) (c t : ℝ) : Plane ≃ₜ Plane where
  toFun p := (d.along p - c, d.proj p - t)
  invFun p := d.point (p.2+t) (p.1+c)
  left_inv p := by cases d <;> simp [along,proj,point]
  right_inv p := by cases d <;> simp [along,proj,point]
  continuous_toFun := by cases d <;> simp only [along,proj] <;> fun_prop
  continuous_invFun := by cases d <;> simp only [point] <;> fun_prop

def rect (d : Direction) (c t v r : ℝ) : Set Plane :=
  {x | |d.along x - c| < v ∧ |d.proj x - t| < r}

lemma rect_open (d : Direction) (c t v r : ℝ) : IsOpen (d.rect c t v r) := by
  have a : Continuous d.along := by cases d; exact continuous_fst; exact continuous_snd
  exact (isOpen_lt (a.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (d.cont.sub continuous_const).abs continuous_const)

lemma rect_eq (d : Direction) (c t : ℝ) {v r : ℝ} (vp : 0 < v) (rp : 0 < r) :
    ∃ l h a b : ℝ, l < h ∧ a < b ∧
      ((d.along = Prod.fst ∧ l = c-v ∧ h = c+v) ∨
       (d.along = Prod.snd ∧ a = c-v ∧ b = c+v)) ∧
      d.rect c t v r = Ioo l h ×ˢ Ioo a b := by
  have eq (x y z : ℝ) : |x-y| < z ↔ x ∈ Ioo (y-z) (y+z) := by
    rw [abs_lt,mem_Ioo]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  cases d
  · refine ⟨c-v,c+v,t-r,t+r,by linarith,by linarith,Or.inl ⟨rfl,rfl,rfl⟩,?_⟩
    ext p
    simp only [rect,mem_ofPred_eq,along,proj,eq,mem_prod]
  refine ⟨t-r,t+r,c-v,c+v,by linarith,by linarith,Or.inr ⟨rfl,rfl,rfl⟩,?_⟩
  ext p
  simp only [rect,mem_ofPred_eq,along,proj,eq,mem_prod,and_comm]

lemma distance (d : Direction) (x : Plane) (s t : ℝ) :
    dist x (d.point t s) = max |d.along x - s| |d.proj x - t| := by
  cases d <;> simp [point,proj,along,Prod.dist_eq,Real.dist_eq,max_comm]

/-- Compactness gives room for a thin rectangle. At either end choose
the transverse radius and the length of the fixed band simultaneously. -/
lemma choose_rect {A : Set Plane} (o : IsOpen A) (sub : A ⊆ D) (e : D ≃ₜ B)
    (d : Direction) (c t : ℝ) {v : ℝ} (vp : 0 < v)
    (room : Icc (c-v) (c+v) ⊆ d.point t ⁻¹' A)
    (reg : ∀ x : D, d.proj x.val = t →
      d.along x.val = c-v ∨ d.along x.val = c+v → Good e x) :
    ∃ r w : ℝ, 0 < r ∧ 0 < w ∧ w < v ∧
      (∀ p, |d.along p-c| ≤ v → |d.proj p-t| ≤ r → p ∈ A) ∧
      ∀ x : D, x.val ∈ d.rect c t v r → w ≤ |d.along x.val-c| → RegularAt e x := by
  have pt : Continuous (d.point t) := by cases d <;> unfold point <;> fun_prop
  have ci := (isCompact_Icc (a := c-v) (b := c+v)).image pt
  obtain ⟨δ,pos,hδ⟩ := ci.exists_thickening_subset_open o (image_subset_iff.mpr room)
  have edge (s : ℝ) (hs : s = c-v ∨ s = c+v) :
      ∃ ε > 0, ∀ x : D, dist x.val (d.point t s) < ε → RegularAt e x := by
    have m : s ∈ Icc (c-v) (c+v) := by
      rcases hs with rfl|rfl <;> constructor <;> linarith
    let x : D := ⟨d.point t s, sub (room m)⟩
    obtain ⟨ε,p,h⟩ := Metric.mem_nhds_iff.mp
      (reg x (by change d.proj (d.point t s) = t; cases d <;> rfl)
        (by change d.along (d.point t s) = _ ∨ _
            rw [show d.along (d.point t s) = s by cases d <;> rfl]; exact hs))
    exact ⟨ε,p,fun _ n => h (mem_ball.mpr n)⟩
  obtain ⟨a,ap,ha⟩ := edge _ (Or.inl rfl)
  obtain ⟨b,bp,hb⟩ := edge _ (Or.inr rfl)
  obtain ⟨r,rp,z⟩ := exists_between (lt_min (lt_min pos vp) (lt_min ap bp))
  obtain ⟨i,j⟩ := lt_min_iff.mp z
  obtain ⟨rd,rv⟩ := lt_min_iff.mp i
  obtain ⟨ra,rb⟩ := lt_min_iff.mp j
  refine ⟨r,v-r,rp,by linarith,by linarith,?_,?_⟩
  · intro x m n
    obtain ⟨l,h⟩ := abs_le.mp m
    refine hδ (Metric.mem_thickening_iff.mpr
      ⟨_,mem_image_of_mem (d.point t) (show d.along x ∈ Icc (c-v) (c+v) from
        ⟨by linarith,by linarith⟩),?_⟩)
    rw [d.distance,sub_self,abs_zero]
    exact max_lt pos (n.trans_lt rd)
  intro x m n
  obtain ⟨l,h⟩ := abs_lt.mp m.1
  rcases le_abs.mp n with k|k
  · apply hb
    rw [d.distance]
    exact max_lt (abs_lt.mpr ⟨by linarith,by linarith⟩) (m.2.trans rb)
  apply ha
  rw [d.distance]
  exact max_lt (abs_lt.mpr ⟨by linarith,by linarith⟩) (m.2.trans ra)

lemma smooth_rect {d : Direction} {c t v r w : ℝ} (rp : 0 < r) (wp : 0 < w) (wv : w < v)
    (s : d.rect c t v r ⊆ D) (e : D ≃ₜ B)
    (reg : ∀ x : D, x.val ∈ d.rect c t v r → w ≤ |d.along x.val-c| → RegularAt e x) :
    ∃ (g : d.rect c t v r ≃ₜ d.rect c t v r) (u : ℝ), w < u ∧ u < v ∧
      (∀ x : d.rect c t v r, u ≤ |d.along x.val-c| → g x = x) ∧
      ∀ x, testsContinuous (e ∘ incl s ∘ g) x := by
  obtain ⟨l,h,a,b,lh,ab,axes,eq⟩ := d.rect_eq c t (wp.trans wv) rp
  have o := d.rect_open c t v r
  generalize d.rect c t v r = U at *
  subst U
  have j := IsOpenEmbedding.inclusion s (o.preimage continuous_subtype_val)
  obtain ⟨g,u,i,k,f,z⟩ := plane_strip_smoothing l h a b lh ab B
    (e ∘ incl s) (e.isEmbedding.comp j.isEmbedding) d.along c v w wp wv axes
    (fun x m n A p y q => reg (incl s x) x.property m n A (incl s ∘ p) y (congrArg (incl s) q))
  exact ⟨g,u,i,k,f,fun x n A p y q _ => z x n A p y q⟩

end Direction

lemma supported {A K : Set Plane} (sub : A ⊆ D) (k : K ⊆ A) (ck : IsCompact K)
    (G : Plane ≃ₜ Plane) (off : ∀ x ∉ K, G x = x) (e : D ≃ₜ B) :
    ∃ J : Replacement e (over D A), J.K = over D K ∧
      ∀ x : D, (e.symm (J.g x)).val = G x.val := by
  have m (x : Plane) : x ∈ D ↔ G x ∈ D := by
    by_cases p : G x ∈ K
    · have q : x ∈ K := by
        by_contra h
        rw [off _ h] at p
        exact h p
      exact iff_of_true (sub (k q)) (sub (k p))
    rw [G.injective (off _ p)]
  have c : IsCompact (over D K) := by
    rw [Subtype.isCompact_iff,over,image_preimage_eq_inter_range,Subtype.range_val,
      inter_eq_self_of_subset_left (k.trans sub)]
    exact ck
  let H : D ≃ₜ D := G.subtype m
  refine ⟨⟨H.trans e,_,c,fun _ n => k n,fun x n =>
    congrArg e (Subtype.ext (off x.val n))⟩,rfl,fun x => ?_⟩
  change (e.symm (e (H x))).val = _
  rw [e.symm_apply_apply]; rfl

lemma good_germ (s : U ⊆ D) (o : IsOpen U) {f : D ≃ₜ B}
    {x : U} {l : U → B} (h : ∀ y, testsContinuous l y)
    (m : f ∘ incl s =ᶠ[𝓝 x] l) : Good f (incl s x) := by
  have j := IsOpenEmbedding.inclusion s (o.preimage continuous_subtype_val)
  unfold Good
  rw [← j.map_nhds_eq]
  exact eventually_map.mpr ((eventually_eventually_nhds.mpr m).mono
    (fun y n => extend_tests s o (h y) n))

/-- Apply the strip smoothing result on a thin open rectangle around the
interior of the segment. Confinement leaves both endpoints untouched. -/
lemma arc_centered {A : Set Plane} (o : IsOpen A) (sub : A ⊆ D) (e : D ≃ₜ B)
    (d : Direction) (c t : ℝ) {v : ℝ} (vp : 0 < v)
    (room : Icc (c-v) (c+v) ⊆ d.point t ⁻¹' A)
    (reg : ∀ x : D, d.proj x.val = t →
      d.along x.val = c-v ∨ d.along x.val = c+v → Good e x) :
    ∃ J : Replacement e (over D (A ∩ d.along ⁻¹' Ioo (c-v) (c+v))),
      ∀ x : D, d.proj x.val = t → d.along x.val ∈ Icc (c-v) (c+v) → Good J.g x := by
  obtain ⟨r,w,rp,wp,wv,box,edge⟩ := d.choose_rect o sub e c t vp room reg
  let F := d.coords c t
  let U := d.rect c t v r
  have ou := d.rect_open c t v r
  have s : U ⊆ D := fun p m => sub (box p m.1.le m.2.le)
  obtain ⟨g,u,wu,uv,h,z⟩ := Direction.smooth_rect rp wp wv s e edge
  obtain ⟨G,off,near⟩ := Slab.localize F ou rp (wp.trans wu) uv (fun p => Iff.rfl) g h
  let K := F ⁻¹' Slab.block u r
  have k : K ⊆ A ∩ d.along ⁻¹' Ioo (c-v) (c+v) := by
    intro p m
    have a : |d.along p-c| < v := (abs_le.mpr m.1).trans_lt uv
    obtain ⟨l,b⟩ := abs_lt.mp a
    exact ⟨box p a.le (abs_le.mpr m.2),show d.along p ∈ Ioo (c-v) (c+v) from ⟨by linarith,by linarith⟩⟩
  have ck : IsCompact K := F.isClosedEmbedding.isCompact_preimage
    (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨J,eq,formula⟩ := supported (inter_subset_left.trans sub) k ck G off e
  refine ⟨J,fun x m n => ?_⟩
  by_cases i : d.along x.val ∈ Ioo (c-v) (c+v)
  · have j : x.val ∈ U := ⟨abs_lt.mpr ⟨by linarith [i.1],by linarith [i.2]⟩,
      by rw [m,sub_self,abs_zero]; exact rp⟩
    let y : U := ⟨x.val,j⟩
    apply good_germ s ou (f := J.g) (x := y) z
    have b : (F y.val).2 = 0 := sub_eq_zero.mpr m
    filter_upwards [near y b] with p hp
    apply e.symm.injective
    change e.symm (J.g (incl s p)) = e.symm (e (incl s (g p)))
    rw [e.symm_apply_apply]
    exact Subtype.ext ((formula _).trans hp)
  have nx : x ∉ J.K := by
    rw [eq]
    exact fun q => i (k q).2
  have v := reg x m (by
    obtain ⟨l,h⟩ := n
    rw [mem_Ioo] at i
    rcases le_iff_eq_or_lt.mp l with l|l
    · exact Or.inl l.symm
    exact Or.inr (h.eq_or_lt.resolve_right (fun b => i ⟨l,b⟩)))
  filter_upwards [v,J.compact.isClosed.isOpen_compl.mem_nhds nx] with y hy ny
  exact regular_congr hy (J.near ny).symm

lemma arc_step : ArcStep := by
  intro D B A o sub e d t a b hab room reg
  have h := arc_centered o sub e d ((a+b)/2) t (show 0 < (b-a)/2 by linarith)
  rw [show (a+b)/2-(b-a)/2 = a by ring,show (a+b)/2+(b-a)/2 = b by ring] at h
  exact h room reg

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.Boundary

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
open JointTopology HandleData SurgeryData Topology Set Filter Surgery.TraceCharts

theorem plane_extension {X : Type} [TopologicalSpace X] [T2Space X] {d k q m : ℕ}
    {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
    (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m) (hk : 0 < k) (hq : 0 < q) :
    NormalizedPlane C E j :=
  reduce_to_handles C E j hk hq Boundary.arc_step Boundary.box_step

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original
