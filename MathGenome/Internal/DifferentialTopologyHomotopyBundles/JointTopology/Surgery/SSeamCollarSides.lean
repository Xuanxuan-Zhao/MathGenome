import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSeamGeometry
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelWallComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelRimAlignment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstSeam
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFaceExtension
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstRelative
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstReduction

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
  (G : UnionSpace w.transition) (c : Collared C) (h : Room w r)

namespace Sides
variable {U : Set Plane} (inc : U ⊆ angle r)

def pars (inc : U ⊆ angle r) (e : Width) : Rim k (q+1) × U → Param k q p.r e r :=
  Prod.map id (Set.inclusion (inc.trans (angle_sub p.r e r)))

def paramMap (x : Rim k (q+1) × U) :=
  (modelTube G h (decode p h.small (pars (p:=p) inc p.w x))).val

def view (p : Prepared S.endMap N) (x : Rim k (q+1) × U) :=
  (cutoff p.r).put p.axes (x.1.1.val,x.1.2.val,x.2.val)

include h inc in
lemma view_facts
    (x : Rim k (q+1) × U) :
    normals (view p x) = x.2.val ∧ view p x ∈ w.main := by
  have hn := ((cutoff p.r).put_facts p.axes (valid_coords h.small (pars (p:=p) inc p.w x))).2.2.1
  have he : normals (view p x) = x.2.val := hn
  exact ⟨he,h.inside _ (by rw [he];exact (inc x.2.property).1)⟩

lemma pm_emb : IsEmbedding (paramMap G h inc) := by
  have hp : IsEmbedding (pars (p:=p) inc p.w) :=
    IsEmbedding.id.prodMap (IsEmbedding.inclusion (inc.trans (angle_sub p.r p.w r)))
  exact IsEmbedding.subtypeVal.comp ((modelTube_open G h).isEmbedding.comp
    ((tubeEquiv p p.w h.small).symm.isEmbedding.comp hp))

lemma pm_test {m} (s : Set (ModelData.Euclidean m)) (f : s → Rim k (q+1) × U) (z : s) :
    seamPlots k (q+1) U s f z ↔ plots G s (paramMap G h inc ∘ f) z := by
  let t := decode p h.small ∘ pars (p:=p) inc p.w ∘ f
  refine Iff.trans ?_ (modelTube_test G h _ m s t z rfl)
  have eq : encode (p:=p) h.small (e:=p.w) ∘ t = pars (p:=p) inc p.w ∘ f :=
    funext fun y => (tubeEquiv p p.w h.small).apply_symm_apply _
  have ht := tube_test h.small (t z) m s t z rfl
  rw [eq] at ht
  exact ht.symm

lemma incL (r : ℝ) : leftHalf r ⊆ angle r := fun _ h => ⟨h.1,.inl h.2⟩
lemma incR (r : ℝ) : quadrant r ⊆ angle r := fun _ h => ⟨h.1,.inr h.2.2⟩

lemma l_exists (x : Half k (q+1) r) :
    ∃ t, inward G c.right t = paramMap G h (incL r) x := by
  apply (lower_range S p G c _).mpr
  unfold paramMap modelTube
  rw [height_chart]
  change (view p x).2.1 ≤ 0
  have he : -(view p x).2.1 = x.2.val.1 :=
    congrArg Prod.fst (view_facts h (incL r) x).1
  linarith [x.2.property.2]

lemma r_exists (x : Quarter k (q+1) r) :
    ∃ t, handleIn S p G t = paramMap G h (incR r) x := by
  have he := (view_facts h (incR r) x).1
  have ha : -(view p x).2.1 = x.2.val.1 := congrArg Prod.fst he
  have hb : P (view p x) = x.2.val.2 := congrArg Prod.snd he
  have hh : view p x ∈ range (fun v : Handle k (q+1) => block p.axes (v.1.val,v.2.val)) := by
    rw [(handleChart p.axes).2.2]
    exact ⟨by linarith [x.2.property.2.1],hb.symm ▸ x.2.property.2.2⟩
  obtain ⟨v,hv⟩ := hh
  exact ⟨v,congrArg G.chart (Subtype.ext hv)⟩

def l (x : Half k (q+1) r) := (l_exists G c h x).choose
def m (x : Quarter k (q+1) r) := (r_exists G h x).choose
def sideL := c.right.j ∘ l G c h
lemma l_eq (x : Half k (q+1) r) :
    inward G c.right (l G c h x) = paramMap G h (incL r) x :=
  (l_exists G c h x).choose_spec
lemma m_eq (x : Quarter k (q+1) r) :
    handleIn S p G (m G h x) = paramMap G h (incR r) x :=
  (r_exists G h x).choose_spec



lemma reach (v : w.main) (hv : normals v.val ∈ square r) (hx : 0 ≤ H p.r p.w v.val) :
    ∃ x : Param k q p.r p.w r, (modelTube G h (decode p h.small x)).val = G.chart v ∧
      x.2.val = normals v.val := by
  let t : tube p p.w r := ⟨v.val,hv,hx⟩
  let E := tubeEquiv p p.w h.small
  refine ⟨E t,?_,rfl⟩
  change (modelTube G h (E.symm (E t))).val = _
  rw [E.symm_apply_apply]
  rfl

lemma l_open : IsOpenEmbedding (l G c h) := by
  have hl := lower_closed S p G c
  have em : IsEmbedding (l G c h) :=
    .of_comp (hl.isEmbedding.isInducing.continuous_iff.mpr (by
      rw [show inward G c.right ∘ l G c h = paramMap G h (incL r) from funext (l_eq G c h)]
      exact (pm_emb G h (incL r)).continuous)) hl.continuous (by
        rw [show inward G c.right ∘ l G c h = paramMap G h (incL r) from funext (l_eq G c h)]
        exact pm_emb G h (incL r))
  let V := {x : w.main | normals x.val ∈ square r}
  have hv : IsOpen V := (square_open r).preimage
    (Cut.norm_smooth.continuous.comp continuous_subtype_val)
  refine ⟨em,?_⟩
  have eq : range (l G c h) = inward G c.right ⁻¹' (G.chart '' V) := by
    ext t
    constructor
    · rintro ⟨x,rfl⟩
      rw [mem_preimage,l_eq]
      obtain ⟨hn,hm⟩ := view_facts h (incL r) x
      exact ⟨⟨view p x,hm⟩,show normals (view p x) ∈ square r from hn.symm ▸ x.2.property.1,rfl⟩
    rintro ⟨v,hv',hv''⟩
    have hh := (lower_range S p G c (G.chart v)).mp ⟨t,hv''.symm⟩
    rw [height_chart] at hh
    have he : 0 ≤ H p.r p.w v.val :=
      (le_max_of_le_left (neg_nonneg.mpr hh)).trans
        ((p.r p.w.val p.w.property).choose_spec.2.2.2.2 _ _).1
    obtain ⟨x,hx,hx'⟩ := reach G h v hv' he
    have hs : x.2.val ∈ leftHalf r := by rw [hx'];exact ⟨hv',neg_nonneg.mpr hh⟩
    let y : Half k (q+1) r := (x.1,⟨x.2.val,hs⟩)
    exact ⟨y,hl.injective ((l_eq G c h y).trans (hx.trans hv''))⟩
  rw [eq]
  exact (G.chartOpen.isOpenMap _ hv).preimage hl.continuous

lemma m_open : IsOpenEmbedding (m G h) := by
  have hl := handle_closed S p G
  have hm : handleIn S p G ∘ m G h = paramMap G h (incR r) := funext (m_eq G h)
  have hj : IsEmbedding (handleIn S p G ∘ m G h) := by rw [hm]; exact pm_emb G h _
  have em : IsEmbedding (m G h) :=
    .of_comp (hl.isEmbedding.isInducing.continuous_iff.mpr hj.continuous) hl.continuous hj
  let V := {x : w.main | normals x.val ∈ square r}
  have hv : IsOpen V := (square_open r).preimage
    (Cut.norm_smooth.continuous.comp continuous_subtype_val)
  refine ⟨em,?_⟩
  have eq : range (m G h) = handleIn S p G ⁻¹' (G.chart '' V) := by
    ext t
    constructor
    · rintro ⟨x,rfl⟩
      rw [mem_preimage,m_eq]
      obtain ⟨hn,hm⟩ := view_facts h (incR r) x
      exact ⟨⟨view p x,hm⟩,show normals (view p x) ∈ square r from hn.symm ▸ x.2.property.1,rfl⟩
    rintro ⟨v,hv',hv''⟩
    have ep : v.val = handlePoint S p t := congrArg Subtype.val (G.chartOpen.injective hv'')
    have ht : 0 ≤ v.val.2.1 ∧ 0 ≤ P v.val := ep.symm ▸ handle_mem S p t
    have he : 0 ≤ H p.r p.w v.val :=
      (le_max_of_le_right ht.2).trans ((p.r p.w.val p.w.property).choose_spec.2.2.2.2 _ _).1
    obtain ⟨x,hx,hx'⟩ := reach G h v hv' he
    have hs : x.2.val ∈ quadrant r := by rw [hx'];exact ⟨hv',neg_nonpos.mpr ht.1,ht.2⟩
    let y : Quarter k (q+1) r := (x.1,⟨x.2.val,hs⟩)
    exact ⟨y,hl.injective ((m_eq G h y).trans (hx.trans hv''))⟩
  rw [eq]
  exact (G.chartOpen.isOpenMap _ hv).preimage hl.continuous

lemma old_product : openProduct (seamPlots k (q+1) _) (charts C.W.smooth) (sideL G c h) := by
  refine ⟨c.right.product.1.comp (l_open G c h),?_⟩
  intro x n s f z _
  refine (pm_test G h (incL r) s f z).trans ?_
  rw [← show inward G c.right ∘ l G c h = paramMap G h (incL r) from funext (l_eq G c h)]
  exact lower_test S p G c s (l G c h ∘ f) z

lemma new_product : openProduct (seamPlots k (q+1) _) (handlePlots k (q+1)) (m G h) := by
  refine ⟨m_open G h,?_⟩
  intro x n s f z _
  refine (pm_test G h (incR r) s f z).trans ?_
  rw [← show handleIn S p G ∘ m G h = paramMap G h (incR r) from funext (m_eq G h)]
  exact handle_plots s (m G h ∘ f) z G



lemma left_face (x : Half k (q+1) r) :
    sideL G c h x ∈ boundary C.W.smooth ↔ x.2.val.1 = 0 := by
  let t := l G c h x
  have he : height G (inward G c.right t) = height G (paramMap G h (incL r) x) :=
    congrArg (height G) (l_eq G c h x)
  rw [inward,height_old,paramMap,modelTube,height_chart] at he
  change scale c.right w * t.2.val = (view p x).2.1 at he
  have hn : -(view p x).2.1 = x.2.val.1 := congrArg Prod.fst (view_facts h (incL r) x).1
  rw [sideL,Function.comp_apply,c.right.inward,← hn,neg_eq_zero,← he,mul_eq_zero,
    or_iff_right (scale_neg c.right (w:=w)).ne]

lemma m_coords (x : Quarter k (q+1) r) :
    handlePoint S p (m G h x) = view p x :=
  congrArg Subtype.val (G.chartOpen.injective (m_eq G h x))

lemma right_face (x : Quarter k (q+1) r) :
    (m G h x ∈ range wall ↔ x.2.val.1 = 0) ∧
    (m G h x ∈ freeFace k (q+1) ↔ x.2.val.2 = 0) := by
  let v := m G h x
  have he : normals (handlePoint S p v) = x.2.val := (congrArg normals
    (m_coords G h x)).trans (view_facts h (incR r) x).1
  have ha : -(handlePoint S p v).2.1 = x.2.val.1 := congrArg Prod.fst he
  have hb : P (handlePoint S p v) = x.2.val.2 := congrArg Prod.snd he
  have ht := (handleChart p.axes).1 (v.1.val,v.2.val) v.2.property
  constructor
  · rw [← ha,neg_eq_zero]
    refine Iff.trans ?_ ht.2.2.2.2.1.symm
    change v ∈ range wall ↔ ‖v.1.val‖ = 1
    constructor
    · rintro ⟨t,ht'⟩
      rw [← ht']
      exact t.1.property
    exact fun hx => ⟨(⟨v.1.val,hx⟩,v.2),rfl⟩
  rw [← hb]
  change ‖v.2.val‖ = 1 ↔ P (block p.axes (v.1.val,v.2.val)) = 0
  rw [ht.2.2.1]
  constructor <;> intro hh <;> nlinarith [norm_nonneg v.2.val]

lemma centerR (x : Quarter k (q+1) r) (hx : x.2.val = (0,0)) :
    m G h x = wall (rim x.1) := by
  apply (handle_closed S p G).injective
  apply congrArg G.chart
  apply Subtype.ext
  change handlePoint S p (m G h x) = handlePoint S p (wall (rim x.1))
  rw [m_coords,view,Cut.put,hx]
  simp only [Cut.move_zero,neg_zero]
  change side p.axes (x.1.1.val,x.1.2.val,0) = block p.axes (x.1.1.val,x.1.2.val)
  simp [side,block,x.1.1.property]

lemma linked_iff (x : Half k (q+1) r) (y : Quarter k (q+1) r) :
    linked x y ↔ inward G c.right (l G c h x) = handleIn S p G (m G h y) := by
  rw [l_eq,m_eq]
  constructor
  · intro he
    exact congrArg G.chart (Subtype.ext (show view p x = view p y by
      rw [view,view,he.1,he.2]))
  intro he
  let f := fun z : Param k q p.r p.w r => (modelTube G h (decode p h.small z)).val
  have hi : Function.Injective f := Subtype.val_injective.comp
    ((modelTube_open G h).injective.comp (tubeEquiv p p.w h.small).symm.injective)
  have eq := hi (show f (pars (p:=p) (incL r) p.w x) =
    f (pars (p:=p) (incR r) p.w y) from he)
  exact ⟨congrArg Prod.fst eq,congrArg (fun z => z.2.val) eq⟩



def Foot (S : Step C.outgoing D.outgoing a) (p : Prepared S.endMap N) (B : PlaneChart p) : Prop :=
  ∀ v : Wall k (q+1), let x := block p.axes (v.1.val,v.2.val)
    ∃ y : B.U, y.val = (x.1,x.2.2) ∧ B.put y = a.a v

lemma link_actual (hf : Foot S p B) (x : Half k (q+1) r) (y : Quarter k (q+1) r) :
    linked x y ↔ S.glue.old (sideL G c h x) = S.glue.block (m G h y) := by
  have e := (linked_iff G c h x y).trans ((handle_meet S p G c hf _ _).trans
    (piece_meet c S.glue.toPushout _ _).symm)
  rw [Subtype.ext_iff] at e
  exact e

lemma centerL (hf : Foot S p B) (x : Half k (q+1) r) (hx : x.2.val = (0,0)) :
    sideL G c h x = (C.outgoing.map ∘ a.a) (rim x.1) := by
  let y : Quarter k (q+1) r := (x.1,⟨x.2.val,x.2.property.1,by rw [hx];exact ⟨le_rfl,le_rfl⟩⟩)
  have e := (link_actual G c h hf x y).mp ⟨rfl,rfl⟩
  rw [centerR G h y hx] at e
  exact S.glue.oldEmb.injective (e.trans ((S.glue.meet _ _).mpr ⟨rim x.1,rfl,rfl⟩).symm)



lemma build_changes (hf : Foot S p B) (hr : 0 < r)
    (U : Set (Half k (q+1) S.glue.rounding.radius)) (hu : IsOpen U)
    (hc : ∀ x : Half k (q+1) S.glue.rounding.radius, x.2.val = (0,0) → x ∈ U) :
    ∃ (f : Half k (q+1) S.glue.rounding.radius ≃ₜ Half k (q+1) S.glue.rounding.radius)
      (g : Quarter k (q+1) S.glue.rounding.radius ≃ₜ Quarter k (q+1) S.glue.rounding.radius)
      (K : Set (Half k (q+1) S.glue.rounding.radius)) (J : Set (Quarter k (q+1) S.glue.rounding.radius)),
      IsCompact K ∧ K ⊆ U ∧ EqOn f id Kᶜ ∧ IsCompact J ∧ EqOn g id Jᶜ ∧
      (∀ x, matchesAt (seamPlots k (q+1) _) (seamPlots k (q+1) _) f x) ∧
      (∀ x, matchesAt (seamPlots k (q+1) _) (seamPlots k (q+1) _) g x) ∧
      (∀ x y, Same S.glue x y ↔ Same S.glue (f x) (g y)) ∧
      (∀ x, x.2.val = (0,0) → ∀ᶠ y in 𝓝 (x : Half k (q+1) S.glue.rounding.radius), ∀ t : leftHalf r,
        y.2.val = t.val → S.glue.rounding.left (f y) = sideL G c h (y.1,t)) ∧
      (∀ x, x.2.val = (0,0) → ∀ᶠ y in 𝓝 (x : Quarter k (q+1) S.glue.rounding.radius), ∀ t : quadrant r,
        y.2.val = t.val → S.glue.rounding.right (g y) = m G h (y.1,t)) := by
  have h₀ := S.glue.rounding.pos.trans S.glue.rounding.small
  obtain ⟨a₁,a₂⟩ := modelNonempty (k:=k) (q:=q+1) hr
  obtain ⟨b₁,b₂⟩ := modelNonempty (k:=k) (q:=q+1) h₀
  have j := old_product G c h
  have i := new_product G h
  let f := StepCompare.RimAlignment.transition S.glue.rounding.leftProduct.1 j.1
  let g := StepCompare.RimAlignment.transition S.glue.rounding.rightProduct.1 i.1
  have ffix : FixesCenter f := by
    intro x hx
    let v : Half k (q+1) S.glue.rounding.radius := (x.1,⟨(0,0),by simpa [square] using h₀,le_rfl⟩)
    have he : S.glue.rounding.left v = sideL G c h x :=
      (leftCenter S.glue (p:=v) rfl).trans (centerL G c h hf x hx).symm
    have hm := (transition_mem S.glue.rounding.leftProduct.1 j.1 x).mpr ⟨v,he⟩
    have hy : f x = v := S.glue.rounding.leftProduct.1.injective
      ((transition_eq S.glue.rounding.leftProduct.1 j.1 hm).trans he.symm)
    rw [hy]
    exact ⟨hm,rfl,rfl⟩
  have gfix : FixesCenter g := by
    intro x hx
    let v : Quarter k (q+1) S.glue.rounding.radius := (x.1,⟨(0,0),by simpa [square] using h₀,le_rfl,le_rfl⟩)
    have he : S.glue.rounding.right v = m G h x :=
      (S.glue.rounding.center v rfl).trans (centerR G h x hx).symm
    have hm := (transition_mem S.glue.rounding.rightProduct.1 i.1 x).mpr ⟨v,he⟩
    have hy : g x = v := S.glue.rounding.rightProduct.1.injective
      ((transition_eq S.glue.rounding.rightProduct.1 i.1 hm).trans he.symm)
    rw [hy]
    exact ⟨hm,rfl,rfl⟩
  have eL (x) (hx : x ∈ f.source) : S.glue.rounding.left (f x) = sideL G c h x :=
    transition_eq S.glue.rounding.leftProduct.1 j.1 hx
  have eR (x) (hx : x ∈ g.source) : S.glue.rounding.right (g x) = m G h x :=
    transition_eq S.glue.rounding.rightProduct.1 i.1 hx
  have ext : ModelExtension := modelOfSteps (stepsOfRegular regularMotions)
  obtain ⟨l,b,K,J,hk,hku,hl,hj,hb,pl,pb,compat,gl,gb⟩ :=
    ext k (q+1) S.glue.rounding.radius r h₀ hr f g ffix gfix
      (transition_plots S.glue.rounding.leftProduct j CollarComparison.charts_congr)
      (transition_plots j S.glue.rounding.leftProduct CollarComparison.charts_congr)
      (transition_plots S.glue.rounding.rightProduct i handleCongr)
      (transition_plots i S.glue.rounding.rightProduct handleCongr)
      (by intro x hx;rw [← S.glue.rounding.leftFace,eL x hx];exact left_face G c h x)
      (by
        intro x hx
        rw [← S.glue.rounding.rightWall,← S.glue.rounding.rightFree,eR x hx]
        exact right_face G h x)
      (by
        intro x hx y hy
        refine (link_actual G c h hf x y).trans ?_
        rw [← eL x hx,← eR y hy]
        exact (same_iff S.glue (f x) (g y)).symm)
      U hu hc
  refine ⟨l,b,K,J,hk,hku,hl,hj,hb,pl,pb,compat,?_,?_⟩
  · intro x hx
    filter_upwards [gl x hx] with y hy
    intro t ht
    obtain ⟨hm,he⟩ := hy t ht
    exact (congrArg S.glue.rounding.left he).trans (eL _ hm)
  intro x hx
  filter_upwards [gb x hx] with y hy
  intro t ht
  obtain ⟨hm,he⟩ := hy t ht
  exact (congrArg S.glue.rounding.right he).trans (eR _ hm)




attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
lemma geometry (hf : Foot S p B) (hr : 0 < r) :
    ∃ (F : C.W.X ≃ₜ C.W.X) (F' : Handle k (q+1) ≃ₜ Handle k (q+1))
      (ρ : Wall k (q+1) ≃ Wall k (q+1)) (t : ℝ),
      0 < t ∧ t ≤ S.glue.rounding.radius ∧ t ≤ r ∧
      (∀ x, ⇑F =ᶠ[𝓝 (C.incoming.map x)] id) ∧
      (∀ x ∈ Deep.outside c, ⇑F =ᶠ[𝓝 x] id) ∧
      (∀ x, matchesAt (charts C.W.smooth) (charts C.W.smooth) F x) ∧
      (∀ x, matchesAt (handlePlots k (q+1)) (handlePlots k (q+1)) F' x) ∧
      (∀ z, F ((C.outgoing.map ∘ a.a) z) = (C.outgoing.map ∘ a.a) (ρ z)) ∧
      (∀ z, F' (wall z) = wall (ρ z)) ∧
      (∃ K : Set (Quarter k (q+1) S.glue.rounding.radius), IsCompact K ∧
        ∀ v ∉ S.glue.rounding.right '' K, F' v = v) ∧
      (∀ z (x : leftHalf S.glue.rounding.radius) (b : leftHalf r),
        x.val ∈ square t → x.val = b.val →
        F (S.glue.rounding.left (z,x)) = sideL G c h (z,b)) ∧
      (∀ z (x : quadrant S.glue.rounding.radius) (b : quadrant r),
        x.val ∈ square t → x.val = b.val →
        F' (S.glue.rounding.right (z,x)) = m G h (z,b)) := by
  let H₀ := S.glue
  let : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace C.W.X := C.compact
  obtain ⟨V,hv,hv0,hi,ho⟩ := safeOpen (N := a) c H₀
  obtain ⟨s,hs,hsmall⟩ := small_left S c
  let U : Set (Left H₀) := V ∩ {x | ‖x.2.val‖ < s}
  have hu : IsOpen U := hv.inter (isOpen_lt continuous_snd.subtype_val.norm continuous_const)
  have h0 (x : Left H₀) (hx : x.2.val = (0,0)) : x ∈ U := by
    refine ⟨hv0 x hx,?_⟩
    change ‖x.2.val‖ < s
    rw [show x.2.val = 0 from hx,norm_zero]
    exact hs
  obtain ⟨l,b,K,J,hk,hku,hl,hj,hb,pl,pb,compat,gl,gb⟩ := build_changes G c h hf hr U hu h0
  have hkv : K ⊆ V := hku.trans inter_subset_left
  obtain ⟨F,hf,fl,fo⟩ := extendPatch H₀.rounding.leftProduct (fun h => h.1)
    CollarComparison.charts_congr l pl hk hl
  obtain ⟨G,hg,gt,go⟩ := extendPatch H₀.rounding.rightProduct handleContinuous
    handleCongr b pb hj hb
  obtain ⟨ρ,hρ,gρ⟩ := recoverWall H₀ l b compat F G fl gt
    (fun z hz => (fo _ (fun h => ho z hz (image_mono hkv h))).eq_of_nhds)
    (fun p hp => (go _ (fun h => hp (image_subset_range _ _ h))).eq_of_nhds)
  have hL := H₀.rounding.pos.trans H₀.rounding.small
  have hR := hr
  have hsq : ((0,0) : Plane) ∈ square H₀.rounding.radius := by
    simpa [square] using hL
  obtain ⟨r₁,hr₁,ar⟩ := uniformSquare (k := k) (q := q+1)
    (S := leftHalf H₀.rounding.radius) ⟨hsq,le_rfl⟩ gl
  obtain ⟨s₁,hs₁,as'⟩ := uniformSquare (k := k) (q := q+1)
    (S := quadrant H₀.rounding.radius) ⟨hsq,le_rfl,le_rfl⟩ gb
  let t := min (min H₀.rounding.radius r) (min r₁ s₁)
  have ht : 0 < t := lt_min (lt_min hL hR) (lt_min hr₁ hs₁)
  have sub {v : ℝ} (hv : t ≤ v) : square t ⊆ square v :=
    fun _ h => ⟨h.1.trans_le hv,h.2.trans_le hv⟩
  refine ⟨F,G,ρ,t,ht,(min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),
    fun x => fo _ (fun h => hi x (image_mono hkv h)),?_,hf,hg,hρ,gρ,⟨J,hj,fun v hv => (go v hv).eq_of_nhds⟩,?_,?_⟩
  · intro x hx
    apply fo
    rintro ⟨y,hy,rfl⟩
    exact (hsmall y hx).not_ge (hku hy).2.le
  · intro z p w hp he
    rw [fl]
    exact ar (z,p) (sub ((min_le_right _ _).trans (min_le_left _ _)) hp) w he
  · intro z p w hp he
    rw [gt]
    exact as' (z,p) (sub ((min_le_right _ _).trans (min_le_right _ _)) hp) w he







end Sides

end Repair
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
