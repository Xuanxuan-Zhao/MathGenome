import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeProtectedRounding
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeUnique
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain

/-!
A comparison relative to a pending one-handle foot (paper.tex 2803–2825,
2890–2897 and 2913–2922). The old rounding chart may overlap the foot.
Choose a narrow common profile away from the foot. The smooth graph comparison
preserves the difference coordinate, but the original homeomorphism from
the angle may reparametrize that coordinate. We interpolate the two boundary
parametrizations on the foot, extend this isotopy and undo its final map.
-/
noncomputable section
namespace JointTopology.BallTube
open HandleData SurgeryData Set SmoothManifolds Filter Topology Surgery.Remark
universe u
namespace Protection

open Surgery Sharp
set_option maxHeartbeats 800000
variable {d : ℕ} {A M N L : Closed.{u} d}
  {D : Cobordism A M} {E : Cobordism A N} {C : Cobordism A L}
  {a b : Framing M 1 d}
  (S : Step D.outgoing E.outgoing a)

abbrev mark (b : Framing M 1 d) := S.glue.old ∘ D.outgoing.map ∘ b.a

lemma exteriorAxis (apart : Disjoint (range a.a) (range b.a))
    {p : Patch 1 d S.glue.rounding.radius} {w : Wall 1 d}
    (h : sharp S.glue.rounding p = mark S b w) :
    p.2.val.1 = 0 ∧ p.2.val.2 < 0 := by
  let R := S.glue.rounding
  have hu := (leftRange R p).mp ⟨_,h.symm⟩
  let v : leftHalf R.radius := ⟨p.2.val,p.2.property.1,hu⟩
  have hv : R.left (p.1,v) = D.outgoing.map (b.a w) :=
    S.glue.oldEmb.injective ((R.oldChart (p.1,v)).trans h)
  have hz : p.2.val.1 = 0 := (R.leftFace (p.1,v)).mp
    (hv.symm ▸ (show D.outgoing.map (b.a w) ∈ boundary D.W.smooth from
      (D.outgoing.incl _).property))
  refine ⟨hz,lt_of_not_ge fun hn => ?_⟩
  obtain ⟨z,ez⟩ := (wallRange R p).mpr ⟨hz,hn⟩
  have e := S.glue.oldEmb.injective (ez.trans h)
  exact disjoint_left.mp apart (mem_range_self z)
    ⟨w,((C3_1.faceParam D.outgoing).inj e).symm⟩

lemma margin (apart : Disjoint (range a.a) (range b.a)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Patch 1 d S.glue.rounding.radius,
      sharp S.glue.rounding p ∈ range (mark S b) → p.2.val ∉ square δ := by
  let R := S.glue.rounding
  let : CompactSpace (HandleData.Sphere 1) := Radial.sphereCompact
  let : CompactSpace (HandleData.Sphere d) := Radial.sphereCompact
  let : CompactSpace (Disk d) := Radial.ballCompact
  have := E.W.smooth.topologicalManifold.hausdorff
  have hc : Continuous D.outgoing.map :=
    continuous_iff_continuousAt.mpr fun x => ((C3_1.faceParam D.outgoing).sm x).1
  have ck : IsCompact (range (mark S b)) :=
    isCompact_range (S.glue.oldEmb.continuous.comp (hc.comp b.emb.continuous))
  let o : angle R.radius := ⟨(0,0),⟨by simpa using R.pos.trans R.small,
    by simpa using R.pos.trans R.small⟩,Or.inl le_rfl⟩
  have sub : (univ : Set (Rim 1 d)) ×ˢ {o} ⊆ sharp R ⁻¹' (range (mark S b))ᶜ := by
    rintro ⟨z,p⟩ ⟨_,hp⟩ ⟨w,hw⟩
    change p = o at hp
    subst p
    exact lt_irrefl (0:ℝ) (exteriorAxis S apart (p := (z,o)) hw.symm).2
  obtain ⟨U,V,_,hV,hU,ho,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (ck.isClosed.isOpen_compl.preimage (embedding R).continuous) sub
  obtain ⟨T,hT,rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨δ,hδ,hδT⟩ := Metric.isOpen_iff.mp hT (0 : Plane) (ho (mem_singleton o))
  refine ⟨δ,hδ,fun p hp hs => h (a := p) ⟨hU (mem_univ _),hδT ?_⟩ hp⟩
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_lt hs.1 hs.2

def Track (b : Framing M 1 d) (l : E.W.X ≃ₜ E.W.X) : Prop :=
  ∃ c : unitInterval → Framing N 1 d, AttachTransport.Isotopy c ∧
    E.outgoing.map ∘ (c 0).a = mark S b ∧ E.outgoing.map ∘ (c 1).a = l ∘ mark S b

def Correct (b : Framing M 1 d) (H : Plane → Plane) : Prop :=
  ∃ l : E.W.X ≃ₜ E.W.X,
    Preserves (tests S.glue.rounding H) (charts E.W.smooth) l ∧
    (∃ V : Set D.W.X, IsOpen V ∧ range D.incoming.map ⊆ V ∧
      ∀ x ∈ V, l (S.glue.old x) = S.glue.old x) ∧ ∀ p, l (mark S b p) = mark S b p

lemma correctOfTrack (hs : S.glue.old ∘ D.incoming.map = E.incoming.map)
    {H : Plane → Plane} {l : E.W.X ≃ₜ E.W.X}
    (pl : Preserves (tests S.glue.rounding H) (charts E.W.smooth) l)
    (cl : closure {y | l y ≠ y} ⊆ range (sharp S.glue.rounding))
    (tr : Track S b l) : Correct S b H := by
  obtain ⟨c,hc,e0,e1⟩ := tr
  obtain ⟨J,_,hj,_,_,_,ej⟩ := extendAttachment c hc univ isOpen_univ (fun _ _ => mem_univ _)
  obtain ⟨r,⟨pr,W,ow,hw,ew⟩,er⟩ := RimAlignment.liftEnd E hj
  obtain ⟨V,ov,hv,ev⟩ := protectedGerm S cl
  refine ⟨l.trans r.symm,Preserves.comp (j := ⇑l) (l := ⇑r.symm) (Preserves.inv (e := r) pr) pl,
    ⟨V ∩ S.glue.old ⁻¹' W,ov.inter (ow.preimage S.glue.oldEmb.continuous),
      subset_inter hv ?_,?_⟩,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact hw ⟨x,(congrFun hs x).symm⟩
  · intro x hx
    exact r.symm_apply_eq.mpr ((ev x hx.1).trans (ew hx.2).symm)
  · intro p
    apply r.symm_apply_eq.mpr
    change l (mark S b p) = r (mark S b p)
    rw [← show E.outgoing.map ((c 0).a p) = mark S b p from congrFun e0 p,
      er,ej]
    exact (congrArg l (congrFun e0 p)).trans (congrFun e1 p).symm

/-- Only the track on a single outgoing face remains to be constructed. -/
def LocalTrack : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {A M N : Closed.{u} d}
    {D : Cobordism A M} {E : Cobordism A N} {a b : Framing M 1 d},
    Disjoint (range a.a) (range b.a) → ∀ S : Step D.outgoing E.outgoing a,
    let R := S.glue.rounding
    ∀ {e : ℝ} (P : RoundCompare.Profile e) (G : R.domain ≃ₜ profileDomain R.radius P),
    e < R.radius/2 →
    (∀ x, (G x).val.1 - (G x).val.2 = x.val.1 - x.val.2) →
    smoothRestriction G → smoothRestriction G.symm →
    ∀ l : E.W.X ≃ₜ E.W.X, closure {y | l y ≠ y} ⊆ range (sharp R) →
    (∀ p : Patch 1 d R.radius, sharp R p ∈ range (mark S b) →
      e < -p.2.val.2 ∧ ∃ v : profileDomain R.radius P, v.val = p.2.val ∧
        l (sharp R p) = R.chart (p.1,G.symm v)) → Track S b l

lemma oneSide (step : LocalTrack.{u}) (hd : 0 < d)
    (apart : Disjoint (range a.a) (range b.a))
    (hs : S.glue.old ∘ D.incoming.map = E.incoming.map) :
    let R := S.glue.rounding
    ∃ ε : ℝ, 0 < ε ∧ ∀ {e : ℝ}, 0 < e → e < ε →
    ∀ (P : RoundCompare.Profile e) (H : Plane → Plane)
      (h : angle R.radius ≃ₜ profileDomain R.radius P), (∀ p, (h p).val = H p.val) →
      (∀ p : angle R.radius, p.val ∉ square ε → H p.val = p.val) → Correct S b H := by
  let R := S.glue.rounding
  have := E.W.smooth.topologicalManifold.hausdorff
  obtain ⟨δ,hδ,hm⟩ := margin S apart
  obtain ⟨η,hη,cmp⟩ := compareGraph R
  refine ⟨min δ (min η (R.support/2)),lt_min hδ (lt_min hη (half_pos R.pos)),?_⟩
  intro e he he' P H h eh fix
  obtain ⟨t,st,tr,G,w,fg,sg,si⟩ := cmp e he (lt_min_iff.mp (lt_min_iff.mp he').2).1 P
  let j := fun x : Rim 1 d × profileDomain R.radius P => R.chart (x.1,G.symm x.2)
  have pj : openProduct (seamPlots 1 d _) (charts E.W.smooth) j :=
    seamProduct (F := G.symm) si sg R.product
  let c := (Homeomorph.refl (Rim 1 d)).prodCongr h
  let k := (Homeomorph.refl (Rim 1 d)).prodCongr R.change
  let K := {x : Patch 1 d R.radius | |x.2.val.1| ≤ t ∧ |x.2.val.2| ≤ t}
  have ck : IsCompact K := compactAngle tr
  have eq : EqOn (j ∘ c) (sharp R) Kᶜ := by
    rintro ⟨z,p⟩ hp
    have ht : p.val ∉ square t := fun v => hp ⟨v.1.le,v.2.le⟩
    have hs' : p.val ∉ square R.support := fun v => ht ⟨v.1.trans st,v.2.trans st⟩
    have hn := (min_le_right δ (min η (R.support/2))).trans ((min_le_right _ _).trans (half_le_self R.pos.le))
    have ep : G (R.change p) = h p := Subtype.ext
      ((fg _ (by rwa [R.fixed p hs'])).trans ((R.fixed p hs').trans ((eh p).trans
        (fix p (fun v => hs' ⟨v.1.trans_le hn,v.2.trans_le hn⟩))).symm))
    change R.chart (z,G.symm (h p)) = R.chart (z,R.change p)
    rw [← ep, Homeomorph.symm_apply_apply]
  have rg : range (sharp R) = range (j ∘ c) := by
    let g := (Homeomorph.refl (Rim 1 d)).prodCongr G.symm
    change range (R.chart ∘ k) = range ((R.chart ∘ g) ∘ c)
    rw [c.surjective.range_comp,k.surjective.range_comp,g.surjective.range_comp]
  obtain ⟨l,el,fl⟩ := alignOpen (embedding R) (pj.1.comp c.isOpenEmbedding) ck eq rg
  have cl : closure {y | l y ≠ y} ⊆ range (sharp R) := by
    apply Subset.trans _ (image_subset_range (sharp R) K)
    apply closure_minimal _ (ck.image (embedding R).continuous).isClosed
    exact fun x hx => Classical.byContradiction fun hn => hx (fl hn)
  refine correctOfTrack S hs (realize R eh pj (fun z p => congrFun el (z,p)) cl) cl
    (step hd apart S P G (((lt_min_iff.mp (lt_min_iff.mp he').2).2).trans (div_lt_div_of_pos_right R.small (by norm_num))) w sg si l cl ?_)
  intro p hp
  have hn := min_le_left δ (min η (R.support/2))
  obtain ⟨w,hw⟩ := hp
  obtain ⟨hz,hneg⟩ := exteriorAxis S apart hw.symm
  have hdlt := (lt_min_iff.mp he').1
  exact ⟨lt_of_not_ge fun bad => hm p ⟨w,hw⟩ ⟨by rw [hz,abs_zero]; exact hδ,
    by rw [abs_of_neg hneg]; exact bad.trans_lt hdlt⟩,h p.2,(eh _).trans (fix _ (fun v =>
    hm p ⟨w,hw⟩ ⟨v.1.trans_le hn,v.2.trans_le hn⟩)),congrFun el p⟩

theorem ofLocalTrack (step : LocalTrack.{u}) : roundProtectedType.{u} := by
  intro d hd A M N L D E C a b apart S T hs ht F t U data
  obtain ⟨pos,le,al,sm,op,sub,eq⟩ := data
  obtain ⟨hr,hu⟩ := le_min_iff.mp le
  obtain ⟨r,pr,cr⟩ := oneSide S step hd apart hs
  obtain ⟨s,ps,cs⟩ := oneSide T step hd apart ht
  obtain ⟨v,hv,h⟩ := exists_between (lt_min pos (lt_min pr ps))
  obtain ⟨vt,h⟩ := lt_min_iff.mp h
  obtain ⟨vr,vs⟩ := lt_min_iff.mp h
  obtain ⟨e,he,ev⟩ := exists_between (show 0 < v/4 by positivity)
  have ev' : e < v := by linarith
  obtain ⟨f,hf,_,w,_⟩ := DRound.exists_rounding e he
  let P : RoundCompare.Profile e :=
    ⟨f,hf,fun x => ⟨(w x).1,(w x).2.1⟩,fun x => (w x).2.2.1,fun x => (w x).2.2.2⟩
  obtain ⟨H,fix,hh⟩ := uniformChange hv ev.le P
  obtain ⟨i,ei⟩ := hh _ (vt.trans_le hr)
  obtain ⟨j,ej⟩ := hh _ (vt.trans_le hu)
  obtain ⟨l,pl,⟨V,ov,hV,eV⟩,fl⟩ := cr he (ev'.trans vr) P H i ei
    (fun p hp => fix _ (fun h => hp ⟨h.1.trans vr,h.2.trans vr⟩) p.property.2)
  obtain ⟨q,pq,⟨W,ow,hW,eW⟩,fq⟩ := cs he (ev'.trans vs) P H j ej
    (fun p hp => fix _ (fun h => hp ⟨h.1.trans vs,h.2.trans vs⟩) p.property.2)
  let G := l.symm.trans (F.trans q)
  have pg : Preserves (charts E.W.smooth) (charts C.W.smooth) G :=
    Preserves.comp (l := ⇑q) (j := F ∘ l.symm) pq (Preserves.comp (j := ⇑l.symm) (l := ⇑F) (transport _ _ vt hr hu fix al sm)
      (Preserves.inv (e := l) pl))
  have hi := subset_inter (union_subset_iff.mp sub).1 (subset_inter hV hW)
  have ag : EqOn (G ∘ S.glue.old) T.glue.old (U ∩ (V ∩ W)) := by
    rintro x ⟨hx,hy,hz⟩
    change q (F (l.symm (S.glue.old x))) = _
    rw [l.symm_apply_eq.mpr (eV x hy).symm,show F (S.glue.old x) = _ from eq hx,eW x hz]
  refine ⟨G,_,(outgoingOfMatches S T hs ht G pg hi ag).1,op.inter (ov.inter ow),hi,ag,?_⟩
  intro p
  have ef : F (mark S b p) = mark T b p :=
    eq (sub (Or.inr (mem_range_self (f := D.outgoing.map ∘ b.a) p)))
  change q (F (l.symm (mark S b p))) = mark T b p
  rw [l.symm_apply_eq.mpr (fl p).symm,ef,fq]

open GraphChange
open scoped ContDiff

section Plane
variable {r e : ℝ} {P : RoundCompare.Profile e}

lemma openPlane {U : Set Plane} (ho : IsOpen U) (f : U → Plane)
    (hc : Continuous f) (hi : Function.Injective f) : IsOpen (range f) := by
  let g : Plane ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let V := g.symm ⁻¹' U
  let j : V → U := fun x => ⟨g.symm x.val,x.property⟩
  have cj : Continuous j := (g.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have bij : Function.Bijective j := by
    constructor
    · exact fun x y h => Subtype.ext (g.symm.injective (congrArg Subtype.val h))
    · intro x
      exact ⟨⟨g x.val,by simp [V]⟩,Subtype.ext (g.symm_apply_apply x.val)⟩
  have h := (P202.InvarianceDomain.invarianceDomain 2 (by decide) V
    (ho.preimage g.symm.continuous) (g ∘ f ∘ j) (g.continuous.comp (hc.comp cj))
    (g.injective.comp (hi.comp bij.1))).2.1
  rw [← Function.comp_assoc,bij.2.range_comp,range_comp] at h
  simpa only [preimage_image_eq _ g.injective] using h.preimage g.continuous

def w (p : Plane) := p.1 - p.2
def q (p : Plane) := p.1 + p.2
lemma xy_self (p : Plane) : xy (w p) (q p) = p := by
  ext <;> simp [xy,w,q]

/-- If the image of a graph point were strictly above the new graph, a
neighborhood there would map back to a plane neighborhood in the old domain.
This uses planar invariance of domain and requires no derivatives of the change. -/
lemma graphToGraph {f g : ℝ → ℝ} (hg : Continuous g)
    {U V : Set Plane} (hu : ∀ p, p ∈ U ↔ p ∈ square r ∧ f (w p) ≤ q p)
    (hv : ∀ p, p ∈ V ↔ p ∈ square r ∧ g (w p) ≤ q p)
    (j : U ≃ₜ V) {p : U} (hp : f (w p.val) = q p.val) :
    g (w (j p).val) = q (j p).val := by
  obtain ⟨sq,le⟩ := (hv _).mp (j p).property
  refine le.eq_or_lt.resolve_right fun lt => ?_
  let B := {y : Plane | y ∈ square r ∧ g (w y) < q y}
  have ob : IsOpen B := ((isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)).inter
      (isOpen_lt (hg.comp (continuous_fst.sub continuous_snd)) (continuous_fst.add continuous_snd))
  let i : B → V := Set.inclusion (fun y h => (hv y).mpr ⟨h.1,h.2.le⟩)
  let F := Subtype.val ∘ j.symm ∘ i
  have op := openPlane ob F (continuous_subtype_val.comp
    (j.symm.continuous.comp (continuous_inclusion _)))
    (Subtype.val_injective.comp (j.symm.injective.comp (Set.inclusion_injective _)))
  have mem : p.val ∈ range F := ⟨⟨_,sq,lt⟩,congrArg Subtype.val (j.symm_apply_apply p)⟩
  have cc : Continuous (fun s => xy (w p.val) s) := by unfold xy; fun_prop
  have ev := cc.continuousAt (x := q p.val) |>.eventually
    (op.eventually_mem (by dsimp only; rw [xy_self]; exact mem))
  obtain ⟨s,⟨y,hy⟩,hs⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Iio (q p.val)))).exists
  have m : xy (w p.val) s ∈ U := hy ▸ (show F y ∈ U from (j.symm (i y)).property)
  have a := ((hu _).mp m).2
  change f ((xy _ _).1 - (xy _ _).2) ≤ (xy _ _).1 + (xy _ _).2 at a
  rw [diff_xy,sum_xy,hp] at a
  exact (show s < q p.val from hs).not_ge a

def axis (x : ℝ) := xy x (-|x|)
lemma axis_pos {x : ℝ} (h : 0 ≤ x) : axis x = (0,-x) := by
  ext <;> simp [axis,xy,abs_of_nonneg h]; ring
lemma axis_neg {x : ℝ} (h : x ≤ 0) : axis x = (x,0) := by
  ext <;> simp [axis,xy,abs_of_nonpos h]

lemma angleShape (p : Plane) :
    p ∈ angle r ↔ p ∈ square r ∧ -|w p| ≤ q p := by
  have h := sides (w p) (q p)
  rw [xy_self] at h
  exact and_congr Iff.rfl h

lemma axis_mem {x : ℝ} (hx : |x| < r) : axis x ∈ angle r := by
  have hr := (abs_nonneg x).trans_lt hx
  rcases le_total 0 x with h|h
  · rw [axis_pos h]
    exact ⟨⟨by simpa,by simpa using hx⟩,Or.inl le_rfl⟩
  rw [axis_neg h]
  exact ⟨⟨hx,by simpa⟩,Or.inr le_rfl⟩

def graphPt (P : RoundCompare.Profile e) (x : ℝ) := xy x (-P.f x)
lemma graph_mem (er : e < r/2) {x : ℝ} (hx : |x| < r) : graphPt P x ∈ profileDomain r P := by
  refine ⟨(diamond _ _ _).mpr ?_,?_⟩
  · rcases lt_or_ge |x| e with h|h
    · constructor <;> linarith [(P.bounds x).1,(P.bounds x).2,abs_nonneg x]
    rw [P.tail x h]
    constructor <;> linarith [abs_nonneg x]
  · unfold graphPt
    rw [diff_xy,sum_xy]

lemma axis_image (j : angle r ≃ₜ profileDomain r P) {p : angle r}
    (hp : -|w p.val| = q p.val) :
    graphPt P (w (j p).val) = (j p).val ∧ |w (j p).val| < r := by
  have h := graphToGraph (f := fun x => -|x|) (p := p) (r := r) (g := fun x => -P.f x) P.smooth.continuous.neg angleShape
    (fun _ => Iff.rfl) j hp
  have he : graphPt P (w (j p).val) = (j p).val := by
    unfold graphPt
    rw [show -P.f (w (j p).val) = q (j p).val from h,xy_self]
  have hm := (j p).property.1
  rw [← he] at hm
  have hl := ((diamond _ _ _).mp hm).1
  exact ⟨he,by linarith [(P.bounds (w (j p).val)).1]⟩
end Plane

section Motion
variable {r : ℝ} {f : ℝ → ℝ}

def blend (f : ℝ → ℝ) (t : unitInterval) (x : ℝ) := (1-t.val)*f x+t.val*x

lemma blend_strict (hf : StrictMonoOn f (Ioo 0 r)) (t : unitInterval) :
    StrictMonoOn (blend f t) (Ioo 0 r) := by
  intro x hx y hy h
  unfold blend
  have h' := hf hx hy h
  rcases t.property.1.eq_or_lt with h0|h0
  · simpa [← h0]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h'.le (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left h h0)

lemma localInv {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo 0 r)
    (hg : ContDiffOn ℝ ∞ g (Ioo 0 r))
    (hd : ∀ y ∈ Ioo 0 r, 0 < deriv g y) :
    ∃ (h : ℝ → ℝ) (V : Set ℝ), IsOpen V ∧ g x ∈ V ∧
      ContDiffOn ℝ ∞ h V ∧ ∀ᶠ y in 𝓝 x, h (g y) = y := by
  have c := hg.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have df := (c.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv (hd x hx).ne'
  let j := c.toOpenPartialHomeomorph g df (by simp)
  have h : x ∈ j.source := c.mem_toOpenPartialHomeomorph_source df (by simp)
  let V := j.target ∩ j.symm ⁻¹' Ioo 0 r
  refine ⟨j.symm,V,j.symm.isOpen_inter_preimage isOpen_Ioo,
    ⟨j.map_source h,show j.symm (j x) ∈ Ioo 0 r by rwa [j.left_inv h]⟩,?_,
    (j.open_source.eventually_mem h).mono fun _ hy => j.left_inv hy⟩
  intro y hy
  have cy := hg.contDiffAt (isOpen_Ioo.mem_nhds hy.2)
  exact (j.contDiffAt_symm_deriv (hd _ hy.2).ne' hy.1
    (cy.differentiableAt (by simp)).hasDerivAt cy).contDiffWithinAt

lemma blend_inv (hf : StrictMonoOn f (Ioo 0 r)) (cf : ContDiffOn ℝ ∞ f (Ioo 0 r))
    {t : unitInterval} (ht : t ≠ 0) {x : ℝ} (hx : x ∈ Ioo 0 r) :
    ∃ (h : ℝ → ℝ) (V : Set ℝ), IsOpen V ∧ blend f t x ∈ V ∧
      ContDiffOn ℝ ∞ h V ∧ ∀ᶠ y in 𝓝 x, h (blend f t y) = y := by
  apply localInv hx ((contDiffOn_const.mul cf).add (contDiffOn_const.mul contDiffOn_id))
  intro y hy
  have d := ((cf.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt
    (by simp)).hasDerivAt
  have dn : 0 ≤ deriv f y := by
    rw [← derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hy)]
    exact hf.monotoneOn.derivWithin_nonneg
  simp only [id_eq]
  rw [show deriv (fun x => (1-t.val)*f x+t.val*x) y = _ from ((d.const_mul (1-t.val)).add ((hasDerivAt_id' y).const_mul t.val)).deriv,mul_one]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) dn)
    (lt_of_le_of_ne t.property.1 (fun he => ht (Subtype.ext he.symm)))
end Motion

section Axis
variable {e : ℝ} {P : RoundCompare.Profile e}
/-- Difference coordinate of the image of the exterior point (0, -x).
Only the restriction to the positive interval is used for interpolation. -/
def speed (x : ℝ) : ℝ :=
  if hx : |x| < S.glue.rounding.radius then w (S.glue.rounding.change ⟨axis x,axis_mem hx⟩).val else x

lemma speed_eq {x : ℝ} (hx : |x| < S.glue.rounding.radius) :
    speed S x = w (S.glue.rounding.change ⟨axis x,axis_mem hx⟩).val := by simp [speed,hx]

lemma speed_tail {x : ℝ} (hx : x ∈ Ioo 0 S.glue.rounding.radius) (hx' : S.glue.rounding.support ≤ x) :
    speed S x = x := by
  rw [speed_eq S (by rw [abs_of_pos hx.1]; exact hx.2),S.glue.rounding.fixed]
  · exact diff_xy _ _
  intro h
  have h' := h.2
  change |(axis x).2| < S.glue.rounding.support at h'
  rw [axis_pos hx.1.le] at h'
  exact hx'.not_gt (by simpa [abs_of_pos hx.1] using h')

variable (G : S.glue.rounding.domain ≃ₜ profileDomain S.glue.rounding.radius P)
  (gw : ∀ x, w (G x).val = w x.val)
include gw

lemma speed_graph {x : ℝ} (hx : x ∈ Ioo 0 S.glue.rounding.radius) :
    |speed S x| < S.glue.rounding.radius ∧
      graphPt P (speed S x) = (G (S.glue.rounding.change ⟨axis x,axis_mem (by rw [abs_of_pos hx.1]; exact hx.2)⟩)).val := by
  have h : |x| < S.glue.rounding.radius := by rw [abs_of_pos hx.1]; exact hx.2
  let p : angle S.glue.rounding.radius := ⟨axis x,axis_mem h⟩
  have eq : -|w p.val| = q p.val := by
    change -|(xy x (-|x|)).1 - (xy x (-|x|)).2| = (xy x (-|x|)).1 + (xy x (-|x|)).2
    rw [diff_xy,sum_xy]
  rw [speed_eq S h,← gw]
  exact (axis_image (S.glue.rounding.change.trans G) eq).symm

lemma speed_mono : StrictMonoOn (speed S) (Ioo 0 S.glue.rounding.radius) := by
  have cr : ContinuousOn (speed S) (Ioo 0 S.glue.rounding.radius) := by
    let i : Ioo 0 S.glue.rounding.radius → angle S.glue.rounding.radius := fun x =>
      ⟨axis x,axis_mem (by rw [abs_of_pos x.property.1]; exact x.property.2)⟩
    have ci : Continuous i := by unfold i axis xy; fun_prop
    rw [continuousOn_iff_continuous_domRestrict]
    have c := continuous_subtype_val.comp (S.glue.rounding.change.continuous.comp ci)
    exact (c.fst.sub c.snd).congr fun x =>
      (speed_eq S (x := x.val) (by rw [abs_of_pos x.property.1]; exact x.property.2)).symm
  have inj : InjOn (speed S) (Ioo 0 S.glue.rounding.radius) := by
    intro x hx y hy eq
    have h := (speed_graph S G gw hx).2.symm.trans
      ((congrArg (graphPt P) eq).trans (speed_graph S G gw hy).2)
    have e : axis x = axis y := congrArg Subtype.val (S.glue.rounding.change.injective (G.injective (Subtype.ext h)))
    rw [axis_pos hx.1.le,axis_pos hy.1.le] at e
    simpa using e
  refine (cr.strictMonoOn_of_injOn_Ioo (S.glue.rounding.pos.trans S.glue.rounding.small) inj).resolve_right fun h => ?_
  obtain ⟨x,hx,xr⟩ := exists_between S.glue.rounding.small
  have p : S.glue.rounding.support ∈ Ioo 0 S.glue.rounding.radius := ⟨S.glue.rounding.pos,S.glue.rounding.small⟩
  have qx : x ∈ Ioo 0 S.glue.rounding.radius := ⟨S.glue.rounding.pos.trans hx,xr⟩
  have v := h p qx hx
  rw [speed_tail S p le_rfl,speed_tail S qx hx.le] at v
  exact hx.asymm v
end Axis

variable {n : ℕ} {s : Set (ModelData.Euclidean n)} {x : s}

section Plot
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Plot (x : s) (f : s → X) := ambient id s f x

lemma Plot.pair {f : s → X} {g : s → Y} (hf : Plot x f) (hg : Plot x g) :
    Plot x (fun y => (f y,g y)) := by
  obtain ⟨U,hu,hx,F,hF,eF⟩ := hf
  obtain ⟨V,hv,hy,G,hG,eG⟩ := hg
  exact ⟨U ∩ V,hu.inter hv,⟨hx,hy⟩,_,(hF.mono inter_subset_left).prodMk
    (hG.mono inter_subset_right),(eF.and eG).mono fun _ h => Prod.ext h.1 h.2⟩

lemma Plot.map {f : s → X} (hf : Plot x f) {g : X → Y} (hg : ContDiff ℝ ∞ g) :
    Plot x (fun y => g (f y)) :=
  Radial.ambient_comp hf isOpen_univ (mem_univ _) hg.contDiffOn

lemma Plot.fst {f : s → X × Y} (hf : Plot x f) : Plot x (fun y => (f y).1) :=
  hf.map contDiff_fst
lemma Plot.snd {f : s → X × Y} (hf : Plot x f) : Plot x (fun y => (f y).2) :=
  hf.map contDiff_snd
lemma Plot.congr {f g : s → X} (hf : Plot x f) (e : f =ᶠ[𝓝 x] g) : Plot x g := by
  obtain ⟨U,hu,hx,F,hF,eF⟩ := hf
  exact ⟨U,hu,hx,F,hF,eF.trans e⟩

lemma Plot.const (v : X) : Plot x (fun _ => v) :=
  ⟨univ,isOpen_univ,mem_univ _,_,contDiffOn_const,Eventually.of_forall fun _ => rfl⟩

lemma Plot.blended {t : s → unitInterval} {v : s → ℝ} {f : ℝ → ℝ}
    (ht : Plot x (fun y => (t y).val)) (hv : Plot x v) (hf : Plot x (fun y => f (v y))) :
    Plot x (fun y => blend f (t y) (v y)) :=
  (ht.pair (hv.pair hf)).map (g := fun p => (1-p.1)*p.2.2+p.1*p.2.1) (by fun_prop)

lemma Plot.unblend {t : unitInterval} {v : s → ℝ} {f : ℝ → ℝ} {r : ℝ}
    (h : Plot x (fun y => blend f t (v y))) (hv : ContinuousAt v x) (hx : v x ∈ Ioo 0 r)
    (hm : StrictMonoOn f (Ioo 0 r)) (hs : ContDiffOn ℝ ∞ f (Ioo 0 r)) (ht : t ≠ 0) :
    Plot x v := by
  obtain ⟨g,V,ho,hx',cg,eg⟩ := blend_inv hm hs ht hx
  have hh : Plot x (fun y => g (blend f t (v y))) :=
    Radial.ambient_comp h ho hx' cg
  exact hh.congr (hv.eventually eg)
end Plot

lemma faceTest (C : Cobordism A N) :
    Preserves (charts N.smooth) (charts C.W.smooth) C.outgoing.map := by
  let : CompactSpace C.W.X := C.compact
  obtain ⟨_,K,_⟩ := DCollar.disjoint C.incoming C.outgoing C.separate
  intro _ n s f x _
  let i := fun y => ((f y,⟨0,le_rfl,K.pos⟩) : N.X × Ico (0:ℝ) K.width)
  have eq : K.j ∘ i = C.outgoing.map ∘ f := funext fun _ => K.base _
  rw [← eq,← K.product.2 _ n s i x rfl]
  exact ⟨fun h => ⟨h,Plot.const (0:ℝ)⟩,fun h => h.1⟩

lemma faceEmb (C : Cobordism A N) : IsEmbedding C.outgoing.map := by
  have := N.closed.1
  have := C.W.smooth.topologicalManifold.hausdorff
  have h := C3_1.faceParam C.outgoing
  exact ((continuous_iff_continuousAt.mpr fun x => (h.sm x).1).isClosedEmbedding h.inj).isEmbedding

lemma kept (a : Framing M 1 d) {g : s → M.X} (hg : ∀ y, g y ∉ range a.a) :
    ∀ (S : Step D.outgoing E.outgoing a),
      charts M.smooth s g x ↔ charts E.W.smooth s (S.glue.old ∘ D.outgoing.map ∘ g) x := by
  intro T
  let i : s → complement a := fun y => ⟨g y,fun ⟨z,_,hz⟩ => hg y ⟨z,hz⟩⟩
  have e : E.outgoing.map ∘ T.endMap.keep ∘ i = T.glue.old ∘ D.outgoing.map ∘ g :=
    funext fun y => T.oldEnd (i y)
  rw [← e]
  exact (T.endMap.keepSmooth _ n s i x rfl).trans (faceTest E _ n s _ x rfl)

lemma marked (apart : Disjoint (range a.a) (range b.a)) :
    Preserves (wallPlots 1 d) (charts E.W.smooth) (mark S b) := by
  intro _ n s f x _
  exact (b.smooth _ n s f x rfl).trans (kept a (g := b.a ∘ f)
    (fun y h => disjoint_left.mp apart h (mem_range_self (f y))) S)

abbrev Side (d : ℕ) (r : ℝ) := Rim 1 d × Ioo (0:ℝ) r
def sidePt {r : ℝ} (p : Side d r) : Patch 1 d r :=
  (p.1,⟨axis p.2.val,axis_mem (by rw [abs_of_pos p.2.property.1]; exact p.2.property.2)⟩)
lemma side_val {r : ℝ} (p : Side d r) : (sidePt p).2.val = (0,-p.2.val) :=
  axis_pos p.2.property.1.le

def edge (p : Side d S.glue.rounding.radius) := sharp S.glue.rounding (sidePt p)

lemma edge_data (p : Side d S.glue.rounding.radius) :
    ∃ y, y ∉ range a.a ∧ S.glue.old (D.outgoing.map y) = edge S p := by
  let R := S.glue.rounding
  let v : leftHalf R.radius := ⟨(sidePt p).2.val,(sidePt p).2.property.1,
    by rw [side_val]⟩
  obtain ⟨y,hy⟩ := leftBoundaryOutgoing S p.1 v (by change (sidePt p).2.val.1 = 0; rw [side_val])
  have e : S.glue.old (D.outgoing.map y) = edge S p := (congrArg S.glue.old hy).trans
    (R.oldChart (p.1,v))
  refine ⟨y,?_,e⟩
  rintro ⟨z,rfl⟩
  have h := ((wallRange R (sidePt p)).mp ⟨z,e⟩).2
  rw [side_val] at h
  exact (neg_lt_zero.mpr p.2.property.1).not_ge h

lemma edgePlots (g : s → Side d S.glue.rounding.radius) (x : s) :
    charts E.W.smooth s (edge S ∘ g) x ↔
      Plot x (fun y => ((g y).1.1.val,(g y).1.2.val,(g y).2.val)) := by
  let R := S.glue.rounding
  choose j hj ej using edge_data S
  have eq : edge S ∘ g = S.glue.old ∘ D.outgoing.map ∘ j ∘ g := funext fun y => (ej _).symm
  let i : s → Rim 1 d × leftHalf R.radius := fun y =>
    ((g y).1,⟨(sidePt (g y)).2.val,(sidePt (g y)).2.property.1,by rw [side_val]⟩)
  have e : R.left ∘ i = D.outgoing.map ∘ j ∘ g := funext fun y =>
    S.glue.oldEmb.injective ((R.oldChart (i y)).trans (ej _).symm)
  rw [eq,← kept a (g := j ∘ g) (fun y => hj _) S]
  refine (faceTest D _ n s (j ∘ g) x rfl).trans ?_
  rw [← e]
  refine (R.leftProduct.2 _ n s i x rfl).symm.trans ?_
  change Plot x (fun y => ((g y).1.1.val,(g y).1.2.val,(sidePt (g y)).2.val)) ↔ _
  simp only [side_val]
  constructor
  · intro h
    exact h.fst.pair (h.snd.fst.pair (by simpa using h.snd.snd.snd.map (g := Neg.neg) contDiff_neg))
  · intro h
    exact h.fst.pair (h.snd.fst.pair ((Plot.const 0).pair (h.snd.snd.map contDiff_neg)))

/-- Read the reparametrization along a constant rim point by testing the
smooth inclusion of the kept part of the outgoing face. -/
lemma speed_smooth (z : Rim 1 d) : ContDiffOn ℝ ∞ (speed S) (Ioo 0 S.glue.rounding.radius) := by
  let R := S.glue.rounding
  let c : ModelData.Euclidean 1 ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [ModelData.Euclidean])
  let U := c ⁻¹' Ioo 0 R.radius
  have ou : IsOpen U := isOpen_Ioo.preimage c.continuous
  let g : U → Side d R.radius := fun y => (z,⟨c y.val,y.property⟩)
  intro t ht
  let x : U := ⟨c.symm t,by simpa [U] using ht⟩
  have p : Plot x (fun y : U => c y.val) :=
    ⟨univ,isOpen_univ,mem_univ _,c,c.contDiff.contDiffOn,Eventually.of_forall fun _ => rfl⟩
  have h := (edgePlots S g x).mpr ((Plot.const z.1.val).pair ((Plot.const z.2.val).pair p))
  let v : U → Rim 1 d × R.domain := fun y => (z,R.change (sidePt (g y)).2)
  have hv : Plot x (fun y => (z.1.val,z.2.val,(v y).2.val)) :=
    (R.product.2 _ 1 U v x rfl).mpr h
  have hw : Plot x (fun y => speed S (c y.val)) := by
    apply (hv.snd.snd.map (g := w) (by unfold w; fun_prop)).congr
    exact Eventually.of_forall fun y => (speed_eq S (x := c y.val)
      (by rw [abs_of_pos (g y).2.property.1]; exact (g y).2.property.2)).symm
  obtain ⟨V,ho,hx,F,hF,eF⟩ := hw
  have ev : ∀ᶠ y in 𝓝 x.val, F y = speed S (c y) := by
    rw [← (ou.isOpenEmbedding_subtypeVal.map_nhds_eq x)]
    exact eF
  apply ContDiffAt.contDiffWithinAt
  have hd := (hF.contDiffAt (ho.mem_nhds hx)).comp t c.symm.contDiff.contDiffAt
  exact hd.congr_of_eventuallyEq ((c.symm.continuous.continuousAt (x := t)).eventually
    ev |>.mono fun y hy => by simpa using hy.symm)

lemma sharp_graph_end {p : Patch 1 d S.glue.rounding.radius}
    (h : -|w p.2.val| = q p.2.val) :
    sharp S.glue.rounding p ∈ range E.outgoing.map := by
  let R := S.glue.rounding
  have e : axis (w p.2.val) = p.2.val := by unfold axis; rw [h,xy_self]
  rcases lt_or_ge 0 (w p.2.val) with hp|hp
  · rw [axis_pos hp.le] at e
    have hh : w p.2.val < R.radius := by
      have hs := p.2.property.1.2
      rw [← e] at hs
      simpa [abs_of_pos hp] using hs
    let z : Side d R.radius := (p.1,⟨w p.2.val,hp,hh⟩)
    have eq : sidePt z = p := Prod.ext rfl (Subtype.ext ((side_val z).trans e))
    obtain ⟨y,hy,ey⟩ := edge_data S z
    let v : complement a := ⟨y,fun ⟨u,_,hu⟩ => hy ⟨u,hu⟩⟩
    exact ⟨_,(S.oldEnd v).trans (ey.trans (congrArg (sharp R) eq))⟩
  rw [axis_neg hp] at e
  have hz : p.2.val.2 = 0 := (congrArg Prod.snd e).symm
  let v : quadrant R.radius := ⟨p.2.val,p.2.property.1,
    (congrArg Prod.fst e).symm.le.trans hp,hz.ge⟩
  let y := R.right (p.1,v)
  have hy : ‖y.2.val‖ = 1 := (R.rightFree (p.1,v)).mpr hz
  let z : Wall d 1 := (⟨y.2.val,hy⟩,y.1)
  exact ⟨_,(S.newEnd z).trans (R.blockChart (p.1,v))⟩

structure Motion where
  e : ℝ
  small : e < S.glue.rounding.radius / 2
  P : RoundCompare.Profile e
  G : S.glue.rounding.domain ≃ₜ profileDomain S.glue.rounding.radius P
  gw : ∀ x, w (G x).val = w x.val
  sg : smoothRestriction G
  si : smoothRestriction G.symm

namespace Motion
variable {S} (m : Motion S)

def j (p : Rim 1 d × profileDomain S.glue.rounding.radius m.P) := S.glue.rounding.chart (p.1,m.G.symm p.2)

lemma pj : openProduct (seamPlots 1 d _) (charts E.W.smooth) m.j :=
  seamProduct (F := m.G.symm) m.si m.sg S.glue.rounding.product

def pos (t : unitInterval) (p : Side d S.glue.rounding.radius) : profileDomain S.glue.rounding.radius m.P :=
  ⟨graphPt m.P (blend (speed S) t p.2.val),graph_mem m.small (by
    have h := abs_lt.mp (speed_graph S m.G m.gw p.2.property).1
    have h' := abs_lt.mp (show |p.2.val| < S.glue.rounding.radius by
      rw [abs_of_pos p.2.property.1]; exact p.2.property.2)
    apply abs_lt.mpr
    unfold blend
    exact convex_Ioo _ _ (show speed S p.2.val ∈ Ioo _ _ from h) (show p.2.val ∈ Ioo _ _ from h') (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val))⟩

def move (t : unitInterval) (p : Side d S.glue.rounding.radius) := m.j (p.1,m.pos t p)

lemma atZero (p : Side d S.glue.rounding.radius) : m.move 0 p = edge S p := by
  have e : m.pos 0 p = m.G (S.glue.rounding.change (sidePt p).2) := by
    apply Subtype.ext
    change graphPt m.P (blend (speed S) 0 p.2.val) = _
    simpa [blend] using!
      (speed_graph S m.G m.gw p.2.property).2
  unfold move j
  simp only [e,Homeomorph.symm_apply_apply]
  rfl

lemma fixed {p : Side d S.glue.rounding.radius} (h : S.glue.rounding.support ≤ p.2.val) (t : unitInterval) :
    m.move t p = edge S p := by
  rw [← m.atZero]
  exact congrArg (fun v => m.j (p.1,v)) (show m.pos t p = m.pos 0 p from
    Subtype.ext (congrArg (graphPt m.P) (show blend (speed S) t p.2.val =
      blend (speed S) 0 p.2.val by unfold blend; rw [speed_tail S p.2.property h]; ring)))

lemma inside (t : unitInterval) (p : Side d S.glue.rounding.radius) :
    m.move t p ∈ range (sharp S.glue.rounding) ∧ m.move t p ∈ range E.outgoing.map := by
  let H := S.glue.rounding.change.trans m.G
  let v := m.pos t p
  let b : Patch 1 d S.glue.rounding.radius := (p.1,H.symm v)
  have eq : sharp S.glue.rounding b = m.move t p := by
    change S.glue.rounding.chart (p.1,S.glue.rounding.change (S.glue.rounding.change.symm (m.G.symm v))) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  refine ⟨⟨b,eq⟩,eq ▸ sharp_graph_end S (p := b) ?_⟩
  apply graphToGraph (p := v) (r := S.glue.rounding.radius) (f := fun y => -m.P.f y)
    (g := fun y => -|y|) continuous_id.abs.neg (fun _ => Iff.rfl) angleShape H.symm
  change -m.P.f (w (graphPt m.P _)) = q (graphPt m.P _)
  unfold w q graphPt
  rw [diff_xy,sum_xy]

lemma inj (t : unitInterval) : Function.Injective (m.move t) := by
  intro p v e
  have h := m.pj.1.injective (show m.j (p.1,m.pos t p) = m.j (v.1,m.pos t v) from e)
  refine Prod.ext (Prod.mk.inj h).1 (Subtype.ext
    ((blend_strict (speed_mono S m.G m.gw) t).injOn p.2.property v.2.property ?_))
  have hw : w (m.pos t p).val = w (m.pos t v).val :=
    congrArg (fun z => w z.2.val) h
  simpa only [pos,w,graphPt,diff_xy] using hw

lemma movePlots (g : s → Side d S.glue.rounding.radius) (t : s → unitInterval) (x : s) :
    charts E.W.smooth s (fun y => m.move (t y) (g y)) x ↔
      Plot x (fun y => ((g y).1.1.val,(g y).1.2.val,blend (speed S) (t y) (g y).2.val)) := by
  let i := fun y => ((g y).1,m.pos (t y) (g y))
  refine (m.pj.2 _ n s i x rfl).symm.trans ?_
  change Plot x (fun y => ((g y).1.1.val,(g y).1.2.val,
    graphPt m.P (blend (speed S) (t y) (g y).2.val))) ↔ _
  constructor
  · intro h
    have k := h.snd.snd.map (g := w) (by unfold w; fun_prop)
    simp only [graphPt,w,diff_xy] at k
    exact h.fst.pair (h.snd.fst.pair k)
  intro h
  have c : ContDiff ℝ ∞ (graphPt m.P) := by
    have := m.P.smooth
    unfold graphPt xy
    fun_prop
  exact h.fst.pair (h.snd.fst.pair (h.snd.snd.map c))

def path (t : unitInterval) : E.W.X → E.W.X := Function.extend (edge S) (m.move t) id

lemma on_edge (t : unitInterval) (p : Side d S.glue.rounding.radius) :
    m.path t (edge S p) = m.move t p := by
  have hi : Function.Injective (edge S) := by rw [← funext m.atZero]; exact m.inj 0
  exact hi.extend_apply _ _ _

lemma off {y : E.W.X} (h : y ∉ range (edge S)) (t : unitInterval) :
    m.path t y = y := Function.extend_apply' _ _ _ h

lemma start (y : E.W.X) : m.path 0 y = y := by
  by_cases h : y ∈ range (edge S)
  · obtain ⟨p,rfl⟩ := h
    rw [on_edge,atZero]
  exact m.off h 0

lemma right_side (apart : Disjoint (range a.a) (range b.a)) {v : Wall 1 d}
    (h : mark S b v ∈ range (sharp S.glue.rounding)) :
    mark S b v ∈ range (edge S) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨hz,hn⟩ := exteriorAxis S apart hp
  have hr : -p.2.val.2 < S.glue.rounding.radius :=
    (neg_le_abs _).trans_lt p.2.property.1.2
  let q : Side d S.glue.rounding.radius := (p.1,⟨-p.2.val.2,neg_pos.mpr hn,hr⟩)
  have eq : sidePt q = p := Prod.ext rfl (Subtype.ext
    ((side_val q).trans (Prod.ext hz.symm (neg_neg _))))
  exact ⟨q,(congrArg (sharp S.glue.rounding) eq).trans hp⟩

lemma far {y : E.W.X} (h : y ∉ range (sharp S.glue.rounding)) :
    ∀ᶠ z in 𝓝 y, ∀ t, m.path t z = z := by
  have := E.W.smooth.topologicalManifold.hausdorff
  let R := S.glue.rounding
  let K := {x : Patch 1 d R.radius | |x.2.val.1| ≤ R.support ∧ |x.2.val.2| ≤ R.support}
  have hc : IsCompact K := compactAngle R.small
  have hn : y ∉ sharp R '' K := fun hy => h (image_subset_range _ _ hy)
  filter_upwards [(hc.image (embedding R).continuous).isClosed.isOpen_compl.eventually_mem hn]
    with z hz
  intro t
  by_cases he : z ∈ range (edge S)
  · obtain ⟨p,rfl⟩ := he
    rw [on_edge]
    apply m.fixed
    by_contra! bad
    apply hz
    refine ⟨sidePt p,?_,rfl⟩
    change |(sidePt p).2.val.1| ≤ R.support ∧ |(sidePt p).2.val.2| ≤ R.support
    rw [side_val]
    simp [abs_of_pos p.2.property.1,R.pos.le,bad.le,R]
  exact m.off he t

lemma edge_emb : IsEmbedding (edge S) := by
  have ci : Continuous (sidePt (d := d) (r := S.glue.rounding.radius)) := by
    unfold sidePt axis xy
    fun_prop
  let i := sidePt (d := d) (r := S.glue.rounding.radius)
  let j := fun p : Patch 1 d S.glue.rounding.radius => (p.1,-p.2.val.2)
  have hj : Continuous j := by unfold j; fun_prop
  have he : j ∘ i = Prod.map id Subtype.val := by
    funext p; exact Prod.ext rfl (by simp [i,j,side_val])
  have hi : IsEmbedding (j ∘ i) := he.symm ▸ IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  exact (embedding S.glue.rounding).isEmbedding.comp (.of_comp ci hj hi)

lemma contMark (b : Framing M 1 d) : Continuous (mark S b) :=
  S.glue.oldEmb.continuous.comp ((faceEmb D).continuous.comp b.emb.continuous)

lemma germ {X : Type} [TopologicalSpace X] {x : X} (apart : Disjoint (range a.a) (range b.a))
    {u : X → Wall 1 d} (hu : ContinuousAt u x)
    (h : mark S b (u x) ∈ range (sharp S.glue.rounding)) :
    ∃ g : X → Side d S.glue.rounding.radius, ContinuousAt g x ∧
      edge S ∘ g =ᶠ[𝓝 x] mark S b ∘ u := by
  have c := (contMark (S := S) b).continuousAt.comp hu
  have ev : ∀ᶠ y in 𝓝 x, mark S b (u y) ∈ range (edge S) :=
    (c.eventually ((embedding S.glue.rounding).isOpen_range.eventually_mem h)).mono
      fun _ hy => right_side apart hy
  have : Nonempty (Side d S.glue.rounding.radius) := ⟨ev.self_of_nhds.choose⟩
  let g := Function.invFun (edge S) ∘ mark S b ∘ u
  have e : edge S ∘ g =ᶠ[𝓝 x] mark S b ∘ u := ev.mono fun _ hy => Function.invFun_eq hy
  exact ⟨g,(edge_emb (S := S)).isInducing.continuousAt_iff.mpr (c.congr e.symm),e⟩

lemma moveCont (t : unitInterval) : Continuous (m.move t) := by
  apply m.pj.1.continuous.comp (continuous_fst.prodMk _)
  have h : Continuous (fun p : Side d S.glue.rounding.radius => speed S p.2.val) :=
    continuous_iff_continuousAt.mpr fun p =>
      ((speed_smooth S p.1).continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds p.2.property)).comp (f := fun y : Side d S.glue.rounding.radius => y.2.val) (continuous_snd.subtype_val.continuousAt)
  have c : Continuous (graphPt m.P) := by
    have := m.P.smooth.continuous
    unfold graphPt xy
    fun_prop
  exact (c.comp ((continuous_const.mul h).add
    (continuous_const.mul continuous_snd.subtype_val))).subtype_mk _

lemma pathEmb (apart : Disjoint (range a.a) (range b.a)) (t : unitInterval) :
    IsEmbedding (m.path t ∘ mark S b) := by
  let : CompactSpace (HandleData.Sphere 1) := Radial.sphereCompact
  let : CompactSpace (Disk d) := Radial.ballCompact
  have := E.W.smooth.topologicalManifold.hausdorff
  have hm := S.glue.oldEmb.comp ((faceEmb D).comp b.emb)
  have hc : Continuous (m.path t ∘ mark S b) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases h : mark S b y ∈ range (sharp S.glue.rounding)
    · obtain ⟨g,cg,eg⟩ := germ apart (u := id) continuousAt_id h
      apply ((m.moveCont t).continuousAt.comp cg).congr
      filter_upwards [eg] with z hz
      change edge S (g z) = mark S b z at hz
      exact (m.on_edge t _).symm.trans (congrArg (m.path t) hz)
    exact (contMark (S := S) b).continuousAt.congr
      (((contMark (S := S) b).continuousAt.eventually (m.far h)).mono fun _ hy => (hy t).symm)
  apply IsClosedEmbedding.isEmbedding
  apply hc.isClosedEmbedding
  have un {v : Wall 1 d} (hv : mark S b v ∉ range (sharp S.glue.rounding)) :
      m.path t (mark S b v) = mark S b v := (m.far hv).self_of_nhds t
  intro u v he
  change m.path t (mark S b u) = m.path t (mark S b v) at he
  apply hm.injective
  change mark S b u = mark S b v
  by_cases hu : mark S b u ∈ range (sharp S.glue.rounding)
  · obtain ⟨p,hp⟩ := right_side apart hu
    rw [← hp,on_edge] at he
    by_cases hv : mark S b v ∈ range (sharp S.glue.rounding)
    · obtain ⟨q,hq⟩ := right_side apart hv
      rw [← hq,on_edge] at he
      rw [← hp,← hq,m.inj t he]
    rw [un hv] at he
    exact (hv (he ▸ (m.inside t p).1)).elim
  rw [un hu] at he
  by_cases hv : mark S b v ∈ range (sharp S.glue.rounding)
  · obtain ⟨q,hq⟩ := right_side apart hv
    rw [← hq,on_edge] at he
    exact (hu (he.symm ▸ (m.inside t q).1)).elim
  rw [un hv] at he
  exact he

lemma wallCont {u : s → Wall 1 d} (h : wallPlots 1 d s u x) : ContinuousAt u x := by
  obtain ⟨U,o,hx,F,hF,e⟩ := h
  have hc : ContinuousAt (fun y => ((u y).1.val,(u y).2.val)) x :=
    ((hF.continuousOn.continuousAt (o.mem_nhds hx)).comp
      continuous_subtype_val.continuousAt).congr e
  exact (IsEmbedding.subtypeVal.continuousAt_iff.mpr hc.fst).prodMk_nhds
    (IsEmbedding.subtypeVal.continuousAt_iff.mpr hc.snd)

lemma push (apart : Disjoint (range a.a) (range b.a))
    {u : s → Wall 1 d} {t : s → unitInterval}
    (hu : wallPlots 1 d s u x) (ht : Plot x (fun y => (t y).val)) :
    charts E.W.smooth s (fun y => m.path (t y) (mark S b (u y))) x := by
  have c := wallCont hu
  have h := (marked S apart _ n s u x rfl).mp hu
  by_cases hx : mark S b (u x) ∈ range (sharp S.glue.rounding)
  · obtain ⟨g,cg,eg⟩ := germ apart c hx
    have he := (edgePlots S g x).mp ((DGlue.chartsCongr _ eg).mpr h)
    have hs : Plot x (fun y => speed S (g y).2.val) :=
      Radial.ambient_comp he.snd.snd isOpen_Ioo (g x).2.property (speed_smooth S (g x).1)
    have mov := (m.movePlots g t x).mpr
      (he.fst.pair (he.snd.fst.pair (Plot.blended ht he.snd.snd hs)))
    refine (DGlue.chartsCongr _ ?_).mp mov
    exact eg.mono fun y hy => (m.on_edge _ _).symm.trans (congrArg (m.path (t y)) hy)
  exact (DGlue.chartsCongr _ ((h.1.eventually (m.far hx)).mono
    fun y hy => hy (t y))).mpr h

/-- At positive times the linear term gives a positive derivative even
when the initial coordinate has vanishing derivative. At zero use the
original framing directly. -/
lemma pull (apart : Disjoint (range a.a) (range b.a))
    (t : unitInterval) {u : s → Wall 1 d}
    (h : charts E.W.smooth s (m.path t ∘ mark S b ∘ u) x) :
    wallPlots 1 d s u x := by
  have c : ContinuousAt u x := (m.pathEmb apart t).continuousAt_iff.mpr h.1
  apply (marked S apart _ n s u x rfl).mpr
  by_cases hx : mark S b (u x) ∈ range (sharp S.glue.rounding)
  · obtain ⟨g,cg,eg⟩ := germ apart c hx
    have eq : (fun y => m.move t (g y)) =ᶠ[𝓝 x] m.path t ∘ mark S b ∘ u :=
      eg.mono fun y hy => (m.on_edge t _).symm.trans (congrArg (m.path t) hy)
    have he := (DGlue.chartsCongr _ eq).mpr h
    by_cases ht : t = 0
    · subst t
      simp only [atZero] at he
      exact (DGlue.chartsCongr _ eg).mp he
    have k := (m.movePlots g (fun _ => t) x).mp he
    refine (DGlue.chartsCongr _ eg).mp ((edgePlots S g x).mpr
      (k.fst.pair (k.snd.fst.pair ?_)))
    exact Plot.unblend k.snd.snd (continuous_subtype_val.continuousAt.comp cg.snd)
      (g x).2.property (speed_mono S m.G m.gw) (speed_smooth S (g x).1) ht
  have cm := (contMark (S := S) b).continuousAt.comp c
  exact (DGlue.chartsCongr _ ((cm.eventually (m.far hx)).mono fun _ hy => hy t)).mp h

lemma outgoing (apart : Disjoint (range a.a) (range b.a)) (t : unitInterval) (p : Wall 1 d) :
    m.path t (mark S b p) ∈ range E.outgoing.map := by
  by_cases h : mark S b p ∈ range (edge S)
  · obtain ⟨v,hv⟩ := h
    rw [← hv,on_edge]
    exact (m.inside t v).2
  rw [m.off h]
  let v : complement a := ⟨b.a p,fun ⟨z,_,hz⟩ =>
    disjoint_left.mp apart ⟨z,hz⟩ (mem_range_self p)⟩
  exact ⟨_,S.oldEnd v⟩

lemma family (apart : Disjoint (range a.a) (range b.a)) :
    ∃ c : unitInterval → Framing N 1 d, AttachTransport.Isotopy c ∧
      ∀ t, E.outgoing.map ∘ (c t).a = m.path t ∘ mark S b := by
  choose j ej using m.outgoing apart
  have e (t) : E.outgoing.map ∘ j t = m.path t ∘ mark S b := funext (ej t)
  have emb (t) : IsEmbedding (j t) := (faceEmb E).of_comp_iff.mp
    (by rw [e]; exact m.pathEmb apart t)
  have plots (t) : Preserves (wallPlots 1 d) (charts N.smooth) (j t) := by
    intro _ n s u x _
    refine Iff.trans ?_ (faceTest E _ n s (j t ∘ u) x rfl).symm
    rw [← Function.comp_assoc,e]
    exact ⟨fun hu => m.push apart (t := fun _ => t) hu (Plot.const _),m.pull apart t⟩
  refine ⟨fun t => ⟨b.dim,j t,emb t,plots t⟩,?_,e⟩
  intro n s f x h
  have k : Plot x (fun y => ((f y).1.val,(f y).2.1.val,(f y).2.2.val)) := h
  let u := fun y => j (f y).1 (f y).2
  apply (faceTest E _ n s u x rfl).mpr
  have eq : E.outgoing.map ∘ u = fun y => m.path (f y).1 (mark S b (f y).2) :=
    funext fun y => ej _ _
  rw [eq]
  exact m.push apart (u := Prod.snd ∘ f) (t := Prod.fst ∘ f) k.snd k.fst

end Motion

theorem track : LocalTrack.{u} := by
  intro d hd A M N D E a b apart S R e P G small gw sg si l cl eq
  let m : Motion S := ⟨e,small,P,G,gw,sg,si⟩
  obtain ⟨c,hc,ec⟩ := m.family apart
  refine ⟨c,hc,(ec 0).trans (funext fun p => m.start _),(ec 1).trans ?_⟩
  funext p
  change m.path 1 (mark S b p) = l (mark S b p)
  by_cases h : mark S b p ∈ range (sharp R)
  · obtain ⟨v,hv⟩ := Motion.right_side apart h
    obtain ⟨lt,z,hz,el⟩ := eq (sidePt v) ⟨p,hv.symm⟩
    rw [side_val] at lt hz
    have he : e ≤ |v.2.val| := by
      rw [abs_of_pos v.2.property.1]
      simpa using lt.le
    have ep : m.pos 1 v = z := by
      apply Subtype.ext
      change graphPt P (blend (speed S) 1 v.2.val) = z.val
      have e1 : blend (speed S) 1 v.2.val = v.2.val := by simp [blend]
      rw [e1,graphPt,P.tail _ he,hz]
      exact axis_pos v.2.property.1.le
    rw [← hv,m.on_edge]
    unfold Motion.move Motion.j
    simp only [ep]
    exact el.symm
  have f : l (mark S b p) = mark S b p :=
    Classical.byContradiction fun hn => h (cl (subset_closure hn))
  exact ((m.far h).self_of_nhds 1).trans f.symm

end Protection

theorem roundProtected : roundProtectedType.{u} := Protection.ofLocalTrack Protection.track

end JointTopology.BallTube
