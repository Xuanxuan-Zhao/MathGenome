import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSeamAlignment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSeamCollarSides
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


open Sides
variable {s b : ℝ} {e : Width}


lemma inv_match {X : Type*} [TopologicalSpace X] {P : Plots X}
    (F : X ≃ₜ X) (hf : ∀ x, matchesAt P P F x) :
    ∀ x, matchesAt P P F.symm x := by
  intro x n U f z hz
  have hm := hf _ n U (F.symm ∘ f) z (congrArg F.symm hz)
  rw [show (⇑F ∘ ⇑F.symm ∘ f) = f from funext fun t => F.apply_symm_apply (f t)] at hm
  exact hm.symm

lemma inv_fix {X : Type*} [TopologicalSpace X] (F : X ≃ₜ X) (x : X)
    (hf : ⇑F =ᶠ[𝓝 x] id) : ⇑F.symm =ᶠ[𝓝 x] id := by
  filter_upwards [hf] with y hy
  apply F.injective
  rw [F.apply_symm_apply]
  exact hy.symm

structure Fitted (J : Pushout C.W D.W (C.outgoing.map ∘ a.a))
    (G : UnionSpace w.transition) (c : Collared C) (h : Room w r)
    (hr : r ≤ S.glue.rounding.radius) : Prop where
  fix : ∀ x, J.old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old
  deep : ∀ x ∈ Deep.outside c, J.old =ᶠ[𝓝 x] S.glue.old
  old : ∀ x, matchesAt (charts C.W.smooth) (StepCompare.sectorPlots S.glue.rounding id) J.old x
  block : ∀ x, matchesAt (handlePlots k (q+1)) (StepCompare.sectorPlots S.glue.rounding id) J.block x
  support : ∃ K : Set (Quarter k (q+1) S.glue.rounding.radius), IsCompact K ∧
    ∀ v ∉ S.glue.rounding.right '' K, J.block v = S.glue.block v
  bare : ∀ e : Width, Aligned (S:=S) J G c h e hr

include h in
lemma fit (hf : Foot S p B) (hr : 0 < r) :
    ∃ (s : ℝ) (hs : Room w s) (hs₀ : s ≤ S.glue.rounding.radius)
      (J : Pushout C.W D.W (C.outgoing.map ∘ a.a)), 0 < s ∧ s ≤ r ∧ Fitted (S:=S) J G c hs hs₀ := by
  obtain ⟨F,F',ρ,t,ht,ht₀,htr,fix,deep,old,new,hρ,gρ,supp,fl,fr⟩ := geometry G c h hf hr
  have ht' : Room w t :=
    ⟨htr.trans_lt h.small,fun x hx => h.inside _ (square_mono htr hx),htr.trans_lt h.shallow⟩
  obtain ⟨Q,qo,qb⟩ := StepCompare.quotientComparison S.glue.toPushout S.glue.toPushout
    F.symm F'.symm ρ.symm
    (by intro z;apply F.injective;rw [F.apply_symm_apply,hρ,ρ.apply_symm_apply])
    (by intro z;apply F'.injective;rw [F'.apply_symm_apply,gρ,ρ.apply_symm_apply])
  let J := transportPush S.glue.toPushout Q
  have jo : J.old = S.glue.old ∘ F.symm := funext qo
  have jb : J.block = S.glue.block ∘ F'.symm := funext qb
  refine ⟨t,ht',ht₀,J,ht,htr,?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [jo]
    exact (inv_fix F _ (fix x)).fun_comp S.glue.old
  · intro x hx
    rw [jo]
    exact (inv_fix F x (deep x hx)).fun_comp S.glue.old
  · rw [jo]
    intro x n U f z hz
    exact (inv_match F old x n U f z hz).trans
      (StepCompare.old_preserves S.glue _ n U (F.symm ∘ f) z (congrArg F.symm hz))
  · rw [jb]
    intro x n U f z hz
    exact (inv_match F' new x n U f z hz).trans
      (StepCompare.block_preserves S.glue _ n U (F'.symm ∘ f) z (congrArg F'.symm hz))
  · obtain ⟨K,hK,kf⟩ := supp
    refine ⟨K,hK,fun v hv => ?_⟩
    rw [jb,Function.comp_apply,show F'.symm v = v from F'.symm_apply_eq.mpr (kf v hv).symm]
  intro e
  constructor
  · intro v z a' eq
    have hn := (view_facts ht' (show angle t ⊆ angle t from Subset.rfl) (z,a')).1
    have hv := (lower_range S p G c _).mp ⟨v,eq⟩
    unfold rawModel modelTube at hv
    rw [height_chart] at hv
    have h0 : 0 ≤ a'.val.1 := by
      rw [← hn]
      exact neg_nonneg.mpr hv
    let x : leftHalf r := ⟨a'.val,square_mono htr a'.property.1,h0⟩
    let y : leftHalf S.glue.rounding.radius := ⟨a'.val,square_mono ht₀ a'.property.1,h0⟩
    have ev : v = l G c h (z,x) :=
      (lower_closed S p G c).injective (eq.trans (l_eq G c h (z,x)).symm)
    have hF : F.symm (c.right.j v) = S.glue.rounding.left (z,y) := by
      rw [ev]
      exact F.symm_apply_eq.mpr (fl z y x a'.property.1 rfl).symm
    rw [jo,Function.comp_apply,hF]
    exact S.glue.rounding.oldChart (z,y)
  · intro v z a' eq
    have hn := (view_facts ht' (show angle t ⊆ angle t from Subset.rfl) (z,a')).1
    have hv : handlePoint S p v = view p (z,a') := congrArg Subtype.val (G.chartOpen.injective eq)
    have hc := handle_mem S p v
    rw [hv] at hc
    have h0 : a'.val.1 ≤ 0 ∧ 0 ≤ a'.val.2 := by
      rw [← hn]
      exact ⟨neg_nonpos.mpr hc.1,hc.2⟩
    let x : quadrant r := ⟨a'.val,square_mono htr a'.property.1,h0⟩
    let y : quadrant S.glue.rounding.radius := ⟨a'.val,square_mono ht₀ a'.property.1,h0⟩
    have ev : v = m G h (z,x) :=
      (handle_closed S p G).injective (eq.trans (m_eq G h (z,x)).symm)
    have hF : F'.symm v = S.glue.rounding.right (z,y) := by
      rw [ev]
      exact F'.symm_apply_eq.mpr (fr z y x a'.property.1 rfl).symm
    rw [jb,Function.comp_apply,hF]
    exact S.glue.rounding.blockChart (z,y)





lemma narrower (m : Width)
    (G : UnionSpace w.transition) (c : Collared C) (h : Room w r) (hr : 0 < r)
    (hr₀ : r ≤ S.glue.rounding.radius)
    (J : Pushout C.W D.W (C.outgoing.map ∘ a.a))
    (qJ : Fitted (S:=S) J G c h hr₀) :
    ∃ (e : Width) (b s : ℝ) (T : Tune S.glue.rounding p.r e b s),
      e.val < m.val ∧ e.val ≤ p.w.val ∧ 4*e.val < r ∧ s < r ∧ S.glue.rounding.support ≤ b ∧ b < S.glue.rounding.radius ∧
      (∀ x, T.E ∘ J.old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old) ∧
      (∀ x ∈ Deep.outside c, matchesAt (charts C.W.smooth) (charts D.W.smooth) (T.E ∘ J.old) x) := by
  let := D.compact
  obtain ⟨a₁,b,hb,hbr,hr',hT⟩ := transports S.glue.rounding p.r
  obtain ⟨t,ht,hleft⟩ := small_left S c
  obtain ⟨s,hs,hu⟩ := exists_between (lt_min hr (lt_min ht (S.glue.rounding.pos.trans hb)))
  obtain ⟨hsr,hu⟩ := lt_min_iff.mp hu
  obtain ⟨st,sb⟩ := lt_min_iff.mp hu
  let e : Width := ⟨min (min p.w.val (m.val/2)) (s/8),lt_min (lt_min p.w.property (half_pos m.property)) (by linarith)⟩
  have he : e.val ≤ s/8 := min_le_right _ _
  obtain ⟨T⟩ := hT e (by linarith [e.property])
  obtain ⟨f,hh⟩ := sharp p.r e (show 4*e.val ≤ s by linarith) (sb.trans (hbr.trans hr'))
  obtain ⟨E,hE,ho⟩ := T.rechart (hb.trans hbr).le hr' f (sb.trans hbr).le hh
  let U : Tune S.glue.rounding p.r e b s := ⟨T,f,E,hh,hE,ho⟩
  refine ⟨e,b,s,U,lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self m.property),
    (min_le_left _ _).trans (min_le_left _ _),by linarith,hsr,(hb.trans hbr).le,hr',?_,?_⟩
  · intro x
    have eq : E ∘ S.glue.old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old :=
      S.glue.oldEmb.continuous.continuousAt.eventually (ho _ (incoming S x))
    exact ((qJ.fix x).fun_comp E).trans eq
  intro x hx
  have notInner : J.old x ∉ StepCompare.inner S.glue.rounding s := by
    rw [(qJ.deep x hx).eq_of_nhds]
    intro hi
    obtain ⟨v,hv⟩ := (old_range S.glue.rounding x).mp (StepCompare.inner_subset _ _ hi)
    obtain ⟨u,hu,heq⟩ := hi
    have e : u = (v.1,Transport.fromLeft v.2) :=
      (StepCompare.sharp_open S.glue.rounding).injective
        (heq.trans ((congrArg S.glue.old hv).symm.trans (S.glue.rounding.oldChart v)))
    rw [e] at hu
    have le : ‖v.2.val‖ ≤ s := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
      exact hu
    exact (st.trans (hleft _ (hv.symm ▸ hx))).not_ge le
  intro n V g y hy
  exact (qJ.old x n V g y hy).trans (U.smooth _ notInner n V (J.old ∘ g) y (congrArg J.old hy))





def Labelled {G : UnionSpace w.transition} {c : Collared C} (R : Relative S p G c e)
    (he : e.val ≤ p.w.val) : Prop :=
  ∀ (x : w.main) (y : Marking.markedSet p e), x.val = y.val →
    R.put (G.chart x) = D.outgoing.map (Marking.boundaryMap he y)

structure ComparisonData (S : Step C.outgoing D.outgoing a) (p : Prepared S.endMap N)
    {B : PlaneChart p} {w : B.WidthChoice} (G : UnionSpace w.transition) (c : Collared C) where
  e : Width
  r : ℝ
  b : ℝ
  s : ℝ
  h : Room w r
  hr : r ≤ S.glue.rounding.radius
  le : e.val ≤ p.w.val
  small : 4*e.val < r
  hs : s < r
  strict : r < S.glue.rounding.radius
  support : S.glue.rounding.support ≤ b
  within : b < S.glue.rounding.radius
  J : Pushout C.W D.W (C.outgoing.map ∘ a.a)
  fit : Fitted (S:=S) J G c h hr
  T : Tune S.glue.rounding p.r e b s
  R : Relative S p G c e
  push : R.push = transportPush J T.E
  ready : Ready R r h
  left : ∀ t, inward G c.right t ∉ range (Subtype.val ∘ modelTube (e:=e) G h) →
    R.put (inward G c.right t) = T.E (J.old (c.right.j t))
  right : ∀ t, handleIn S p G t ∉ range (Subtype.val ∘ modelTube (e:=e) G h) →
    R.put (handleIn S p G t) = T.E (J.block t)
  tube_eq : ∀ x : tube p e r, R.put (modelTube G h x).val = actualTube (p:=p) T.T h.small hr x

lemma select_width (hf : Foot S p B) (m : ℝ → Width) :
    ∃ X : ComparisonData S p G c, X.r < p.σ ∧ X.e.val < (m X.r).val := by
  obtain ⟨d,hd,hdr,h⟩ := room w _ (lt_min (S.glue.rounding.pos.trans S.glue.rounding.small) (show 0 < p.σ by linarith [p.w.property,p.cut]))
  obtain ⟨t,ht,ht₀,J,pt,htr,qJ⟩ := fit G c h hf hd
  obtain ⟨e,b,s,T,hm,he,hs,hs',hsup,hb',hfix,hdeep⟩ := narrower (m t) G c ht pt ht₀ J qJ
  obtain ⟨R,hJ,hR,hl,hb,ht'⟩ := compare_tuned T G c ht hs hs' ht₀ J (qJ.bare e)
    hfix hdeep hf qJ.old qJ.block
  exact ⟨⟨e,t,b,s,ht,ht₀,he,hs,hs',htr.trans_lt (lt_min_iff.mp hdr).1,hsup,hb',J,qJ,T,R,hJ,hR,hl,hb,ht'⟩,htr.trans_lt (lt_min_iff.mp hdr).2,hm⟩

lemma construct (hf : Foot S p B) : Nonempty (ComparisonData S p G c) := by
  obtain ⟨X,_,_⟩ := select_width G c hf (fun _ => p.w)
  exact ⟨X⟩

section
variable {G : UnionSpace w.transition} {c : Collared C}
theorem ready_wall {R : Relative S p G c e} (he : e.val ≤ p.w.val) (hr : 4*e.val < r)
    (h : Room w r) (ok : Ready R r h) (label : Labelled R he) : WallRepair R :=
  repair_from_tube R he label h (by linarith [e.property]) ok.left ok.right ok.rim
end

theorem relative_unmarked : relativeBaseType.{u} := by
  intro d k q _ _ A L M C D a N S p c _ B hf _ w G
  obtain ⟨U⟩ := construct (S:=S) (p:=p) G c hf
  exact ⟨U.e,U.le,⟨U.R⟩⟩





section SideSupport
variable {G : UnionSpace w.transition} {c : Collared C} (X : ComparisonData S p G c)

omit [NeZero k] [NeZero q] in
lemma free_range (S : Step C.outgoing D.outgoing a) (v : Wall (q+1) k)
    (hv : S.glue.block (free v) ∈ range S.glue.rounding.chart) :
    free v ∈ range S.glue.rounding.right := by
  let R := S.glue.rounding
  rw [← raw_range] at hv
  obtain ⟨⟨z,b⟩,he⟩ := hv
  by_cases h : 0 ≤ b.val.1
  · let t : Rim k (q+1) × leftHalf R.radius := (z,⟨b.val,b.property.1,h⟩)
    obtain ⟨u,_,eu⟩ := (S.glue.meet _ _).mp ((R.oldChart t).trans he)
    have hn : ‖u.2.val‖ = 1 := by
      have : ‖(wall u).2.val‖ = 1 := eu.symm ▸ (show ‖(free v).2.val‖ = 1 from v.1.property)
      exact this
    let b' : quadrant R.radius := ⟨(0,0),by simpa [square] using R.pos.trans R.small,le_rfl,le_rfl⟩
    exact ⟨((u.1,⟨u.2.val,hn⟩),b'),(R.center _ rfl).trans eu⟩
  · let t : Rim k (q+1) × quadrant R.radius :=
      (z,⟨b.val,b.property.1,le_of_not_ge h,b.property.2.resolve_left h⟩)
    exact ⟨t,S.glue.blockEmb.injective ((R.blockChart t).trans he)⟩

lemma E_far (z : Rim k (q+1)) (t : quadrant S.glue.rounding.radius)
    (ht : t.val ∉ square X.b) (hu : t.val ∉ square X.s) :
    X.T.E (S.glue.block (S.glue.rounding.right (z,t))) =
      S.glue.block (S.glue.rounding.right (z,t)) := by
  let u : angle S.glue.rounding.radius := ⟨t.val,t.property.1,.inr t.property.2.2⟩
  change X.T.E _ = _
  rw [S.glue.rounding.blockChart]
  change X.T.E (raw S.glue.rounding (z,u)) = _
  rw [X.T.eq]
  have ht' : (X.T.h u).val = t.val := X.T.he u hu
  rw [X.T.T.chart_fixed X.support z _ (by rw [ht'];exact ht) (by rw [ht']; exact u.property)]
  rw [show (⟨(X.T.h u).val,_⟩ : angle S.glue.rounding.radius) = u from Subtype.ext ht']

lemma block_tube (v : Handle k (q+1))
    (hv : handleIn S p G v ∈ range (Subtype.val ∘ modelTube (e:=X.e) G X.h)) :
    ∃ u : Quarter k (q+1) S.glue.rounding.radius, u.2.val ∈ square X.r ∧
      X.J.block v = S.glue.block (S.glue.rounding.right u) := by
  obtain ⟨y,hy⟩ := hv
  have he : y.val = handlePoint S p v := congrArg Subtype.val (G.chartOpen.injective hy)
  have hf := handle_mem S p v
  rw [← he] at hf
  let t : angle X.r := ⟨normals y.val,y.property.1,.inr hf.2⟩
  let z := (encode X.h.small y).1
  let u : quadrant S.glue.rounding.radius :=
    ⟨normals y.val,square_mono X.hr y.property.1,neg_nonpos.mpr hf.1,hf.2⟩
  have eq : handleIn S p G v = rawModel (e:=X.e) G X.h z t := by
    have ep := (tubeEquiv p X.e X.h.small).symm_apply_apply y
    exact hy.symm.trans (congrArg (Subtype.val ∘ modelTube G X.h) ep.symm)
  exact ⟨(z,u),y.property.1,((X.fit.bare X.e).2 v z t eq).trans
    (S.glue.rounding.blockChart (z,u)).symm⟩



omit [NeZero k] [NeZero q] in
lemma tight (K : Set (Quarter k (q+1) S.glue.rounding.radius)) (hK : IsCompact K) :
    ∃ t : ℝ, 0 < t ∧ t < S.glue.rounding.radius ∧ ∀ u ∈ K, u.2.val ∈ square t := by
  have hpos := S.glue.rounding.pos.trans S.glue.rounding.small
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨_,half_pos hpos,half_lt_self hpos,by simp [h]⟩
  obtain ⟨p,hp,hm⟩ := hK.exists_isMaxOn h
    (show Continuous fun v : Quarter k (q+1) S.glue.rounding.radius => ‖v.2.val‖ from
      continuous_snd.subtype_val.norm).continuousOn
  have lt : ‖p.2.val‖ < S.glue.rounding.radius := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
    exact p.2.property.1
  obtain ⟨t,ht,ht'⟩ := exists_between lt
  refine ⟨t,(norm_nonneg _).trans_lt ht,ht',fun u hu => ?_⟩
  have hs : ‖u.2.val‖ < t := (hm hu).trans_lt ht
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at hs
  exact hs

theorem free_agreement :
    ∃ t : ℝ, 0 < t ∧ t < S.glue.rounding.radius ∧
    ∀ v : Wall (q+1) k, (∀ u, S.glue.rounding.right u = free v → u.2.val ∉ square t) →
    X.R.put (handleIn S p G (free v)) = D.outgoing.map (S.endMap.insert v) := by
  obtain ⟨K,hK,kf⟩ := X.fit.support
  obtain ⟨t,ht,ht',hk⟩ := tight (S:=S) K hK
  let l := max t (max X.b X.r)
  have ht₀ : t ≤ l := le_max_left _ _
  have hb : X.b ≤ l := (le_max_left _ _).trans (le_max_right _ _)
  have hr : X.r ≤ l := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨l,ht.trans_le ht₀,max_lt ht' (max_lt X.within X.strict),fun v hv => ?_⟩
  have hf : X.J.block (free v) = S.glue.block (free v) := by
    apply kf
    rintro ⟨u,hu,eq⟩
    exact hv u eq (square_mono ht₀ (hk u hu))
  have hn : handleIn S p G (free v) ∉ range (Subtype.val ∘ modelTube (e:=X.e) G X.h) := by
    intro hm
    obtain ⟨u,hu,he⟩ := block_tube X _ hm
    exact hv u (S.glue.blockEmb.injective (he.symm.trans hf)) (square_mono hr hu)
  rw [X.right _ hn,hf,S.newEnd]
  by_cases hy : S.glue.block (free v) ∈ range S.glue.rounding.chart
  · obtain ⟨⟨z,x⟩,hx⟩ := free_range S v hy
    rw [← hx]
    exact E_far X z x (fun h => hv _ hx (square_mono hb h))
      (fun h => hv _ hx (square_mono (X.hs.le.trans hr) h))
  exact (X.T.off _ hy).eq_of_nhds

end SideSupport





section Adjust
variable {G : UnionSpace w.transition} {c : Collared C}
structure EndAdjustment (S : Step C.outgoing D.outgoing a) where
  E : D.W.X ≃ₜ D.W.X
  test : ∀ x, matchesAt (charts D.W.smooth) (charts D.W.smooth) E x
  fixed : ∀ x, ⇑E =ᶠ[𝓝 (S.glue.old (C.incoming.map x))] id

variable (Q : EndAdjustment S)
def EndAdjustment.adjust (Q : EndAdjustment S) (R : Relative S p G c e) : Relative S p G c e where
  push := transportPush R.push Q.E
  fixed x := ((R.fixed x).fun_comp Q.E).trans
    (S.glue.oldEmb.continuous.continuousAt.eventually (Q.fixed x))
  smooth x hx := by
    intro n U f z hz
    exact (R.smooth x hx n U f z hz).trans
      (Q.test _ n U (R.push.old ∘ f) z (congrArg R.push.old hz))
  put := Q.E ∘ R.put
  emb := Q.E.isOpenEmbedding.comp R.emb
  image := by
    rw [Set.image_comp,R.image,collarBlock,collarBlock,image_union,← image_comp,← range_comp Q.E R.push.block]
    rfl
  overlap t ht := congrArg Q.E (R.overlap t ht)
  deep x hx := by
    intro n U f z hz
    let F := (region G e).domRestrict R.put
    exact (R.deep x hx n U f z hz).trans
      (Q.test _ n U (F ∘ f) z (congrArg F hz))

theorem EndAdjustment.ready (Q : EndAdjustment S) (R : Relative S p G c e) (h : Room w r)
    (ok : Ready R r h) : Ready (Q.adjust R) r h := by
  constructor
  · intro t ht n U f z hz
    exact (ok.left t ht n U f z hz).trans
      (Q.test _ n U (R.put ∘ inward G c.right ∘ f) z (congrArg (R.put ∘ inward G c.right) hz))
  · intro t ht n U f z hz
    exact (ok.right t ht n U f z hz).trans
      (Q.test _ n U (R.put ∘ handleIn S p G ∘ f) z (congrArg (R.put ∘ handleIn S p G) hz))
  · intro t n U f z hz
    let F := R.put ∘ Subtype.val ∘ modelTube (e:=e) G h
    exact (ok.rim t n U f z hz).trans
      (Q.test _ n U (F ∘ f) z (congrArg F hz))

lemma corrected (X : ComparisonData S p G c) (Q : EndAdjustment S)
    (mark : ∀ (x : w.main) (y : Marking.markedSet p X.e), x.val = y.val →
      Q.E (X.R.put (G.chart x)) = D.outgoing.map (Marking.boundaryMap X.le y)) :
    WallRepair (Q.adjust X.R) :=
  ready_wall X.le X.small X.h (Q.ready X.R X.h X.ready) mark

end Adjust





end Repair
end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
