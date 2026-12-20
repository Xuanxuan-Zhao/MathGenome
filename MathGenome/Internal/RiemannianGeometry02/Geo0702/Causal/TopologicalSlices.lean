import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TimelikeOrbits
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SmoothOrientation
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TopologicalSlices
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Flowout
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.TopologicalSlices

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open SmoothManifolds.VectorFieldData SmoothManifolds.MaximalFlowData
open SmoothManifolds.FlowoutData P202.MetricData
open Specs.Geo0702.Causal.TopologicalSlices
open Set Filter Function
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {X : Spacetime S} {V : SmoothField (tangentStructure S)} {F : CurveFamily M}
  {t : M → ℝ}

private theorem curve_reachable {c : ℝ → M} {I : Set ℝ}
    (hc : IsFutureCausalOnInterval X.timeOrientation c I)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    CausalReachable X (c a) (c b) :=
  ⟨a, b, c, hc.2 a b hab (hc.1.out ha hb), rfl, rfl⟩

private theorem time_le (ht : IsTimeFunction X t) {p q : M}
    (h : CausalReachable X p q) : t p ≤ t q := by
  by_cases hpq : p = q
  · rw [hpq]
  · exact (ht.2 p q h hpq).le

theorem cauchy_levels : CauchyLevels.{u} := by
  intro n M _ S X t ht a c I hc
  have ha : a ∈ (t ∘ c) '' I := ht.2 c I hc ▸ mem_univ a
  obtain ⟨s, hs, hsa⟩ := ha
  refine ⟨c s, ⟨mem_image_of_mem c hs, hsa⟩, ?_⟩
  rintro _ ⟨⟨r, hr, rfl⟩, hra⟩
  change t (c r) = a at hra
  by_contra hne
  rcases le_total r s with h | h
  · exact (ht.1.2 _ _ (curve_reachable hc.2.1 hr hs h) hne).ne (hra.trans hsa.symm)
  · exact (ht.1.2 _ _ (curve_reachable hc.2.1 hs hr h) (fun h => hne h.symm)).ne (hsa.trans hra.symm)

open private orbit_injOn from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TimelikeOrbits

private theorem orbit_strict (ht : IsTimeFunction X t) (hX : GloballyHyperbolic X)
    (hV : ∀ p, V.val p ∈ X.timeOrientation.future p) (hF : IsMaximalFamily V F) (p : M) :
    StrictMonoOn (t ∘ F.curve p) (F.interval p).carrier := by
  intro a ha b hb hab
  exact ht.2 _ _ (curve_reachable
    (timelike_orbits_inextendible X hX V hV F hF p).2.1 ha hb hab.le)
    (fun heq => hab.ne (orbit_injOn hX hV hF p ha hb heq))

/-- A lower or upper bound on a hitting time persists by testing an intermediate
fixed flow parameter in the open flow domain. -/
private theorem continuous_hit (ht : IsTimeFunction X t) (hF : IsMaximalFamily V F)
    (hmono : ∀ p, StrictMonoOn (t ∘ F.curve p) (F.interval p).carrier)
    {hit : ℝ × M → ℝ}
    (hh : ∀ a p, hit (a, p) ∈ (F.interval p).carrier ∧ t (F.curve p (hit (a, p))) = a) :
    Continuous hit := by
  obtain ⟨hD, hflow⟩ := Geo0702.Flow.autonomous_flow.2.2.1 S (tangentStructure S) V F hF
  rw [continuous_iff_continuousAt]
  rintro ⟨a, p⟩
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro l hl
    have hnear := inter_mem (hD.preimage (continuous_id.prodMk continuous_const) |>.mem_nhds
      (show (hit (a, p), p) ∈ flowDomain F from (hh a p).1)) (Ioi_mem_nhds hl)
    obtain ⟨lo, hi, ⟨hlo, hhi⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
    obtain ⟨s, hlos, hsh⟩ := exists_between hlo
    have hs := hsub ⟨hlos, hsh.trans hhi⟩
    have hsD : (s, p) ∈ flowDomain F := hs.1
    have hsa : t (F.curve p s) < a := (hh a p).2 ▸ hmono p hsD (hh a p).1 hsh
    have hpair : Continuous (fun z : ℝ × M => (s,z.2)) :=
      continuous_const.prodMk continuous_snd
    have hfcont : ContinuousAt (fun z : ℝ × M => flow F (s,z.2)) (a,p) :=
      (hflow _ hsD).1.comp' (x := (a,p)) hpair.continuousAt
    have hmap : ContinuousAt (fun z : ℝ × M => t (flow F (s, z.2))) (a,p) :=
      ht.1.continuousAt.comp' hfcont
    have hlt := hmap.eventually_lt continuousAt_fst hsa
    have hdom : (fun z : ℝ × M => (s,z.2)) ⁻¹' flowDomain F ∈ 𝓝 (a,p) :=
      hpair.continuousAt.preimage_mem_nhds (hD.mem_nhds hsD)
    filter_upwards [hlt, hdom] with z hz hzD
    have hzD' : s ∈ (F.interval z.2).carrier := hzD
    have hsz : s < hit z := by
      by_contra! h
      have := (hmono z.2).monotoneOn (hh z.1 z.2).1 hzD' h
      exact (not_lt_of_ge (show z.1 ≤ t (flow F (s,z.2)) from (hh z.1 z.2).2 ▸ this)) hz
    exact hs.2.trans hsz
  · intro r hr
    have hnear := inter_mem (hD.preimage (continuous_id.prodMk continuous_const) |>.mem_nhds
      (show (hit (a, p), p) ∈ flowDomain F from (hh a p).1)) (Iio_mem_nhds hr)
    obtain ⟨lo, hi, ⟨hlo, hhi⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
    obtain ⟨s, hhs, hshi⟩ := exists_between hhi
    have hs := hsub ⟨hlo.trans hhs, hshi⟩
    have hsD : (s, p) ∈ flowDomain F := hs.1
    have hsa : a < t (F.curve p s) := (hh a p).2 ▸ hmono p (hh a p).1 hsD hhs
    have hpair : Continuous (fun z : ℝ × M => (s,z.2)) :=
      continuous_const.prodMk continuous_snd
    have hfcont : ContinuousAt (fun z : ℝ × M => flow F (s,z.2)) (a,p) :=
      (hflow _ hsD).1.comp' (x := (a,p)) hpair.continuousAt
    have hmap : ContinuousAt (fun z : ℝ × M => t (flow F (s, z.2))) (a,p) :=
      ht.1.continuousAt.comp' hfcont
    have hlt := continuousAt_fst.eventually_lt hmap hsa
    have hdom : (fun z : ℝ × M => (s,z.2)) ⁻¹' flowDomain F ∈ 𝓝 (a,p) :=
      hpair.continuousAt.preimage_mem_nhds (hD.mem_nhds hsD)
    filter_upwards [hlt, hdom] with z hz hzD
    have hzD' : s ∈ (F.interval z.2).carrier := hzD
    have hzs : hit z < s := by
      by_contra! h
      have := (hmono z.2).monotoneOn hzD' (hh z.1 z.2).1 h
      exact (not_lt_of_ge (show t (flow F (s,z.2)) ≤ z.1 from (hh z.1 z.2).2 ▸ this)) hz
    exact hzs.trans hs.2

private theorem causal_sides (ht : IsTimeFunction X t) (hX : GloballyHyperbolic X)
    (hV : ∀ p, V.val p ∈ X.timeOrientation.future p) (hF : IsMaximalFamily V F)
    {hit : ℝ × M → ℝ}
    (hh : ∀ a p, hit (a, p) ∈ (F.interval p).carrier ∧ t (F.curve p (hit (a, p))) = a)
    (a : ℝ) :
    {q : M | ∃ p : M, t p = a ∧ CausalReachable X p q} = {q | a ≤ t q} ∧
    {q : M | ∃ p : M, t p = a ∧ CausalReachable X q p} = {q | t q ≤ a} := by
  constructor <;> ext q
  · constructor
    · rintro ⟨p, hp, h⟩
      exact hp ▸ time_le ht h
    · intro h
      change a ≤ t q at h
      have hs : hit (a, q) ≤ 0 := by
        by_contra! hpos
        have hs := orbit_strict ht hX hV hF q (hF q).1 (hh a q).1 hpos
        change t (F.curve q 0) < t (F.curve q (hit (a,q))) at hs
        rw [(hF q).2.1, (hh a q).2] at hs
        exact (not_lt_of_ge h) hs
      refine ⟨F.curve q (hit (a,q)), (hh a q).2, ?_⟩
      simpa only [(hF q).2.1] using
        curve_reachable (timelike_orbits_inextendible X hX V hV F hF q).2.1
          (hh a q).1 (hF q).1 hs
  · constructor
    · rintro ⟨p, hp, h⟩
      exact hp ▸ time_le ht h
    · intro h
      change t q ≤ a at h
      have hs : 0 ≤ hit (a, q) := by
        by_contra! hneg
        have hs := orbit_strict ht hX hV hF q (hh a q).1 (hF q).1 hneg
        change t (F.curve q (hit (a,q))) < t (F.curve q 0) at hs
        rw [(hF q).2.1, (hh a q).2] at hs
        exact (not_lt_of_ge h) hs
      refine ⟨F.curve q (hit (a,q)), (hh a q).2, ?_⟩
      simpa only [(hF q).2.1] using
        curve_reachable (timelike_orbits_inextendible X hX V hV F hF q).2.1
          (hF q).1 (hh a q).1 hs

private theorem orbit_splitting (ht : IsTimeFunction X t) (hF : IsMaximalFamily V F)
    (hmono : ∀ p, StrictMonoOn (t ∘ F.curve p) (F.interval p).carrier)
    {hit : ℝ × M → ℝ}
    (hh : ∀ a p, hit (a, p) ∈ (F.interval p).carrier ∧ t (F.curve p (hit (a, p))) = a)
    (hcont : Continuous hit) :
    ∃ e : (ℝ × {p : M // t p = 0}) ≃ₜ M, IsOrbitSplitting F t hit e := by
  let L := {p : M // t p = 0}
  let eval : ℝ × M → M := fun z => F.curve z.2 (hit z)
  have heval : Continuous eval := by
    have hflow := (Geo0702.Flow.autonomous_flow.2.2.1 S (tangentStructure S) V F hF).2
    rw [continuous_iff_continuousAt]
    intro z
    exact (hflow (hit z, z.2) (hh z.1 z.2).1).1.comp
      (f := fun w : ℝ × M => (hit w, w.2)) (hcont.prodMk continuous_snd).continuousAt
  have hshift (a : ℝ) (p : M) {s : ℝ} (hs : s ∈ (F.interval p).carrier) :
      eval (a, F.curve p s) = eval (a,p) := by
    obtain ⟨hI, hlaw⟩ := Geo0702.Flow.autonomous_flow.2.2.2.1 S
      (tangentStructure S) V F hF p s hs
    let v := hit (a, F.curve p s)
    have hv := (hh a (F.curve p s)).1
    rw [hI] at hv
    change s + v ∈ (F.interval p).carrier at hv
    change F.curve (F.curve p s) v = F.curve p (hit (a,p))
    rw [hlaw v hv]
    congr 1
    apply (hmono p).injOn hv (hh a p).1
    change t (F.curve p (s + v)) = t (F.curve p (hit (a,p)))
    rw [← hlaw v hv, (hh a p).2]
    exact (hh a (F.curve p s)).2
  have hself (p : M) : eval (t p,p) = p := by
    have hz : hit (t p,p) = 0 := by
      apply (hmono p).injOn (hh (t p) p).1 (hF p).1
      change t (F.curve p (hit (t p,p))) = t (F.curve p 0)
      rw [(hh (t p) p).2, (hF p).2.1]
    change F.curve p (hit (t p,p)) = p
    rw [hz, (hF p).2.1]
  let f : ℝ × L → M := fun z => eval (z.1,z.2.val)
  let g : M → ℝ × L := fun p => (t p, ⟨eval (0,p), (hh 0 p).2⟩)
  let e : (ℝ × L) ≃ₜ M :=
    { toFun := f
      invFun := g
      left_inv := by
        rintro ⟨a, x⟩
        apply Prod.ext
        · exact (hh a x.val).2
        · apply Subtype.ext
          change eval (0, F.curve x.val (hit (a,x.val))) = x.val
          rw [hshift 0 x.val (hh a x.val).1]
          exact (congrArg (fun s : ℝ => eval (s,x.val)) x.property).symm.trans (hself x.val)
      right_inv := by
        intro p
        change eval (t p, F.curve p (hit (0,p))) = p
        rw [hshift (t p) p (hh 0 p).1, hself]
      continuous_toFun := heval.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      continuous_invFun := ht.1.prodMk ((heval.comp (continuous_const.prodMk continuous_id)).subtype_mk _) }
  exact ⟨e, hcont, hh, (fun z => ⟨rfl, (hh z.1 z.2.val).2⟩), fun _ => ⟨rfl, rfl⟩⟩

private theorem local_graph (hV : ∀ p, V.val p ∈ X.timeOrientation.future p)
    (hF : IsMaximalFamily V F)
    (hmono : ∀ p, StrictMonoOn (t ∘ F.curve p) (F.interval p).carrier)
    {hit : ℝ × M → ℝ}
    (hh : ∀ a p, hit (a, p) ∈ (F.interval p).carrier ∧ t (F.curve p (hit (a, p))) = a)
    (hcont : Continuous hit) (a : ℝ) (p : M) (hp : t p = a) :
    HasLocalFlowGraph F {q | t q = a} p S := by
  have hne : V.val p ≠ 0 := by
    obtain ⟨v, _, hv⟩ := X.timeOrientation.component p
    let : TopologicalSpace (SmoothManifolds.TangentData.TangentSpace S p) := fiberTopology S p
    exact (connectedComponentIn_subset _ v (hv ▸ hV p)).1
  obtain ⟨_, h, hbox⟩ := SmoothManifolds.Flowout.flow_box S (tangentStructure S) V F hF p hne
  obtain ⟨hD, hflow⟩ := Geo0702.Flow.autonomous_flow.2.2.1 S (tangentStructure S) V F hF
  let E := Euclidean (n - 1)
  let b : E → M := fun y => h.symm (0, y)
  have horigin : ((0,0) : ℝ × E) ∈ h.target := hbox.2.1 ▸ h.map_source hbox.1
  have hb0 : b 0 = p := by
    change h.symm (0,0) = p
    rw [← hbox.2.1, h.left_inv hbox.1]
  have hbc : ContinuousAt b 0 :=
    (h.symm.continuousAt horigin).comp (f := fun y : E => (0,y))
      (continuous_const.prodMk continuous_id).continuousAt
  let G : ℝ × E → ℝ × M := fun z => (z.1, b z.2)
  have hGc : ContinuousAt G (0,0) := continuousAt_fst.prodMk (hbc.comp
    (f := Prod.snd) (x := ((0,0) : ℝ × E)) continuousAt_snd)
  have hG0 : G (0,0) = (0,p) := congrArg (fun q : M => ((0 : ℝ),q)) hb0
  have hD0 : (0,p) ∈ flowDomain F := (hF p).1
  have hgdom : G ⁻¹' flowDomain F ∈ 𝓝 ((0,0) : ℝ × E) :=
    hGc.preimage_mem_nhds (hG0.symm ▸ hD.mem_nhds hD0)
  have hGc' : ContinuousAt (fun z => flow F (G z)) (0,0) :=
    ((hflow _ (hG0.symm ▸ hD0)).1).comp hGc
  have hgsource : (fun z => flow F (G z)) ⁻¹' h.source ∈ 𝓝 ((0,0) : ℝ × E) := by
    apply hGc'.preimage_mem_nhds
    rw [hG0]
    rw [show flow F (0,p) = p from (hF p).2.1]
    exact h.open_source.mem_nhds hbox.1
  obtain ⟨J, W, hJ, hJ0, hW, hW0, hprod⟩ :=
    mem_nhds_prod_iff'.mp (inter_mem (h.open_target.mem_nhds horigin) (inter_mem hgdom hgsource))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds hJ0)
  have hδJ : Ioo (-δ) δ ⊆ J := by
    intro s hs
    apply hball
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using And.intro hs.1 hs.2
  have hδ0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ, hδ⟩
  -- In the box the coordinate velocity of the orbit is (1, 0) at every time.
  have hvert (y : E) (hy : y ∈ W) (s : ℝ) (hs : s ∈ Ioo (-δ) δ) :
      s ∈ (F.interval (b y)).carrier ∧ F.curve (b y) s = h.symm (s,y) := by
    have hmem (r : ℝ) (hr : r ∈ Ioo (-δ) δ) :=
      hprod (show (r,y) ∈ J ×ˢ W from ⟨hδJ hr, hy⟩)
    have hder (r : ℝ) (hr : r ∈ Ioo (-δ) δ) :
        HasDerivAt (fun v => h (F.curve (b y) v)) (1,0) r := by
      have hrD : r ∈ (F.interval (b y)).carrier := (hmem r hr).2.1
      have hrs : F.curve (b y) r ∈ h.source := (hmem r hr).2.2
      obtain ⟨_, hlaw⟩ := Geo0702.Flow.autonomous_flow.2.2.2.1 S
        (tangentStructure S) V F hF (b y) r hrD
      have hsub : HasDerivAt (fun v : ℝ => v - r) 1 r := (hasDerivAt_id r).sub_const r
      have hd := (hbox.2.2.2.2 _ hrs).scomp_of_eq r hsub (by simp)
      rw [one_smul] at hd
      apply hd.congr_of_eventuallyEq
      filter_upwards [(F.interval (b y)).isOpen.mem_nhds hrD] with v hv
      have hv' : r + (v - r) ∈ (F.interval (b y)).carrier := by
        simpa only [add_sub_cancel] using hv
      have he := hlaw (v - r) hv'
      simp only [Function.comp_apply, add_sub_cancel] at he ⊢
      rw [he]
    have hline (r : ℝ) : HasDerivAt (fun v : ℝ => (v,y)) (1,0) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r y)
    have heq := isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (-δ) δ).isPreconnected
      (fun r hr => (hder r hr).differentiableAt.differentiableWithinAt)
      (fun r _ => (hline r).differentiableAt.differentiableWithinAt)
      (fun r hr => (hder r hr).deriv.trans (hline r).deriv.symm) hδ0
      (show h (F.curve (b y) 0) = (0,y) by
        rw [(hF (b y)).2.1]
        exact h.right_inv (hmem 0 hδ0).1)
    exact ⟨(hmem s hs).2.1, (h.left_inv (hmem s hs).2.2).symm.trans (congrArg h.symm (heq hs))⟩
  have hbW : ContinuousOn b W := by
    intro y hy
    have hbT : (0,y) ∈ h.target := (hprod (show (0,y) ∈ J ×ˢ W from ⟨hJ0,hy⟩)).1
    exact ((h.symm.continuousAt hbT).comp (f := fun w : E => (0,w))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  let k : E → ℝ := fun y => hit (a,b y)
  have hkW : ContinuousOn k W := hcont.comp_continuousOn (continuousOn_const.prodMk hbW)
  have hk0 : k 0 = 0 := by
    change hit (a,b 0) = 0
    rw [hb0]
    apply (hmono p).injOn (hh a p).1 (hF p).1
    change t (F.curve p (hit (a,p))) = t (F.curve p 0)
    rw [(hh a p).2, (hF p).2.1, hp]
  -- Shrink the transverse neighborhood so that every hit stays inside the box.
  let U : Set E := W ∩ k ⁻¹' Ioo (-δ) δ
  have hU : IsOpen U := hkW.isOpen_inter_preimage hW isOpen_Ioo
  refine ⟨h, δ, U, fun y => k y.val, hbox, hδ, hU, ⟨hW0, by simpa only [mem_preimage, hk0] using hδ0⟩,
    ?_, ?_, fun y => y.property.2, ?_⟩
  · intro z hz
    exact (hprod (show z ∈ J ×ˢ W from ⟨hδJ hz.1, hz.2.1⟩)).1
  · exact (hkW.mono inter_subset_left).domRestrict
  · intro s hs y
    obtain ⟨hdom, heq⟩ := hvert y.val y.property.1 s hs
    refine ⟨hdom, heq, ?_⟩
    change t (h.symm (s,y.val)) = a ↔ s = hit (a,b y.val)
    rw [← heq]
    exact ⟨fun h => (hmono _).injOn hdom (hh _ _).1 (h.trans (hh _ _).2.symm),
      fun h => h.symm ▸ (hh _ _).2⟩

theorem flow_slices_and_splitting : FlowSlicesAndSplitting.{u} := by
  intro n M _ S X hX t ht V hV F hF
  classical
  have hex (z : ℝ × M) := (timelike_orbits_meet_cauchy_levels X hX V hV F hF t ht z.2 z.1).exists
  choose hit hh' using hex
  have hh (a : ℝ) (p : M) := hh' (a,p)
  have hmono := orbit_strict ht.1 hX hV hF
  have hcont := continuous_hit ht.1 hF hmono hh
  obtain ⟨e, he⟩ := orbit_splitting ht.1 hF hmono hh hcont
  exact ⟨local_graph hV hF hmono hh hcont, causal_sides ht.1 hX hV hF hh, hit, e, he⟩

theorem cauchy_time_splitting : CauchyTimeSplitting.{u} := by
  intro n M _ S X hX t ht
  obtain ⟨W, hW, hfuture⟩ := SmoothOrientation.smoothFutureField X.timeOrientation
  let V : SmoothField (tangentStructure S) := ⟨W, hW⟩
  obtain ⟨F, hF⟩ := Geo0702.Flow.autonomous_flow.1 S (tangentStructure S) V
  obtain ⟨hgraph, hsides, hsplit⟩ := flow_slices_and_splitting X hX t ht V hfuture F hF
  exact ⟨cauchy_levels X t ht, hsides, V, F, hfuture, hF, hgraph, hsplit⟩

end Geo0702.Causal.TopologicalSlices
