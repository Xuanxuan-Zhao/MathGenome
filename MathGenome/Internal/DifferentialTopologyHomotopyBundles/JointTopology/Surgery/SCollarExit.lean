import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_1
import Mathlib.Topology.Maps.Proper.Basic
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCollarExit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAbsorb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Flow
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.CollarExit
open Absorption Set Filter Topology
open private localSolve shearSmooth shearReg from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAbsorb
universe u

theorem glue : glueType.{u} := Absorption.absorb

theorem stretch : stretchType := by
  intro η hη
  let C := cutoff η hη
  refine ⟨C.r, C.sm, C.mono, C.lo, C.hi, ?_⟩
  intro a ha
  let f := fun s => s + a * C.r s
  have mono : StrictMono f := fun _ _ h =>
    add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (C.mono h.le) ha)
  have lo : f (-η) = -η := by simp [f,C.lo _ (show -η ≤ -η/2 by linarith)]
  have hi : f 0 = a := by simp [f,C.hi _ (show -η/4 ≤ 0 by linarith)]
  have onto : SurjOn f (Icc (-η) 0) (Icc (-η) a) := by
    have hc : Continuous f := continuous_id.add (continuous_const.mul C.sm.continuous)
    have h := intermediate_value_Icc (neg_nonpos.mpr hη.le) hc.continuousOn
    rw [lo,hi] at h
    exact h
  refine ⟨mono, ?_, ⟨?_, mono.injective.injOn, onto⟩, ?_⟩
  · intro s
    have hd := (hasDerivAt_id' s).add
      (((C.sm.differentiable (by simp)) s).hasDerivAt.const_mul a)
    exact hd.deriv.symm ▸ (le_add_of_nonneg_right (mul_nonneg ha C.mono.deriv_nonneg))
  · intro s hs
    exact ⟨lo.symm.trans_le (mono.monotone hs.1), (mono.monotone hs.2).trans_eq hi⟩
  · intro t ht
    obtain ⟨s,_,hs⟩ := onto ht
    obtain ⟨U,ho,hu,G,hG,hg⟩ := localSolve (shearSmooth C.sm) (a,s)
      (shearReg C.sm C.mono (a,s) ha)
    have eq : shear C.r (a,s) = (a,t) := Prod.ext rfl hs
    refine ⟨U,ho,eq ▸ hu,fun z => (G z).2,hG.snd,?_⟩
    intro z hz
    have e : (G z).1 = z.1 := by have q := congrArg Prod.fst (hg z hz); exact q
    rw [← e]
    exact congrArg Prod.snd (hg z hz)

lemma crossing {f : ℝ → ℝ} {t a : ℝ} (hd : HasDerivAt f a t) (ha : 0 < a) :
    (∀ᶠ s in 𝓝[<] t, f s < f t) ∧ (∀ᶠ s in 𝓝[>] t, f t < f s) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (lt_mem_nhds ha)
  constructor
  · filter_upwards [h.filter_mono (nhdsLT_le_nhdsNE t), self_mem_nhdsWithin] with s hs hst
    change 0 < slope f t s at hs
    rw [slope_def_field] at hs
    exact sub_neg.mp ((div_pos_iff.mp hs).resolve_left
      (fun q => (sub_neg.mpr (show s < t from hst)).not_ge q.2.le)).1
  · filter_upwards [h.filter_mono (nhdsGT_le_nhdsNE t), self_mem_nhdsWithin] with s hs hst
    change 0 < slope f t s at hs
    rw [slope_def_field] at hs
    exact sub_pos.mp ((div_pos_iff.mp hs).resolve_right
      (fun q => (sub_pos.mpr (show t < s from hst)).not_ge q.2.le)).1

lemma growth {K : Set ℝ} {f : ℝ → ℝ}
    (hd : ∀ t ∈ K, ∃ a, 1 ≤ a ∧ HasDerivAt f a t)
    {x y : ℝ} (hxy : x ≤ y) (h : Icc x y ⊆ K) :
    y - x ≤ f y - f x := by
  have diff : DifferentiableOn ℝ f (Icc x y) := by
    intro t ht
    obtain ⟨_,_,d⟩ := hd t (h ht)
    exact d.differentiableAt.differentiableWithinAt
  rw [← one_mul (y-x)]
  apply (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv diff.continuousOn
    (diff.mono interior_subset) _ x (left_mem_Icc.mpr hxy) y (right_mem_Icc.mpr hxy) hxy
  intro t ht
  obtain ⟨_,ha,d⟩ := hd t (h (interior_subset ht))
  rwa [d.deriv]

lemma passage {K : Set ℝ} (hc : IsClosed K) (hz : 0 ∈ K)
    {f : ℝ → ℝ} {L : ℝ} (hb : ∀ t ∈ K, f t ∈ Icc 0 L)
    (hd : ∀ t ∈ K, ∃ a, 1 ≤ a ∧ HasDerivAt f a t) :
    ∃ a b : ℝ, a ≤ 0 ∧ 0 ≤ b ∧ b - a ≤ L ∧ Icc a b ⊆ K ∧
      K ∉ 𝓝[<] a ∧ K ∉ 𝓝[>] b := by
  let C := connectedComponentIn K 0
  have hC : C ⊆ K := connectedComponentIn_subset _ _
  have h0 : (0 : ℝ) ∈ C := mem_connectedComponentIn hz
  have hp : IsPreconnected C := isPreconnected_connectedComponentIn
  have cl : IsClosed C := isClosed_of_closure_subset
    (hp.closure.subset_connectedComponentIn (subset_closure h0) (closure_minimal hC hc))
  have bounds : C ⊆ Icc (-L) L := by
    intro t ht
    have ⟨u,v⟩ := hb t (hC ht)
    have ⟨w,z⟩ := hb 0 hz
    rcases le_total 0 t with h|h
    · have := growth hd h ((hp.Icc_subset h0 ht).trans hC)
      constructor <;> linarith
    · have := growth hd h ((hp.Icc_subset ht h0).trans hC)
      constructor <;> linarith
  have ha := cl.isLeast_csInf ⟨0,h0⟩ (bddBelow_Icc.mono bounds)
  have hb' := cl.isGreatest_csSup ⟨0,h0⟩ (bddAbove_Icc.mono bounds)
  have sub := (hp.Icc_subset ha.1 hb'.1).trans hC
  refine ⟨_,_,ha.2 h0,hb'.2 h0,?_,sub,?_,?_⟩
  · exact (growth hd (ha.2 hb'.1) sub).trans
      (sub_le_self _ (hb _ (hC ha.1)).1 |>.trans (hb _ (hC hb'.1)).2)
  · intro h
    obtain ⟨s,hs,hs'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp h
    have lt : s < sInf C := hs
    have sub' : Icc s (sInf C) ⊆ K := fun t ht =>
      (ht.2.eq_or_lt.elim (fun e => e.symm ▸ hC ha.1) (fun l => hs' ⟨ht.1,l⟩))
    have aux := isPreconnected_Icc.subset_connectedComponentIn (right_mem_Icc.mpr lt.le) sub'
    rw [← connectedComponentIn_eq ha.1] at aux
    exact lt.not_ge (ha.2 (aux (left_mem_Icc.mpr lt.le)))
  · intro h
    obtain ⟨s,hs,hs'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
    have lt : sSup C < s := hs
    have sub' : Icc (sSup C) s ⊆ K := fun t ht =>
      (ht.1.eq_or_lt.elim (fun e => e ▸ hC hb'.1) (fun l => hs' ⟨l,ht.2⟩))
    have aux := isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr lt.le) sub'
    rw [← connectedComponentIn_eq hb'.1] at aux
    exact lt.not_ge (hb'.2 (aux (right_mem_Icc.mpr lt.le)))

open SmoothManifolds AtlasData TangentBundleData VectorFieldData MaximalFlowData
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : AtlasData.SmoothManifold n .euclidean M} {B : TangentBundleStructure S}
  {D : Set M} {h : M → ℝ} {V : Section S} {X : SmoothField B} {F : CurveFamily M}

lemma ScalarAt.cont {x : M} (hs : ScalarAt S h x) : ContinuousAt h x := by
  obtain ⟨e,he,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨U,ho,hu,g,hg,eq⟩ := hs e he hx
  have c : ContinuousAt (fun y => (e y).val) x := continuous_subtype_val.continuousAt.comp (e.continuousAt hx)
  exact ((hg.continuousOn.continuousAt (ho.mem_nhds hu)).comp (f := fun y => (e y).val) c).congr eq

structure Extended (D : Set M) (h : M → ℝ) (V : Section S)
    (X : SmoothField B) (F : CurveFamily M) : Prop where
  agree : ∀ x ∈ added D h, ∀ᶠ y in 𝓝[D] x, X.val y = V y
  maximal : IsMaximalFamily X F
  complete : ∀ p, (F.interval p).carrier = univ

namespace Extended
variable (E : Enlargement B D h V) (A : Extended D h V X F)
include A

lemma path (p : M) : Continuous (F.curve p) := by
  have hc := (A.maximal p).2.2.1.1
  rw [A.complete p] at hc
  exact continuousOn_univ.mp hc

lemma rate {p : M} {t a : ℝ} {r : M → ℝ} (ht : F.curve p t ∈ added D h)
    (hr : Rate B V r (F.curve p t) a) :
    HasDerivAt (r ∘ F.curve p) a t := by
  apply hr _ _ rfl (A.path p).continuousAt
  intro e he hy
  have heq := (A.agree _ ht).self_of_nhdsWithin ht.1
  rw [← heq]
  exact ((A.maximal p).2.2.1.2 t (by rw [A.complete]; trivial) e he hy).2

include E
lemma transversality {p : M} {t : ℝ} (ht : F.curve p t ∈ added D h)
    (hf : F.curve p t ∈ frontier D) :
    (∀ᶠ s in 𝓝[<] t, F.curve p s ∈ D) ∧ (∀ᶠ s in 𝓝[>] t, F.curve p s ∉ D) := by
  obtain ⟨r,_,hz,he,a,ha,hr⟩ := E.outward _ ht hf
  have eq := (A.path p).continuousAt (x := t) |>.eventually he
  obtain ⟨l,u⟩ := crossing (A.rate ht hr) ha
  constructor
  · filter_upwards [l,eq.filter_mono nhdsWithin_le_nhds] with s hs es
    exact es.mpr (le_trans hs.le hz.le)
  · filter_upwards [u,eq.filter_mono nhdsWithin_le_nhds] with s hs es
    exact fun hD => hs.not_ge ((es.mp hD).trans hz.ge)

lemma segment {p : M} (hp : p ∈ added D h) {L : ℝ}
    (hL : ∀ x ∈ added D h, h x ≤ L) :
    ∃ a b : ℝ, a ≤ 0 ∧ 0 ≤ b ∧ b - a ≤ L ∧
      (∀ t ∈ Icc a b, F.curve p t ∈ added D h) ∧
      F.curve p a ∈ base D h ∧ F.curve p b ∈ frontier D := by
  let := S.topologicalManifold.hausdorff
  let K := F.curve p ⁻¹' added D h
  have hc : IsClosed K := E.compact.isClosed.preimage (A.path p)
  have hz : 0 ∈ K := by change F.curve p 0 ∈ added D h; rwa [(A.maximal p).2.1]
  have hd : ∀ t ∈ K, ∃ a, 1 ≤ a ∧ HasDerivAt (h ∘ F.curve p) a t := by
    intro t ht
    obtain ⟨a,ha,hr⟩ := E.rising _ ht
    exact ⟨a,ha,A.rate ht hr⟩
  obtain ⟨a,b,ha,hb,hle,hsub,hl,hr⟩ := passage hc hz
    (fun t ht => ⟨ht.2,hL _ ht⟩) hd
  have hab := ha.trans hb
  have ea : F.curve p a ∈ added D h := hsub (left_mem_Icc.mpr hab)
  have eb : F.curve p b ∈ added D h := hsub (right_mem_Icc.mpr hab)
  refine ⟨a,b,ha,hb,hle,fun _ ht => hsub ht,⟨ea.1,?_⟩,?_⟩
  · by_contra hn
    apply hl
    have pos := ea.2.lt_of_ne (Ne.symm hn)
    have hy := ((E.height _ ea.1).cont.comp ((A.path p).continuousAt (x := a))).eventually
      (lt_mem_nhds pos)
    have left : ∀ᶠ s in 𝓝[<] a, F.curve p s ∈ D := by
      by_cases hf : F.curve p a ∈ frontier D
      · exact (transversality E A ea hf).1
      have hi : F.curve p a ∈ interior D :=
        by_contra fun h' => hf ⟨subset_closure ea.1,h'⟩
      exact ((A.path p).continuousAt (x := a)).continuousWithinAt (mem_interior_iff_mem_nhds.mp hi)
    filter_upwards [left,hy.filter_mono nhdsWithin_le_nhds] with s hs hy'
    exact ⟨hs,le_of_lt hy'⟩
  · refine ⟨subset_closure eb.1,fun hi => hr ?_⟩
    have right : ∀ᶠ s in 𝓝[>] b, F.curve p s ∈ D :=
      ((A.path p).continuousAt (x := b)).continuousWithinAt (mem_interior_iff_mem_nhds.mp hi)
    obtain ⟨c,hh,d⟩ := hd b eb
    filter_upwards [right,(crossing d (zero_lt_one.trans_le hh)).2] with s hs hs'
    exact ⟨hs,eb.2.trans hs'.le⟩

lemma last {p : M} {s t : ℝ} (hs : F.curve p s ∈ added D h)
    (hf : F.curve p s ∈ frontier D) (stay : ∀ u ∈ Icc 0 t, F.curve p u ∈ D)
    (hn : 0 ≤ s) : t ≤ s := by
  by_contra! h
  have he := (transversality E A hs hf).2
  have gt : ∀ᶠ u in 𝓝[>] s, s < u := self_mem_nhdsWithin
  have lt : ∀ᶠ u in 𝓝[>] s, u < t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)
  obtain ⟨u,hu,hu',hu''⟩ := (he.and (gt.and lt)).exists
  exact hu (stay u ⟨hn.trans (le_of_lt hu'),le_of_lt hu''⟩)

def First (D : Set M) (h : M → ℝ) (F : CurveFamily M) (p : M) (L b : ℝ) :=
  b ∈ Icc 0 L ∧ (b = 0 ↔ p ∈ frontier D) ∧
  (∀ t ∈ Icc 0 b, F.curve p t ∈ added D h) ∧ F.curve p b ∈ frontier D ∧
  ∀ t, 0 ≤ t → (∀ s ∈ Icc 0 t, F.curve p s ∈ D) → F.curve p t ∈ frontier D → t = b

lemma first {p : M} (hp : p ∈ base D h) {L : ℝ} (hL : ∀ x ∈ added D h, h x ≤ L) :
    ∃ b, First D h F p L b := by
  have hp' : p ∈ added D h := ⟨hp.1,hp.2.ge⟩
  obtain ⟨a,b,ha,hb,hle,hsub,_,hf⟩ := segment E A hp' hL
  have stay : ∀ t ∈ Icc 0 b, F.curve p t ∈ added D h :=
    fun t ht => hsub t ⟨ha.trans ht.1,ht.2⟩
  have endpt := stay b (right_mem_Icc.mpr hb)
  have old := (A.maximal p).2.1
  have stayD : ∀ t ∈ Icc 0 b, F.curve p t ∈ D := fun t ht => (stay t ht).1
  refine ⟨b,⟨hb,by linarith⟩,⟨?_,?_⟩,stay,hf,?_⟩
  · rintro rfl
    rwa [old] at hf
  · intro h
    exact le_antisymm (last E A (stay 0 (left_mem_Icc.mpr hb)) (by rwa [old]) stayD le_rfl) hb
  · intro t ht hD hfront
    have le := last E A endpt hf hD hb
    exact le_antisymm le (last E A (stay t ⟨ht,le⟩) hfront stayD ht)

lemma times :
    ∃ (L : ℝ) (b : M → ℝ), (∀ p ∈ base D h, First D h F p L (b p)) ∧
      ∀ x ∈ added D h, ∃ t, 0 ≤ t ∧ -t ∈ (F.interval x).carrier ∧
        F.curve x (-t) ∈ base D h ∧ ∀ s ∈ Icc (-t) 0, F.curve x s ∈ added D h := by
  have cont : ContinuousOn h (added D h) :=
    fun _ hx => (E.height _ hx.1).cont.continuousWithinAt
  obtain ⟨L,hL⟩ := E.compact.bddAbove_image cont
  have bound : ∀ x ∈ added D h, h x ≤ L := fun x hx => hL (mem_image_of_mem h hx)
  choose! b hb using fun p hp => first E A (p := p) hp bound
  refine ⟨L,b,hb,?_⟩
  intro x hx
  obtain ⟨a,c,ha,hc,_,hs,he,_⟩ := segment E A hx bound
  refine ⟨-a,neg_nonneg.mpr ha,by rw [A.complete]; trivial,?_⟩
  rw [neg_neg]
  exact ⟨he,fun s h' => hs s ⟨h'.1,h'.2.trans hc⟩⟩

omit E in
lemma shift (p : M) (s t : ℝ) :
    F.curve (F.curve p s) t = F.curve p (s+t) :=
  (Flow.flow.2.2.1 S B X F A.maximal p s (by rw [A.complete]; trivial)).2 t
    (by rw [A.complete]; trivial)

lemma positive {p : M} (hp : p ∈ base D h) {t : ℝ} (ht : 0 < t)
    (hs : ∀ s ∈ Icc 0 t, F.curve p s ∈ added D h) : 0 < h (F.curve p t) := by
  have hd : ∀ s ∈ Icc 0 t, ∃ a, 1 ≤ a ∧ HasDerivAt (h ∘ F.curve p) a s := by
    intro s hu
    obtain ⟨a,ha,hr⟩ := E.rising _ (hs s hu)
    exact ⟨a,ha,A.rate (hs s hu) hr⟩
  have hle := growth hd ht.le (Subset.refl _)
  simp only [Function.comp_apply,(A.maximal p).2.1,hp.2,sub_zero] at hle
  exact ht.trans_le hle

lemma time_le {p q : M} {s t : ℝ} (hp : p ∈ base D h) (hq : q ∈ base D h)
    (hs : ∀ r ∈ Icc 0 s, F.curve p r ∈ added D h) (ht : 0 ≤ t)
    (eq : F.curve p s = F.curve q t) : s ≤ t := by
  by_contra! hlt
  have he := congrArg (fun x => F.curve x (-t)) eq
  simp only [A.shift,add_neg_cancel,(A.maximal q).2.1] at he
  have pos := positive E A hp (show 0 < s + -t by linarith)
    (fun r hr => hs r ⟨hr.1, hr.2.trans (by linarith)⟩)
  rw [he,hq.2] at pos
  exact lt_irrefl _ pos

lemma bijective {L : ℝ} {b : M → ℝ}
    (hb : ∀ p ∈ base D h, First D h F p L (b p)) :
    BijOn (follow F) (strip (base D h) 0 b) (added D h) := by
  simp only [strip,neg_zero]
  refine ⟨fun z hz => (hb _ hz.1).2.2.1 _ hz.2,?_,?_⟩
  · rintro ⟨p,s⟩ ⟨hp,hs⟩ ⟨q,t⟩ ⟨hq,ht⟩ eq
    change F.curve p s = F.curve q t at eq
    have ts : s = t := le_antisymm
      (time_le E A hp hq (fun r hr => (hb p hp).2.2.1 r ⟨hr.1,hr.2.trans hs.2⟩) ht.1 eq)
      (time_le E A hq hp (fun r hr => (hb q hq).2.2.1 r ⟨hr.1,hr.2.trans ht.2⟩) hs.1 eq.symm)
    subst t
    have he := congrArg (fun x => F.curve x (-s)) eq
    simp only [A.shift,add_neg_cancel,(A.maximal q).2.1,(A.maximal p).2.1] at he
    exact Prod.ext he rfl
  · intro x hx
    obtain ⟨_,_,_,ret⟩ := times E A
    obtain ⟨t,ht,_,hp,stay⟩ := ret x hx
    let p := F.curve x (-t)
    have hfirst := hb p hp
    have hD : ∀ s ∈ Icc 0 t, F.curve p s ∈ D := by
      intro s hs
      unfold p
      rw [A.shift]
      exact (stay _ ⟨by linarith [hs.1],by linarith [hs.2]⟩).1
    have le := last E A (hfirst.2.2.1 _ (right_mem_Icc.mpr hfirst.1.1))
      hfirst.2.2.2.1 hD hfirst.1.1
    refine ⟨(p,t),⟨hp,ht,le⟩,?_⟩
    change F.curve (F.curve x (-t)) t = x
    rw [A.shift,neg_add_cancel,(A.maximal x).2.1]

omit E in
lemma joint : Continuous (MaximalFlowData.flow F) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (Flow.flow.2.1 S B X F A.maximal |>.2 z
    (show z.1 ∈ (F.interval z.2).carrier by rw [A.complete]; trivial)).1

lemma continuous_time {L : ℝ} {b : M → ℝ}
    (hb : ∀ p ∈ base D h, First D h F p L (b p)) :
    ContinuousOn b (base D h) := by
  let f : base D h → Icc 0 L := fun p => ⟨b p.val,(hb _ p.property).1⟩
  let T := base D h × Icc 0 L
  let ev : T → M := fun z => F.curve z.1.val z.2.val
  let cut : ℝ → T → M := fun r z => F.curve z.1.val (min r z.2.val)
  have ce : Continuous ev := A.joint.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))
  have cc (r : ℝ) : Continuous (cut r) := A.joint.comp
    ((continuous_const.min (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp continuous_fst))
  have eq : Function.graph f = ev ⁻¹' frontier D ∩ ⋂ r : Ici (0 : ℝ), cut r.val ⁻¹' D := by
    ext z
    simp only [mem_inter_iff,mem_iInter,mem_preimage]
    constructor
    · intro e
      have he : b z.1.val = z.2.val := congrArg Subtype.val e
      have H := hb _ z.1.property
      unfold ev cut
      rw [← he]
      exact ⟨H.2.2.2.1,fun r => (H.2.2.1 _ ⟨le_min r.property H.1.1,min_le_right _ _⟩).1⟩
    · rintro ⟨hf,hs⟩
      apply Subtype.ext
      symm
      apply (hb _ z.1.property).2.2.2.2 _ z.2.property.1 _ hf
      intro s hs'
      have hh := hs ⟨s,hs'.1⟩
      change F.curve z.1.val (min s z.2.val) ∈ D at hh
      rwa [min_eq_left hs'.2] at hh
  have c : Continuous f := continuous_of_isClosed_graph (by
    rw [eq]
    exact (isClosed_frontier.preimage ce).inter (isClosed_iInter fun r => E.closed.preimage (cc r.val)))
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp c)

omit A in
lemma base_compact : IsCompact (base D h) := by
  have c : ContinuousOn h D := fun x hx => (E.height x hx).cont.continuousWithinAt
  exact E.compact.of_isClosed_subset (E.closed.isClosed_eq c (continuousOn_const (c := 0)))
    (fun _ hx => ⟨hx.1,hx.2.ge⟩)

lemma compact_strip {L : ℝ} {b : M → ℝ}
    (hb : ∀ p ∈ base D h, First D h F p L (b p)) (η : ℝ) :
    IsCompact (strip (base D h) η b) := by
  let := S.topologicalManifold.hausdorff
  have c := (base_compact E).prod (isCompact_Icc (a := -η) (b := L))
  have hc := c.isClosed.isClosed_le continuous_snd.continuousOn
    ((continuous_time E A hb).comp continuous_fst.continuousOn (fun _ hz => hz.1))
  have eq : strip (base D h) η b =
      {z : M × ℝ | z ∈ base D h ×ˢ Icc (-η) L ∧ z.2 ≤ b z.1} := by
    ext z
    exact ⟨fun hz => ⟨⟨hz.1,hz.2.1,hz.2.2.trans (hb _ hz.1).1.2⟩,hz.2.2⟩,
      fun hz => ⟨hz.1.1,hz.1.2.1,hz.2⟩⟩
  rw [eq]
  exact c.of_isClosed_subset hc (fun _ hz => hz.1)

lemma embedding {L : ℝ} {b : M → ℝ}
    (hb : ∀ p ∈ base D h, First D h F p L (b p)) (η : ℝ)
    (inj : InjOn (follow F) (strip (base D h) η b)) :
    IsClosedEmbedding (fun z : strip (base D h) η b => follow F z.val) := by
  let := S.topologicalManifold.hausdorff
  let : CompactSpace (strip (base D h) η b) := isCompact_iff_compactSpace.mp (compact_strip E A hb η)
  have c : Continuous (follow F) := A.joint.comp (continuous_snd.prodMk continuous_fst)
  exact (c.comp continuous_subtype_val).isClosedEmbedding
    (fun x y e => Subtype.ext (inj x.property y.property e))

omit E A in
lemma of_compact_support (hs : IsCompact (ModelData.sectionSupport X.val))
    (agree : ∀ x ∈ added D h, ∀ᶠ y in 𝓝[D] x, X.val y = V y) :
    ∃ F, Extended D h V X F := by
  obtain ⟨G,hG⟩ := Flow.flow.1 S B X
  exact ⟨G,agree,hG,fun p => Flow.escape.2.2 S B X hs p _ _ (hG p)⟩

end Extended

open ModelData
def Improve (B : TangentBundleStructure S) (D : Set M) (V : Section S) (K : Set M) :=
  ∀ X : SmoothField B, IsCompact (ModelData.sectionSupport X.val) →
    ∃ Y : SmoothField B, IsCompact (ModelData.sectionSupport Y.val) ∧
      (∀ y ∈ D, X.val y = V y → Y.val y = V y) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝[D] x, Y.val y = V y

lemma local_improve (H : SmoothAlong B D V) {x : M} (hx : x ∈ D) :
    ∃ K ∈ 𝓝 x, Improve B D V K := by
  classical
  obtain ⟨e,he,hxe⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨U,ho,hu,g,hg,eq⟩ := H x hx e he hxe
  have ce : ContinuousAt (fun y => (e y).val) x :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hxe)
  obtain ⟨W,hW,ow,xw⟩ := mem_nhds_iff.mp
    ((e.open_source.eventually_mem hxe).and
      ((ce.eventually (ho.eventually_mem hu)).and (eventually_nhdsWithin_iff.mp eq)))
  have ws : W ⊆ e.source := fun _ hy => (hW hy).1
  obtain ⟨χ,sm,_,⟨K,ok,xk,one⟩,sub,comp⟩ :=
    Partition.compactSmoothCutoff S {x} W isCompact_singleton ow (singleton_subset_iff.mpr xw)
  refine ⟨K,ok.mem_nhds (xk rfl),?_⟩
  intro X hc
  let Z : Section S := fun y => if hy : y ∈ e.source then
    (B.fiberCoordinates.equiv e he y hy).symm (g (e y).val) else 0
  let Y : Section S := fun y => χ y • Z y + (1 - χ y) • X.val y
  have off (y) (hy : y ∉ tsupport χ) : Y y = X.val y := by
    have hz : χ y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds
    simp [Y,hz]
  have onD (y) (hy : y ∈ D) (hw : y ∈ W) : Z y = V y := by
    unfold Z
    rw [dite_eq_left (ws hw),(hW hw).2.2 hy (ws hw),LinearEquiv.symm_apply_apply]
  have smooth : letI := B.topology
                MapData.IsSmoothMap S B.manifold (fun y => ⟨y,Y y⟩) := by
    let := B.topology
    intro p
    by_cases hp : p ∈ tsupport χ
    · have pw := sub hp
      obtain ⟨T,ot,pt,G,hs,eg⟩ := VectorFields.field_local_coordinates S B X p e he (ws pw)
      obtain ⟨R,orr,pr,r,hr,er⟩ := ((scalarContDiffAt_iff _ _ _ _).mp (sm p)).2 e he (ws pw)
      let v := fun y => χ y • g (e y).val + (1 - χ y) • G (e y).val
      obtain ⟨O,hO,oo,po⟩ := mem_nhds_iff.mp eg
      have os : O ⊆ e.source := fun _ hy => (hO hy).choose
      apply VectorFields.section_smoothAt_of_coordinates S B Y p e he (ws pw) O oo po os v
      · apply TangentBundle.euclidean_smoothAt_of_chart S v p e he (ws pw)
        refine ⟨R ∩ (U ∩ T),orr.inter (ho.inter ot),⟨pr,(hW pw).2.1,pt⟩,
          fun z => r z • g z + (1 - r z) • G z,?_,?_⟩
        · have hr' := hr.mono (inter_subset_left (t := U ∩ T))
          exact (hr'.smul (hg.mono (fun _ hz => hz.2.1))).add
            ((contDiffOn_const.sub hr').smul (hs.mono (fun _ hz => hz.2.2)))
        · filter_upwards [er] with y hy
          simp only [v,hy]
      · intro y hy
        obtain ⟨hey,ey⟩ := hO hy
        simp only [v,Y,Z,dite_eq_left hey,map_add,map_smul,LinearEquiv.apply_symm_apply,ey]
    · have ev : (fun y => (⟨y,X.val y⟩ : TotalSpace S)) =ᶠ[𝓝 p] (fun y => ⟨y,Y y⟩) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp] with y hy
        rw [off y hy]
      refine ⟨(X.smooth p).1.congr ev,?_⟩
      intro c hc' d hd hpc hpd
      have hpx : (⟨p,X.val p⟩ : TotalSpace S) ∈ d.source := (congrArg (fun z => z ∈ d.source) ev.eq_of_nhds).mpr hpd
      obtain ⟨T,o,m,G,s,a⟩ := (X.smooth p).2 c hc' d hd hpc hpx
      exact ⟨T,o,m,G,s,a.trans (ev.mono fun y hy => congrArg (fun z => (d z).val) hy)⟩
  refine ⟨⟨Y,smooth⟩,?_,?_,?_⟩
  · let := S.topologicalManifold.hausdorff
    apply (hc.union comp).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (hc.union comp).isClosed
    intro y hy
    by_cases h : y ∈ tsupport χ
    · exact Or.inr h
    · exact Or.inl (subset_closure (show X.val y ≠ 0 from fun eq' => hy ((off y h).trans eq')))
  · intro y hy eq'
    change Y y = _
    by_cases h : y ∈ tsupport χ
    · unfold Y
      simp only [onD y hy (sub h),eq',← add_smul,add_sub_cancel,one_smul]
    · exact (off y h).trans eq'
  · intro z hz
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ok.mem_nhds hz),self_mem_nhdsWithin] with y hy hd
    have h1 : χ y = 1 := one hy
    have ht : y ∈ tsupport χ := subset_tsupport χ (show χ y ≠ 0 by rw [h1]; norm_num)
    change Y y = _
    simp [Y,h1,onD y hd (sub ht)]

lemma extension (E : Enlargement B D h V) :
    ∃ (X : SmoothField B) (F : CurveFamily M), Extended D h V X F := by
  have H : Improve B D V (added D h) := by
    refine E.compact.induction_on (p := Improve B D V) ?_ ?_ ?_ ?_
    · intro X hc
      exact ⟨X,hc,fun _ _ h' => h',by simp⟩
    · intro s t sub ht X hc
      obtain ⟨Y,hy,hp,ha⟩ := ht X hc
      exact ⟨Y,hy,hp,fun x hx => ha x (sub hx)⟩
    · intro s t hs ht X hc
      obtain ⟨Y,hy,hp,ha⟩ := hs X hc
      obtain ⟨Z,hz,hq,hb⟩ := ht Y hy
      refine ⟨Z,hz,fun y hd he => hq y hd (hp y hd he),?_⟩
      rintro x (hx|hx)
      · filter_upwards [ha x hx,self_mem_nhdsWithin] with y he hd
        exact hq y hd he
      · exact hb x hx
    · intro x hx
      obtain ⟨K,hK,im⟩ := local_improve E.field hx.1
      exact ⟨K,mem_nhdsWithin_of_mem_nhds hK,im⟩
  let Z : SmoothField B := ⟨fun _ => 0,TangentBundle.zero_smooth S B⟩
  have hc : IsCompact (ModelData.sectionSupport Z.val) := by
    simp [Z,ModelData.sectionSupport]
  obtain ⟨X,hX,_,agree⟩ := H Z hc
  exact ⟨X,Extended.of_compact_support hX agree⟩


local notation "∞ₛ" => (⊤ : ℕ∞)
abbrev Space (n : ℕ) := ℝ × ModelData.Euclidean n

lemma implicit_time {U : Set (Space n)} {f : Space n → ℝ}
    {t a : ℝ} {x : ModelData.Euclidean n} (ho : IsOpen U) (hp : (t,x) ∈ U)
    (hf : ContDiffOn ℝ ∞ₛ f U) (hz : f (t,x) = 0)
    (hd : HasDerivAt (fun s => f (s,x)) a t) (ha : 0 < a) :
    ∃ g : ModelData.Euclidean n → ℝ, g x = t ∧
      (∃ W, IsOpen W ∧ x ∈ W ∧ ContDiffOn ℝ ∞ₛ g W) ∧
      ∀ᶠ z in 𝓝 (t,x), f z = 0 ↔ z.1 = g z.2 := by
  let H : Space n → Space n := fun z => (f z,z.2)
  have hH : ContDiffOn ℝ ∞ₛ H U := hf.prodMk contDiffOn_snd
  have hn : (∞ₛ : WithTop ℕ∞) ≠ 0 := by simp
  have dp := (hf.contDiffAt (ho.mem_nhds hp)).differentiableAt hn
  have dH := dp.hasFDerivAt.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (t,x)))
  let L := fderiv ℝ H (t,x)
  have ker : L.toLinearMap.ker = ⊥ := by
    apply eq_bot_iff.mpr
    rintro ⟨s,y⟩ h
    change fderiv ℝ H (t,x) (s,y) = 0 at h
    erw [dH.fderiv] at h
    have hy : y = 0 := by have u := congrArg Prod.snd h; exact u
    subst y
    have hs : fderiv ℝ f (t,x) (s,0) = 0 := by have u := congrArg Prod.fst h; exact u
    have e := dp.hasFDerivAt.comp_hasDerivAt t (f := fun r => (r,x))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    have eq : fderiv ℝ f (t,x) (1,0) = a := e.unique hd
    rw [show (s,(0 : ModelData.Euclidean n)) = s • ((1 : ℝ),(0 : ModelData.Euclidean n)) by
      simp, map_smul,eq,smul_eq_mul] at hs
    exact Prod.ext ((mul_eq_zero.mp hs).resolve_right ha.ne') rfl
  let A := ContinuousLinearEquiv.ofBijective L ker (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)))
  have d : HasFDerivAt H (A : Space n →L[ℝ] Space n) (t,x) :=
    ((hH.contDiffAt (ho.mem_nhds hp)).differentiableAt hn).hasFDerivAt
  have c := hH.contDiffAt (ho.mem_nhds hp)
  let e := c.toOpenPartialHomeomorph H d hn
  have src : (t,x) ∈ e.source := c.mem_toOpenPartialHomeomorph_source d hn
  have tgt : (0,x) ∈ e.target := by
    have h : H (t,x) ∈ e.target := e.map_source src
    simpa [H,hz] using h
  have ex : e.symm (0,x) = (t,x) := by
    rw [← show e (t,x) = (0,x) from Prod.ext hz rfl,e.left_inv src]
  let i : ModelData.Euclidean n → Space n := fun y => (0,y)
  have ci : ContDiff ℝ ∞ₛ i := contDiff_const.prodMk contDiff_id
  let g := fun y => (e.symm (i y)).1
  have ce : ContinuousAt (e.symm ∘ i) x := (e.continuousAt_symm tgt).comp (f := i) ci.continuous.continuousAt
  have near : ∀ᶠ y in 𝓝 x, e.symm (i y) ∈ U := ce.eventually
    (ho.eventually_mem (show e.symm (i x) ∈ U by change e.symm (0,x) ∈ U; rwa [ex]))
  have inv : ∀ᶠ y in 𝓝 x, (fderiv ℝ H (e.symm (i y))).IsInvertible := by
    have cf := (hH.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt (ho.mem_nhds hp)
    rw [← ex] at cf
    exact (cf.comp (f := e.symm ∘ i) ce).eventually
      (ContinuousLinearMap.IsInvertible.eventually_nhds ⟨A,by change _ = fderiv ℝ H (e.symm (0,x)); rw [ex]; rfl⟩)
  have tar : ∀ᶠ y in 𝓝 x, i y ∈ e.target :=
    (ci.continuous.continuousAt (x := x)).eventually (e.open_target.eventually_mem tgt)
  refine ⟨g,by change (e.symm (0,x)).1 = t; rw [ex],?_,?_⟩
  · obtain ⟨W,hw,ow,xw⟩ := mem_nhds_iff.mp (near.and (inv.and tar))
    refine ⟨W,ow,xw,?_⟩
    intro y hy
    obtain ⟨hu,⟨D,hD⟩,ht⟩ := hw hy
    have h := hH.contDiffAt (ho.mem_nhds hu)
    have d' := (h.differentiableAt hn).hasFDerivAt
    rw [← hD] at d'
    exact ((e.contDiffAt_symm ht (f₀' := D) d' h).comp y ci.contDiffAt).fst.contDiffWithinAt
  · have cy : ContinuousAt Prod.snd (t,x) := continuous_snd.continuousAt
    filter_upwards [e.open_source.mem_nhds src,cy.eventually tar] with z hs ht
    constructor
    · intro h
      have hz' : e z = i z.2 := Prod.ext h rfl
      unfold g
      rw [← hz',e.left_inv hs]
    · intro h
      have eq : H (e.symm (i z.2)) = i z.2 := e.right_inv ht
      have q : e.symm (i z.2) = z := Prod.ext h.symm (by have u := congrArg Prod.snd eq; exact u)
      rw [q] at eq
      have u := congrArg Prod.fst eq
      exact u

lemma Extended.root (A : Extended D h V X F) {p : M} {t a : ℝ}
    {r : M → ℝ} (hs : ScalarAt S r (F.curve p t)) (hz : r (F.curve p t) = 0)
    (hd : HasDerivAt (r ∘ F.curve p) a t) (ha : 0 < a) :
    ∃ g : M → ℝ, g p = t ∧ (∀ᶠ y in 𝓝 p, ScalarAt S g y) ∧
      ∀ᶠ z in 𝓝 (t,p), r (F.curve z.2 z.1) = 0 ↔ z.1 = g z.2 := by
  obtain ⟨e,he,hp⟩ := S.smoothStructure.property.1.1 p
  obtain ⟨d,hd',hq⟩ := S.smoothStructure.property.1.1 (F.curve p t)
  obtain ⟨U,ou,pu,G,cG,eg⟩ :=
    ((Flow.flow.2.1 S B X F A.maximal).2 (t,p)
      (show t ∈ (F.interval p).carrier by rw [A.complete]; trivial)).2 e he d hd' hp hq
  obtain ⟨W,ow,pw,R,cR,er⟩ := hs d hd' hq
  let j := fun z : ℝ × M => (z.1,(e z.2).val)
  have ce : ContinuousAt (fun y => (e y).val) p :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hp)
  have cj : ContinuousAt j (t,p) :=
    continuousAt_fst.prodMk_nhds (ce.tendsto.comp (continuousAt_snd (p := (t,p))).tendsto)
  have pm : G (j (t,p)) ∈ W := by
    have eq : G (j (t,p)) = (d (F.curve p t)).val := eg.eq_of_nhds
    rwa [eq]
  obtain ⟨T,ht,ot,pt⟩ := mem_nhds_iff.mp ((ou.eventually_mem pu).and
    ((cG.continuousOn.continuousAt (ou.mem_nhds pu)).eventually (ow.eventually_mem pm)))
  have c : ContDiffOn ℝ ∞ₛ (R ∘ G) T :=
    cR.comp (cG.mono (fun _ hx => (ht hx).1)) (fun _ hx => (ht hx).2)
  have eq : ∀ᶠ z in 𝓝 (t,p), (R ∘ G) (j z) = r (F.curve z.2 z.1) := by
    filter_upwards [eg,(A.joint.continuousAt (x := (t,p))).eventually er] with z hz hr
    exact (congrArg R hz).trans hr
  have line : ContinuousAt (fun s : ℝ => (s,p)) t := continuousAt_id.prodMk_nhds continuousAt_const
  have der : HasDerivAt (fun s => (R ∘ G) (s,(e p).val)) a t :=
    hd.congr_of_eventuallyEq (line.eventually eq)
  obtain ⟨g,ge,⟨O,oo,po,cg⟩,ee⟩ := implicit_time ot pt c (eq.self_of_nhds.trans hz) der ha
  refine ⟨fun y => g (e y).val,ge,?_,?_⟩
  · filter_upwards [e.open_source.mem_nhds hp,ce.eventually (oo.eventually_mem po)] with y hy hyo
    intro b hb hyb
    have tr := chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 b hb e he) hyb hy
    obtain ⟨Q,oq,yq,H,ch,eh⟩ := tr
    refine ⟨Q ∩ H ⁻¹' O,ch.continuousOn.isOpen_inter_preimage oq oo,⟨yq,?_⟩,g ∘ H,
      cg.comp (ch.mono inter_subset_left) (fun _ hq => hq.2),?_⟩
    · change H (b y).val ∈ O
      exact (congrArg (fun z => z ∈ O) eh.eq_of_nhds).mpr hyo
    · exact eh.mono fun _ eq => congrArg g eq
  · filter_upwards [eq,cj.eventually ee] with z hz' he'
    rw [← hz']
    exact he'

lemma ScalarAt.near {x : M} (hx : ScalarAt S h x) :
    ∀ᶠ y in 𝓝 x, ContinuousAt h y := by
  obtain ⟨e,he,hp⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨U,o,m,g,c,eq⟩ := hx e he hp
  have ce : ContinuousAt (fun y => (e y).val) x :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hp)
  filter_upwards [e.open_source.mem_nhds hp,ce.eventually (o.eventually_mem m),
    eventually_eventually_nhds.mpr eq] with y hy hU heq
  exact ((c.continuousOn.continuousAt (o.mem_nhds hU)).comp (f := fun z => (e z).val)
    (continuous_subtype_val.continuousAt.comp (e.continuousAt hy))).congr heq

lemma frontier_zero {x : M} {r : M → ℝ} (hs : ScalarAt S r x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ D ↔ r y ≤ 0) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier D → r y = 0 := by
  filter_upwards [hs.near,eventually_eventually_nhds.mpr he] with y cy ey hf
  rcases lt_trichotomy (r y) 0 with l|e|l
  · exact (hf.2 (mem_interior_iff_mem_nhds.mpr
      ((ey.and (cy.eventually (gt_mem_nhds l))).mono fun _ a => a.1.mpr (le_of_lt a.2)))).elim
  · exact e
  · have nh : Dᶜ ∈ 𝓝 y :=
      (ey.and (cy.eventually (lt_mem_nhds l))).mono fun _ a => fun hd => (not_le.mpr a.2) (a.1.mp hd)
    exact (notMem_of_mem_compl (show y ∈ (closure D)ᶜ by rw [← interior_compl]; exact mem_interior_iff_mem_nhds.mpr nh) hf.1).elim

def PatchScalar (S : AtlasData.SmoothManifold n .euclidean M) (P : Set M)
    (b : M → ℝ) (K : Set M) :=
  ∀ f : M → ℝ, (∀ x, ScalarAt S f x) → ∃ g : M → ℝ, (∀ x, ScalarAt S g x) ∧
    (∀ x ∈ P, f x = b x → g x = b x) ∧ ∀ x ∈ K, x ∈ P → g x = b x

lemma patch_scalar {P : Set M} {b : M → ℝ} (cp : IsCompact P)
    (loc : ∀ p ∈ P, ∃ g, (∀ᶠ y in 𝓝 p, ScalarAt S g y) ∧ g =ᶠ[𝓝[P] p] b) :
    ∃ g, (∀ x, ScalarAt S g x) ∧ EqOn g b P := by
  have H : PatchScalar S P b P := by
    refine cp.induction_on (p := PatchScalar S P b) ?_ ?_ ?_ ?_
    · exact fun f hf => ⟨f,hf,fun _ _ he => he,by simp⟩
    · intro s t sub ht f hf
      obtain ⟨g,hg,u,v⟩ := ht f hf
      exact ⟨g,hg,u,fun x hx => v x (sub hx)⟩
    · intro s t hs ht f hf
      obtain ⟨g,hg,u,v⟩ := hs f hf
      obtain ⟨k,hk,w,z⟩ := ht g hg
      -- The induction sets need only be matched on P.
      refine ⟨k,hk,fun y hy he => w y hy (u y hy he),?_⟩
      intro y hy hP
      rcases hy with h|h
      · exact w y hP (v y h hP)
      · exact z y h hP
    · intro p hp
      obtain ⟨g,hg,eq⟩ := loc p hp
      obtain ⟨U,hu,ou,pu⟩ := mem_nhds_iff.mp (hg.and (eventually_nhdsWithin_iff.mp eq))
      obtain ⟨χ,sm,_,⟨K,ok,pk,one⟩,sub,_⟩ :=
        Partition.compactSmoothCutoff S {p} U isCompact_singleton ou (singleton_subset_iff.mpr pu)
      refine ⟨K,mem_nhdsWithin_of_mem_nhds (ok.mem_nhds (pk rfl)),?_⟩
      intro f hf
      let k := fun y => f y + χ y * (g y - f y)
      refine ⟨k,?_,?_,?_⟩
      · intro y e he hy
        obtain ⟨T,ot,pt,G,cG,eg⟩ := hf y e he hy
        by_cases h : y ∈ tsupport χ
        · obtain ⟨R,orr,pr,r,cr,er⟩ := ((scalarContDiffAt_iff _ _ _ _).mp (sm y)).2 e he hy
          obtain ⟨Q,oq,pq,H,ch,eh⟩ := (hu (sub h)).1 e he hy
          refine ⟨R ∩ (T ∩ Q),orr.inter (ot.inter oq),⟨pr,pt,pq⟩,
            fun z => G z + r z * (H z - G z),?_,?_⟩
          · have c := cG.mono (show R ∩ (T ∩ Q) ⊆ T from fun _ h => h.2.1)
            exact c.add ((cr.mono inter_subset_left).mul ((ch.mono (fun _ h => h.2.2)).sub c))
          · filter_upwards [eg,er,eh] with z ez rz hz
            simp only [k,ez,rz,hz]
        · refine ⟨T,ot,pt,G,cG,?_⟩
          filter_upwards [eg,notMem_tsupport_iff_eventuallyEq.mp h] with z ez hz
          simp [k,ez,show χ z = 0 from hz]
      · intro y hy he
        by_cases h : y ∈ tsupport χ
        · simp [k,he,(hu (sub h)).2 hy]
        · simp [k,he,show χ y = 0 from (notMem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds]
      · intro y hy hP
        have h1 : χ y = 1 := one hy
        have ht := subset_tsupport χ (show χ y ≠ 0 by rw [h1]; norm_num)
        simp [k,h1,(hu (sub ht)).2 hP]
  obtain ⟨g,hg,_,e⟩ := H (fun _ => 0) (fun _ _ _ _ =>
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,EventuallyEq.rfl⟩)
  exact ⟨g,hg,fun x hx => e x hx hx⟩

namespace Extended
variable (E : Enlargement B D h V) (A : Extended D h V X F)
include E A

lemma smooth_times :
    ∃ (L : ℝ) (b : M → ℝ), (∀ x, ScalarAt S b x) ∧
      (∀ p ∈ base D h, First D h F p L (b p)) := by
  obtain ⟨L,b,hb,_⟩ := times E A
  have loc : ∀ p ∈ base D h, ∃ g, (∀ᶠ y in 𝓝 p, ScalarAt S g y) ∧
      g =ᶠ[𝓝[base D h] p] b := by
    intro p hp
    have H := hb p hp
    have hx := H.2.2.1 _ (right_mem_Icc.mpr H.1.1)
    obtain ⟨r,hs,hz,he,a,ha,hr⟩ := E.outward _ hx H.2.2.2.1
    obtain ⟨g,_,hg,eq⟩ := A.root hs hz (A.rate hx hr) ha
    have ct : Tendsto (fun y => (b y,y)) (𝓝[base D h] p) (𝓝 (b p,p)) :=
      (continuous_time E A hb p hp).prodMk_nhds nhdsWithin_le_nhds
    have cf := (A.joint.continuousAt (x := (b p,p))).tendsto.comp ct
    refine ⟨g,hg,?_⟩
    filter_upwards [ct.eventually eq,cf.eventually (frontier_zero hs he),self_mem_nhdsWithin]
      with y ey er hy
    exact (ey.mp (er (hb y hy).2.2.2.1)).symm
  obtain ⟨g,hg,e⟩ := patch_scalar (base_compact E) loc
  exact ⟨L,g,hg,fun p hp => by rw [e hp]; exact hb p hp⟩

omit E A in
lemma negative_of_unique {f : ℝ → ℝ} {a t : ℝ} (ht : t < 0)
    (hz : f 0 = 0) (hd : HasDerivAt f a 0) (ha : 0 < a)
    (hc : ContinuousOn f (Icc t 0)) (hu : ∀ s ∈ Icc t 0, f s = 0 → s = 0) :
    f t < 0 := by
  by_contra! h
  have gt : ∀ᶠ s in 𝓝[<] (0 : ℝ), t < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)
  have lt : ∀ᶠ s in 𝓝[<] (0 : ℝ), s < 0 := self_mem_nhdsWithin
  obtain ⟨s,hs,hs',hl⟩ := (gt.and (lt.and (crossing hd ha).1)).exists
  have sub : Icc t s ⊆ Icc t 0 := Icc_subset_Icc le_rfl hs'.le
  obtain ⟨u,hm,he⟩ := intermediate_value_Icc' hs.le (hc.mono sub)
    (show (0 : ℝ) ∈ Icc (f s) (f t) from ⟨hl.le.trans hz.le,h⟩)
  exact (hm.2.trans_lt hs').ne (hu u (sub hm) he)

lemma inward {p : M} (hp : p ∈ base D h) :
    ∀ᶠ z in 𝓝 ((0 : ℝ),p), z.2 ∈ base D h → z.1 < 0 →
      F.curve z.2 z.1 ∈ interior D ∧ h (F.curve z.2 z.1) < 0 := by
  have at0 (q : M) := (A.maximal q).2.1
  have hx : F.curve p 0 ∈ added D h := by rw [at0]; exact ⟨hp.1,hp.2.ge⟩
  obtain ⟨a,ha,hr⟩ := E.rising _ hx
  have hs := E.height _ hx.1
  obtain ⟨g,_,_,eq⟩ := A.root hs (by rw [at0]; exact hp.2) (A.rate hx hr) (zero_lt_one.trans_le ha)
  have cf : Tendsto (MaximalFlowData.flow F) (𝓝 ((0 : ℝ),p)) (𝓝 p) :=
    by have c := (A.joint.continuousAt (x := (0,p))).tendsto; rwa [show MaximalFlowData.flow F (0,p) = p from at0 p] at c
  have near := cf.eventually ((E.height p hp.1).near.and
    (eventually_eventually_nhds.mpr (E.collar p hp)))
  obtain ⟨T,ht,W,hw,sub⟩ := mem_nhds_prod_iff.mp (eq.and near)
  obtain ⟨l,u,⟨ho,hu⟩,ss⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds ho hu) hw] with z hz hq neg
  have sub' : Icc z.1 0 ⊆ T := fun _ hy => ss ⟨hz.1.1.trans_le hy.1,hy.2.trans_lt hu⟩
  have h0 : h (F.curve z.2 0) = 0 := by rw [at0]; exact hq.2
  have hm : F.curve z.2 0 ∈ added D h := by rw [at0]; exact ⟨hq.1,hq.2.ge⟩
  obtain ⟨c,hc,d⟩ := E.rising _ hm
  have P (s : ℝ) (hs' : s ∈ Icc z.1 0) := sub (show (s,z.2) ∈ T ×ˢ W from ⟨sub' hs',hz.2⟩)
  have ng : h (F.curve z.2 z.1) < 0 := by
    apply negative_of_unique neg h0 (A.rate hm d) (zero_lt_one.trans_le hc)
    · intro s hs'
      exact ((P s hs').2.1.comp (f := F.curve z.2) ((A.path z.2).continuousAt (x := s))).continuousWithinAt
    · intro s hs' he
      exact ((P s hs').1.mp he).trans ((P 0 (right_mem_Icc.mpr neg.le)).1.mp h0).symm
  have q := (P z.1 (left_mem_Icc.mpr neg.le)).2
  refine ⟨mem_interior_iff_mem_nhds.mpr ?_,ng⟩
  exact (q.2.and (q.1.eventually (gt_mem_nhds ng))).mono fun y h' => h'.1 (le_of_lt h'.2)

lemma uniform_inward : ∃ η : ℝ, 0 < η ∧ ∀ p ∈ base D h, ∀ t ∈ Ico (-η) 0,
    F.curve p t ∈ interior D ∧ h (F.curve p t) < 0 := by
  let U := {z : ℝ × M | z.2 ∈ base D h → z.1 < 0 →
    F.curve z.2 z.1 ∈ interior D ∧ h (F.curve z.2 z.1) < 0}
  have sub : {(0 : ℝ)} ×ˢ base D h ⊆ interior U := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    change t = 0 at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (inward E A hp)
  obtain ⟨T,W,ot,_,ht,hw,hu⟩ := generalized_tube_lemma isCompact_singleton
    (base_compact E) isOpen_interior sub
  obtain ⟨l,hl,hs⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (mem_nhdsWithin_of_mem_nhds (ot.mem_nhds (ht (mem_singleton 0))))
  refine ⟨-l,neg_pos.mpr hl,fun p hp t h' => ?_⟩
  rw [neg_neg] at h'
  exact (interior_subset (hu (show (t,p) ∈ T ×ˢ W from ⟨hs h',hw hp⟩))) hp h'.2

lemma upper_control {L : ℝ} {b : M → ℝ}
    (hb : ∀ p ∈ base D h, First D h F p L (b p)) (cb : ∀ p, ScalarAt S b p)
    {p : M} (hp : p ∈ base D h) :
    ∀ᶠ z in 𝓝 (b p,p), z.2 ∈ base D h → F.curve z.2 z.1 ∈ D → z.1 ≤ b z.2 := by
  have H := hb p hp
  have hx := H.2.2.1 _ (right_mem_Icc.mpr H.1.1)
  obtain ⟨r,hs,hz,he,a,ha,hr⟩ := E.outward _ hx H.2.2.2.1
  obtain ⟨g,_,_,eq⟩ := A.root hs hz (A.rate hx hr) ha
  have cf := (A.joint.continuousAt (x := (b p,p))).tendsto
  obtain ⟨T,ht,W,hw,sub⟩ := mem_nhds_prod_iff.mp
    (eq.and (cf.eventually (hs.near.and (he.and (frontier_zero hs he)))))
  obtain ⟨l,u,ho,ss⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  have cw := (cb p).cont.preimage_mem_nhds (Ioo_mem_nhds ho.1 ho.2)
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds ho.1 ho.2) (inter_mem hw cw)]
    with z h' hq hd
  by_contra! lt
  have hq' : b z.2 ∈ Ioo l u := h'.2.2
  have P (s : ℝ) (hs' : s ∈ Icc (b z.2) z.1) := sub (show (s,z.2) ∈ T ×ˢ W from
    ⟨ss ⟨hq'.1.trans_le hs'.1,hs'.2.trans_lt h'.1.2⟩,h'.2.1⟩)
  have h0 := P _ (left_mem_Icc.mpr lt.le)
  have ht' := P _ (right_mem_Icc.mpr lt.le)
  have Hq := hb z.2 hq
  have bq : b z.2 = g z.2 := h0.1.mp (h0.2.2.2 Hq.2.2.2.1)
  have out := (transversality E A (Hq.2.2.1 _ (right_mem_Icc.mpr Hq.1.1)) Hq.2.2.2.1).2
  have gt : ∀ᶠ s in 𝓝[>] (b z.2), b z.2 < s := self_mem_nhdsWithin
  have low : ∀ᶠ s in 𝓝[>] (b z.2), s < z.1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds lt)
  obtain ⟨s,hout,hgt,hlt⟩ := (out.and (gt.and low)).exists
  have pos : 0 < r (F.curve z.2 s) :=
    lt_of_not_ge fun h => hout ((P s ⟨hgt.le,hlt.le⟩).2.2.1.mpr h)
  have c : ContinuousOn (r ∘ F.curve z.2) (Icc s z.1) := by
    intro t h
    have cr : ContinuousAt r (F.curve z.2 t) := (P t ⟨hgt.le.trans h.1,h.2⟩).2.1
    exact (cr.comp ((A.path z.2).continuousAt (x := t))).continuousWithinAt
  obtain ⟨t,hm,et⟩ := intermediate_value_Icc' hlt.le c
    (show (0 : ℝ) ∈ Icc ((r ∘ F.curve z.2) z.1) ((r ∘ F.curve z.2) s) from
      ⟨ht'.2.2.1.mp hd,pos.le⟩)
  exact (hgt.trans_le hm.1).ne (bq.trans ((P t ⟨hgt.le.trans hm.1,hm.2⟩).1.mp et).symm)

omit E in
lemma undo (p : M) (t : ℝ) : F.curve (F.curve p t) (-t) = p := by
  rw [A.shift,add_neg_cancel,(A.maximal p).2.1]

omit E in
lemma regular (p : M) (t : ℝ) :
    t ∈ (F.interval p).carrier ∧ FlowSmoothAt S F (t,p) := by
  have ht : t ∈ (F.interval p).carrier := by rw [A.complete]; trivial
  exact ⟨ht,(Flow.flow.2.1 S B X F A.maximal).2 _ ht⟩

lemma return_root {p : M} (hp : p ∈ base D h) (t : ℝ) :
    ∃ g : M → ℝ, g (F.curve p t) = -t ∧ ScalarAt S g (F.curve p t) ∧
      ∀ᶠ z in 𝓝 (-t,F.curve p t), h (F.curve z.2 z.1) = 0 ↔ z.1 = g z.2 := by
  have hx : F.curve (F.curve p t) (-t) ∈ added D h := by
    rw [A.undo]; exact ⟨hp.1,hp.2.ge⟩
  obtain ⟨a,ha,hr⟩ := E.rising _ hx
  obtain ⟨g,hg,hs,he⟩ := A.root (E.height _ hx.1) (by rw [A.undo]; exact hp.2)
    (A.rate hx hr) (zero_lt_one.trans_le ha)
  exact ⟨g,hg,hs.self_of_nhds,he⟩

variable {L η : ℝ} {b : M → ℝ}
  (hb : ∀ p ∈ base D h, First D h F p L (b p))
  (hin : ∀ p ∈ base D h, ∀ t ∈ Ico (-η) 0,
    F.curve p t ∈ interior D ∧ h (F.curve p t) < 0)
include hb hin

omit E A in
lemma signs {p : M} {t : ℝ} (hp : p ∈ base D h) (ht : t ∈ Icc (-η) (b p)) :
    F.curve p t ∈ D ∧ (h (F.curve p t) < 0 ↔ t < 0) ∧
      (F.curve p t ∈ frontier D ↔ t = b p) := by
  have H := hb p hp
  rcases lt_or_ge t 0 with neg|pos
  · obtain ⟨hi,hn⟩ := hin p hp t ⟨ht.1,neg⟩
    exact ⟨interior_subset hi,iff_of_true hn neg,iff_of_false
      (fun hf => hf.2 hi) (neg.trans_le H.1.1).ne⟩
  · have hx := H.2.2.1 t ⟨pos,ht.2⟩
    exact ⟨hx.1,iff_of_false (not_lt.mpr hx.2) (not_lt.mpr pos),
      fun hf => H.2.2.2.2 t pos
        (fun s hs => (H.2.2.1 s ⟨hs.1,hs.2.trans ht.2⟩).1) hf,
      fun he => he.symm ▸ H.2.2.2.1⟩

lemma ordered {p q : M} {s t : ℝ} (hp : p ∈ base D h) (hq : q ∈ base D h)
    (hs : s ∈ Icc (-η) (b p)) (ht : t ∈ Icc (-η) (b q))
    (eq : F.curve p s = F.curve q t) : s ≤ t := by
  by_cases hn : 0 ≤ t
  · exact time_le E A hp hq (fun r hr => (hb p hp).2.2.1 r ⟨hr.1,hr.2.trans hs.2⟩) hn eq
  have neg : s < 0 := (signs hb hin hp hs).2.1.mp
    (eq.symm ▸ (hin _ hq _ ⟨ht.1,lt_of_not_ge hn⟩).2)
  by_contra! lt
  have he := congrArg (fun x => F.curve x (-s)) eq
  change F.curve (F.curve p s) (-s) = F.curve (F.curve q t) (-s) at he
  rw [A.undo,A.shift] at he
  have ng := (hin q hq (t + -s) ⟨by linarith [ht.1],by linarith⟩).2
  rw [← he,hp.2] at ng
  exact lt_irrefl _ ng

lemma injective : InjOn (follow F) (strip (base D h) η b) := by
  rintro ⟨p,s⟩ ⟨hp,hs⟩ ⟨q,t⟩ ⟨hq,ht⟩ eq
  change F.curve p s = F.curve q t at eq
  have et : s = t := le_antisymm (ordered E A hb hin hp hq hs ht eq)
    (ordered E A hb hin hq hp ht hs eq.symm)
  subst t
  exact Prod.ext ((A.undo p s).symm.trans
    ((congrArg (fun x => F.curve x (-s)) eq).trans (A.undo q s))) rfl

lemma inverse {z : M × ℝ} (hz : z ∈ strip (base D h) η b) :
    ∃ s : M → ℝ, ScalarAt S s (follow F z) ∧
      ∀ᶠ y in 𝓝[follow F '' strip (base D h) η b] (follow F z),
        -s y ∈ (F.interval y).carrier ∧ FlowSmoothAt S F (-s y,y) ∧
        (F.curve y (-s y), s y) ∈ strip (base D h) η b ∧
        follow F (F.curve y (-s y), s y) = y := by
  obtain ⟨g,eg,hg,eq⟩ := return_root E A hz.1 z.2
  refine ⟨fun y => -g y,?_,?_⟩
  · intro e he hx
    obtain ⟨U,ho,m,G,c,a⟩ := hg e he hx
    exact ⟨U,ho,m,fun x => -G x,c.neg,a.mono fun _ h => congrArg Neg.neg h⟩
  · let Z := strip (base D h) η b
    let j : Z → M := fun w => follow F w.val
    have em : IsEmbedding j := (embedding E A hb η (injective E A hb hin)).isEmbedding
    have ran : follow F '' Z = range j := by
      ext y
      exact ⟨fun ⟨w,hw,e⟩ => ⟨⟨w,hw⟩,e⟩,fun ⟨w,e⟩ => ⟨w.val,w.property,e⟩⟩
    have fil : 𝓝[follow F '' Z] (follow F z) = map j (𝓝 (⟨z,hz⟩ : Z)) := by
      rw [ran]; exact (em.map_nhds_eq ⟨z,hz⟩).symm
    rw [fil,eventually_map]
    have c : Continuous (fun w : Z => (-w.val.2,j w)) :=
      (continuous_subtype_val.snd.neg).prodMk em.continuous
    filter_upwards [(c.continuousAt (x := (⟨z,hz⟩ : Z))).eventually eq] with w hw
    have h0 : h (F.curve (j w) (-w.val.2)) = 0 := by
      unfold j follow
      rw [A.undo]; exact w.property.1.2
    have e : -g (j w) = w.val.2 := neg_eq_iff_eq_neg.mpr (hw.mp h0).symm
    have e' : F.curve (j w) (-w.val.2) = w.val.1 := A.undo _ _
    rw [e,e']
    exact ⟨(A.regular _ _).1,(A.regular _ _).2,w.property,rfl⟩

omit hin in
lemma neighborhood (cb : ∀ p, ScalarAt S b p) (pos : 0 < η)
    {p : M} (hp : p ∈ base D h) {t : ℝ} (ht : t ∈ Icc 0 (b p)) :
    follow F '' strip (base D h) η b ∈ 𝓝[D] (F.curve p t) := by
  obtain ⟨g,eg,hg,eq⟩ := return_root E A hp t
  let x := F.curve p t
  let q : M → M := fun y => F.curve y (g y)
  have cg : Tendsto (fun y => (g y,y)) (𝓝 x) (𝓝 (-t,x)) := by
    have c := hg.cont.prodMk_nhds  (show Tendsto (fun y => y) (𝓝 x) (𝓝 x) from tendsto_id)
    rw [eg] at c
    exact c
  have cq : Tendsto q (𝓝 x) (𝓝 p) := by
    have c := (A.joint.continuousAt (x := (-t,x))).tendsto.comp cg
    rwa [show MaximalFlowData.flow F (-t,x) = p from A.undo p t] at c
  have cs : Tendsto (fun y => -g y) (𝓝 x) (𝓝 t) := by
    have c := hg.cont.neg.tendsto
    change Tendsto (fun y => -g y) (𝓝 x) (𝓝 (-g (F.curve p t))) at c
    rw [eg,neg_neg] at c
    exact c
  have upper : ∀ᶠ z in 𝓝 (t,p), z.2 ∈ base D h → F.curve z.2 z.1 ∈ D → z.1 ≤ b z.2 := by
    rcases ht.2.eq_or_lt with e|l
    · rw [e]
      exact upper_control E A hb cb hp
    · have c : ContinuousAt (fun z : ℝ × M => b z.2 - z.1) (t,p) :=
        ((cb p).cont.comp (f := Prod.snd) (x := (t,p)) continuousAt_snd).sub continuousAt_fst
      exact (c.eventually (lt_mem_nhds (sub_pos.mpr l))).mono fun z h _ _ => (sub_pos.mp h).le
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [cg.eventually eq,cq.eventually (E.collar _ hp),
    cs.eventually (lt_mem_nhds ((neg_lt_zero.mpr pos).trans_le ht.1)),
    (cs.prodMk_nhds cq).eventually upper] with y hy hc hl hu hd
  have h0 : h (q y) = 0 := hy.mpr rfl
  have baseq : q y ∈ base D h := ⟨hc h0.le,h0⟩
  have back : F.curve (q y) (-g y) = y := A.undo _ _
  exact ⟨(q y,-g y),⟨baseq,le_of_lt hl,hu baseq (back.symm ▸ hd)⟩,back⟩

lemma coordinates (cb : ∀ p, ScalarAt S b p) (pos : 0 < η) :
    Coordinates S D h F η b := by
  refine ⟨injective E A hb hin,?_,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (signs hb hin hz.1 hz.2).1
  · intro x hx
    obtain ⟨z,hz,e⟩ := (bijective E A hb).2.2 hx
    have lo := hz.2.1
    rw [neg_zero] at lo
    exact ⟨z,⟨hz.1,(neg_nonpos.mpr pos.le).trans lo,hz.2.2⟩,e⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := (bijective E A hb).2.2 hx
    have lo := hz.2.1
    rw [neg_zero] at lo
    exact neighborhood E A hb cb pos hz.1 ⟨lo,hz.2.2⟩
  · intro z hz
    have H := signs hb hin hz.1 hz.2
    exact ⟨(A.regular _ _).1,(A.regular _ _).2,H.2.1,H.2.2,inverse E A hb hin hz⟩

end Extended

theorem exit : exitType.{u} := by
  intro n M _ S B D h V E
  obtain ⟨X,F,A⟩ := extension E
  obtain ⟨L,b,cb,hb⟩ := Extended.smooth_times E A
  obtain ⟨η,hη,hin⟩ := Extended.uniform_inward E A
  obtain ⟨_,_,_,back⟩ := Extended.times E A
  refine ⟨X,F,η,b,L,A.agree,A.maximal,hη,
    Extended.coordinates E A hb hin cb hη,?_,back⟩
  intro p hp
  have H := hb p hp
  exact ⟨cb p,H.1,H.2.1,H.2.2.1,fun t ht _ => H.2.2.2.2 t ht⟩

end JointTopology.CollarExit
