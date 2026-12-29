import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.AnalyticPaths
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.ContinuousMap.Compact

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_NULLSTELLENSATZ
noncomputable section
open Filter Topology Metric Set
open scoped unitInterval
namespace FourVolumes.AN05
namespace AnalyticPaths
variable {n : ℕ} {a x y : Cn n} {U Z : Set (Cn n)}

def SmallConnected (Z : Set (Cn n)) : Prop :=
  ∀ x ∈ Z, ∀ W ∈ 𝓝 x, ∃ C ∈ 𝓝[Z] x, C ⊆ Z ∩ W ∧ IsConnected C

/-- An ambient path assembled from pieces in radius-r balls. Each piece has endpoints
in a connected part of Z in the same ball. This lets us refine each piece independently. -/
inductive Approx (Z : Set (Cn n)) (r : ℝ) :
    {x y : Cn n} → Path x y → Prop
  | piece {x y : Cn n} (p : Path x y) (c : Cn n) (C : Set (Cn n))
      (hc : IsConnected C) (hs : C ⊆ Z ∩ ball c r)
      (hx : x ∈ C) (hy : y ∈ C) (hp : ∀ t, p t ∈ ball c r) : Approx Z r p
  | join {x y z : Cn n} {p : Path x y} {q : Path y z} :
      Approx Z r p → Approx Z r q → Approx Z r (p.trans q)

lemma approx_in (h : SmallConnected Z) {C W : Set (Cn n)} (hc : IsConnected C)
    (hs : C ⊆ Z ∩ W) (hw : IsOpen W) {r : ℝ} (hr : 0 < r)
    (hx : x ∈ C) (hy : y ∈ C) :
    ∃ p : Path x y, Approx Z r p ∧ ∀ t, p t ∈ W := by
  apply hc.2.induction₂' (fun u v => ∃ p : Path u v, Approx Z r p ∧ ∀ t, p t ∈ W) _ _ hx hy
  · intro u hu
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hs hu).2)
    have hm := lt_min hr hδ
    obtain ⟨D,hD,hsub,hconn⟩ := h u (hs hu).1 _ (ball_mem_nhds u hm)
    have huD := mem_of_mem_nhdsWithin (hs hu).1 hD
    have aux : ∀ v ∈ D, ∀ w ∈ D, ∃ p : Path v w, Approx Z r p ∧ ∀ t, p t ∈ W := by
      intro v hv w hw'
      obtain ⟨p,hp⟩ := ((convex_ball u (min r δ)).isPathConnected
        ⟨v,(hsub hv).2⟩).joinedIn v (hsub hv).2 w (hsub hw').2
      exact ⟨p,.piece p u D hconn (hsub.trans (inter_subset_inter_right _
        (ball_subset_ball (min_le_left _ _)))) hv hw'
        (fun t => ball_subset_ball (min_le_left _ _) (hp t)),
        fun t => hd (ball_subset_ball (min_le_right _ _) (hp t))⟩
    filter_upwards [nhdsWithin_mono u (hs.trans inter_subset_left) hD] with v hv
    exact ⟨aux u huD v hv,aux v hv u huD⟩
  · rintro u v w _ _ _ ⟨p,hp,hpw⟩ ⟨q,hq,hqw⟩
    refine ⟨p.trans q,.join hp hq,fun t => ?_⟩
    rw [Path.trans_apply]
    split <;> [apply hpw; apply hqw]

lemma improve (h : SmallConnected Z) {r s : ℝ} (hs : 0 < s)
    {p : Path x y} (hp : Approx Z r p) :
    ∃ q : Path x y, Approx Z s q ∧ ∀ t, dist (p t) (q t) ≤ 2 * r := by
  induction hp with
  | piece p c C hc hsub hx hy hball =>
    obtain ⟨q,hq,hb⟩ := approx_in h hc hsub isOpen_ball hs hx hy
    refine ⟨q,hq,fun t => ?_⟩
    rw [two_mul]
    exact (dist_triangle_right _ _ c).trans (add_le_add (mem_ball.mp (hball t)).le (mem_ball.mp (hb t)).le)
  | join _ _ ih ij =>
    obtain ⟨p,hp,dp⟩ := ih
    obtain ⟨q,hq,dq⟩ := ij
    refine ⟨p.trans q,.join hp hq,fun t => ?_⟩
    rw [Path.trans_apply, Path.trans_apply]
    split <;> [apply dp; apply dq]

lemma near {r : ℝ} {p : Path x y} (hp : Approx Z r p) (t : I) :
    ∃ z ∈ Z, dist z (p t) ≤ 2 * r := by
  induction hp generalizing t with
  | piece p c C hc hsub hx hy hball =>
    refine ⟨_,(hsub hx).1,?_⟩
    rw [two_mul]
    exact (dist_triangle_right _ _ c).trans
      (add_le_add (mem_ball.mp (hsub hx).2).le (mem_ball.mp (hball t)).le)
  | join _ _ ih ij =>
    rw [Path.trans_apply]
    split <;> [apply ih; apply ij]

/-- Successive refinements converge uniformly, and their distances to Z tend to zero.
We apply this to a relatively open part with closure inside the desired neighborhood. -/
lemma joinedClosure (h : SmallConnected Z) {C : Set (Cn n)} (hc : IsConnected C)
    (hs : C ⊆ Z) (hx : x ∈ C) (hy : y ∈ C) : JoinedIn (closure Z) x y := by
  let r := fun k : ℕ => (1/2 : ℝ)^k
  have hr (k) : 0 < r k := by unfold r; positivity
  obtain ⟨p,hp,_⟩ := approx_in h hc (subset_inter hs (subset_univ _)) isOpen_univ (hr 0) hx hy
  let A := fun k => {q : Path x y // Approx Z (r k) q}
  have step (k) (q : A k) : ∃ w : A (k+1), ∀ t, dist (q.val t) (w.val t) ≤ 2 * r k := by
    obtain ⟨w,hw,hd⟩ := improve h (hr (k+1)) q.property
    exact ⟨⟨w,hw⟩,hd⟩
  let f : ∀ k, A k := Nat.rec (motive := A) ⟨p,hp⟩ fun k q => (step k q).choose
  let g := fun k => (f k).val.toContinuousMap
  have hg : CauchySeq g := by
    apply cauchySeq_of_le_geometric (1/2) 2 (by norm_num)
    intro k
    exact (ContinuousMap.dist_le (by positivity)).2 (step k (f k)).choose_spec
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hg
  have ht := (ContinuousMap.tendsto_iff_tendstoUniformly.mp hw).tendsto_at
  refine ⟨⟨w,?_,?_⟩,?_⟩
  · exact tendsto_nhds_unique (ht 0) (by change Tendsto (fun k => (f k).val 0) _ _; simp)
  · exact tendsto_nhds_unique (ht 1) (by change Tendsto (fun k => (f k).val 1) _ _; simp)
  intro t
  change w t ∈ closure Z
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlim : Tendsto (fun k => 2 * r k) atTop (𝓝 0) := by
    simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 2
  obtain ⟨k,hk,hl⟩ := ((Metric.tendsto_nhds.mp (ht t) _ (half_pos hε)).and
    (hlim.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨z,hz,hd⟩ := near (f k).property t
  refine ⟨z,hz,?_⟩
  rw [dist_comm]
  exact lt_of_le_of_lt (dist_triangle z (g k t) (w t))
    (by simpa using! add_lt_add (hd.trans_lt hl) hk)

lemma localJoined (h : SmallConnected Z) (ha : IsAnalyticSubset U Z)
    (hx : x ∈ Z) {W : Set (Cn n)} (hw : W ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝[Z] x, JoinedIn (Z ∩ W) x y := by
  obtain ⟨V,ho,hv,_,k,f,hf,he⟩ := ha.2.2 x (ha.2.1 hx)
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem (ho.mem_nhds hv) hw)
  let B := Z ∩ ball x r
  have hb : SmallConnected B := by
    intro z hz D hd
    obtain ⟨C,hc,hsub,hcon⟩ := h z hz.1 _ (inter_mem (isOpen_ball.mem_nhds hz.2) hd)
    exact ⟨C,nhdsWithin_mono z inter_subset_left hc,fun w hw' =>
      ⟨⟨(hsub hw').1,(hsub hw').2.1⟩,(hsub hw').2.2⟩,hcon⟩
  have hcl : closure B ⊆ Z ∩ W := by
    intro z hz
    have hz' := hs (closure_minimal (inter_subset_right.trans ball_subset_closedBall)
      isClosed_closedBall hz)
    refine ⟨(he z hz'.1).2 fun i => ?_,hz'.2⟩
    by_contra hn
    have hc := ((holomorphicIff ho).mp (hf i)).continuousOn.continuousAt (ho.mem_nhds hz'.1)
    obtain ⟨w,hw',hwB⟩ := mem_closure_iff_nhds.mp hz _ (hc.eventually (eventually_ne_nhds hn))
    exact hw' ((he w (hs (ball_subset_closedBall hwB.2)).1).1 hwB.1 i)
  obtain ⟨C,hc,hsub,hcon⟩ := h x hx _ (ball_mem_nhds x hr)
  filter_upwards [hc] with y hy
  exact (joinedClosure hb hcon hsub (mem_of_mem_nhdsWithin hx hc) hy).mono hcl

lemma paths (h : SmallConnected Z) (ha : IsAnalyticSubset U Z)
    (hc : IsConnected Z) : IsPathConnected Z := by
  obtain ⟨z,hz⟩ := hc.1
  refine ⟨z,hz,fun y hy => hc.2.induction₂ (JoinedIn Z) ?_ (fun _ _ _ _ _ _ => JoinedIn.trans)
    (fun _ _ _ _ => JoinedIn.symm) hz hy⟩
  intro u hu
  simpa using localJoined h ha hu (W := univ) univ_mem

lemma center (S : AnalyticSetGerm a) (hi : IrreducibleGerm S)
    (hu : a ∈ U) (ha : IsAnalyticSubset U Z) (he : RepresentsGerm S Z) : a ∈ Z := by
  obtain ⟨V,ho,hv,_,k,f,hf,hz⟩ := ha.2.2 a hu
  apply (hz a hv).2
  intro i
  by_contra hn
  have hc := ((holomorphicIff ho).mp (hf i)).continuousOn.continuousAt (ho.mem_nhds hv)
  apply hi.1
  rw [← show _ = S.val from he]
  apply Germ.coe_eq.mpr
  filter_upwards [ho.mem_nhds hv, hc.eventually (eventually_ne_nhds hn)] with w hw hw'
  exact propext ⟨fun h => (hw' ((hz w hw).mp h i)).elim,False.elim⟩

lemma connectedRep (reg : Expected.connectedRegularRepresentatives)
    (S : OriginGerm n) (hi : IrreducibleGerm S) {W : Set (Cn n)} (hw : W ∈ 𝓝 0) :
    ∃ U Z : Set (Cn n), (0 : Cn n) ∈ U ∧ U ⊆ W ∧ IsAnalyticSubset U Z ∧
      RepresentsGerm S Z ∧ (0 : Cn n) ∈ Z ∧ IsConnected Z := by
  obtain ⟨d,_,_,h⟩ := reg S hi
  obtain ⟨U,Z,hu,hs,ha,he,hc,hd,_⟩ := h W hw
  exact ⟨U,Z,hu,hs,ha,he,center S hi hu ha he,hc.subset_closure
    (fun _ ⟨_,hk⟩ => hk.1) (hd.trans (closure_mono fun _ hx => ⟨d,hx⟩))⟩

open private eqOnBall from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity

/-- Extend a germ equation across the representative. On the regular locus local
vanishing is locally constant by the identity theorem in a coordinate ball. -/
lemma propagate {V : Set (Cn n)} {f : Cn n → ℂ} (ho : IsOpen V)
    (hf : DifferentiableOn ℂ f V) (hs : Z ⊆ V)
    (hc : IsConnected {x | ∃ k, ReducedRegularAt Z x k})
    (hd : Z ⊆ closure {x | ∃ k, ReducedRegularAt Z x k})
    (ha : a ∈ Z) (he : ∀ᶠ z in 𝓝 a, z ∈ Z → f z = 0) :
    ∀ z ∈ Z, f z = 0 := by
  let P := fun x => ∀ᶠ z in 𝓝 x, z ∈ Z → f z = 0
  let R := {x | ∃ k, ReducedRegularAt Z x k}
  have localP (x) (hx : x ∈ R) : ∀ᶠ y in 𝓝[R] x, P x ↔ P y := by
    obtain ⟨k,hxz,D,B,p,q,hxD,hp,hq,hpB,hqD,hl,hr⟩ := hx
    have dp := (holomorphicMapIff hp.1).mp hp
    have dq := (holomorphicMapIff hq.1).mp hq
    obtain ⟨r,hpos,hsub⟩ := Metric.mem_nhds_iff.mp (hq.1.mem_nhds (hpB ⟨hxD,hxz⟩))
    have dp' := dp.continuousOn.continuousAt (hp.1.mem_nhds hxD)
    have van (y) (hy : y ∈ D ∩ Z) (hyb : p y ∈ ball (p x) r) (h : P y) :
        EqOn (f ∘ q) (fun _ => 0) (ball (p x) r) := by
      apply eqOnBall ((hf.comp dq (fun z hz => hs (hqD hz).2)).mono hsub)
        (differentiableOn_const _) hyb
      have hq' := dq.continuousOn.continuousAt (hq.1.mem_nhds (hpB hy))
      have tq : Tendsto q (𝓝 (p y)) (𝓝 y) := by
        unfold ContinuousAt at hq'
        rwa [hl hy] at hq'
      filter_upwards [tq.eventually h,hq.1.mem_nhds (hpB hy)] with w hw hw'
      exact hw (hqD hw').2
    have back (y) (hy : y ∈ D) (hyb : p y ∈ ball (p x) r)
        (h : EqOn (f ∘ q) (fun _ => 0) (ball (p x) r)) : P y := by
      have cp := dp.continuousOn.continuousAt (hp.1.mem_nhds hy)
      filter_upwards [hp.1.mem_nhds hy,cp.preimage_mem_nhds (isOpen_ball.mem_nhds hyb)]
        with z hz hz' using fun hzZ => by
          simpa only [Function.comp_apply,hl ⟨hz,hzZ⟩] using h (show p z ∈ _ from hz')
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hp.1.mem_nhds hxD),
      mem_nhdsWithin_of_mem_nhds (dp'.preimage_mem_nhds (ball_mem_nhds _ hpos))] with y hy hyD hyb
    obtain ⟨_,hy'⟩ := hy
    exact ⟨fun h => back y hyD hyb (van x ⟨hxD,hxz⟩ (mem_ball_self hpos) h),
      fun h => back x hxD (mem_ball_self hpos) (van y ⟨hyD,hy'.1⟩ hyb h)⟩
  obtain ⟨b,hb,hbr⟩ := mem_closure_iff_nhds.mp (hd ha) _ he.eventually_nhds
  have allR (z) (hz : z ∈ R) : P z :=
    (hc.2.induction₂ (fun u v => P u ↔ P v) localP (fun _ _ _ _ _ _ => Iff.trans)
      (fun _ _ _ _ => Iff.symm) hbr hz).mp hb
  intro z hz
  by_contra hn
  have cp := hf.continuousOn.continuousAt (ho.mem_nhds (hs hz))
  obtain ⟨w,hw,hwr⟩ := mem_closure_iff_nhds.mp (hd hz) _ (cp.eventually (eventually_ne_nhds hn))
  exact hw ((allR w hwr).self_of_nhds (by obtain ⟨_,h⟩ := hwr; exact h.1))

abbrev atZero (A : Set (Cn n)) : Germ (𝓝 (0 : Cn n)) Prop := (fun x => x ∈ A)

/-- Induct on subgerms of the fixed analytic set Z. Keep the same target Z ∩ W
throughout, so the two connected witnesses can be united at the center. -/
lemma connectedAtZero (reg : Expected.connectedRegularRepresentatives) (dcc : Expected.germDCC)
    (ha : IsAnalyticSubset U Z) (hz : (0 : Cn n) ∈ Z)
    (W : Set (Cn n)) (hw : W ∈ 𝓝 0) (S : OriginGerm n) (hs : S.val ≤ atZero Z) :
    ∃ C : Set (Cn n), (0 : Cn n) ∈ C ∧ IsConnected C ∧ C ⊆ Z ∩ W ∧ S.val ≤ atZero C := by
  induction S using (dcc n).induction with
  | h S ih =>
    by_cases h0 : S.val = Germ.const False
    · refine ⟨{0},rfl,isConnected_singleton,singleton_subset_iff.mpr ⟨hz,mem_of_mem_nhds hw⟩,?_⟩
      rw [h0]
      exact Germ.coe_le.mpr (Eventually.of_forall fun _ h => False.elim h)
    by_cases hi : IrreducibleGerm S
    · obtain ⟨V,ho,hv,_,k,f,hf,he⟩ := ha.2.2 0 (ha.2.1 hz)
      obtain ⟨d,_,_,h⟩ := reg S hi
      obtain ⟨D,C,hu,hsub,hA,e,hc,hd,_⟩ := h _ (inter_mem (ho.mem_nhds hv) hw)
      have hC := center S hi hu hA e
      have dense := hd.trans (closure_mono (t := {x | ∃ k, ReducedRegularAt C x k})
        fun _ hx => ⟨d,hx⟩)
      change atZero C = S.val at e
      have ev : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ C → z ∈ Z := Germ.coe_le.mp (e.le.trans hs)
      have sub := hA.2.1.trans hsub
      refine ⟨C,hC,hc.subset_closure (fun _ ⟨_,hk⟩ => hk.1) dense,?_,e.ge⟩
      intro z hz'
      refine ⟨(he z (sub hz').1).2 fun i => ?_,(sub hz').2⟩
      exact propagate ho ((holomorphicIff ho).mp (hf i)) (sub.trans inter_subset_left)
        hc dense hC (ev.mono fun w h' hw' => (he w (sub hw').1).1 (h' hw') i) z hz'
    unfold IrreducibleGerm at hi
    push Not at hi
    obtain ⟨T,R,ht,hr,e⟩ := hi h0
    obtain ⟨C,hc,cc,sc,ec⟩ := ih T ht (le_trans (show T.val ≤ S.val from ht.le) hs)
    obtain ⟨D,hd,cd,sd,ed⟩ := ih R hr (le_trans (show R.val ≤ S.val from hr.le) hs)
    refine ⟨C ∪ D,Or.inl hc,cc.union ⟨0,hc,hd⟩ cd,union_subset sc sd,?_⟩
    obtain ⟨_,A,_,_,ea⟩ := T.property
    obtain ⟨_,B,_,_,eb⟩ := R.property
    rw [← e,← ea,← eb,Germ.map₂_coe]
    rw [← ea] at ec
    rw [← eb] at ed
    apply Germ.coe_le.mpr
    filter_upwards [Germ.coe_le.mp ec,Germ.coe_le.mp ed] with z h₁ h₂
    exact fun h => Or.imp h₁ h₂ h

variable {b : Cn n}

def shift (a b z : Cn n) := z - a + b

@[simp] lemma shift_self (a b : Cn n) : shift a b a = b := by simp [shift]
@[simp] lemma shift_inv (a b z : Cn n) : shift b a (shift a b z) = z := by simp [shift]

lemma diffShift (a b : Cn n) : Differentiable ℂ (shift a b) :=
  (differentiable_id.sub (differentiable_const a)).add (differentiable_const b)

lemma tendShift (a b : Cn n) : Tendsto (shift a b) (𝓝 a) (𝓝 b) := by
  simpa only [shift_self] using ((diffShift a b).continuous.tendsto a)

lemma analyticShift (a b : Cn n) (ha : IsAnalyticSubset U Z) :
    IsAnalyticSubset (shift a b ⁻¹' U) (shift a b ⁻¹' Z) := by
  have hd := diffShift a b
  refine ⟨ha.1.preimage hd.continuous,preimage_mono ha.2.1,?_⟩
  intro z hz
  obtain ⟨V,ho,hv,hs,k,f,hf,he⟩ := ha.2.2 _ hz
  refine ⟨_,ho.preimage hd.continuous,hv,preimage_mono hs,k,fun i => f i ∘ shift a b,
    fun i => ?_,fun w hw => he _ hw⟩
  exact (holomorphicIff (ho.preimage hd.continuous)).2
    (((holomorphicIff ho).1 (hf i)).comp hd.differentiableOn (mapsTo_preimage _ _))

def pull (a : Cn n) (S : AnalyticSetGerm b) : AnalyticSetGerm a :=
  ⟨S.val.compTendsto _ (tendShift a b),by
    obtain ⟨V,T,hv,ha,e⟩ := S.property
    refine ⟨_,_,?_,analyticShift a b ha,?_⟩
    · simpa using hv
    · rw [← e]; rfl⟩

lemma pull_rep (S : AnalyticSetGerm b) (h : RepresentsGerm S Z) :
    RepresentsGerm (pull a S) (shift a b ⁻¹' Z) := by
  unfold RepresentsGerm pull
  dsimp only
  rw [← show _ = S.val from h]
  rfl

@[simp] lemma pull_inv (S : AnalyticSetGerm a) : pull a (pull b S) = S := by
  apply Subtype.ext
  obtain ⟨V,T,_,_,e⟩ := S.property
  unfold pull
  dsimp only
  rw [← e,Germ.coe_compTendsto,Germ.coe_compTendsto]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun z => by simp)

lemma pull_le {S T : AnalyticSetGerm b} (h : S ≤ T) : pull a S ≤ pull a T := by
  obtain ⟨_,A,_,_,e⟩ := S.property
  obtain ⟨_,B,_,_,d⟩ := T.property
  change S.val ≤ T.val at h
  change (pull a S).val ≤ (pull a T).val
  rw [← show _ = (pull a S).val from pull_rep S e,← show _ = (pull a T).val from pull_rep T d]
  rw [← e,← d] at h
  exact Germ.coe_le.mpr ((tendShift a b).eventually (Germ.coe_le.mp h))

lemma pull_lt {S T : AnalyticSetGerm b} (h : S < T) : pull a S < pull a T := by
  refine lt_of_le_not_ge (pull_le h.le) fun e => h.not_ge ?_
  simpa using pull_le (a := b) e

lemma pull_irred (S : AnalyticSetGerm a) (h : IrreducibleGerm S) :
    IrreducibleGerm (pull b S) := by
  constructor
  · intro e
    apply h.1
    calc
      S.val = (pull a (pull b S)).val := by rw [pull_inv]
      _ = Germ.const False := by
        change (pull b S).val.compTendsto _ (tendShift a b) = _
        rw [e]; rfl
  intro T R ht hr e
  have ht' : pull a T < S := by simpa using pull_lt (a := a) ht
  have hr' : pull a R < S := by simpa using pull_lt (a := a) hr
  apply h.2 _ _ ht' hr'
  calc
    _ = (Germ.map₂ Or T.val R.val).compTendsto _ (tendShift a b) := by
      obtain ⟨_,_,_,_,et⟩ := T.property
      obtain ⟨_,_,_,_,er⟩ := R.property
      unfold pull
      dsimp only
      rw [← et,← er]
      rfl
    _ = S.val := by
      rw [e]
      exact congrArg Subtype.val (pull_inv (b := b) S)

lemma small (reg : Expected.connectedRegularRepresentatives) (dcc : Expected.germDCC)
    (ha : IsAnalyticSubset U Z) : SmallConnected Z := by
  intro x hx W hw
  let S : OriginGerm n := ⟨atZero (shift 0 x ⁻¹' Z),_,_,by simpa using ha.2.1 hx,
    analyticShift 0 x ha,rfl⟩
  obtain ⟨C,_,hc,hs,he⟩ := connectedAtZero reg dcc (analyticShift 0 x ha)
    (by simpa using hx) _ ((tendShift 0 x) hw) S le_rfl
  have ev : ∀ᶠ z in 𝓝 (0 : Cn n), shift 0 x z ∈ Z → z ∈ C := Germ.coe_le.mp he
  refine ⟨shift 0 x '' C,?_,image_subset_iff.mpr hs,
    hc.image _ (diffShift 0 x).continuous.continuousOn⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((tendShift x 0).eventually ev),
    self_mem_nhdsWithin] with y hy hyZ
  exact ⟨shift x 0 y,hy (by simpa using hyZ),shift_inv _ _ _⟩

lemma shift_image (a b : Cn n) (T : Set (Cn n)) :
    shift a b '' T = shift b a ⁻¹' T := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    simpa using hw
  · exact fun h => ⟨_,h,shift_inv _ _ _⟩

end AnalyticPaths
open AnalyticPaths

theorem branchPathRepresentatives_conditional
    (reg : Expected.connectedRegularRepresentatives) (dcc : Expected.germDCC) :
    Expected.branchPathRepresentatives := by
  intro n a S hi N hn
  obtain ⟨U,Z,hu,hs,ha,he,hz,hc⟩ := connectedRep reg (pull 0 S) (pull_irred S hi)
    ((tendShift 0 a) hn)
  refine ⟨_,_,?_,?_,analyticShift a 0 ha,?_,?_,?_⟩
  · simpa using hu
  · intro z h
    have hh : shift 0 a (shift a 0 z) ∈ N := hs h
    simpa using hh
  · simpa only [pull_inv] using pull_rep (a := a) (pull 0 S) he
  · simpa using hz
  · rw [← shift_image]
    exact (paths (small reg dcc ha) ha hc).image (diffShift 0 a).continuous

universe u
theorem complexSpaceLocallyPathConnected_conditional
    (reg : Expected.connectedRegularRepresentatives) (dcc : Expected.germDCC) :
    Expected.complexSpaceLocallyPathConnected.{u} := by
  intro X A
  constructor
  intro x
  apply Filter.hasBasis_self.mpr
  intro N hn
  obtain ⟨n,e,hx⟩ := A.cover x
  let y : e.domain := ⟨x,hx⟩
  have ha : IsAnalyticSubset (e.ambient : Set (Cn n)) (range e.coord) := by
    refine ⟨e.ambient.isOpen,range_subset_iff.mpr e.inside,?_⟩
    intro z hz
    refine ⟨_,e.ambient.isOpen,hz,Subset.rfl,e.count,e.eqn,e.holo,fun w hw => ?_⟩
    rw [e.image]
    exact ⟨fun h => h.2,fun h => ⟨hw,h⟩⟩
  have he := e.embedding.isInducing
  have hy : Subtype.val ⁻¹' N ∈ 𝓝 y := continuous_subtype_val.continuousAt hn
  rw [he.nhds_eq_comap] at hy
  obtain ⟨W,hw,hs⟩ := Filter.mem_comap.mp hy
  let C := pathComponentIn (range e.coord ∩ W) (e.coord y)
  have hc : C ∈ 𝓝[range e.coord] (e.coord y) :=
    localJoined (small reg dcc ha) ha (mem_range_self y) hw
  have hsub : C ⊆ range e.coord ∩ W := pathComponentIn_subset
  have hp : IsPathConnected C := isPathConnected_pathComponentIn
    ⟨mem_range_self y,mem_of_mem_nhds hw⟩
  refine ⟨Subtype.val '' (e.coord ⁻¹' C),?_,?_,?_⟩
  · rw [← he.map_nhds_eq] at hc
    change Subtype.val '' (e.coord ⁻¹' C) ∈ 𝓝 (y.val)
    rw [← e.domain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq y]
    exact Filter.mem_map.mpr (mem_of_superset (Filter.mem_map.mp hc) (subset_preimage_image _ _))
  · refine IsPathConnected.image ?_ continuous_subtype_val
    rw [he.isPathConnected_iff,image_preimage_eq_of_subset (hsub.trans inter_subset_left)]
    exact hp
  · exact image_subset_iff.mpr (fun z hz => hs (hsub hz).2)

end FourVolumes.AN05

universe v8_closure_29d4244f011f519d_u0
theorem _root_.«FourVolumes».«AN05».«branchPathRepresentatives» : _root_.«FourVolumes».«AN05».«Expected».«branchPathRepresentatives» :=
  @_root_.«FourVolumes».«AN05».«branchPathRepresentatives_conditional» (@_root_.«FourVolumes».«AN05».«connectedRegularRepresentatives») (@_root_.«FourVolumes».«AN05».«germDCC»)
theorem _root_.«FourVolumes».«AN05».«complexSpaceLocallyPathConnected» : _root_.«FourVolumes».«AN05».«Expected».«complexSpaceLocallyPathConnected».{v8_closure_29d4244f011f519d_u0} :=
  @_root_.«FourVolumes».«AN05».«complexSpaceLocallyPathConnected_conditional».{v8_closure_29d4244f011f519d_u0} (@_root_.«FourVolumes».«AN05».«connectedRegularRepresentatives») (@_root_.«FourVolumes».«AN05».«germDCC»)
