import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtHits
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Flowbox
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.FlowPeriods
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtComplete
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch03.PathOperations
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace YeChenII

open RtFlowDataSpec RtHitsSpec

abbrev flowCap := @RtHitsSpec.flowCap
abbrev firstCapHeights := @RtHitsSpec.firstCapHeights
abbrev FirstReturnBeforeCaps := @RtHitsSpec.FirstReturnBeforeCaps

/-- The gaps between consecutive candidates have length M/4. -/
private def candidateLeft (M : ℝ) (j : Fin 3) : ℝ :=
  ((j.val : ℝ) * 7 - 8) * M / 20

private def candidateRight (M : ℝ) (j : Fin 3) : ℝ :=
  candidateLeft M j + M / 10

private theorem candidate_margin (M : ℝ) (hM : 0 < M) (j : Fin 3) :
    RtFlowDataSpec.FlowReturnInterval M (candidateLeft M j) (candidateRight M j) := by
  fin_cases j <;> unfold RtFlowDataSpec.FlowReturnInterval candidateRight candidateLeft <;>
    (refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith)

private def capLabel (D : RtFlowDataSpec.FlowDomain) (c : D.capIndices) : Bool :=
  match c.val with
  | some .upper => true
  | _ => false

private theorem capLabel_injective (D : RtFlowDataSpec.FlowDomain) : Function.Injective (capLabel D) := by
  cases D with
  | disk W Δ =>
    intro c d _
    apply Subtype.ext
    have hc : c.val = none := by simpa [RtFlowDataSpec.FlowDomain.capIndices] using c.property
    have hd : d.val = none := by simpa [RtFlowDataSpec.FlowDomain.capIndices] using d.property
    exact hc.trans hd.symm
  | cylinder C =>
    rintro ⟨c, hc⟩ ⟨d, hd⟩ h
    obtain ⟨s, _, rfl⟩ := hc
    obtain ⟨u, _, rfl⟩ := hd
    cases s <;> cases u <;> simp_all [capLabel]

private theorem some_candidate_capFree
    (D : RtFlowDataSpec.FlowDomain) (η M : ℝ) (Φ₀ : ℂ → ℂ) (F : Specs.YeChenII.FlowExist.Field)
    (hM : 0 < M) (hE : 2 * RtFlowDataSpec.flowBoundaryLength D η < M / 4)
    (hdiam : ∀ c : D.capIndices,
      diam (firstCapHeights D M Φ₀ F c) ≤ 2 * RtFlowDataSpec.flowBoundaryLength D η) :
    ∃ j : Fin 3, ∀ c : D.capIndices,
      Disjoint (Icc (candidateLeft M j) (candidateRight M j)) (firstCapHeights D M Φ₀ F c) := by
  classical
  by_contra! h
  have hh (j : Fin 3) : ∃ c : D.capIndices, ∃ x : ℝ,
      x ∈ Icc (candidateLeft M j) (candidateRight M j) ∧
      x ∈ firstCapHeights D M Φ₀ F c := by
    obtain ⟨c, hc⟩ := h j
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hc
    exact ⟨c, x, hx, hx'⟩
  choose c x hx using hh
  have hsep (i j : Fin 3) (hij : i < j) : M / 4 ≤ x j - x i := by
    have hcij : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hm := mul_le_mul_of_nonneg_right hcij hM.le
    have hi := (hx i).1.2
    have hj := (hx j).1.1
    unfold candidateRight candidateLeft at hi hj
    linarith
  have hne (i j : Fin 3) (hij : i < j) : c i ≠ c j := by
    intro hc
    have hb : Bornology.IsBounded (firstCapHeights D M Φ₀ F (c i)) :=
      (isCompact_Icc (a := -M / 2) (b := M / 2)).isBounded.subset
        (fun _ hv => hv.1)
    have hj : x j ∈ firstCapHeights D M Φ₀ F (c i) := hc ▸ (hx j).2
    have hdist := (dist_le_diam_of_mem hb hj (hx i).2).trans (hdiam (c i))
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hsep i j hij])] at hdist
    linarith [hsep i j hij]
  have hinj : Function.Injective (capLabel D ∘ c) := by
    intro i j he
    have h := capLabel_injective D he
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hne i j hlt h).elim
    · exact heq
    · exact (hne j i hgt h.symm).elim
  have hcard := Fintype.card_le_of_injective _ hinj
  norm_num at hcard

theorem exists_capFreeInterval : RtHitsSpec.exists_capFreeInterval_type := by
  intro D η M Φ₀ F hM hE hdiam
  obtain ⟨j, hj⟩ := some_candidate_capFree D η M Φ₀ F hM hE hdiam
  exact ⟨_, _, candidate_margin M hM j, hj⟩

theorem select_capFreeInterval : RtHitsSpec.select_capFreeInterval_type := by
  intro ι l hl D η M Φ₀ F hM hE hdiam
  have he : ∀ᶠ i in l, 2 * RtFlowDataSpec.flowBoundaryLength (D i) (η i) < M / 4 := by
    have hsmall := hE.eventually_lt_const (show 0 < M / 8 by positivity)
    filter_upwards [hsmall] with i hi
    linarith
  have hall : ∀ᶠ i in l, ∃ j : Fin 3, ∀ c : (D i).capIndices,
      Disjoint (Icc (candidateLeft M j) (candidateRight M j))
        (firstCapHeights (D i) M (Φ₀ i) (F i) c) := by
    filter_upwards [he, hdiam] with i hei hdi
    exact some_candidate_capFree (D i) (η i) M (Φ₀ i) (F i) hM hei hdi
  have hfreq := hall.frequently
  rw [Filter.frequently_exists] at hfreq
  obtain ⟨j, hj⟩ := hfreq
  exact ⟨_, _, candidate_margin M hM j, hj⟩

open Specs.YeChenII.FlowExist FlowboxSpec FlowPeriodsSpec FormSpec RtCompleteSpec
open D12Complex

private abbrev transversalPoint (D : RtFlowDataSpec.FlowDomain) (Φ₀ : ℂ → ℂ) (v : ℝ) :=
  D.project (RtFlowDataSpec.flowTransversal Φ₀ v)

private theorem transversal_data {D : RtFlowDataSpec.FlowDomain} {η M : ℝ} {σ : ℂ} {p inverse : ℂ → ℂ}
    {U : Set ℂ} (hbox : RtFlowDataSpec.FlowInitialSquare D η M σ p U inverse)
    (hinit : InitialTrajectories D η M (RtFlowDataSpec.flowInitialChart σ inverse)) :
    let S := transversalPoint D (RtFlowDataSpec.flowInitialChart σ inverse)
    InjOn S (RtFlowDataSpec.flowTransversalHeights M) ∧
    ∀ v ∈ RtFlowDataSpec.flowTransversalHeights M,
      S v ∈ D.omega \ D.caps ∧ HasDerivAt S (Complex.I * RtFlowDataSpec.flowCoordinateField D η (S v)) v := by
  let Φ := RtFlowDataSpec.flowInitialChart σ inverse
  have hM := hbox.1
  rcases hbox with ⟨_, _, _, _, _, _, _, hU, _, _, _, _, hinj, hd⟩
  have hmem (v : ℝ) (hv : v ∈ RtFlowDataSpec.flowTransversalHeights M) : RtFlowDataSpec.flowPoint 0 v ∈ U := by
    apply hU
    refine ⟨by simpa [RtFlowDataSpec.flowPoint] using hM.le, ?_⟩
    simp only [RtFlowDataSpec.flowPoint, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero]
    exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
  refine ⟨?_, ?_⟩
  · intro v hv w hw he
    have hh := congrArg Complex.im (hinj (hmem v hv) (hmem w hw) he)
    simpa [RtFlowDataSpec.flowPoint, Complex.mul_im] using hh
  · intro v hv
    have hc := (hinit v hv).2.1 0 ⟨by linarith, hM⟩
    have hp : DifferentiableAt ℂ D.project (Φ (RtFlowDataSpec.flowPoint 0 v)) := by
      cases D <;> unfold RtFlowDataSpec.FlowDomain.project <;> fun_prop
    have hdp := hp.hasDerivAt.comp _ (hd _ (hmem v hv)).1
    have ht : HasDerivAt (fun t : ℝ => RtFlowDataSpec.flowPoint t v) (1 : ℂ) 0 := by
      simpa [RtFlowDataSpec.flowPoint] using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).add_const
        ((v : ℂ) * Complex.I)
    have htime := hdp.scomp 0 ht
    rw [one_smul] at htime
    have he := htime.unique hc.2.2
    have hi : HasDerivAt (fun s : ℝ => RtFlowDataSpec.flowPoint 0 s) Complex.I v := by
      simpa [RtFlowDataSpec.flowPoint, smul_eq_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := v)).mul_const Complex.I
    refine ⟨⟨hc.1, hc.2.1⟩, ?_⟩
    have hvertical := hdp.scomp v hi
    change _ = RtFlowDataSpec.flowCoordinateField D η (transversalPoint D Φ v) at he
    rw [← he, ← smul_eq_mul]
    exact hvertical

/-- A coincidence can be translated backward by either elapsed time. -/
private theorem complete_cancel {F : Field} {S : Set ℂ} {X : ℂ → ℂ}
    (hF : CompleteExtension S X F) {x y : ℂ} {s t : ℝ}
    (he : flow F s x = flow F t y) : flow F (s - t) x = y := by
  have hC : C1 F := (hF.2.1.of_le (by simp)).contDiffOn
  have hall := hF.2.2.2.2.1
  have law (a b : ℝ) (z : ℂ) :
      flow F b (flow F a z) = flow F (a + b) z :=
    (FlowExist.flowLaw F hC z (by simp [hF.1]) a (by simp [hall])).2 b |>.2
      (by simp [hall])
  have hz := (FlowExist.maximalTrajectory F hC y (by simp [hF.1])).2.2.1
  have hh := congrArg (flow F (-t)) he
  change flow F 0 y = y at hz
  rwa [law, law, add_neg_cancel, hz, ← sub_eq_add_neg] at hh

private theorem no_early_repeat {F : Field} {S B : Set ℂ} {X : ℂ → ℂ} {x : ℂ}
    {T : ℝ} (hF : CompleteExtension S X F) (hx : x ∈ B)
    (havoid : ∀ t ∈ Ioo 0 T, flow F t x ∉ B)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hlt : s < t)
    (he : flow F s x = flow F t x) : s = 0 ∧ t = T := by
  have hh := complete_cancel hF he.symm
  by_contra! hf
  have hst : t - s < T := by
    by_cases hs0 : s = 0
    · linarith [lt_of_le_of_ne ht.2 (hf hs0), hs.1]
    · linarith [lt_of_le_of_ne hs.1 (Ne.symm hs0), ht.2]
  exact havoid (t - s) ⟨sub_pos.mpr hlt, hst⟩ (hh.symm ▸ hx)

private theorem distinct_cap_trajectories {F : Field} {S B : Set ℂ} {X : ℂ → ℂ}
    {x y : ℂ} {T U : ℝ} (hF : CompleteExtension S X F) (hxy : x ≠ y)
    (hx : x ∈ B) (hy : y ∈ B)
    (ha : ∀ t ∈ Ioc 0 T, flow F t x ∉ B)
    (hb : ∀ t ∈ Ioc 0 U, flow F t y ∉ B) :
    Disjoint ((fun t => flow F t x) '' Icc 0 T) ((fun t => flow F t y) '' Icc 0 U) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
  rcases lt_trichotomy s t with hst | heq | hts
  · have h := complete_cancel hF he
    exact hb (t - s) ⟨sub_pos.mpr hst, by linarith [hs.1, ht.2]⟩ (h.symm ▸ hx)
  · have h := complete_cancel hF he
    have h0 : flow F 0 y = y := (FlowExist.maximalTrajectory F
      (hF.2.1.of_le (by simp)).contDiffOn y (by simp [hF.1])).2.2.1
    rw [heq, sub_self, h0] at h
    exact hxy h.symm
  · have h := complete_cancel hF he.symm
    exact ha (s - t) ⟨sub_pos.mpr hts, by linarith [hs.2, ht.1]⟩ (h.symm ▸ hy)

open private glue_piecewise from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch03.PathOperations

private def PathSimple (p : PiecewiseC1Path) : Prop :=
  InjOn p (Icc p.path.a p.path.b)

private def PathSimpleClosed (p : PiecewiseC1Path) : Prop :=
  ∀ s ∈ Icc p.path.a p.path.b, ∀ t ∈ Icc p.path.a p.path.b,
    s < t → p s = p t → s = p.path.a ∧ t = p.path.b

private theorem path_jordan {p : PiecewiseC1Path} (h : p.path.a < p.path.b)
    (hclosed : p.IsClosed) (hsimple : PathSimpleClosed p) :
    SimpleIndexSpec.IsJordanLoop (WindingSpec.contourLoop p hclosed) := by
  intro s t he
  let r (x : Set.Icc (0 : ℝ) 1) := p.path.a + (p.path.b - p.path.a) * (x : ℝ)
  have hr (x : Set.Icc (0 : ℝ) 1) : r x ∈ Icc p.path.a p.path.b := by
    constructor
    · have := mul_nonneg (sub_nonneg.mpr h.le) x.property.1
      linarith [show r x = _ from rfl]
    · have := mul_le_mul_of_nonneg_left x.property.2 (sub_nonneg.mpr h.le)
      linarith [show r x = _ from rfl]
  have hrlt {x y : Set.Icc (0 : ℝ) 1} (hxy : x < y) : r x < r y :=
    by
      change (x : ℝ) < (y : ℝ) at hxy
      dsimp [r]
      linarith [mul_lt_mul_of_pos_left hxy (sub_pos.mpr h)]
  have hbound {x y : Set.Icc (0 : ℝ) 1} (hlt : x < y) (hh : p (r x) = p (r y)) :
      x = 0 ∧ y = 1 := by
    obtain ⟨hx, hy⟩ := hsimple _ (hr _) _ (hr _) (hrlt hlt) hh
    constructor <;> apply Subtype.ext
    · change (x : ℝ) = 0
      exact (mul_eq_zero.mp (by linarith [show r x = _ from rfl] :
        (p.path.b - p.path.a) * (x : ℝ) = 0)).resolve_left (sub_ne_zero.mpr h.ne')
    · change (y : ℝ) = 1
      have hh' : (p.path.b - p.path.a) * ((y : ℝ) - 1) = 0 := by
        rw [mul_sub, mul_one]
        linarith [show r y = _ from rfl]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left (sub_ne_zero.mpr h.ne'))
  change p (r s) = p (r t) at he
  rcases lt_trichotomy s t with hst | heq | hts
  · exact Or.inr (Or.inl (hbound hst he))
  · exact Or.inl heq
  · obtain ⟨ht, hs⟩ := hbound hts he.symm
    exact Or.inr (Or.inr ⟨hs, ht⟩)

private theorem join_paths (p q : PiecewiseC1Path) (f : ℂ → ℂ)
    (hjoin : p.path.b = q.path.a) (hval : p.path.target = q.path.source)
    (hp : ContinuousOn f p.trace) (hq : ContinuousOn f q.trace) :
    ∃ r : PiecewiseC1Path, r.path.a = p.path.a ∧ r.path.b = q.path.b ∧
      EqOn r p (Icc p.path.a p.path.b) ∧ EqOn r q (Icc q.path.a q.path.b) ∧
      r.trace = p.trace ∪ q.trace ∧ r.integral f = p.integral f + q.integral f := by
  obtain ⟨r, ha, hb, h₁, h₂⟩ := glue_piecewise p q hjoin hval
  have hle : p.path.b ≤ q.path.b := hjoin.trans_le q.path.ordered
  have htrace : r.trace = p.trace ∪ q.trace := by
    change r '' Icc r.path.a r.path.b = p '' Icc p.path.a p.path.b ∪ q '' Icc q.path.a q.path.b
    rw [ha, hb, ← Icc_union_Icc_eq_Icc p.path.ordered hle, image_union]
    congr 1
    · exact h₁.image_eq
    · exact (h₂.mono (by rw [hjoin])).image_eq.trans (by rw [hjoin])
  refine ⟨r, ha, hb, h₁, h₂, htrace, ?_⟩
  exact PiecewiseC1Path.integral_concatenation p q r p.path.b 0 1 0 1 f
    (by rw [ha, hb]; exact ⟨p.path.ordered, hle⟩) zero_le_one zero_le_one hval
    (by simp [ha]) (by simp) (by simp [hjoin]) (by simp [hb])
    (by simpa [ha] using h₁) (by simpa [hb, hjoin] using h₂) hp hq

/-- Any repetition across a join of simple paths uses one parameter from each piece. -/
private theorem joined_coincidence
    {p q r : PiecewiseC1Path}
    (hjoin : p.path.b = q.path.a) (ha : r.path.a = p.path.a) (hb : r.path.b = q.path.b)
    (hp : PathSimple p) (hq : PathSimple q)
    (h₁ : EqOn r p (Icc p.path.a p.path.b)) (h₂ : EqOn r q (Icc q.path.a q.path.b))
    {s t : ℝ} (hs : s ∈ Icc r.path.a r.path.b) (ht : t ∈ Icc r.path.a r.path.b)
    (hlt : s < t) (he : r s = r t) :
    s ∈ Icc p.path.a p.path.b ∧ t ∈ Icc q.path.a q.path.b ∧ p s = q t := by
  rw [ha, hb] at hs ht
  have hst : s ≤ p.path.b ∧ q.path.a ≤ t := by
    constructor
    · by_contra! h
      have hs' : s ∈ Icc q.path.a q.path.b := ⟨by linarith, hs.2⟩
      have ht' : t ∈ Icc q.path.a q.path.b := ⟨by linarith, ht.2⟩
      exact hlt.ne (hq hs' ht' (by rwa [h₂ hs', h₂ ht'] at he))
    · by_contra! h
      have hs' : s ∈ Icc p.path.a p.path.b := ⟨hs.1, by linarith⟩
      have ht' : t ∈ Icc p.path.a p.path.b := ⟨ht.1, by linarith⟩
      exact hlt.ne (hp hs' ht' (by rwa [h₁ hs', h₁ ht'] at he))
  have hs' : s ∈ Icc p.path.a p.path.b := ⟨hs.1, hst.1⟩
  have ht' : t ∈ Icc q.path.a q.path.b := ⟨hst.2, ht.2⟩
  exact ⟨hs', ht', by rwa [h₁ hs', h₂ ht'] at he⟩

private theorem omega_open (D : RtFlowDataSpec.FlowDomain) : IsOpen D.omega := by
  cases D with
  | disk W Δ =>
    change IsOpen (id '' ball (0 : ℂ) 1)
    simp
  | cylinder C =>
    have hscale : (RtFlowDataSpec.FlowDomain.cylinder C).exponentialFactor ≠ 0 := by
      unfold RtFlowDataSpec.FlowDomain.exponentialFactor RtFlowDataSpec.FlowDomain.coordinateSign
      by_cases h : C.heights.lower = ⊥ <;> simp [h, RtFlowDataSpec.FlowDomain.endSign, Real.pi_ne_zero]
    have hp : IsOpenMap (fun z : ℂ => (RtFlowDataSpec.FlowDomain.cylinder C).exponentialFactor * z) := by
      exact (Homeomorph.mulLeft₀ _ hscale).isOpenMap
    apply (Complex.isOpenMap_exp.comp hp)
    exact (isOpen_lt continuous_const (continuous_coe_real_ereal.comp
      (Complex.continuous_im.add continuous_const))).inter
      (isOpen_lt (continuous_coe_real_ereal.comp (Complex.continuous_im.sub continuous_const)) continuous_const)

/-- The reciprocal identity and the nonzero Laurent coefficient force a stationary point. -/
private theorem field_eq_zero_on_poles {D : RtFlowDataSpec.FlowDomain} {η : ℝ}
    (h : FlowFormAt D η) {p : ℂ} (hp : p ∈ flowPoleSet D) :
    RtFlowDataSpec.flowCoordinateField D η p = 0 := by
  rcases hp with ⟨z, ⟨hz, hΔ⟩, rfl⟩ | ⟨s, _, rfl⟩
  · let p := D.project z
    let form := RtFlowDataSpec.flowCoordinateForm D η
    let X := RtFlowDataSpec.flowCoordinateField D η
    have hp : p ∈ flowPoleSet D := Or.inl ⟨z, ⟨hz, hΔ⟩, rfl⟩
    have hpΩ : p ∈ D.omega := ⟨z, hz, rfl⟩
    obtain ⟨g, hg, hgr, hr, he⟩ := (h.2.2.2.2.2.1 z hz hΔ).2.2.1
    have hX := (h.2.2.1 p (Or.inl (Or.inl hpΩ))).continuousAt
    have hclosed := (h.1.subset (show flowPoleSet D \ {p} ⊆ flowPoleSet D from
      sdiff_subset)).isClosed
    have hreg : ∀ᶠ q in 𝓝[≠] p, q ∈ D.compactification \ flowPoleSet D := by
      have hn : p ∈ D.omega \ (flowPoleSet D \ {p}) :=
        ⟨hpΩ, fun hh => hh.2 (mem_singleton p)⟩
      have hn' : D.omega \ (flowPoleSet D \ {p}) ∈ 𝓝[≠] p := mem_nhdsWithin_of_mem_nhds (((omega_open D).sdiff hclosed).mem_nhds hn)
      filter_upwards [hn', self_mem_nhdsWithin] with q hq hne
      exact ⟨Or.inl (Or.inl hq.1), fun hh => hq.2 ⟨hh, hne⟩⟩
    have hprod : (fun q => g q * X q) =ᶠ[𝓝[≠] p] (fun q => q - p) := by
      filter_upwards [he, hreg] with q hq hregular
      change (q - p) * form q = g q at hq
      rw [← hq, mul_assoc, (h.2.2.2.2.1 q hregular).2, mul_one]
    have hval := tendsto_nhds_unique ((hg.continuousAt.mul hX).mono_left nhdsWithin_le_nhds)
      (((continuous_id.sub continuous_const).continuousAt.mono_left
        nhdsWithin_le_nhds).congr' hprod.symm)
    exact (mul_eq_zero.mp (show g p * X p = 0 by simpa using hval)).resolve_left (by rwa [hgr])
  · cases D <;> simp_all [RtFlowDataSpec.FlowDomain.filledEnds, RtFlowDataSpec.flowCoordinateField]

open private completeTrajectory from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtComplete

private theorem never_hits_pole {D : RtFlowDataSpec.FlowDomain} {η M : ℝ} {Φ : ℂ → ℂ} {F : Field}
    (hform : FlowFormAt D η) (hF : CompleteExtension D.compactification (RtFlowDataSpec.flowCoordinateField D η) F)
    (hM : 0 < M) (hi : InitialTrajectories D η M Φ)
    {v : ℝ} (hv : v ∈ RtFlowDataSpec.flowTransversalHeights M) (t : ℝ) :
    flow F t (transversalPoint D Φ v) ∉ flowPoleSet D := by
  intro hp
  let x := transversalPoint D Φ v
  let y := flow F t x
  have hC : C1 F := (hF.2.1.of_le (by simp)).contDiffOn
  have hall := hF.2.2.2.2.1
  obtain ⟨U, hU, hsub, he⟩ := hF.2.2.2.1
  have psub : flowPoleSet D ⊆ D.compactification := by
    rintro _ (⟨z, ⟨hz, _⟩, rfl⟩ | hf)
    · exact Or.inl (Or.inl ⟨z, hz, rfl⟩)
    · exact Or.inr hf
  have hzero : velocity F y = 0 := (he (hsub (psub hp))).trans (field_eq_zero_on_poles hform hp)
  let J : D13Unified.OpenTimeInterval :=
    ⟨⟨univ, univ_nonempty, ordConnected_univ⟩, isOpen_univ⟩
  have hconst : Trajectory F J (fun _ => y) := by
    refine ⟨contDiffOn_const, fun _ _ => by simp [hF.1], ?_⟩
    intro t ht
    simpa [hzero] using hasDerivAt_const t y
  have hn := FlowExist.maximalTrajectory F hC x (by simp [hF.1])
  have hsame := FlowExist.uniqueness F hC _ J _ _ hn.1 hconst t
    (by simp [hall, J]) rfl
  have hlocal := initialTrajectories_eq_flow D η M Φ hM hi F hC v hv
    (by simp [hF.1]) (by
      intro t ht
      exact he (hsub (Or.inl (Or.inl ((hi v hv).2.1 t ht).1))))
  have hx : x ∈ RtFlowDataSpec.flowTransversalSet D M Φ := ⟨v, hv, rfl⟩
  have h₀ : flow F 0 x = y := hsame (by simp [hall, J])
  have h₁ : flow F (M / 2) x = y := hsame (by simp [hall, J])
  have hx' : flow F (M / 2) x ∈ RtFlowDataSpec.flowTransversalSet D M Φ := by
    have h0 : flow F 0 x = x := hn.2.2.1
    rwa [h₁, ← h₀, h0]
  exact (hlocal.2.2 (M / 2) ⟨by positivity, le_rfl⟩).2 hx'

private def smoothPath (a b : ℝ) (hab : a < b) (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) : PiecewiseC1Path :=
  let p : ComplexPath := ⟨a, b, hab.le, f, hf.continuousOn⟩
  ⟨p, ⟨C1Partition.single p hf⟩⟩

private theorem form_continuous {D : RtFlowDataSpec.FlowDomain} {η : ℝ} (h : FlowFormAt D η)
    {S : Set ℂ} (hS : S ⊆ D.compactification \ flowPoleSet D) :
    ContinuousOn (RtFlowDataSpec.flowCoordinateForm D η) S :=
  (h.2.2.2.1.continuousOn).mono hS

private theorem path_integral_const {p : PiecewiseC1Path} {f : ℂ → ℂ} {c : ℂ}
    (hf : ContinuousOn f p.trace)
    (hc : ∀ t ∈ Ioo p.path.a p.path.b, f (p t) * deriv p t = c) :
    p.integral f = (p.path.b - p.path.a) • c := by
  rw [PiecewiseC1Path.integral, C1Partition.integral_eq_intervalIntegral _ _ _ hf]
  exact (intervalIntegral.integral_congr_Ioo_of_le p.path.ordered hc).trans
    (intervalIntegral.integral_const c)

private theorem transversal_smooth {D : RtFlowDataSpec.FlowDomain} {η M : ℝ} {σ : ℂ}
    {p inverse : ℂ → ℂ} {U : Set ℂ} (hbox : RtFlowDataSpec.FlowInitialSquare D η M σ p U inverse) :
    ContDiffOn ℝ 1 (transversalPoint D (RtFlowDataSpec.flowInitialChart σ inverse)) (RtFlowDataSpec.flowTransversalHeights M) := by
  let Φ := RtFlowDataSpec.flowInitialChart σ inverse
  have hM := hbox.1
  rcases hbox with ⟨_, _, _, _, _, _, hu, hU, _, _, _, _, _, hd⟩
  have hΦ : DifferentiableOn ℂ Φ U := fun z hz => (hd z hz).1.differentiableAt.differentiableWithinAt
  have hq : Differentiable ℂ D.project := by
    cases D <;> unfold RtFlowDataSpec.FlowDomain.project <;> fun_prop
  have hc : ContDiffOn ℝ 1 (D.project ∘ Φ) U :=
    ((hq.comp_differentiableOn hΦ).analyticOnNhd hu).contDiffOn_of_completeSpace.restrict_scalars ℝ
  have hline : ContDiff ℝ 1 (RtFlowDataSpec.flowPoint 0) := by unfold RtFlowDataSpec.flowPoint; fun_prop
  apply hc.comp hline.contDiffOn
  intro v hv
  apply hU
  constructor
  · simpa [RtFlowDataSpec.flowPoint] using hM.le
  · have hv' : |v| ≤ M := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    simpa [RtFlowDataSpec.flowPoint, Complex.mul_im] using hv'

private theorem flow_path {D : RtFlowDataSpec.FlowDomain} {η M : ℝ} {Φ : ℂ → ℂ} {F : Field}
    (hF : CompleteExtension D.compactification (RtFlowDataSpec.flowCoordinateField D η) F)
    (hform : FlowFormAt D η) (hM : 0 < M)
    (hi : InitialTrajectories D η M Φ) {v T : ℝ} (hv : v ∈ RtFlowDataSpec.flowTransversalHeights M)
    (hT : 0 < T)
    (hm : MapsTo (fun t => flow F t (transversalPoint D Φ v)) (Icc 0 T) D.compactification) :
    ∃ p : PiecewiseC1Path, p.path.a = 0 ∧ p.path.b = T ∧
      (∀ t, p t = flow F t (transversalPoint D Φ v)) ∧
      p.path.source = transversalPoint D Φ v ∧
      p.trace ⊆ D.compactification \ flowPoleSet D ∧
      p.integral (RtFlowDataSpec.flowCoordinateForm D η) = (T : ℂ) := by
  let γ := fun t => flow F t (transversalPoint D Φ v)
  obtain ⟨hd, hstart, hvel⟩ := completeTrajectory F hF.1 hF.2.1 hF.2.2.2.2.1
    (transversalPoint D Φ v)
  let p := smoothPath 0 T hT γ hd.contDiffOn
  have hs : p.trace ⊆ D.compactification \ flowPoleSet D := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hm ht, never_hits_pole hform hF hM hi hv t⟩
  refine ⟨p, rfl, rfl, fun _ => rfl, hstart, hs, ?_⟩
  obtain ⟨U, hU, hsub, he⟩ := hF.2.2.2.1
  have hpi := path_integral_const (p := p) (c := 1) (form_continuous hform hs) (by
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    change RtFlowDataSpec.flowCoordinateForm D η (γ t) * deriv γ t = 1
    rw [(hvel t).deriv, he (hsub (hm ht'))]
    exact (hform.2.2.2.2.1 (γ t)
      ⟨hm ht', never_hits_pole hform hF hM hi hv t⟩).2)
  simpa [p, smoothPath, PiecewiseC1Path.path, Complex.real_smul] using hpi

private theorem transverse_path {D : RtFlowDataSpec.FlowDomain} {η M : ℝ} {Φ : ℂ → ℂ} {F : Field}
    (hF : CompleteExtension D.compactification (RtFlowDataSpec.flowCoordinateField D η) F)
    (hform : FlowFormAt D η) (hM : 0 < M) (hi : InitialTrajectories D η M Φ)
    (hsmooth : ContDiffOn ℝ 1 (transversalPoint D Φ) (RtFlowDataSpec.flowTransversalHeights M))
    (hinj : InjOn (transversalPoint D Φ) (RtFlowDataSpec.flowTransversalHeights M))
    (hvertical : ∀ v ∈ RtFlowDataSpec.flowTransversalHeights M, transversalPoint D Φ v ∈ D.omega \ D.caps ∧
      HasDerivAt (transversalPoint D Φ)
        (Complex.I * RtFlowDataSpec.flowCoordinateField D η (transversalPoint D Φ v)) v)
    {v w a : ℝ} (hv : v ∈ RtFlowDataSpec.flowTransversalHeights M) (hw : w ∈ RtFlowDataSpec.flowTransversalHeights M)
    (hne : v ≠ w) :
    ∃ p : PiecewiseC1Path, p.path.a = a ∧ p.path.b = a + 1 ∧
      p.path.source = transversalPoint D Φ v ∧ p.path.target = transversalPoint D Φ w ∧
      PathSimple p ∧ p.trace ⊆ RtFlowDataSpec.flowTransversalSet D M Φ ∧
      p.trace ⊆ D.compactification \ flowPoleSet D ∧
      (p.integral (RtFlowDataSpec.flowCoordinateForm D η)).im = w - v := by
  let h (t : ℝ) := v + (w - v) * (t - a)
  let γ := transversalPoint D Φ ∘ h
  have hmap : MapsTo h (Icc a (a + 1)) (RtFlowDataSpec.flowTransversalHeights M) := by
    intro t ht
    have hh := (convex_Icc (-M / 2) (M / 2)).lineMap_mem hv hw
      (show t - a ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have he : h t = AffineMap.lineMap v w (t - a) := by
      simp [h, AffineMap.lineMap_apply, smul_eq_mul]
      ring
    exact he.symm ▸ hh
  have hs : ContDiffOn ℝ 1 γ (Icc a (a + 1)) :=
    hsmooth.comp ((show ContDiff ℝ 1 h by unfold h; fun_prop).contDiffOn) hmap
  let p := smoothPath a (a + 1) (by linarith) γ hs
  have hv₀ : h a = v := by simp [h]
  have hw₁ : h (a + 1) = w := by dsimp [h]; ring
  have hsub : p.trace ⊆ D.compactification \ flowPoleSet D := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' := hmap ht
    have hn := never_hits_pole hform hF hM hi ht' 0
    have h0 := (completeTrajectory F hF.1 hF.2.1 hF.2.2.2.2.1
      (transversalPoint D Φ (h t))).2.1
    rw [h0] at hn
    exact ⟨Or.inl (Or.inl (hvertical _ ht').1.1), hn⟩
  refine ⟨p, rfl, rfl, congrArg (transversalPoint D Φ) hv₀,
    congrArg (transversalPoint D Φ) hw₁, ?_, ?_, hsub, ?_⟩
  · intro s hs t ht he
    have hh := hinj (hmap hs) (hmap ht) he
    have hp : (w - v) * (s - t) = 0 := by dsimp [h] at hh; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne.symm))
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨h t, hmap ht, rfl⟩
  · have hp := path_integral_const (p := p) (c := (w - v : ℝ) • Complex.I)
        (form_continuous hform hsub) (by
      intro t ht
      have ht' : t ∈ Icc a (a + 1) := ⟨ht.1.le, ht.2.le⟩
      have hh : HasDerivAt h (w - v) t := by
        simpa [h] using ((hasDerivAt_id t).sub_const a).const_mul (w - v) |>.const_add v
      change RtFlowDataSpec.flowCoordinateForm D η (γ t) * deriv γ t = _
      rw [((hvertical (h t) (hmap ht')).2.scomp t hh).deriv]
      have hreg := hsub (show p t ∈ p.trace from ⟨t, ht', rfl⟩)
      have hrec := (hform.2.2.2.2.1 _ hreg).2
      change RtFlowDataSpec.flowCoordinateForm D η (γ t) * RtFlowDataSpec.flowCoordinateField D η (γ t) = 1 at hrec
      change RtFlowDataSpec.flowCoordinateForm D η (γ t) *
        ((w - v) • (Complex.I * RtFlowDataSpec.flowCoordinateField D η (γ t))) = _
      rw [Complex.real_smul, Complex.real_smul]
      calc
        _ = ((w - v : ℝ) : ℂ) * Complex.I * (RtFlowDataSpec.flowCoordinateForm D η (γ t) *
            RtFlowDataSpec.flowCoordinateField D η (γ t)) := by ring
        _ = _ := by rw [hrec, mul_one])
    rw [hp]
    change ((a + 1 - a) • ((w - v) • Complex.I)).im = _
    have ha : a + 1 - a = 1 := by ring
    simp [ha]

open private sum_cap_lengths_le from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.FlowPeriods

private theorem boundary_length_nonneg (D : RtFlowDataSpec.FlowDomain) (η : ℝ) :
    0 ≤ RtFlowDataSpec.flowBoundaryLength D η := by
  simpa using (sum_cap_lengths_le (D := D) (η := η) ∅)

theorem firstReturnBeforeCaps_height_le : RtHitsSpec.firstReturnBeforeCaps_height_le_type := by
  intro D η M σ p U inverse F hbox hi hperiod hF v w T hret
  let Φ := RtFlowDataSpec.flowInitialChart σ inverse
  let S := transversalPoint D Φ
  let form := RtFlowDataSpec.flowCoordinateForm D η
  obtain ⟨hv, hw, hT, hmap, hno, hreturn⟩ := hret
  have hM := hbox.1
  by_cases heq : v = w
  · subst w
    simpa using boundary_length_nonneg D η
  obtain ⟨hSinj, hS⟩ := transversal_data hbox hi
  have hx : S v ∈ RtFlowDataSpec.flowTransversalSet D M Φ := ⟨v, hv, rfl⟩
  obtain ⟨P, ha, hb, hP, hsource, hreg, hPint⟩ := flow_path hF hperiod.1
    hM hi hv hT (fun t ht => Or.inl (Or.inl (hmap ht).1))
  have htarget : P.path.target = S w := by
    simpa only [ComplexPath.target, hb, hP] using hreturn
  have hPsimple : PathSimple P := by
    intro s hs t ht he
    rw [ha, hb] at hs ht
    rw [hP, hP] at he
    have no_repeat (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
        (hlt : s < t) (he : flow F s (S v) = flow F t (S v)) : False := by
      obtain ⟨rfl, rfl⟩ := no_early_repeat hF hx hno hs ht hlt he
      have h₀ := (completeTrajectory F hF.1 hF.2.1 hF.2.2.2.2.1 (S v)).2.1
      exact heq (hSinj hv hw (h₀.symm.trans (he.trans hreturn)))
    rcases lt_trichotomy s t with h | h | h
    · exact (no_repeat s t hs ht h he).elim
    · exact h
    · exact (no_repeat t s ht hs h he.symm).elim
  obtain ⟨Q, qa, qb, qsource, qtarget, hQsimple, hQtr, hQreg, hQint⟩ :=
    transverse_path hF hperiod.1 hM hi (transversal_smooth hbox) hSinj hS hw hv (Ne.symm heq)
      (a := T)
  have hj := hb.trans qa.symm
  obtain ⟨R, ra, rb, rP, rQ, htrace, hRint⟩ := join_paths P Q form hj
    (htarget.trans qsource.symm) (form_continuous hperiod.1 hreg) (form_continuous hperiod.1 hQreg)
  have hclosed : R.IsClosed := by
    change R R.path.b = R R.path.a
    rw [rb, ra, rQ ⟨Q.path.ordered, le_rfl⟩, rP ⟨le_rfl, P.path.ordered⟩]
    exact qtarget.trans hsource.symm
  have hsimple : PathSimpleClosed R := by
    intro s hs t ht hlt he
    obtain ⟨hsP, htQ, hst⟩ := joined_coincidence hj ra rb hPsimple hQsimple rP rQ hs ht hlt he
    have hmem : P s ∈ RtFlowDataSpec.flowTransversalSet D M Φ := hst.symm ▸ hQtr ⟨t, htQ, rfl⟩
    have hs_end : s = P.path.a ∨ s = P.path.b := by
      by_contra! hn
      have hi' : s ∈ Ioo 0 T := ⟨by linarith [hsP.1, Ne.lt_of_le hn.1.symm hsP.1],
        by linarith [hsP.2, Ne.lt_of_le hn.2 hsP.2]⟩
      rw [hP] at hmem
      exact hno s hi' hmem
    rcases hs_end with hsa | hsb
    · refine ⟨hsa.trans ra.symm, ?_⟩
      apply (hQsimple htQ ⟨Q.path.ordered, le_rfl⟩ ?_).trans rb.symm
      exact hst.symm.trans ((congrArg P hsa).trans (hsource.trans qtarget.symm))
    · have ht' : t = Q.path.a := hQsimple htQ ⟨le_rfl, Q.path.ordered⟩
        (hst.symm.trans ((congrArg P hsb).trans (htarget.trans qsource.symm)))
      linarith
  have hR : R.trace ⊆ D.compactification \ flowPoleSet D := by
    rw [htrace]
    exact union_subset hreg hQreg
  have hab : R.path.a < R.path.b := by rw [ra, rb, ha, qb]; linarith
  have hE := hperiod.2.2 R hclosed (path_jordan hab hclosed hsimple)
    (fun z hz => (hR hz).1) (Set.disjoint_left.mpr (fun _ hz hp => (hR hz).2 hp))
  rw [hRint, Complex.add_im, hPint, Complex.ofReal_im, zero_add, hQint, abs_sub_comm] at hE
  exact hE

open MeasureTheory
open RtCylDataSpec (CylinderEnd CylinderData)
open RtEndChartSpec (height chart radius scale strip)
open private cylinder_geometry open_directed_strip from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Form
open private cylinder_cap_collar cylinder_ball_subset disk_cap_speed from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFlowBounds
open private radialLength radialLength_param chart_cap_image chart_cap_length
  periodic_time_form disk_cap_eq_sphere from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.FlowPeriods

/-- Compare the length of the projected cap with its original lift contribution to E. -/
private theorem cap_geometry (D : RtFlowDataSpec.FlowDomain) (η : ℝ)
    (hgeom : match D with
     | .disk .. => True
     | .cylinder C =>
       C.heights.lower ≠ ⊤ ∧ C.heights.upper ≠ ⊥ ∧
       (∃ s : CylinderEnd, ∃ y : ℝ, C.heights.endpoint s = (y : EReal)) ∧
       C.truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
       ((0 : ℝ) : EReal) < C.truncatedHeights.upper ∧
       (∃ m : ℝ, RtCylDataSpec.CylinderCaps C m) ∧
       RtCylDataSpec.CylinderLiftOnStrip C)
    (c : D.capIndices) :
    ∃ r > 0, flowCap D c = sphere 0 r ∧
      radialLength (RtFlowDataSpec.flowCoordinateForm D η) r ≤ RtFlowDataSpec.flowBoundaryLength D η := by
  classical
  have hE := sum_cap_lengths_le (D := D) (η := η) {c}
  simp only [Finset.sum_singleton] at hE
  cases D with
  | disk W Δ =>
    have hc : c.val = none := by simpa [RtFlowDataSpec.FlowDomain.capIndices] using c.property
    refine ⟨1, zero_lt_one, ?_, ?_⟩
    · rw [← disk_cap_eq_sphere W Δ]
      ext z
      simp [flowCap, RtHitsSpec.flowCap, RtFlowDataSpec.FlowDomain.caps, RtFlowDataSpec.FlowDomain.capIndices, hc]
    · apply le_trans _ hE
      rw [radialLength_param]
      unfold RtFlowDataSpec.flowCapLength
      apply le_of_eq
      apply intervalIntegral.integral_congr
      intro t _
      rw [hc]
      change ‖RtFlowDataSpec.flowTimeForm η Δ (circleMap 0 1 (2 * Real.pi * t))‖ *
        (2 * Real.pi * 1) = ‖RtFlowDataSpec.flowTimeForm η Δ
        ((RtFlowDataSpec.FlowDomain.disk W Δ).capLift none t)‖ * _
      rw [disk_cap_speed W Δ t]
      simp [circleMap, RtFlowDataSpec.FlowDomain.capLift, mul_comm, mul_left_comm]
  | cylinder C =>
    obtain ⟨hlo, hhi, hex, hzlo, hzhi, ⟨m, hm⟩, hL⟩ := hgeom
    obtain ⟨upper, a, b, hs, _, hU, _, _, _, _⟩ := cylinder_geometry hlo hhi hex
    obtain ⟨s, hse, heq⟩ := c.property
    let D := RtFlowDataSpec.FlowDomain.cylinder C
    let r := radius (if upper then C.capHeight s else -C.capHeight s)
    have hq : D.project = chart upper := by
      funext z
      change Complex.exp (D.exponentialFactor * z) = _
      rw [hs, chart]
    refine ⟨r, Real.exp_pos _, ?_, ?_⟩
    · change (D.project ∘ D.capLift c.val) '' Icc 0 1 = _
      rw [← heq]
      exact chart_cap_image hq s
    · let U := strip upper (a - 1 / 4) (b.map fun t => t + 1 / 4)
      have hperiod : RtEndChartSpec.UnitPeriodicOn U (RtFlowDataSpec.flowTimeForm η C.Δ) := by
        apply periodic_time_form (open_directed_strip _ _ _)
        intro z hz
        have hball := cylinder_ball_subset hlo hhi hm (hU.symm ▸ hz)
        exact hL.2.1 z (hball (mem_closedBall_self (by
          linarith [infDist_nonneg (x := z.im) (s := D.capHeights)])))
      refine le_trans (chart_cap_length hs hperiod s (fun t => ?_)).le ?_
      · rw [← hU]
        exact cylinder_cap_collar ⟨hzlo, hzhi⟩ (c := some s) ⟨s, hse, rfl⟩ t
      · simpa [← heq, RtFlowDataSpec.FlowDomain.Δ] using hE

private theorem cap_subset_caps (D : RtFlowDataSpec.FlowDomain) (c : D.capIndices) :
    flowCap D c ⊆ D.caps := by
  intro z hz
  exact mem_iUnion.mpr ⟨c.val, mem_iUnion.mpr ⟨c.property, hz⟩⟩

private theorem cap_trace_path {D : RtFlowDataSpec.FlowDomain} {η r : ℝ}
    (c : D.capIndices) (hr : 0 < r) (hc : flowCap D c = sphere 0 r)
    (hform : FlowFormAt D η) (hE : radialLength (RtFlowDataSpec.flowCoordinateForm D η) r ≤ RtFlowDataSpec.flowBoundaryLength D η)
    {a b : ℝ} (ha : a ∈ Ioc 0 (2 * Real.pi)) (hb : b ∈ Ioc 0 (2 * Real.pi)) (hab : a < b) :
    ∃ p : PiecewiseC1Path, p.path.source = circleMap 0 r a ∧ p.path.target = circleMap 0 r b ∧
      PathSimple p ∧ p.trace ⊆ D.caps ∧ p.trace ⊆ D.compactification \ flowPoleSet D ∧
      |(p.integral (RtFlowDataSpec.flowCoordinateForm D η)).im| ≤ RtFlowDataSpec.flowBoundaryLength D η := by
  let form := RtFlowDataSpec.flowCoordinateForm D η
  let p := smoothPath a b hab (circleMap 0 r) (by unfold circleMap; fun_prop)
  have hs (t : ℝ) : circleMap 0 r t ∈ D.caps := by
    apply cap_subset_caps D c
    rw [hc, mem_sphere, dist_zero_right, norm_circleMap_zero, abs_of_pos hr]
  have hcap : p.trace ⊆ D.caps := by rintro _ ⟨t, _, rfl⟩; exact hs t
  have hreg : p.trace ⊆ D.compactification \ flowPoleSet D := fun z hz =>
    ⟨Or.inl (Or.inr (hcap hz)), fun hp => Set.disjoint_left.mp hform.2.1 hp (hcap hz)⟩
  refine ⟨p, rfl, rfl, ?_, hcap, hreg, ?_⟩
  · intro x hx y hy he
    apply eq_of_circleMap_eq hr.ne' _ he
    have hx' : x ∈ Icc a b := hx
    have hy' : y ∈ Icc a b := hy
    rw [abs_lt]
    constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2, ha.1, hb.2]
  · change |(p.integral form).im| ≤ _
    rw [PiecewiseC1Path.integral, C1Partition.integral_eq_intervalIntegral _ _ _
      (form_continuous hform hreg)]
    apply (Complex.abs_im_le_norm _).trans
    apply (intervalIntegral.norm_integral_le_integral_norm hab.le).trans
    change (∫ t in a..b, ‖form (circleMap 0 r t) * deriv (circleMap 0 r) t‖) ≤ _
    simp only [norm_mul, deriv_circleMap, Complex.norm_I, norm_circleMap_zero, abs_of_pos hr, mul_one]
    apply le_trans _ hE
    have hcont := (form_continuous hform (S := sphere (0 : ℂ) r) (by
      intro z hz
      have hcap := cap_subset_caps D c (hc.symm ▸ hz)
      exact ⟨Or.inl (Or.inr hcap), fun hp => Set.disjoint_left.mp hform.2.1 hp hcap⟩))
    have hcont' : Continuous (fun t => ‖form (circleMap 0 r t)‖ * r) := by
      refine ((hcont.comp_continuous (continuous_circleMap 0 r) (fun t => ?_)).norm).mul_const _
      simp [norm_circleMap_zero, abs_of_pos hr]
    exact intervalIntegral.integral_mono_interval (μ := volume) ha.1.le hab.le hb.2
      (ae_of_all _ fun t => mul_nonneg (norm_nonneg (form (circleMap 0 r t))) hr.le)
      (hcont'.intervalIntegrable 0 (2 * Real.pi))

open private affine_piecewise from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch03.PathOperations

private theorem shift_path (p : PiecewiseC1Path) (f : ℂ → ℂ) (a : ℝ)
    (hs : PathSimple p) (hf : ContinuousOn f p.trace) :
    ∃ q : PiecewiseC1Path, q.path.a = a ∧ q.path.b = a + (p.path.b - p.path.a) ∧
      q.path.source = p.path.source ∧ q.path.target = p.path.target ∧ PathSimple q ∧
      q.trace = p.trace ∧ q.integral f = p.integral f := by
  let b := a + (p.path.b - p.path.a)
  let c := p.path.a - a
  have hab : a ≤ b := by dsimp [b]; linarith [p.path.ordered]
  have h₁ : c + 1 * a = p.path.a := by dsimp [c]; ring
  have h₂ : c + 1 * b = p.path.b := by dsimp [b, c]; ring
  obtain ⟨q, ha, hb, he⟩ := affine_piecewise p c 1 a b hab zero_le_one h₁ h₂
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : c + 1 * t ∈ Icc p.path.a p.path.b := by
    constructor <;> linarith [ht.1, ht.2]
  have htrace : q.trace = p.trace := by
    change q '' Icc q.path.a q.path.b = p '' Icc p.path.a p.path.b
    rw [ha, hb]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, hmem t ht, (he ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      have hh : t - c ∈ Icc a b := by constructor <;> linarith [ht.1, ht.2]
      refine ⟨t - c, hh, ?_⟩
      rw [he hh]
      exact congrArg p (by ring : c + 1 * (t - c) = t)
  refine ⟨q, ha, hb, ?_, ?_, ?_, htrace, ?_⟩
  · change q q.path.a = _
    rw [ha, he ⟨le_rfl, hab⟩]
    exact congrArg p h₁
  · change q q.path.b = _
    rw [hb, he ⟨hab, le_rfl⟩]
    exact congrArg p h₂
  · intro s hs' t ht' heq
    rw [ha, hb] at hs' ht'
    rw [he hs', he ht'] at heq
    have hh := hs (hmem s hs') (hmem t ht') heq
    linarith
  · rw [PiecewiseC1Path.integral, C1Partition.integral_eq_intervalIntegral _ _ _
      (by change ContinuousOn f q.trace; rwa [htrace]), ha, hb]
    exact PiecewiseC1Path.integral_affine_piece q p c 1 a b hab f h₁ h₂ he hf

private theorem reverse_path (p : PiecewiseC1Path) (f : ℂ → ℂ)
    (hS : PathSimple p) (hf : ContinuousOn f p.trace) :
    ∃ q : PiecewiseC1Path, q.path.source = p.path.target ∧ q.path.target = p.path.source ∧
      PathSimple q ∧ q.trace = p.trace ∧ q.integral f = -p.integral f := by
  obtain ⟨q, ha, hb, he⟩ := p.exists_reversal
  let r (t : ℝ) := p.path.a + p.path.b - t
  have hm (t : ℝ) (ht : t ∈ Icc p.path.a p.path.b) : r t ∈ Icc p.path.a p.path.b := by
    constructor <;> dsimp [r] <;> linarith [ht.1, ht.2]
  have htr : q.trace = p.trace := by
    change q '' Icc q.path.a q.path.b = p '' Icc p.path.a p.path.b
    rw [ha, hb]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨r t, hm t ht, (he ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨r t, hm t ht, ?_⟩
      rw [he (hm t ht)]
      exact congrArg p (by dsimp [r]; ring : p.path.a + p.path.b - r t = t)
  refine ⟨q, ?_, ?_, ?_, htr, PiecewiseC1Path.integral_reversal p q f ha hb (by rwa [ha, hb]) hf⟩
  · change q q.path.a = p p.path.b
    rw [ha, he ⟨le_rfl, p.path.ordered⟩]
    exact congrArg p (by ring : p.path.a + p.path.b - p.path.a = p.path.b)
  · change q q.path.b = p p.path.a
    rw [hb, he ⟨p.path.ordered, le_rfl⟩]
    exact congrArg p (by ring : p.path.a + p.path.b - p.path.b = p.path.a)
  · intro s hs t ht heq
    rw [ha, hb] at hs ht
    rw [he hs, he ht] at heq
    have hh := hS (hm s hs) (hm t ht) heq
    dsimp [r] at hh
    linarith

private theorem join_simple (p q : PiecewiseC1Path) (f : ℂ → ℂ)
    (hp : PathSimple p) (hq : PathSimple q)
    (hval : p.path.target = q.path.source)
    (hf₁ : ContinuousOn f p.trace) (hf₂ : ContinuousOn f q.trace)
    (hcross : ∀ z ∈ p.trace ∩ q.trace, z = p.path.target) :
    ∃ r : PiecewiseC1Path, r.path.source = p.path.source ∧ r.path.target = q.path.target ∧
      PathSimple r ∧ r.trace = p.trace ∪ q.trace ∧ r.integral f = p.integral f + q.integral f := by
  obtain ⟨Q, ha, _, hsrc, htg, hQ, htrace, hQint⟩ := shift_path q f p.path.b hq hf₂
  have hj := ha.symm
  obtain ⟨R, ra, rb, rP, rQ, hRtrace, hRint⟩ := join_paths p Q f hj
    (hval.trans hsrc.symm) hf₁ (by rwa [htrace])
  have hlt {s t : ℝ} (hs : s ∈ Icc R.path.a R.path.b) (ht : t ∈ Icc R.path.a R.path.b)
      (hst : s < t) (he : R s = R t) : False := by
    obtain ⟨hs', ht', he'⟩ := joined_coincidence hj ra rb hp hQ rP rQ hs ht hst he
    have hs0 := hcross (p s) ⟨⟨s, hs', rfl⟩, htrace ▸ ⟨t, ht', he'.symm⟩⟩
    have hs1 : s = p.path.b := hp hs' ⟨p.path.ordered, le_rfl⟩ hs0
    have ht1 : t = Q.path.a := hQ ht' ⟨le_rfl, Q.path.ordered⟩
      (he'.symm.trans (hs0.trans (hval.trans hsrc.symm)))
    linarith
  refine ⟨R, ?_, ?_, ?_, by rwa [htrace] at hRtrace, by rwa [hQint] at hRint⟩
  · change R R.path.a = p p.path.a
    rw [ra, rP ⟨le_rfl, p.path.ordered⟩]
  · change R R.path.b = q q.path.b
    rw [rb, rQ ⟨Q.path.ordered, le_rfl⟩]
    exact htg
  · intro s hs t ht he
    rcases lt_trichotomy s t with h | h | h
    · exact (hlt hs ht h he).elim
    · exact h
    · exact (hlt ht hs h he.symm).elim

/-- Two simple arcs that meet only at their shared endpoints form a Jordan loop. -/
private theorem join_jordan (p q : PiecewiseC1Path) (f : ℂ → ℂ)
    (hp : PathSimple p) (hq : PathSimple q)
    (hval : p.path.target = q.path.source) (hclose : q.path.target = p.path.source)
    (hne : p.path.source ≠ p.path.target)
    (hf₁ : ContinuousOn f p.trace) (hf₂ : ContinuousOn f q.trace)
    (hcross : ∀ z ∈ p.trace ∩ q.trace, z = p.path.source ∨ z = p.path.target) :
    ∃ r : PiecewiseC1Path, ∃ h : r.IsClosed,
      SimpleIndexSpec.IsJordanLoop (WindingSpec.contourLoop r h) ∧
      r.trace = p.trace ∪ q.trace ∧ r.integral f = p.integral f + q.integral f := by
  obtain ⟨Q, ha, _, hsrc, htg, hQ, htrace, hQint⟩ := shift_path q f p.path.b hq hf₂
  have hj := ha.symm
  obtain ⟨R, ra, rb, rP, rQ, hRtrace, hRint⟩ := join_paths p Q f hj
    (hval.trans hsrc.symm) hf₁ (by rwa [htrace])
  have hclosed : R.IsClosed := by
    change R R.path.b = R R.path.a
    rw [rb, ra, rP ⟨le_rfl, p.path.ordered⟩, rQ ⟨Q.path.ordered, le_rfl⟩]
    exact htg.trans hclose
  have hab : R.path.a < R.path.b := by
    rw [ra, rb]
    have hh : p.path.a ≠ p.path.b := fun he => hne (congrArg p he)
    exact (lt_of_le_of_ne p.path.ordered hh).trans_le (hj.trans_le Q.path.ordered)
  refine ⟨R, hclosed, path_jordan hab hclosed ?_, by rwa [htrace] at hRtrace,
    by rwa [hQint] at hRint⟩
  intro s hs t ht hlt he
  obtain ⟨hs', ht', he'⟩ := joined_coincidence hj ra rb hp hQ rP rQ hs ht hlt he
  rcases hcross (p s) ⟨⟨s, hs', rfl⟩, htrace ▸ ⟨t, ht', he'.symm⟩⟩ with h | h
  · exact ⟨(hp hs' ⟨le_rfl, p.path.ordered⟩ h).trans ra.symm,
      (hQ ht' ⟨Q.path.ordered, le_rfl⟩
        (he'.symm.trans (h.trans (htg.trans hclose).symm))).trans rb.symm⟩
  · have hs0 : s = p.path.b := hp hs' ⟨p.path.ordered, le_rfl⟩ h
    have ht0 : t = Q.path.a := hQ ht' ⟨le_rfl, Q.path.ordered⟩
      (he'.symm.trans (h.trans (hval.trans hsrc.symm)))
    linarith

/-- A first cap trajectory meets the cap only at its finish and the section only at its start. -/
private theorem first_cap_arc {D : RtFlowDataSpec.FlowDomain} {η M : ℝ} {Φ : ℂ → ℂ}
    {F : Field} (hF : CompleteExtension D.compactification (RtFlowDataSpec.flowCoordinateField D η) F)
    (hform : FlowFormAt D η) (hM : 0 < M) (hi : InitialTrajectories D η M Φ)
    {c : D.capIndices} {v : ℝ} (hv : v ∈ firstCapHeights D M Φ F c) :
    ∃ T > 0, ∃ P : PiecewiseC1Path, P.path.a = 0 ∧ P.path.b = T ∧
      (∀ t, P t = flow F t (transversalPoint D Φ v)) ∧
      P.path.source = transversalPoint D Φ v ∧ P.path.target ∈ flowCap D c ∧
      PathSimple P ∧ P.trace ⊆ D.compactification \ flowPoleSet D ∧
      (P.integral (RtFlowDataSpec.flowCoordinateForm D η)).im = 0 ∧
      (∀ z ∈ P.trace ∩ D.caps, z = P.path.target) ∧
      (∀ z ∈ P.trace ∩ RtFlowDataSpec.flowTransversalSet D M Φ, z = P.path.source) ∧
      (∀ t ∈ Ioc 0 T, flow F t (transversalPoint D Φ v) ∉ RtFlowDataSpec.flowTransversalSet D M Φ) := by
  obtain ⟨hv, T, hT, hm, hno, hcap, hend, _⟩ := hv
  have hmaps : MapsTo (fun t => flow F t (transversalPoint D Φ v)) (Icc 0 T) D.compactification := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact Or.inl (Or.inr (cap_subset_caps D c hcap))
    · exact Or.inl (Or.inl (hm ⟨ht.1, hlt⟩).1)
  obtain ⟨P, ha, hb, hP, hsrc, hreg, hint⟩ := flow_path hF hform hM hi hv hT hmaps
  have hx : transversalPoint D Φ v ∈ RtFlowDataSpec.flowTransversalSet D M Φ := ⟨v, hv, rfl⟩
  have htgt : P.path.target ∈ flowCap D c := by simpa [ComplexPath.target, hb, hP] using hcap
  have hd (t : ℝ) (ht : t ∈ Ioc 0 T) :
      flow F t (transversalPoint D Φ v) ∉ RtFlowDataSpec.flowTransversalSet D M Φ := by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hend
    · exact hno t ⟨ht.1, hlt⟩
  refine ⟨T, hT, P, ha, hb, hP, hsrc, htgt, ?_, hreg, by rw [hint, Complex.ofReal_im],
    ?_, ?_, hd⟩
  · intro s hs t ht he
    rw [ha, hb] at hs ht
    rw [hP, hP] at he
    have aux (s t : ℝ) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hlt : s < t)
        (he : flow F s (transversalPoint D Φ v) = flow F t (transversalPoint D Φ v)) : False := by
      have h := complete_cancel hF he.symm
      exact hd (t - s) ⟨sub_pos.mpr hlt, by linarith [hs.1, ht.2]⟩ (h.symm ▸ hx)
    rcases lt_trichotomy s t with h | h | h
    · exact (aux s t hs ht h he).elim
    · exact h
    · exact (aux t s ht hs h he.symm).elim
  · rintro z ⟨⟨t, ht, rfl⟩, hz⟩
    rw [ha, hb] at ht
    rcases eq_or_lt_of_le ht.2 with he | hlt
    · simp [ComplexPath.target, hb, he]
    · rw [hP] at hz
      exact ((hm ⟨ht.1, hlt⟩).2 hz).elim
  · rintro z ⟨⟨t, ht, rfl⟩, hz⟩
    rw [ha, hb] at ht
    rcases eq_or_lt_of_le ht.1 with he | hlt
    · simp [ComplexPath.source, ha, he]
    · rw [hP] at hz
      exact (hd t ⟨hlt, ht.2⟩ hz).elim

theorem firstCapHeights_diam_le : RtHitsSpec.firstCapHeights_diam_le_type := by
  intro D η M σ p U inverse F hbox hi hperiod hF hgeom c
  let Φ := RtFlowDataSpec.flowInitialChart σ inverse
  let form := RtFlowDataSpec.flowCoordinateForm D η
  let E := RtFlowDataSpec.flowBoundaryLength D η
  let S := transversalPoint D Φ
  let B := RtFlowDataSpec.flowTransversalSet D M Φ
  have hM := hbox.1
  obtain ⟨hSinj, hS⟩ := transversal_data hbox hi
  have hdis : Disjoint D.caps B := by
    rw [Set.disjoint_left]
    rintro z hc ⟨v, hv, rfl⟩
    exact (hS v hv).1.2 hc
  have hnonnegative : 0 ≤ 2 * E := mul_nonneg (by norm_num) (boundary_length_nonneg D η)
  apply diam_le_of_forall_dist_le hnonnegative
  intro v hv w hw
  by_cases he : v = w
  · simpa [he] using hnonnegative
  obtain ⟨T, hT, P, pa, pb, hP, psrc, ptg, hp, hpreg, hpint, hpc, hpSection, hpno⟩ :=
    first_cap_arc hF hperiod.1 hM hi hv
  obtain ⟨U', hU', Q, qa, qb, hQ, qsrc, qtg, hq, hqreg, hqint, hqc, hqSection, hqno⟩ :=
    first_cap_arc hF hperiod.1 hM hi hw
  have hv' : v ∈ RtFlowDataSpec.flowTransversalHeights M := hv.1
  have hw' : w ∈ RtFlowDataSpec.flowTransversalHeights M := hw.1
  have hpq : Disjoint P.trace Q.trace := by
    have hd := distinct_cap_trajectories hF (fun hh => he (hSinj hv' hw' hh))
      (show S v ∈ B from ⟨v, hv', rfl⟩) (show S w ∈ B from ⟨w, hw', rfl⟩) hpno hqno
    apply hd.mono
    · rintro z ⟨t, ht, rfl⟩
      exact ⟨t, by simpa [pa, pb] using ht, (hP t).symm⟩
    · rintro z ⟨t, ht, rfl⟩
      exact ⟨t, by simpa [qa, qb] using ht, (hQ t).symm⟩
  obtain ⟨r, hr, hrc, hlen⟩ := cap_geometry D η hgeom c
  have hrep (z : ℂ) (hz : z ∈ flowCap D c) :
      ∃ t ∈ Ioc (0 : ℝ) (2 * Real.pi), circleMap 0 r t = z := by
    rw [hrc, ← abs_of_pos hr, ← image_circleMap_Ioc] at hz
    exact hz
  obtain ⟨a, ha, hva⟩ := hrep _ ptg
  obtain ⟨b, hb, hwb⟩ := hrep _ qtg
  have hne : a ≠ b := by
    intro h
    have hw : P.path.target = Q.path.target := hva.symm.trans (h ▸ hwb)
    exact Set.disjoint_left.mp hpq ⟨P.path.b, ⟨P.path.ordered, le_rfl⟩, rfl⟩
      ⟨Q.path.b, ⟨Q.path.ordered, le_rfl⟩, hw.symm⟩
  have hcap : ∃ K : PiecewiseC1Path, K.path.source = P.path.target ∧
      K.path.target = Q.path.target ∧ PathSimple K ∧ K.trace ⊆ D.caps ∧
      K.trace ⊆ D.compactification \ flowPoleSet D ∧ |(K.integral form).im| ≤ E := by
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨K, hs, ht, hi, hc, hreg, hbound⟩ := cap_trace_path c hr hrc hperiod.1 hlen ha hb h
      exact ⟨K, hs.trans hva, ht.trans hwb, hi, hc, hreg, hbound⟩
    · obtain ⟨K, hs, ht, hi, hc, hreg, hbound⟩ := cap_trace_path c hr hrc hperiod.1 hlen hb ha h
      obtain ⟨K', hs', ht', hi', htr, hI⟩ := reverse_path K form hi (form_continuous hperiod.1 hreg)
      exact ⟨K', hs'.trans (ht.trans hva), ht'.trans (hs.trans hwb), hi',
        htr.symm ▸ hc, htr.symm ▸ hreg, by simpa [hI] using hbound⟩
  obtain ⟨K, ksrc, ktg, hk, hkc, hkreg, hkint⟩ := hcap
  obtain ⟨Q', qs', qt', hq', hqt', hqi'⟩ := reverse_path Q form hq (form_continuous hperiod.1 hqreg)
  obtain ⟨A, asrc, atg, hA, hAtr, hAi⟩ := join_simple P K form hp hk ksrc.symm
    (form_continuous hperiod.1 hpreg) (form_continuous hperiod.1 hkreg)
    (fun z hz => hpc z ⟨hz.1, hkc hz.2⟩)
  have haReg : A.trace ⊆ D.compactification \ flowPoleSet D :=
    hAtr.symm ▸ union_subset hpreg hkreg
  have hqReg' : Q'.trace ⊆ D.compactification \ flowPoleSet D := hqt'.symm ▸ hqreg
  obtain ⟨J, jsrc, jtg, hJ, hJtr, hJi⟩ := join_simple A Q' form hA hq'
    (atg.trans (ktg.trans qs'.symm)) (form_continuous hperiod.1 haReg)
    (form_continuous hperiod.1 hqReg') (by
      intro z hz
      have hqz : z ∈ Q.trace := hqt' ▸ hz.2
      rcases hAtr ▸ hz.1 with hpz | hkz
      · exact (Set.disjoint_left.mp hpq hpz hqz).elim
      · exact (hqc z ⟨hqz, hkc hkz⟩).trans (atg.trans ktg).symm)
  obtain ⟨L, _, _, lsrc, ltg, hl, hlSection, hlreg, hli⟩ :=
    transverse_path hF hperiod.1 hM hi (transversal_smooth hbox) hSinj hS hw' hv' (Ne.symm he)
      (a := 0)
  have hJreg : J.trace ⊆ D.compactification \ flowPoleSet D :=
    hJtr.symm ▸ union_subset haReg hqReg'
  have hjv : J.path.source = S v := jsrc.trans (asrc.trans psrc)
  have hjw : J.path.target = S w := jtg.trans (qt'.trans qsrc)
  obtain ⟨R, hR, hJordan, hRtr, hRi⟩ := join_jordan J L form hJ hl
    (hjw.trans lsrc.symm) (ltg.trans hjv.symm)
    (fun hh => he (hSinj hv' hw' (hjv.symm.trans (hh.trans hjw))))
    (form_continuous hperiod.1 hJreg) (form_continuous hperiod.1 hlreg) (by
      intro z hz
      have hzB : z ∈ B := hlSection hz.2
      rcases hJtr ▸ hz.1 with haz | hq'z
      · rcases hAtr ▸ haz with hpz | hkz
        · exact Or.inl ((hpSection z ⟨hpz, hzB⟩).trans (jsrc.trans asrc).symm)
        · exact (Set.disjoint_left.mp hdis (hkc hkz) hzB).elim
      · exact Or.inr ((hqSection z ⟨hqt' ▸ hq'z, hzB⟩).trans (jtg.trans qt').symm))
  have hreg : R.trace ⊆ D.compactification \ flowPoleSet D :=
    hRtr.symm ▸ union_subset hJreg hlreg
  have hbound := hperiod.2.2 R hR hJordan (fun z hz => (hreg hz).1)
    (Set.disjoint_left.mpr (fun _ hz hp => (hreg hz).2 hp))
  change |(R.integral form).im| ≤ E at hbound
  change (P.integral form).im = 0 at hpint
  change (Q.integral form).im = 0 at hqint
  change (L.integral form).im = v - w at hli
  rw [hRi, hJi, hAi, hqi'] at hbound
  simp only [Complex.add_im, Complex.neg_im, hpint, hqint, hli, add_zero, neg_zero, zero_add] at hbound
  rw [Real.dist_eq]
  have htri := abs_sub ((K.integral form).im + (v - w)) ((K.integral form).im)
  have hidentity : (K.integral form).im + (v - w) - (K.integral form).im = v - w := by ring
  rw [hidentity] at htri
  exact htri.trans (by linarith)

end YeChenII
