import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSlabFlow
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Flow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

namespace JointTopology.Shell
open SmoothManifolds ModelData AtlasData TangentBundleData VectorFieldData MaximalFlowData
  Set Filter Topology
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : AtlasData.SmoothManifold n .euclidean M} {T : TangentBundleStructure S}
    {X : SmoothField T} {F : CurveFamily M} (H : IsMaximalFamily X F)
    {K B : Set M} {f : M → ℝ} {b : ℝ} (D : Data S F K B f b)

private def times (F : CurveFamily M) (K : Set M) (p : M) : Set ℝ :=
  {t | t ∈ (F.interval p).carrier ∧ F.curve p t ∈ K}

include H in
private theorem curveCont (p : M) {t : ℝ} (ht : t ∈ (F.interval p).carrier) :
    ContinuousAt (F.curve p) t :=
  (H p).2.2.1.1.continuousAt ((F.interval p).isOpen.mem_nhds ht)

include H D

private theorem height (p : M) {t : ℝ} (ht : t ∈ (F.interval p).carrier) :
    f (F.curve p t) = f p + t := by
  have hd : ∀ s ∈ (F.interval p).carrier,
      HasDerivAt (fun r => f (F.curve p r) - r) 0 s := by
    intro s hs
    have h := (D.speed p s hs).sub (hasDerivAt_id' s)
    rw [sub_self] at h
    exact h
  have he := (F.interval p).ordConnected.convex.is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := fun r => f (F.curve p r) - r)
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [fderivWithin_of_isOpen (F.interval p).isOpen hs, (hd s hs).hasFDerivAt.fderiv]
      simp) ht (H p).1
  simpa [(H p).2.1, sub_eq_iff_eq_add] using he

private theorem closedTimes (p : M) : IsClosed (times F K p) := by
  let _ := S.topologicalManifold.hausdorff
  obtain ⟨δ, hd, hδ⟩ := (Flow.continuation X F H K D.compact).1
  apply isClosed_of_closure_subset
  intro t ht
  have hf := mem_closure_iff_frequently.mp ht
  obtain ⟨s, hs, hst⟩ := (hf.and_eventually
    (Ioo_mem_nhds (show t - δ < t by linarith) (show t < t + δ by linarith))).exists
  obtain ⟨hr, hl⟩ := hδ p s hs.1 hs.2
  have hi := (F.interval p).ordConnected.out hl hr
    (show t ∈ Icc (s - δ) (s + δ) from ⟨by linarith [hst.2], by linarith [hst.1]⟩)
  exact ⟨hi, D.compact.isClosed.mem_of_frequently_of_tendsto
    (hf.mono fun _ h => h.2) (curveCont H p hi)⟩

private theorem crossing (p : M) {t : ℝ} (ht : t ∈ (F.interval p).carrier)
    (hb : F.curve p t ∈ B) :
    ∀ᶠ s in 𝓝[≠] t, F.curve p s ∈ K ↔ t < s := by
  obtain ⟨r,d,hd,hder,hr,_⟩ := D.inward p t ht hb
  have hz := hr.self_of_nhds.2.mp hb
  filter_upwards [((hasDerivAt_iff_tendsto_slope.mp hder).eventually (lt_mem_nhds hd)),
    Eventually.filter_mono nhdsWithin_le_nhds ((curveCont H p ht).eventually hr),
    self_mem_nhdsWithin] with s hs hq hn
  rw [hq.1]
  rw [slope_def_field] at hs
  simp only [hz, sub_zero] at hs
  rcases div_pos_iff.mp hs with h | h
  · exact iff_of_true h.1.le (sub_pos.mp h.2)
  · exact iff_of_false (not_le.mpr h.1) (not_lt.mpr (sub_neg.mp h.2).le)

private theorem forward (p : M) {a : ℝ} (ha : a ∈ times F K p) :
    Icc a (b - f p) ⊆ times F K p := by
  apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    ((closedTimes H D p).inter isClosed_Icc) ha
  rintro t ⟨ht, _, hlt⟩
  have hi := (F.interval p).isOpen.mem_nhds ht.1
  by_cases hb : F.curve p t ∈ B
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hi,
      (crossing H D p ht.1 hb).filter_mono (nhdsGT_le_nhdsNE t),
      self_mem_nhdsWithin] with s hs hq hst
    exact ⟨hs, hq.mpr hst⟩
  · apply mem_nhdsWithin_of_mem_nhds
    filter_upwards [hi, (curveCont H p ht.1).eventually (D.away _ ht.2 hb),
      gt_mem_nhds hlt] with s hs hq hst
    exact ⟨hs, hq.mpr (by rw [height H D p hs]; linarith)⟩

private theorem hitLeast (p : M) {t : ℝ} (ht : t ∈ (F.interval p).carrier)
    (hb : F.curve p t ∈ B) : IsLeast (times F K p) t := by
  refine ⟨⟨ht, D.sub hb⟩, ?_⟩
  intro a ha
  by_contra! h
  have hu := D.below _ hb
  rw [height H D p ht] at hu
  obtain ⟨s, hs, hsa, hst⟩ := (((crossing H D p ht hb).filter_mono
    (nhdsLT_le_nhdsNE t)).and ((eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds h)).and self_mem_nhdsWithin)).exists
  change s < t at hst
  exact (not_lt.mpr hst.le) (hs.mp (forward H D p ha ⟨hsa.le, by linarith⟩).2)

private theorem backward (p : M) (hp : p ∈ K) :
    ∃ t : ℝ, t ≤ 0 ∧ t ∈ (F.interval p).carrier ∧ F.curve p t ∈ B := by
  have hz : 0 ∈ times F K p := ⟨(H p).1, by rwa [(H p).2.1]⟩
  obtain ⟨q, _, hq⟩ := D.compact.exists_isMinOn ⟨p,hp⟩ D.continuous.continuousOn
  have hc : IsCompact (times F K p) := by
    apply (isCompact_Icc (a := f q - f p) (b := b - f p)).of_isClosed_subset
      (closedTimes H D p)
    intro s hs
    have hl : f q ≤ f (F.curve p s) := hq hs.2
    have hu := D.upper _ hs.2
    rw [height H D p hs.1] at hl hu
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, ht⟩ := hc.exists_isLeast ⟨0,hz⟩
  refine ⟨t, ht.2 hz, ht.1.1, ?_⟩
  by_contra hb
  have hu := D.upper _ ht.1.2
  rw [height H D p ht.1.1] at hu
  have he : ∀ᶠ s in 𝓝[<] t, s ∈ times F K p := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((F.interval p).isOpen.mem_nhds ht.1.1),
      ((curveCont H p ht.1.1).eventually (D.away _ ht.1.2 hb)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hq hst
    change s < t at hst
    exact ⟨hs, hq.mpr (by rw [height H D p hs]; linarith)⟩
  obtain ⟨s,hs,hst⟩ := (he.and self_mem_nhdsWithin).exists
  exact (not_lt.mpr (ht.2 hs)) hst

omit D in
private theorem reverseTime (p : M) {t : ℝ} (ht : t ∈ (F.interval p).carrier) :
    -t ∈ (F.interval (F.curve p t)).carrier ∧ F.curve (F.curve p t) (-t) = p := by
  obtain ⟨hI,hc⟩ := Flow.flow.2.2.1 S T X F H p t ht
  have hz : t + -t ∈ (F.interval p).carrier := by simpa using (H p).1
  rw [hI, hc _ hz, add_neg_cancel, (H p).2.1]
  exact ⟨hz,rfl⟩

private theorem tubeMem (w : tube B f b) : w.val.1 ∈ times F K w.val.2 :=
  forward H D _ (a := 0) ⟨(H _).1, by rw [(H _).2.1]; exact D.sub w.property.1⟩
    w.property.2

private theorem chartHomeo :
    ∃ E : tube B f b ≃ₜ K, ∀ w, (E w).val = flow F w.val := by
  let _ := S.topologicalManifold.hausdorff
  let A : tube B f b → K := fun w => ⟨flow F w.val, (tubeMem H D w).2⟩
  have rev (w : tube B f b) :
      -w.val.1 ∈ (F.interval (A w).val).carrier ∧
      F.curve (A w).val (-w.val.1) = w.val.2 :=
    reverseTime H _ (tubeMem H D w).1
  have inj : Function.Injective A := by
    intro v w h
    obtain ⟨hv,ev⟩ := rev v
    rw [h] at hv ev
    obtain ⟨hw,ew⟩ := rev w
    have eq := (hitLeast H D _ hv (ev.symm ▸ v.property.1)).unique
      (hitLeast H D _ hw (ew.symm ▸ w.property.1))
    rw [eq] at ev
    exact Subtype.ext (Prod.ext (neg_injective eq) (ev.symm.trans ew))
  have surj : Function.Surjective A := by
    intro p
    obtain ⟨t,ht,hi,hb⟩ := backward H D _ p.property
    refine ⟨⟨(-t, F.curve p.val t), hb, neg_nonneg.mpr ht, ?_⟩,
      Subtype.ext (reverseTime H _ hi).2⟩
    change -t ≤ b - f (F.curve p.val t)
    rw [height H D _ hi]
    linarith [D.upper _ p.property]
  have ca : Continuous A := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro w
    exact ((Flow.flow.2.1 S T X F H).2 w.val (tubeMem H D w).1).1.comp
      continuous_subtype_val.continuousAt
  have compactTube : IsCompact (tube B f b) := by
    obtain ⟨m,hm⟩ := (D.face.image D.continuous).bddBelow
    apply ((isCompact_Icc (a := (0 : ℝ)) (b := b - m)).prod D.face).of_isClosed_subset
    · exact (D.face.isClosed.preimage continuous_snd).inter
        ((isClosed_le continuous_const continuous_fst).inter
          (isClosed_le continuous_fst (continuous_const.sub (D.continuous.comp continuous_snd))))
    · intro w hw
      exact ⟨⟨hw.2.1, hw.2.2.trans (sub_le_sub_left (hm ⟨_,hw.1,rfl⟩) b)⟩,hw.1⟩
  let _ := isCompact_iff_compactSpace.mp compactTube
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective A ⟨inj,surj⟩) ca,
    fun _ => rfl⟩

omit H D in
private theorem localRoot {G : ModelData.Euclidean n × ℝ → ℝ}
    {x : ModelData.Euclidean n} {t d : ℝ}
    (hnear : ∀ᶠ v in 𝓝 (x,t), ContDiffAt ℝ (⊤ : ℕ∞) G v)
    (hd : HasDerivAt (fun s => G (x,s)) d t) (hp : 0 < d) :
    ∃ (g : ModelData.Euclidean n → ℝ) (W : Set (ModelData.Euclidean n)),
      IsOpen W ∧ x ∈ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
      ∀ᶠ v in 𝓝 (x,t), G v = G (x,t) → g v.1 = v.2 := by
  have hg := hnear.self_of_nhds
  have hn : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hv := (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  have he := ((hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hv).unique hd
  let L := fderiv ℝ G (x,t) ∘L ContinuousLinearMap.inr ℝ (ModelData.Euclidean n) ℝ
  have h1 : L 1 = d := he
  have hi : L.IsInvertible := by
    refine ⟨(Units.mk0 d hp.ne') • ContinuousLinearEquiv.refl ℝ ℝ, ?_⟩
    apply ContinuousLinearMap.ext
    intro a
    change d * a = L a
    rw [← h1, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  let ψ := hg.implicitFunction hn hi
  have hiff := hg.eventually_apply_eq_iff_implicitFunction hn hi
  have htend : Tendsto ψ (𝓝 x) (𝓝 t) := by
    have h : ContinuousAt ψ x := (hg.contDiffAt_implicitFunction hn hi).continuousAt
    have h0 : ψ x = t := hg.implicitFunction_apply_self hn hi
    exact h0 ▸ h.tendsto
  have graph : Tendsto (fun y => (y, ψ y)) (𝓝 x) (𝓝 (x,t)) :=
    tendsto_id.prodMk_nhds htend
  have inv : ∀ᶠ v in 𝓝 (x,t),
      (fderiv ℝ G v ∘L ContinuousLinearMap.inr ℝ (ModelData.Euclidean n) ℝ).IsInvertible :=
    ((hg.continuousAt_fderiv hn).clm_comp
      (continuousAt_const (y := ContinuousLinearMap.inr ℝ (ModelData.Euclidean n) ℝ))).eventually
      hi.eventually_nhds
  -- Recenter at each nearby root. Its local branch agrees with ψ by uniqueness.
  have smooth : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) ψ y := by
    filter_upwards [graph.eventually hnear, graph.eventually inv,
      graph.eventually hiff.eventually_nhds, hg.eventually_apply_implicitFunction hn hi]
      with y hy iy uy ey
    apply (hy.contDiffAt_implicitFunction hn iy).congr_of_eventuallyEq
    let φ := hy.implicitFunction hn iy
    have hφ : ContinuousAt φ y := (hy.contDiffAt_implicitFunction hn iy).continuousAt
    have eφ : φ y = ψ y := hy.implicitFunction_apply_self hn iy
    have htφ : Tendsto φ (𝓝 y) (𝓝 (ψ y)) := eφ ▸ hφ.tendsto
    have gr : Tendsto (fun z => (z, φ z)) (𝓝 y) (𝓝 (y,ψ y)) :=
      tendsto_id.prodMk_nhds htφ
    filter_upwards [gr.eventually uy, hy.eventually_apply_implicitFunction hn iy] with z hz ez
    exact hz.mp (ez.trans ey)
  obtain ⟨W,hw,ho,hx⟩ := eventually_nhds_iff.mp smooth
  exact ⟨ψ,W,ho,hx,fun y hy => (hw y hy).contDiffWithinAt,
    hiff.mono fun _ h => h.mp⟩

private theorem smoothHit (τ : K → ℝ) (hc : Continuous τ)
    (hit : ∀ q : K, F.curve q.val (τ q) ∈ B) (p : K)
    (ht : τ p ∈ (F.interval p.val).carrier)
    (e : ModelData.ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (hp : p.val ∈ e.source) :
    ∃ (g : ModelData.Euclidean n → ℝ) (W : Set (ModelData.Euclidean n)),
      IsOpen W ∧ (e p.val).val ∈ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) g W ∧
      ∀ᶠ q in 𝓝 p, g (e q.val).val = τ q := by
  obtain ⟨r,d,hd,hder,hr,c,g,hc',hz,U,ho,hu,hg,heq⟩ := D.inward _ _ ht (hit p)
  have hsm := (Flow.flow.2.1 S T X F H).2 (τ p,p.val) ht
  obtain ⟨V,hv,hv',A,ha,ha'⟩ := hsm.2 e he c hc' hp hz
  let x := (e p.val).val
  let G := fun v : ModelData.Euclidean n × ℝ => g (A (v.2,v.1))
  have hA : ContDiffAt ℝ (⊤ : ℕ∞) A (τ p,x) := ha.contDiffAt (hv.mem_nhds hv')
  have hU : A (τ p,x) ∈ U := by
    have h : A (τ p,x) = (c (F.curve p.val (τ p))).val := ha'.eq_of_nhds
    rwa [h]
  have hG : ∀ᶠ v in 𝓝 (x,τ p), ContDiffAt ℝ (⊤ : ℕ∞) G v := by
    have swap : Tendsto (fun v : ModelData.Euclidean n × ℝ => (v.2,v.1))
        (𝓝 (x,τ p)) (𝓝 (τ p,x)) :=
      continuous_snd.continuousAt.prodMk_nhds continuous_fst.continuousAt
    filter_upwards [swap (hv.mem_nhds hv'),
      swap (hA.continuousAt (ho.mem_nhds hU))] with v hvv huu
    exact ((hg.contDiffAt (ho.mem_nhds huu)).comp _ (ha.contDiffAt (hv.mem_nhds hvv))).comp
      (f := fun w : ModelData.Euclidean n × ℝ => (w.2,w.1)) v
      (contDiffAt_snd.prodMk contDiffAt_fst)
  have eq : ∀ᶠ w in 𝓝 (τ p,p.val), G ((e w.2).val,w.1) = r (flow F w) := by
    filter_upwards [ha', hsm.1.eventually heq] with w h k
    exact (congrArg g h).trans k
  have hD : HasDerivAt (fun s => G (x,s)) d (τ p) := by
    apply hder.congr_of_eventuallyEq
    have htend : Tendsto (fun s => (s,p.val)) (𝓝 (τ p)) (𝓝 (τ p,p.val)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact htend.eventually eq
  obtain ⟨ψ,W,hW,hw,hψ,hroot⟩ := localRoot hG hD hd
  refine ⟨ψ,W,hW,hw,hψ,?_⟩
  have h1 : Tendsto (fun q : K => (τ q,q.val)) (𝓝 p) (𝓝 (τ p,p.val)) :=
    (hc.prodMk continuous_subtype_val).continuousAt
  have h2 : Tendsto (fun q : K => ((e q.val).val,τ q)) (𝓝 p) (𝓝 (x,τ p)) :=
    (continuous_subtype_val.continuousAt.comp
      ((e.continuousAt hp).comp continuous_subtype_val.continuousAt)).prodMk_nhds
      hc.continuousAt
  filter_upwards [h2.eventually hroot, h1.eventually eq,
    h1.eventually (hsm.1.eventually hr)] with q hq hq' hq''
  apply hq
  exact hq'.trans (((hq''.2.mp (hit q)).trans (hr.self_of_nhds.2.mp (hit p)).symm).trans
    eq.self_of_nhds.symm)

omit H D in
theorem coordinates : coordinatesType.{u} := by
  intro n M inst S T X F H K B f b D
  obtain ⟨E,hE⟩ := chartHomeo H D
  refine ⟨?_, E, ?_, ?_⟩
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    have hz := (E.symm ⟨p,hp⟩).property.1
    exact (Set.nonempty_iff_ne_empty.mp ⟨_,hz⟩) h
  · intro w
    have hw := (tubeMem H D w).1
    exact ⟨hw, (Flow.flow.2.1 S T X F H).2 _ hw, hE w,
      by rw [hE]; exact height H D _ hw⟩
  · let τ : K → ℝ := fun p => -(E.symm p).val.1
    have hc : Continuous τ :=
      (continuous_fst.comp (continuous_subtype_val.comp E.symm.continuous)).neg
    have hrev (p : K) : τ p ∈ (F.interval p.val).carrier ∧
        F.curve p.val (τ p) = (E.symm p).val.2 := by
      have hr := reverseTime H _ (tubeMem H D (E.symm p)).1
      have he : F.curve (E.symm p).val.2 (E.symm p).val.1 = p.val :=
        (hE _).symm.trans (congrArg Subtype.val (E.apply_symm_apply p))
      rw [he] at hr
      exact hr
    have hit (p : K) : F.curve p.val (τ p) ∈ B := by
      rw [(hrev p).2]
      exact (E.symm p).property.1
    intro p
    refine ⟨(hrev p).1, (Flow.flow.2.1 S T X F H).2 _ (hrev p).1, (hrev p).2.symm, ?_⟩
    intro e he hp
    obtain ⟨g,W,hW,hw,hg,heq⟩ := smoothHit H D τ hc hit p (hrev p).1 e he hp
    refine ⟨_,W,hW,hw,hg.neg,?_⟩
    filter_upwards [heq] with q hq
    exact (congrArg Neg.neg hq).trans (neg_neg _)

end JointTopology.Shell
