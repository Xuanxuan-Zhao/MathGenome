import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BMetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

noncomputable section
open Bundle Set Filter Topology
open scoped Bundle
namespace JointTopology.Bundles
variable {𝕜 : Type} [RCLike 𝕜] {X : Type*} [TopologicalSpace X]
  (V W : VBundle 𝕜 X)

private theorem average_cont {ι Y : Type*} [TopologicalSpace Y]
    (ρ : PartitionOfUnity ι X univ) (p : Y → X) (hp : Continuous p)
    (g : ι → Y → 𝕜) (hg : ∀ i y, p y ∈ tsupport (ρ i) → ContinuousAt (g i) y) :
    Continuous fun y => ∑ i ∈ ρ.finsupport (p y), ρ i (p y) • g i y := by
  have eq (y : Y) := ρ.sum_finsupport_smul_eq_finsum (x₀ := p y) (fun i _ => g i y)
  simp only [eq]
  apply continuous_finsum
  · intro i
    apply continuous_of_tsupport
    intro y hy
    exact ((ρ i).continuous.comp hp).continuousAt.smul (hg i y
      (hp.closure_preimage_subset (Function.support (ρ i))
        (tsupport_smul_subset_left (fun y => ρ i (p y)) (g i) hy)))
  · exact (ρ.locallyFinite.preimage_continuous hp).subset fun i =>
      Function.support_smul_subset_left (fun y => ρ i (p y)) (g i)

private theorem pair_pos {d : ℕ} (v : Fin d → 𝕜) (hv : v ≠ 0) :
    0 < RCLike.re (Frames.pairing v v) := by
  unfold Frames.pairing
  simp only [map_sum, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) _⟩

private theorem coord_cont (e : Frames.Chart V) [e.IsLinear 𝕜] (p : V.Total)
    (h : p.1 ∈ e.baseSet) :
    ContinuousAt (fun q : V.Total => V.standard (e.linearMapAt 𝕜 q.1 q.2)) p := by
  have hs : p ∈ e.source := e.mem_source.mpr h
  apply (V.standard.continuous.continuousAt.comp
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hs)).snd).congr
  filter_upwards [e.open_source.mem_nhds hs] with q hq
  simp only [Function.comp_apply, e.coe_linearMapAt_of_mem (R := 𝕜) (e.mem_source.mp hq)]

set_option maxHeartbeats 500000 in
theorem exists_bundleMetric : MetricSpec.existence := by
  intro 𝕜 _ X _ V h
  obtain ⟨ι,U,⟨_,_,ρ,hρ⟩,he⟩ := h
  choose e he hu using he
  let : ∀ i, (e i).IsLinear 𝕜 := he
  let L (i : ι) (x : X) := V.standard.toLinearEquiv.toLinearMap.comp ((e i).linearMapAt 𝕜 x)
  let B (i : ι) (x : X) (u v : V.E x) := Frames.pairing (L i x u) (L i x v)
  have mem (x : X) (i : ι) (hi : i ∈ ρ.finsupport x) : x ∈ (e i).baseSet := by
    rw [hu]
    exact hρ i (subset_closure ((ρ.mem_finsupport x).mp hi))
  refine ⟨⟨fun x u v => ∑ i ∈ ρ.finsupport x, ρ i x • B i x u v, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x u v
    simp only [B, Frames.pairing, star_sum, star_smul, star_trivial, star_mul, star_star]
  · intro x u v w
    simp only [B, Frames.pairing, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, smul_add]
  · intro x u c v
    simp only [B, Frames.pairing, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      RCLike.real_smul_eq_coe_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intros
    ring
  · intro x u hu'
    simp only [map_sum, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    obtain ⟨j,hj⟩ := ρ.exists_pos (mem_univ x)
    refine Finset.sum_pos (fun i hi => mul_pos (lt_of_le_of_ne (ρ.nonneg i x)
      (Ne.symm ((ρ.mem_finsupport x).mp hi))) (pair_pos _ ?_))
      ⟨j, (ρ.mem_finsupport x).mpr hj.ne'⟩
    change V.standard ((e i).linearMapAt 𝕜 x u) ≠ 0
    rw [(e i).linearMapAt_def_of_mem (R := 𝕜) (mem x i hi)]
    exact (map_ne_zero_iff _ V.standard.injective).mpr
      ((map_ne_zero_iff _ ((e i).linearEquivAt 𝕜 x (mem x i hi)).injective).mpr hu')
  · have hd := (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous
    refine average_cont ρ (fun p : (V.sum V).Total => p.1)
      (FiberBundle.continuous_proj _ _) (fun i p => B i p.1 p.2.1 p.2.2) ?_
    intro i p hp
    have hx : p.1 ∈ (e i).baseSet := by rw [hu]; exact hρ i hp
    have h1 := (coord_cont V (e i) ⟨p.1,p.2.1⟩ hx).comp (x := p) hd.fst.continuousAt
    have h2 := (coord_cont V (e i) ⟨p.1,p.2.2⟩ hx).comp (x := p) hd.snd.continuousAt
    have hc : Continuous (fun z : (Fin V.rank → 𝕜) × (Fin V.rank → 𝕜) =>
        Frames.pairing z.1 z.2) := by
      unfold Frames.pairing
      fun_prop
    exact hc.continuousAt.comp (h1.prodMk h2)

private theorem metric_left (m : V.Metric) (x : X) (c : 𝕜) (v w : V.E x) :
    m.inner x (c • v) w = star c * m.inner x v w := by
  rw [← m.symm x w, m.smul, star_mul, m.symm, mul_comm]

private theorem proportional (h : V.rank = 1) (m : V.Metric) (n : W.Metric)
    (f : V.Iso W) (x : X) :
    ∃ q : ℝ, 0 < q ∧ ∀ v w, m.inner x v w =
      (q : 𝕜) * n.inner x (f.equiv x v) (f.equiv x w) := by
  have hd : Module.finrank 𝕜 (V.E x) = 1 :=
    (VectorBundle.continuousLinearEquivAt 𝕜 V.F V.E x).toLinearEquiv.finrank_eq.trans h
  have := Module.nontrivial_of_finrank_pos (hd ▸ (by decide : 0 < (1 : ℕ)) : 0 < Module.finrank 𝕜 (V.E x))
  obtain ⟨u, hu⟩ := exists_ne (0 : V.E x)
  have hn := n.pos x _ ((map_ne_zero_iff _ (f.equiv x).injective).mpr hu)
  let a := RCLike.re (m.inner x u u)
  let b := RCLike.re (n.inner x (f.equiv x u) (f.equiv x u))
  refine ⟨a / b, div_pos (m.pos x u hu) hn, ?_⟩
  have he : m.inner x u u = ((a / b : ℝ) : 𝕜) * n.inner x (f.equiv x u) (f.equiv x u) := by
    have ha : (a : 𝕜) = m.inner x u u := RCLike.conj_eq_iff_re.mp (m.symm _ _ _)
    have hb : (b : 𝕜) = n.inner x (f.equiv x u) (f.equiv x u) :=
      RCLike.conj_eq_iff_re.mp (n.symm _ _ _)
    rw [← hb, ← RCLike.ofReal_mul, div_mul_cancel₀ _ hn.ne', ha]
  intro v w
  obtain ⟨c,rfl⟩ := exists_smul_eq_of_finrank_eq_one hd hu v
  obtain ⟨d,rfl⟩ := exists_smul_eq_of_finrank_eq_one hd hu w
  rw [metric_left, m.smul, he, map_smul, map_smul, metric_left, n.smul]
  ring

private theorem diag_cont (m : V.Metric) :
    Continuous fun p : V.Total => RCLike.re (m.inner p.1 p.2 p.2) := by
  have hd : Continuous (fun p : V.Total => (⟨p.1,p.2,p.2⟩ : (V.sum V).Total)) :=
    (FiberBundle.Prod.isInducing_diag V.F V.E V.F V.E).continuous_iff.mpr
      (continuous_id.prodMk continuous_id)
  exact RCLike.continuous_re.comp (m.continuous.comp hd)

private theorem factor_cont (h : V.rank = 1) (m : V.Metric) (n : W.Metric)
    (f : V.Iso W) (q : X → ℝ) (hq : ∀ x v w, m.inner x v w =
      (q x : 𝕜) * n.inner x (f.equiv x v) (f.equiv x w)) : Continuous q := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank 𝕜 V.F from
    (show 0 < V.rank by rw [h]; decide))
  obtain ⟨u,hu⟩ := exists_ne (0 : V.F)
  let e := trivializationAt V.F V.E x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let s (y : X) := e.symm y u
  have hs : ContinuousAt (fun y => (⟨y,s y⟩ : V.Total)) x :=
    (e.continuousOn_symm.continuousAt
      ((e.open_baseSet.prod isOpen_univ).mem_nhds (show (x,u) ∈ e.baseSet ×ˢ univ from
        ⟨hx,mem_univ _⟩))).comp (f := fun y : X => (y,u)) (x := x) (continuousAt_id.prodMk continuousAt_const)
  have hn : s x ≠ 0 :=
    (map_ne_zero_iff _ (e.linearEquivAt 𝕜 x hx).symm.injective).mpr hu
  let a y := RCLike.re (m.inner y (s y) (s y))
  let b y := RCLike.re (n.inner y (f.equiv y (s y)) (f.equiv y (s y)))
  have ha : ContinuousAt a x := (diag_cont V m).continuousAt.comp hs
  have hb : ContinuousAt b x := (diag_cont W n).continuousAt.comp (f.continuous.continuousAt.comp hs)
  have hb0 : b x ≠ 0 := (n.pos x _ ((map_ne_zero_iff _ (f.equiv x).injective).mpr hn)).ne'
  apply (ha.div hb hb0).congr
  filter_upwards [hb.eventually_ne hb0] with y hy
  change a y / b y = q y
  exact (div_eq_iff hy).mpr (by unfold a b; rw [hq, RCLike.re_ofReal_mul])

private theorem scale_cont (c : X → 𝕜) (hc : Continuous c) :
    Continuous (fun p : V.Total => (⟨p.1, c p.1 • p.2⟩ : V.Total)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hp := FiberBundle.continuous_proj V.F V.E
  refine (FiberBundle.continuousAt_totalSpace V.F _).mpr ⟨hp.continuousAt, ?_⟩
  let e := trivializationAt V.F V.E p.1
  have hs : p ∈ e.source := e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  apply ((hc.comp hp).continuousAt.smul
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hs)).snd).congr
  filter_upwards [e.open_source.mem_nhds hs] with y hy
  exact ((e.linear 𝕜 (e.mem_source.mp hy)).map_smul (c y.1) y.2).symm

theorem rescale_lineIso : MetricSpec.rescaling := by
  intro 𝕜 _ X _ V W h m n f
  choose q hpos hq using proportional V W h m n f
  let r : C(X,ℝ) := ⟨fun x => Real.sqrt (q x), (factor_cont V W h m n f q hq).sqrt⟩
  have hr (x : X) : 0 < r x := Real.sqrt_pos.2 (hpos x)
  let c (x : X) : 𝕜 := r x
  have hc : Continuous c := RCLike.continuous_ofReal.comp r.continuous
  have hn (x : X) : c x ≠ 0 := RCLike.ofReal_ne_zero.mpr (hr x).ne'
  let g : V.Iso W := {
    equiv := fun x => (f.equiv x).trans (LinearEquiv.smulOfNeZero 𝕜 (W.E x) (c x) (hn x))
    continuous := (scale_cont W c hc).comp f.continuous
    continuous_inv := f.continuous_inv.comp (scale_cont W _ (hc.inv₀ hn)) }
  refine ⟨r, g, hr, fun _ _ => rfl, ?_⟩
  intro x v w
  change n.inner x ((r x : 𝕜) • f.equiv x v) ((r x : 𝕜) • f.equiv x w) = _
  have hs : (r x)^2 = q x := Real.sq_sqrt (hpos x).le
  rw [metric_left, n.smul, RCLike.star_def, RCLike.conj_ofReal, ← mul_assoc,
    ← sq, ← RCLike.ofReal_pow, hs, hq]

private theorem pullNumerableCover {ι Y : Type*} [TopologicalSpace Y]
    {U : ι → Set X} (h : NumerableCover U) (f : Y → X) (hf : Continuous f) :
    NumerableCover (fun i => f ⁻¹' U i) := by
  obtain ⟨ho, hc, ρ, hρ⟩ := h
  let σ : PartitionOfUnity ι Y univ := {
    toFun := fun i => ⟨fun y => ρ i (f y), (ρ i).continuous.comp hf⟩
    locallyFinite' := ρ.locallyFinite.preimage_continuous hf
    nonneg' := fun i y => ρ.nonneg i (f y)
    sum_eq_one' := fun y _ => ρ.sum_eq_one (mem_univ (f y))
    sum_le_one' := fun y => ρ.sum_le_one (f y) }
  refine ⟨fun i => (ho i).preimage hf, fun y => hc (f y), σ, ?_⟩
  intro i y hy
  exact hρ i (hf.closure_preimage_subset (Function.support (ρ i)) hy)

universe u
private theorem metricFromCover {ι : Type u} {Y : Type u} [TopologicalSpace Y]
    (A : VBundle 𝕜 Y) {U : ι → Set Y} (h : NumerableCover U)
    (charts : ∀ i, (U i).Nonempty →
      ∃ e : Frames.Chart A, e.IsLinear 𝕜 ∧ e.baseSet = U i) :
    Nonempty A.Metric := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ⟨⟨fun _ _ _ => 0, by simp, by simp, by simp, fun x => isEmptyElim x, ?_⟩⟩
    exact continuous_const
  apply exists_bundleMetric A
  refine ⟨ι, U, h, fun i => ?_⟩
  by_cases hi : (U i).Nonempty
  · exact charts i hi
  · let e := trivializationAt A.F A.E (Classical.choice hY)
    refine ⟨e.restrOpen ∅ isOpen_empty, ⟨fun x hx => False.elim hx.2⟩, ?_⟩
    change e.baseSet ∩ ∅ = U i
    rw [inter_empty, Set.not_nonempty_iff_eq_empty.mp hi]

theorem exists_bundleMetricOnPieces : MetricSpec.existenceOnPieces := by
  intro 𝕜 _ X _ D h
  obtain ⟨ι, U, hU, charts⟩ := h
  have hm (n : ℕ) : Nonempty (D.piece n).Metric :=
    metricFromCover (D.piece n) (pullNumerableCover hU Subtype.val continuous_subtype_val)
      (fun i => charts i n)
  let m := fun n => Classical.choice (hm n)
  exact ⟨m, continuous_sigma_iff.mpr fun n => (m n).continuous⟩

end JointTopology.Bundles
