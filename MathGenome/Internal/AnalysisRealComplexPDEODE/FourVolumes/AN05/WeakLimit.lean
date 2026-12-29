import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.WeakLimit
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
open MeasureTheory TopologicalSpace Filter InnerProductSpace
open scoped ENNReal Topology
namespace FourVolumes.AN05.WeakLimit

private theorem simultaneous (H : ℕ → Type) [∀ k, NormedAddCommGroup (H k)]
    [∀ k, InnerProductSpace ℝ (H k)] [∀ k, CompleteSpace (H k)]
    (x : ∀ k, ℕ → H k) (C : ℕ → ℝ) (h : ∀ k i, ‖x k i‖ ≤ C k) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ k, ∃ y, Weak (x k ∘ s) y := by
  let V (k : ℕ) := (Submodule.span ℝ (Set.range (x k))).topologicalClosure
  have sep (k : ℕ) : SeparableSpace (V k) :=
    (Set.countable_range (x k)).isSeparable.span.closure.separableSpace
  have complete (k : ℕ) : CompleteSpace (V k) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let u (k i : ℕ) : V k := ⟨x k i, Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self i))⟩
  let B (k : ℕ) : Set (WeakDual ℝ (V k)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (C k)
  have hc (k : ℕ) : IsCompact (B k) := WeakDual.isCompact_closedBall _ _
  have compact (k : ℕ) : CompactSpace (B k) := isCompact_iff_compactSpace.mp (hc k)
  have metric (k : ℕ) : MetrizableSpace (B k) :=
    WeakDual.metrizable_of_isCompact ℝ (V k) _ (hc k)
  let a (i k : ℕ) : B k := ⟨StrongDual.toWeakDual (toDual ℝ (V k) (u k i)), by
    change dist (toDual ℝ (V k) (u k i)) 0 ≤ C k
    rw [dist_zero_right, LinearIsometryEquiv.norm_map]
    exact h k i⟩
  obtain ⟨b,s,hs,ht⟩ := CompactSpace.tendsto_subseq a
  refine ⟨s,hs,fun k => ?_⟩
  let y := (toDual ℝ (V k)).symm (WeakDual.toStrongDual (b k).val)
  refine ⟨(y : H k), fun L => ?_⟩
  obtain ⟨v,hv⟩ := (toDual ℝ (V k)).surjective (L.comp (V k).subtypeL)
  have t := ((WeakDual.eval_continuous v).comp continuous_subtype_val).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp ht k)
  change Tendsto (fun i => inner ℝ (u k (s i)) v) atTop
    (𝓝 (WeakDual.toStrongDual (b k).val v)) at t
  have e : ∀ w : V k, inner ℝ w v = L w := by
    intro w
    rw [real_inner_comm, ← toDual_apply_apply, hv]
    rfl
  rw [← toDual_symm_apply] at t
  simp only [e] at t
  exact t

theorem extract : Expected.extract := by
  intro H _ _ _ x C h
  obtain ⟨s,hs,t⟩ := simultaneous (fun _ => H) (fun _ => x) (fun _ => C) (fun _ => h)
  exact ⟨s,hs,t 0⟩

private theorem lowerPow {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : ℕ → H} {y : H} (h : Weak x y) (p : ℕ) :
    ‖y‖ₑ ^ p ≤ liminf (fun i => ‖x i‖ₑ ^ p) atTop := by
  obtain ⟨L,hL,e⟩ := exists_dual_vector'' ℝ y
  have t := (ENNReal.continuous_pow p).continuousAt.tendsto.comp (ENNReal.tendsto_ofReal (h L))
  change L y = ‖y‖ at e
  rw [e] at t
  rw [ofReal_norm] at t
  refine t.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun i => ?_))
  apply pow_le_pow_left'
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (L.le_of_opNorm_le hL _ |>.trans
    (by rw [one_mul])))

theorem lower : Expected.lower := by
  intro H _ _ x y h
  simpa using lowerPow h 1

variable {n q : ℕ} {μ ν : Measure (Cn n)} {c : ℝ≥0∞}

private theorem pack_eq {u : Cn n → AntiFiber n q} (h : MemLp u 2 μ) :
    ⇑(pack μ u) =ᵐ[μ] u := by
  rw [pack, dite_eq_left h]
  exact h.coeFn_toLp

private theorem transfer (hc : c ≠ ∞) (hle : ν ≤ c • μ)
    {x : ℕ → Cn n → AntiFiber n q} {y : Cn n → AntiFiber n q}
    (hx : ∀ᶠ i in atTop, MemLp (x i) 2 μ) (hy : MemLp y 2 μ)
    (hw : Weak (fun i => pack μ (x i)) (pack μ y)) :
    Weak (fun i => pack ν (x i)) (pack ν y) := by
  let R : Lp (AntiFiber n q) 2 μ →L[ℝ] Lp (AntiFiber n q) 2 ν :=
    Lp.LpToLpOfMeasureLeSMul hc hle
  have e (u : Cn n → AntiFiber n q) (hu : MemLp u 2 μ) :
      R (pack μ u) = pack ν u := by
    apply Lp.ext
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul hc hle _).trans
      (((pack_eq hu).filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr
        (Measure.absolutelyContinuous_of_le_smul hle))).trans
          (pack_eq (hu.of_measure_le_smul hc hle)).symm)
  intro L
  rw [← e y hy]
  apply (hw (L.comp R)).congr'
  filter_upwards [hx] with i hi
  exact congrArg L (e _ hi)

theorem energy : Expected.energy := by
  intro n q D x y h K hk hd ρ hr ν
  let μ := (lebesgueVolume n).restrict K
  obtain ⟨C,hC⟩ := hk.bddAbove_image hr
  have le : ν ≤ ENNReal.ofReal C • μ := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal (hC (Set.mem_image_of_mem ρ hz))
  obtain ⟨hx,hw⟩ := h.2 K hk hd
  have hy := h.1 K hk hd
  have t := lowerPow (transfer ENNReal.ofReal_ne_top le hx hy hw) 2
  have e (u : Cn n → AntiFiber n q) (hu : MemLp u 2 μ) :
      ‖pack ν u‖ₑ = eLpNorm u 2 ν := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (pack_eq (hu.of_measure_le_smul ENNReal.ofReal_ne_top le))]
  rw [e y hy] at t
  refine t.trans (liminf_le_liminf ?_)
  filter_upwards [hx] with i hi
  exact le_of_eq (congrArg (· ^ 2) (e _ hi))

private theorem unique {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : ℕ → H} {y z : H} (h : Weak x y) (g : Weak x z) : y = z := by
  obtain ⟨L,_,e⟩ := exists_dual_vector'' ℝ (y-z)
  change L (y-z) = ‖y-z‖ at e
  rw [map_sub, tendsto_nhds_unique (h L) (g L), sub_self] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp e.symm)

theorem equation : Expected.equation := by
  intro n q D x y h U hm hu K hk hd v hv b hb
  have cov : K ⊆ ⋃ i, (U i : Set (Cn n)) := by
    rw [← Opens.coe_iSup, ← hu]
    exact hd
  obtain ⟨j,hj⟩ := hk.elim_directed_cover _ (fun i => (U i).isOpen) cov
    (fun i j => ⟨max i j, hm (le_max_left i j), hm (le_max_right i j)⟩)
  let μ := (lebesgueVolume n).restrict K
  let L := (innerSL ℂ (pack μ v)).restrictScalars ℝ
  have e (u : Cn n → AntiFiber n q) (hu : MemLp u 2 μ) :
      L (pack μ u) = ∫ z in K, inner ℂ (v z) (u z) ∂lebesgueVolume n := by
    change inner ℂ (pack μ v) (pack μ u) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [pack_eq hv, pack_eq hu] with z hz hz'
    rw [hz,hz']
  obtain ⟨hx,hw⟩ := h.2 K hk hd
  rw [← e y (h.1 K hk hd)]
  have t (A : ℂ →L[ℝ] ℝ) : A (L (pack μ y)) = A b := by
    apply tendsto_nhds_unique (hw (A.comp L))
    apply tendsto_const_nhds.congr'
    filter_upwards [hx,hb,eventually_ge_atTop j] with i hi he hij
    exact congrArg A ((he (hj.trans (hm hij))).symm.trans (e _ hi).symm)
  exact Complex.ext (t Complex.reCLM) (t Complex.imCLM)

private theorem localDom (D : Opens (Cn n)) (φ : Cn n → ℝ) (hφ : ContinuousOn φ D)
    (he : μ = weightedMeasure D φ) (K : Set (Cn n)) (hk : IsCompact K) (hd : K ⊆ D) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ (lebesgueVolume n).restrict K ≤ c • μ := by
  obtain ⟨C,hC⟩ := hk.bddAbove_image (hφ.mono hd)
  let c := ENNReal.ofReal (Real.exp C)
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hle : c • μ.restrict K ≤ c • μ := by
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self s) zero_le
  refine ⟨c,hc,le_trans ?_ hle⟩
  rw [he, weightedMeasure, restrict_withDensity hk.measurableSet,
    Measure.restrict_restrict_of_subset hd, ← withDensity_smul' _ _ hc]
  have e : (lebesgueVolume n).restrict K =
      ((lebesgueVolume n).restrict K).withDensity (fun _ => 1) := by
    rw [withDensity_const, one_smul]
  conv => lhs; rw [e]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hk.measurableSet] with z hz
  change 1 ≤ ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (Real.exp (-φ z))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (sub_nonneg.mpr
    (hC (Set.mem_image_of_mem φ hz)) : 0 ≤ C - φ z))

private theorem pack_coe (u : Lp (AntiFiber n q) 2 μ) : pack μ ⇑u = u :=
  Lp.ext (pack_eq (Lp.memLp u))

theorem weighted : Expected.weighted := by
  intro n q D φ hφ μ he x C h
  obtain ⟨s,hs,y,hw⟩ := extract x C h
  refine ⟨s,hs,y,hw,lower hw,?_,?_⟩
  · intro K hk hd
    obtain ⟨c,hc,hl⟩ := localDom D φ hφ he K hk hd
    exact (Lp.memLp y).of_measure_le_smul hc hl
  · intro K hk hd
    obtain ⟨c,hc,hl⟩ := localDom D φ hφ he K hk hd
    refine ⟨Eventually.of_forall fun i => (Lp.memLp _).of_measure_le_smul hc hl, ?_⟩
    apply transfer hc hl (Eventually.of_forall fun i => Lp.memLp _) (Lp.memLp y)
    simp only [pack_coe]
    exact hw

private theorem glue (K : ℕ → Set (Cn n)) (hk : ∀ k, IsCompact (K k))
    (u : ℕ → Cn n → AntiFiber n q)
    (h : ∀ i j, i ≤ j → u i =ᵐ[(lebesgueVolume n).restrict (K i)] u j) :
    ∃ y, ∀ i, u i =ᵐ[(lebesgueVolume n).restrict (K i)] y := by
  classical
  let y (z : Cn n) := if hz : ∃ i, z ∈ K i then u hz.choose z else 0
  refine ⟨y,fun i => (ae_restrict_iff' (hk i).measurableSet).mpr ?_⟩
  have a (j : ℕ) : ∀ᵐ z ∂lebesgueVolume n, z ∈ K i → z ∈ K j → u i z = u j z := by
    rcases le_total i j with hij|hji
    · filter_upwards [(ae_restrict_iff' (hk i).measurableSet).mp (h i j hij)] with z hz hi _
      exact hz hi
    · filter_upwards [(ae_restrict_iff' (hk j).measurableSet).mp (h j i hji)] with z hz _ hj
      exact (hz hj).symm
  filter_upwards [ae_all_iff.mpr a] with z hz hi
  have he : ∃ i, z ∈ K i := ⟨i,hi⟩
  unfold y
  rw [dite_eq_left he]
  exact hz _ hi he.choose_spec

private theorem compactCover (D : Opens (Cn n)) :
    ∃ K : ℕ → Set (Cn n), Monotone K ∧ (∀ k, IsCompact (K k) ∧ K k ⊆ D) ∧
    ∀ A : Set (Cn n), IsCompact A → A ⊆ D → ∃ k, A ⊆ K k := by
  have : LocallyCompactSpace D := D.isOpen.locallyCompactSpace
  let E := CompactExhaustion.choice D
  refine ⟨fun k => Subtype.val '' E k,fun i j hij => Set.image_mono (E.subset hij),
    fun k => ⟨(E.isCompact k).image continuous_subtype_val, ?_⟩, ?_⟩
  · rintro z ⟨w,_,rfl⟩
    exact w.property
  · intro A ha hd
    have hs : A ⊆ Set.range (Subtype.val : D → Cn n) := by
      simpa using hd
    obtain ⟨k,hk⟩ := E.exists_superset_of_isCompact
      (Topology.IsInducing.subtypeVal.isCompact_preimage' ha hs)
    exact ⟨k,fun z hz => ⟨⟨z,hd hz⟩,hk hz,rfl⟩⟩

private theorem smaller (hle : ν ≤ μ)
    {x : ℕ → Cn n → AntiFiber n q} {y : Cn n → AntiFiber n q}
    (hx : ∀ᶠ i in atTop, MemLp (x i) 2 μ) (hy : MemLp y 2 μ)
    (hw : Weak (fun i => pack μ (x i)) (pack μ y)) :
    Weak (fun i => pack ν (x i)) (pack ν y) :=
  transfer ENNReal.one_ne_top (by simpa using hle) hx hy hw

set_option maxHeartbeats 800000 in
theorem diagonal : Expected.diagonal := by
  intro n q D x h
  obtain ⟨K, hm, hk, cover⟩ := compactCover D
  let μ (k : ℕ) := (lebesgueVolume n).restrict (K k)
  let X (k i : ℕ) := pack (μ k) (x i)
  have bound (k : ℕ) : ∃ C : ℝ, ∀ i, ‖X k i‖ ≤ C := by
    obtain ⟨C,hC⟩ := h (K k) (hk k).1 (hk k).2
    have b : IsBoundedUnder (· ≤ ·) atTop (fun i => ‖X k i‖) := by
      refine ⟨(ENNReal.ofReal C).toReal, eventually_map.mpr ?_⟩
      filter_upwards [hC] with i hi
      rw [Lp.norm_def, eLpNorm_congr_ae (pack_eq hi.1)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hi.2
    obtain ⟨M,hM⟩ := b.bddAbove_range
    exact ⟨M,fun i => hM (Set.mem_range_self i)⟩
  choose C hc using bound
  obtain ⟨s,hs,hw⟩ := simultaneous (fun k => Lp (AntiFiber n q) 2 (μ k)) X C hc
  choose u hu using hw
  let z := x ∘ s
  have hx (k : ℕ) : ∀ᶠ i in atTop, MemLp (z i) 2 (μ k) := by
    obtain ⟨_,ha⟩ := h (K k) (hk k).1 (hk k).2
    exact hs.tendsto_atTop.eventually (ha.mono fun i hi => hi.1)
  have compat (i j : ℕ) (hij : i ≤ j) : ⇑(u i) =ᵐ[μ i] ⇑(u j) := by
    have hl : μ i ≤ μ j := Measure.restrict_mono (hm hij) le_rfl
    have t := smaller hl (hx j) (Lp.memLp (u j)) (by rw [pack_coe]; exact hu j)
    have e := unique (hu i) t
    exact (congrArg (fun a : Lp (AntiFiber n q) 2 (μ i) => ⇑a) e).eventuallyEq.trans
      (pack_eq ((Lp.memLp (u j)).mono_measure hl))
  obtain ⟨y,hy⟩ := glue K (fun k => (hk k).1) (fun k => ⇑(u k)) compat
  have mem (k : ℕ) : MemLp y 2 (μ k) := (Lp.memLp (u k)).ae_eq (hy k)
  refine ⟨s,hs,y,?_,?_⟩
  · intro A ha hd
    obtain ⟨k,hk'⟩ := cover A ha hd
    exact (mem k).mono_measure (Measure.restrict_mono hk' le_rfl)
  · intro A ha hd
    obtain ⟨k,hk'⟩ := cover A ha hd
    have hl : (lebesgueVolume n).restrict A ≤ μ k := Measure.restrict_mono hk' le_rfl
    refine ⟨(hx k).mono fun i hi => hi.mono_measure hl, smaller hl (hx k) (mem k) ?_⟩
    have e : pack (μ k) y = u k := Lp.ext ((pack_eq (mem k)).trans (hy k).symm)
    rw [e]
    exact hu k

end FourVolumes.AN05.WeakLimit
