import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.WaveExpansion
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Eigen
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApWeakDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

noncomputable section
namespace FourVolumes.EQ01.WaveExpansion
open Spec Set Filter MeasureTheory OrdinaryV89.ApWeakDerivative
open scoped Topology ContDiff
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable {𝕜 : Type} [RCLike 𝕜]

private theorem dq {l : ℝ} (hl : 0 < l) (a b : 𝕜) (t : ℝ) :
    HasDerivAt (q (Real.sqrt l) a b) (p (Real.sqrt l) a b t) t := by
  have h := (hasDerivAt_id' t).mul_const (Real.sqrt l)
  have hd := (h.cos.smul_const a).add ((h.sin.div_const (Real.sqrt l)).smul_const b)
  simp only [one_mul,neg_mul,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hl).ne'] at hd
  exact hd

private theorem dp {l : ℝ} (hl : 0 < l) (a b : 𝕜) (t : ℝ) :
    HasDerivAt (p (Real.sqrt l) a b) ((-l) • q (Real.sqrt l) a b t) t := by
  have h := (hasDerivAt_id' t).mul_const (Real.sqrt l)
  have hd := (((h.sin.mul_const (Real.sqrt l)).neg.smul_const a).add (h.cos.smul_const b))
  have hs := Real.sqrt_pos.mpr hl
  refine (show HasDerivAt (p (Real.sqrt l) a b) _ t from hd).congr_deriv ?_
  simp only [q, smul_add, smul_smul, one_mul]
  congr 2
  · rw [mul_assoc, Real.mul_self_sqrt hl.le]; ring
  · field_simp
    rw [Real.sq_sqrt hl.le]
    ring

private theorem de {x y : ℝ → 𝕜} {l t : ℝ} (hx : HasDerivAt x (y t) t)
    (hy : HasDerivAt y ((-l) • x t) t) :
    HasDerivAt (fun s => l * ‖x s‖^2 + ‖y s‖^2) 0 t := by
  convert (hx.norm_sq.const_mul l).add hy.norm_sq using 1
  rw [real_inner_smul_right, real_inner_comm (y t)]
  ring

private theorem rotation {l : ℝ} (hl : 0 < l) (a b : 𝕜) (t : ℝ) :
    l * ‖q (Real.sqrt l) a b t‖^2 + ‖p (Real.sqrt l) a b t‖^2 =
    l * ‖a‖^2 + ‖b‖^2 := by
  have h := fun s => de (dq hl a b s) (dp hl a b s)
  simpa [q,p] using is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0

private theorem weak_iff {T : {t : ℝ // 0 < t}} {f g : ℝ → 𝕜}
    (hf : ContinuousOn f (Ioo 0 T.val)) (hg : ContinuousOn g (Ioo 0 T.val)) :
    (∀ η, Time.IsTimeTest T η →
      (∫ t, deriv η t • f t) = -(∫ t, η t • g t)) ↔
    ∀ t ∈ Ioo 0 T.val, HasDerivAt f (g t) t := by
  have lf := hf.locallyIntegrableOn (μ := volume) measurableSet_Ioo
  have lg := hg.locallyIntegrableOn (μ := volume) measurableSet_Ioo
  obtain ⟨a, ha⟩ := nonempty_Ioo.mpr T.property
  have h : HasWeakDerivative (Ioo 0 T.val) f g ↔
      ∃ c : 𝕜, f =ᵐ[volume.restrict (Ioo 0 T.val)] fun x => c + ∫ t in a..x, g t := by
    simpa using firstOrderSolutions (0 : 𝕜) isOpen_Ioo ordConnected_Ioo ha lf lg
  rw [hasWeakDerivative_iff_realTests lf lg] at h
  have hi (x) (hx : x ∈ Ioo 0 T.val) : IntervalIntegrable g volume a x :=
    (lg.integrableOn_compact_subset (ordConnected_Ioo.uIcc_subset ha hx)
      isCompact_uIcc).intervalIntegrable
  have hd (x) (hx : x ∈ Ioo 0 T.val) :=
    intervalIntegral.integral_hasDerivAt_right (hi x hx)
      (hg.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hg.continuousAt (isOpen_Ioo.mem_nhds hx))
  constructor
  · intro hw
    obtain ⟨c,hc⟩ := h.mp (fun η h₁ h₂ h₃ => hw η ⟨h₁,h₂,h₃⟩)
    have he := Measure.eqOn_Ioo_of_ae_eq volume hc hf
      (continuousOn_const.add (fun x hx => (hd x hx).continuousAt.continuousWithinAt))
    intro x hx
    exact ((hd x hx).const_add c).congr_of_eventuallyEq
      (he.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))
  · intro hd' η hη
    apply h.mpr _ η hη.1 hη.2.1 hη.2.2
    refine ⟨f a, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd' t (ordConnected_Ioo.uIcc_subset ha hx ht)) (hi x hx)]
    abel

private theorem unique {T l : ℝ} (hT : 0 < T) (hl : 0 < l)
    {x y : ℝ → 𝕜} (cx : ContinuousOn x (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (hx : ∀ t ∈ Ioo 0 T, HasDerivAt x (y t) t)
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y ((-l) • x t) t)
    (x0 : x 0 = 0) (y0 : y 0 = 0) (t) (ht : t ∈ Icc 0 T) : x t = 0 ∧ y t = 0 := by
  let E := fun s => l * ‖x s‖^2 + ‖y s‖^2
  have hd : ∀ s ∈ Ioo 0 T, HasDerivAt E 0 s := fun s hs => de (hx s hs) (hy s hs)
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv)
  have he : EqOn E (fun _ => c) (Icc 0 T) :=
    Set.EqOn.of_subset_closure (s := Ioo 0 T) (fun s hs => hc s hs)
      ((continuousOn_const.mul (cx.norm.pow 2)).add (cy.norm.pow 2)) continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])
  have hz := (he ht).trans (he (left_mem_Icc.mpr hT.le)).symm
  simp only [E,x0,y0,norm_zero] at hz
  have h1 : l * ‖x t‖^2 = 0 := by nlinarith [mul_nonneg hl.le (sq_nonneg ‖x t‖)]
  have h2 : ‖y t‖^2 = 0 := by nlinarith
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hl.ne')),
    norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
section Series
variable {V H G : Type} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  (i : V →L[𝕜] H) (A : V →L[𝕜] G) (e : ℕ → V) (l : ℕ → ℝ)
  (hon : Orthonormal 𝕜 (fun j => i (e j)))
  (eig : ∀ j z, inner 𝕜 (A (e j)) (A z) = (l j : 𝕜) * inner 𝕜 (i (e j)) (i z))

include hon eig in
private theorem normModes (s : Finset ℕ) (c : ℕ → 𝕜) :
    ‖A (∑ j ∈ s, c j • e j)‖^2 = ∑ j ∈ s, l j * ‖c j‖^2 := by
  let x := ∑ j ∈ s, c j • e j
  have hc (j) (hj : j ∈ s) : inner 𝕜 (A (e j)) (A x) = (l j : 𝕜) * c j := by
    rw [eig]
    simp only [x,map_sum,map_smul]
    rw [hon.inner_right_sum c hj]
  have h : ‖A x‖^2 = RCLike.re (inner 𝕜 (A x) (A x)) := (inner_self_eq_norm_sq _).symm
  rw [h]
  have hsum (z : G) : inner 𝕜 (A x) z = ∑ j ∈ s, inner 𝕜 (A (c j • e j)) z := by
    unfold x
    rw [map_sum,sum_inner]
  rw [hsum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul,inner_smul_left,hc j hj,mul_left_comm,RCLike.conj_mul,
    RCLike.re_ofReal_mul,RCLike.re_ofReal_pow]

private theorem uniformLimit {X : Type} [MetricSpace X] [CompleteSpace X]
    (F : ℕ → ℝ → X) (R : ℕ → ℕ → ℝ)
    (hR : Tendsto (fun z : ℕ × ℕ => R z.1 z.2) atTop (𝓝 0))
    (h : ∀ m n, n ≤ m → ∀ t, dist (F m t) (F n t) ^ 2 ≤ R m n) :
    ∃ f, TendstoUniformly F f atTop := by
  have hc : UniformCauchySeqOn F atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨⟨a,b⟩, hab⟩ := eventually_atTop.1 (hR.eventually (gt_mem_nhds (pow_pos hε 2)))
    refine ⟨max a b, ?_⟩
    have aux (m) (hm : max a b ≤ m) (n) (hn : max a b ≤ n) (hle : n ≤ m) (t) :
        dist (F m t) (F n t) < ε := by
      have hr : R m n < ε^2 := hab (m,n) ⟨(le_max_left _ _).trans hm,(le_max_right _ _).trans hn⟩
      nlinarith [h m n hle t]
    intro m hm n hn t _
    rcases le_total n m with hmn|hmn
    · exact aux m hm n hn hmn t
    · rw [dist_comm]; exact aux n hn m hm hmn t
  choose f hf using fun t => cauchySeq_tendsto_of_complete (hc.cauchySeq (mem_univ t))
  exact ⟨f,tendstoUniformlyOn_univ.mp (hc.tendstoUniformlyOn_of_tendsto (fun t _ => hf t))⟩

variable [NormedSpace ℝ H] [NormedSpace ℝ G] [CompleteSpace H] [CompleteSpace G]
  {T : {t : ℝ // 0 < t}}

private theorem testInt {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {f : ℝ → X} {η : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 T.val))
    (hc : Continuous η) (hk : HasCompactSupport η) (hs : tsupport η ⊆ Time.timeInterval T) :
    Integrable (fun t => (η t : 𝕜) • f t) := by
  have h : ContinuousOn (fun t => (η t : 𝕜) • f t) (tsupport η) :=
    (RCLike.continuous_ofReal.comp hc).continuousOn.smul (hf.mono hs)
  apply (h.integrableOn_compact hk).integrable_of_forall_notMem_eq_zero
  intro t ht
  simp [image_eq_zero_of_notMem_tsupport ht]

include eig in
private theorem modeTest {w : ℝ → V} {v : ℝ → H}
    (hw : ContinuousOn w (Ioo 0 T.val)) (hv : ContinuousOn v (Ioo 0 T.val)) (j : ℕ) :
    Tests i A T w v (e j) ↔ ∀ t ∈ Ioo 0 T.val,
      HasDerivAt (fun s => inner 𝕜 (i (e j)) (v s))
        ((-l j) • inner 𝕜 (i (e j)) (i (w t))) t := by
  rw [← weak_iff (T := T) (g := fun t => (-l j) • inner 𝕜 (i (e j)) (i (w t))) ((continuousOn_const (c := i (e j))).inner (𝕜 := 𝕜) hv)
    (continuousOn_const.smul ((continuousOn_const (c := i (e j))).inner (𝕜 := 𝕜) (i.continuous.comp_continuousOn hw)))]
  unfold Tests
  apply forall_congr'
  intro η
  apply forall_congr'
  intro hη
  rw [← integral_inner (testInt hv (hη.1.continuous_deriv (by simp))
    hη.2.1.deriv (tsupport_deriv_subset.trans hη.2.2)),
    ← integral_inner (testInt (f := fun t => A (w t)) (A.continuous.comp_continuousOn hw) hη.1.continuous hη.2.1 hη.2.2)]
  simp only [inner_smul_right,eig,RCLike.real_smul_eq_coe_mul,RCLike.ofReal_neg,
    neg_mul,mul_neg,integral_neg,neg_neg]


private theorem extendTests {w : ℝ → V} {v : ℝ → H} {S : Set V}
    (hd : Dense S) (h : ∀ z ∈ S, Tests i A T w v z) (z : V) : Tests i A T w v z := by
  intro η hη
  exact Set.EqOn.closure (s := S) (fun x hx => h x hx η hη)
    (i.continuous.inner continuous_const) (A.continuous.inner continuous_const) (hd z)

private theorem denseTests {w : ℝ → V} {v : ℝ → H}
    (hd : (Submodule.span 𝕜 (Set.range e)).topologicalClosure = ⊤)
    (h : ∀ j, Tests i A T w v (e j)) (z : V) : Tests i A T w v z := by
  apply extendTests i A (S := ↑(Submodule.span 𝕜 (Set.range e))) _ _ z
  swap
  · intro x hx η hη
    change x ∈ Submodule.span 𝕜 (Set.range e) at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨j,rfl⟩ := hx; exact h j η hη
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,map_add,inner_add_left,inner_add_left,hx,hy]
    | smul c x _ hx => rw [map_smul,map_smul,inner_smul_left,inner_smul_left,hx]
  · intro x
    rw [← Submodule.topologicalClosure_coe,hd]
    trivial

include hon eig in
private theorem tail (hl : ∀ j, 0 < l j) (a b : ℕ → 𝕜) (s : Finset ℕ) (t : ℝ) :
    ‖A (∑ j ∈ s, q (Real.sqrt (l j)) (a j) (b j) t • e j)‖^2 +
    ‖∑ j ∈ s, p (Real.sqrt (l j)) (a j) (b j) t • i (e j)‖^2 =
    ‖A (∑ j ∈ s, a j • e j)‖^2 + ‖∑ j ∈ s, b j • i (e j)‖^2 := by
  have hh (c : ℕ → 𝕜) : ‖∑ j ∈ s, c j • i (e j)‖^2 = ∑ j ∈ s, ‖c j‖^2 := by
    simpa using normModes i i e (fun _ => 1) hon (by simp) s c
  rw [normModes i A e l hon eig s (fun j => q (Real.sqrt (l j)) (a j) (b j) t),
    hh (fun j => p (Real.sqrt (l j)) (a j) (b j) t),normModes i A e l hon eig s a,hh b,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => rotation (hl j) (a j) (b j) t

include hon eig in
private theorem limits [CompleteSpace V] (hl : ∀ j, 0 < l j)
    (C : ℝ) (bound : ∀ z, ‖z‖ ≤ C * ‖A z‖)
    (a b : ℕ → 𝕜) (u : V) (y : H)
    (ha : Tendsto (fun m => ∑ j ∈ Finset.range m, a j • e j) atTop (𝓝 u))
    (hb : Tendsto (fun m => ∑ j ∈ Finset.range m, b j • i (e j)) atTop (𝓝 y)) :
    (∃ w, TendstoUniformly (fun m t => ∑ j ∈ Finset.range m,
      q (Real.sqrt (l j)) (a j) (b j) t • e j) w atTop) ∧
    (∃ v, TendstoUniformly (fun m t => ∑ j ∈ Finset.range m,
      p (Real.sqrt (l j)) (a j) (b j) t • i (e j)) v atTop) := by
  let U := fun m => A (∑ j ∈ Finset.range m, a j • e j)
  let Y := fun m => ∑ j ∈ Finset.range m, b j • i (e j)
  let R := fun m n => ‖U m - U n‖^2 + ‖Y m - Y n‖^2
  have hU : Tendsto U atTop (𝓝 (A u)) := (A.continuous.tendsto u).comp ha
  have hY : Tendsto Y atTop (𝓝 y) := hb
  have hr : Tendsto (fun z : ℕ × ℕ => R z.1 z.2) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    simpa [Function.comp_def,R] using
      (((hU.comp tendsto_fst).sub (hU.comp tendsto_snd)).norm.pow 2).add
        (((hY.comp tendsto_fst).sub (hY.comp tendsto_snd)).norm.pow 2)
  have ht (m n : ℕ) (hm : n ≤ m) (t : ℝ) := by
    have h := tail i A e l hon eig hl a b (Finset.range m \ Finset.range n) t
    simp only [Finset.sum_sdiff_eq_sub (Finset.range_mono hm)] at h
    rw [map_sub A (∑ j ∈ Finset.range m, a j • e j)] at h
    exact h
  constructor
  · apply uniformLimit _ (fun m n => C^2 * R m n) (by simpa using hr.const_mul (C^2))
    intro m n hm t
    rw [dist_eq_norm]
    refine (pow_le_pow_left₀ (norm_nonneg _) (bound _) 2).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (ht m n hm t).le
  · apply uniformLimit _ R hr
    intro m n hm t
    rw [dist_eq_norm]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (ht m n hm t).le

include eig in
private theorem compareModes (hl : ∀ j, 0 < l j)
    (w u : ℝ → V) (v y : ℝ → H)
    (cw : ContinuousOn w (Icc 0 T.val)) (cu : ContinuousOn u (Icc 0 T.val))
    (cv : ContinuousOn v (Icc 0 T.val)) (cy : ContinuousOn y (Icc 0 T.val))
    (dw : ∀ t ∈ Icc 0 T.val, HasDerivWithinAt (i ∘ w) (v t) (Icc 0 T.val) t)
    (du : ∀ t ∈ Icc 0 T.val, HasDerivWithinAt (i ∘ u) (y t) (Icc 0 T.val) t)
    (h0 : u 0 = w 0) (h1 : y 0 = v 0)
    (hw : ∀ z, Tests i A T w v z) (hu : ∀ z, Tests i A T u y z)
    (t) (ht : t ∈ Icc 0 T.val) (j : ℕ) :
    inner 𝕜 (i (e j)) (i (u t)) = inner 𝕜 (i (e j)) (i (w t)) ∧
    inner 𝕜 (i (e j)) (y t) = inner 𝕜 (i (e j)) (v t) := by
  let B := fun z : H => inner 𝕜 (i (e j)) z
  have cb : Continuous B := continuous_const.inner continuous_id
  have hy := (modeTest i A e l eig (T := T) (cu.mono Ioo_subset_Icc_self)
    (cy.mono Ioo_subset_Icc_self) j).mp (hu _)
  have hv := (modeTest i A e l eig (T := T) (cw.mono Ioo_subset_Icc_self)
    (cv.mono Ioo_subset_Icc_self) j).mp (hw _)
  have h := unique T.property (hl j)
    ((cb.comp_continuousOn (i.continuous.comp_continuousOn cu)).sub
      (cb.comp_continuousOn (i.continuous.comp_continuousOn cw)))
    ((cb.comp_continuousOn cy).sub (cb.comp_continuousOn cv))
  have hu' (s) (hs : s ∈ Ioo 0 T.val) :=
    (du s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hw' (s) (hs : s ∈ Ioo 0 T.val) :=
    (dw s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  rw [← sub_eq_zero, ← sub_eq_zero (a := inner 𝕜 _ (y t))]
  apply h _ _ _ _ t ht
  · intro s hs
    have hc := hasDerivAt_const s (i (e j))
    have hh := (hc.inner 𝕜 (hu' s hs)).sub (hc.inner 𝕜 (hw' s hs))
    simp only [inner_zero_left,add_zero] at hh
    exact hh
  · intro s hs
    rw [Pi.sub_apply,smul_sub]
    exact (hy s hs).sub (hv s hs)
  · simp [h0]
  · simp [h1]

include hon in
private theorem readMode (c : ℕ → 𝕜) (x : H)
    (hx : Tendsto (fun m => ∑ j ∈ Finset.range m, c j • i (e j)) atTop (𝓝 x))
    (j : ℕ) : inner 𝕜 (i (e j)) x = c j := by
  apply tendsto_nhds_unique ((tendsto_const_nhds (x := i (e j))).inner (𝕜 := 𝕜) hx)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop j] with m hm
  exact (hon.inner_right_sum c (Finset.mem_range.mpr hm)).symm

end Series

private theorem denseSub {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (S : Submodule 𝕜 E) : Dense {z : S.topologicalClosure | z.val ∈ S} := by
  intro z
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_mono _ (show z.val ∈ closure (S : Set E) from z.property)
  intro x hx
  exact ⟨⟨x, S.le_topologicalClosure hx⟩,hx,rfl⟩

open Spatial.Spec Modes.Spec

set_option maxHeartbeats 6000000 in
theorem waveExpansion : Spec.WaveExpansion := by
  intro d 𝕜 inst Ω e l hb T a b i A I S Q P
  obtain ⟨_, hd, _, _, th, tv⟩ := Eigen.eigenExpansion hb
  obtain ⟨_, hΩ, hon, _, hl, he⟩ := hb
  obtain ⟨C, _, hC⟩ := GradientNorm.poincare (Nat.succ_pos d) 𝕜 Ω
    (P201.Dirichlet.lipschitz_isBounded Ω hΩ)
  obtain ⟨_, _, _, _, inj, _⟩ := DirichletEmbedding.embedding 𝕜 Ω
  have bound (z : H10 𝕜 Ω) : ‖z‖ ≤ C * ‖A z‖ := by
    rw [show A z = P201.hGradient z.val from GradientNorm.gradMap_apply z]
    exact (hC z).2
  have eig (j : ℕ) (z : H10 𝕜 Ω) :
      inner 𝕜 (A (e j)) (A z) = (l j : 𝕜) * inner 𝕜 (i (e j)) (i z) := by
    simp only [A, GradientNorm.gradMap_apply]
    exact he j z
  let ca := coefficient e (i a)
  let cb := coefficient e b
  have ha : Tendsto (fun m => ∑ j ∈ Finset.range m, ca j • e j) atTop (𝓝 a) := (tv a).1
  have hbb : Tendsto (fun m => ∑ j ∈ Finset.range m, cb j • i (e j)) atTop (𝓝 b) := by
    apply (th b).congr'
    exact Eventually.of_forall fun m => by simp only [projectH,projectToV,map_sum,map_smul,cb,i]
  obtain ⟨⟨w,hw⟩,⟨v,hv⟩⟩ := limits i A e l hon eig hl C bound ca cb a b ha hbb
  let W := fun (m : ℕ) (t : ℝ) => ∑ j ∈ Finset.range m, Q j t • e j
  let Y := fun (m : ℕ) (t : ℝ) => ∑ j ∈ Finset.range m, P j t • i (e j)
  change TendstoUniformly W w atTop at hw
  change TendstoUniformly Y v atTop at hv
  have cw : Continuous w := by
    apply hw.continuous
    apply Eventually.frequently
    refine Eventually.of_forall fun m => continuous_finsetSum _ fun j _ => ?_
    exact (show Continuous (Q j) from continuous_iff_continuousAt.mpr
      fun t => (dq (hl j) (ca j) (cb j) t).continuousAt).smul continuous_const
  have cv : Continuous v := by
    apply hv.continuous
    apply Eventually.frequently
    refine Eventually.of_forall fun m => continuous_finsetSum _ fun j _ => ?_
    exact (show Continuous (P j) from continuous_iff_continuousAt.mpr
      fun t => (dp (hl j) (ca j) (cb j) t).continuousAt).smul continuous_const
  have dW (m : ℕ) (t : ℝ) : HasDerivAt (i ∘ W m) (Y m t) t := by
    have hW : i ∘ W m = fun s => ∑ j ∈ Finset.range m, Q j s • i (e j) := by
      funext s
      simp only [Function.comp_apply,W,map_sum,map_smul]
    rw [hW]
    exact HasDerivAt.fun_sum (A := fun j s => Q j s • i (e j))
      (A' := fun j => P j t • i (e j)) (fun j _ =>
        (dq (hl j) (ca j) (cb j) t).smul_const (i (e j)))
  have hi := i.uniformContinuous.comp_tendstoUniformly hw
  have dw (t) (_ : t ∈ I) : HasDerivWithinAt (i ∘ w) (v t) I t :=
    (hasDerivAt_of_tendstoUniformly hv (Eventually.of_forall dW) hi.tendsto_at t).hasDerivWithinAt
  have w0 : w 0 = a := by
    apply tendsto_nhds_unique (hw.tendsto_at 0)
    apply ha.congr'
    exact Eventually.of_forall fun m => by simp [W,Q,q,ca]
  have v0 : v 0 = b := by
    apply tendsto_nhds_unique (hv.tendsto_at 0)
    apply hbb.congr'
    exact Eventually.of_forall fun m => by simp [Y,P,p,cb]
  have hq (j) (t) : inner 𝕜 (i (e j)) (i (w t)) = Q j t := by
    apply readMode i e hon (fun k => Q k t) (i (w t)) _ j
    apply (hi.tendsto_at t).congr'
    exact Eventually.of_forall fun m => by simp only [Function.comp_apply,W,map_sum,map_smul]
  have hp (j) : (fun t => inner 𝕜 (i (e j)) (v t)) = P j :=
    funext fun t => readMode i e hon (fun k => P k t) (v t) (hv.tendsto_at t) j
  have tests : ∀ z, Tests i A T w v z := by
    apply denseTests i A e hd
    intro j
    apply (modeTest i A e l eig (T := T) cw.continuousOn cv.continuousOn j).mpr
    intro t _
    rw [hp j,hq j t]
    exact dp (hl j) (ca j) (cb j) t
  refine ⟨w,v,hw.tendstoUniformlyOn,(A.uniformContinuous.comp_tendstoUniformly hw).tendstoUniformlyOn,
    hv.tendstoUniformlyOn,cw.continuousOn,cv.continuousOn,dw,w0,v0,tests,?_⟩
  intro u y cu cy du u0 y0 hu
  have hu' : ∀ z, Tests i A T u y z := extendTests i A (denseSub S) hu
  have hc := compareModes i A e l eig hl w u v y cw.continuousOn cu cv.continuousOn cy
    dw du (u0.trans w0.symm) (y0.trans v0.symm) tests hu'
  have extH (x z : Lp 𝕜 Ω 2) (h : ∀ j, inner 𝕜 (i (e j)) x = inner 𝕜 (i (e j)) z) :
      x = z := by
    have heq : coefficient e x = coefficient e z := funext h
    apply tendsto_nhds_unique (th x)
    apply (th z).congr'
    exact Eventually.of_forall fun m => congrArg
      (fun c : ℕ → 𝕜 => i (∑ j ∈ Finset.range m, c j • e j)) heq.symm
  exact ⟨fun t ht => inj (extH _ _ fun j => (hc t ht j).1),
    fun t ht => extH _ _ fun j => (hc t ht j).2⟩

end FourVolumes.EQ01.WaveExpansion
