import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_HARMONIC_APPROX
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskWeakCompactness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.HarmonicKernel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open MeasureTheory Filter Metric Topology
open scoped ContDiff InnerProductSpace
namespace A056.HarmonicApprox
open Disk
variable {m q : ℕ} (D : Disk m)

local instance diskFinite : IsFiniteMeasure D.measure :=
  isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)

private def shift (c : E q) : D.Pair q :=
  WithLp.toLp 2 (Lp.const 2 D.measure c, 0)

private lemma shift_mem (c : E q) : shift D c ∈ D.W12 q := by
  intro i j φ h
  have hd : Continuous (partialD φ i) :=
    (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (partialD φ i) volume :=
    hd.integrable_of_hasCompactSupport (h.2.1.fderiv_apply ℝ _)
  have hb := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : E m => c j) (g := φ) (v := EuclideanSpace.single i 1)
    (by simp) (hi.const_mul _) ((h.1.continuous.integrable_of_hasCompactSupport
      h.2.1).const_mul _) (fun _ _ => differentiableAt_const _)
    (fun x _ => h.1.differentiable (by simp) x)
  simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_mul, integral_zero, neg_zero] at hb
  have he : (∫ x, c j * partialD φ i x ∂D.measure) = 0 := by
    unfold Disk.measure
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact hb
    intro x hx
    simp [partialD, fderiv_of_notMem_tsupport ℝ (mt (@h.2.2 x) hx)]
  have hf : (shift D c).fst =ᵐ[D.measure] fun _ => c := Lp.coeFn_const _ _ _
  have hg : (shift D c).snd =ᵐ[D.measure] fun _ => 0 := Lp.coeFn_zero _ _ _
  rw [integral_congr_ae (hf.mono fun x hx => congrArg (fun z : E q => z j * partialD φ i x) hx),
    integral_congr_ae (hg.mono fun x hx => congrArg (fun z : Jacobian m q => z i j * φ x) hx)]
  simpa using he

private lemma centered (g : D.Pair q) :
    (⨍ x, (g - shift D (⨍ y, g.fst y ∂D.measure)).fst x ∂D.measure) = 0 := by
  let c := ⨍ y, g.fst y ∂D.measure
  have h : (g - shift D c).fst =ᵐ[D.measure] fun x => g.fst x - c := by
    refine (Lp.coeFn_sub g.fst (Lp.const 2 D.measure c)).trans ?_
    filter_upwards [Lp.coeFn_const 2 D.measure c] with x hx
    exact congrArg (g.fst x - ·) hx
  rw [average_congr h, average_eq, integral_sub_average D.measure g.fst, smul_zero]

private lemma opBound (L : E m →L[ℝ] E q) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ‖L (EuclideanSpace.single i 1)‖ ≤ B) : ‖L‖ ≤ m * B := by
  apply L.opNorm_le_bound (by positivity)
  intro x
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  calc
    ‖L x‖ = ‖∑ i, x i • L (e i)‖ := by
      conv => lhs; rw [← e.sum_repr x, map_sum]
      simp [map_smul, e]
    _ ≤ ∑ _i : Fin m, B * ‖x‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_comm]
      exact mul_le_mul (by simpa [e] using h i) (PiLp.norm_apply_le x i)
        (norm_nonneg _) hB
    _ = _ := by simp [mul_assoc]

theorem estimates : HarmonicApproxSpec.estimates := by
  intro m q D hD
  obtain ⟨C, hC, h⟩ := HarmonicKernel.interiorBounds m q D.radius D.radius_pos
  have hm : (0 : ℝ) < m := by exact_mod_cast D.dim_pos
  refine ⟨C + m * (m * C), by positivity, ?_⟩
  intro u hu
  have hb := h D rfl u hu
  rw [hD] at hb
  have hr := D.radius_pos
  constructor
  · intro hf
    exact ((hb 0 (mem_ball_self (by positivity))).1 hf).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  intro hg ρ hρ hρ' y hy
  let A := Real.sqrt (∫ x, ‖jacobian u x‖ ^ 2 ∂D.measure)
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  let s := ball (0 : E m) ρ
  have hs : s ⊆ D.domain := by
    unfold domain
    rw [hD]
    exact ball_subset_ball (by linarith)
  have hd : ∀ x ∈ s, DifferentiableAt ℝ u x := fun x hx =>
    (hu.1.contDiffAt (isOpen_ball.mem_nhds (hs hx))).differentiableAt (by simp)
  have h0 : (0 : E m) ∈ s := mem_ball_self hρ
  have hp (i : Fin m) (x : E m) (hx : x ∈ s) :
      ‖partialD u i x - partialD u i 0‖ ≤ (m * (C * A)) * ρ := by
    have hd' : ∀ z ∈ s, DifferentiableAt ℝ (partialD u i) z := fun z hz =>
      ((HarmonicKernel.smoothPartial hu.1 i).contDiffAt
        (isOpen_ball.mem_nhds (hs hz))).differentiableAt (by simp)
    have hbd (z : E m) (hz : z ∈ s) : ‖fderiv ℝ (partialD u i) z‖ ≤ m * (C * A) := by
      have h2 := (hb z (ball_subset_ball (by linarith : ρ ≤ D.radius / 2) hz)).2 hg
      apply opBound _ (by positivity)
      intro k
      let H : PiLp 2 (fun _ : Fin m => Jacobian m q) :=
        WithLp.toLp 2 (fun l => jacobian (partialD u l) z)
      exact (PiLp.norm_apply_le (H i) k).trans ((PiLp.norm_apply_le H i).trans
        ((le_add_of_nonneg_left (norm_nonneg _)).trans h2))
    apply ((convex_ball (0 : E m) ρ).norm_image_sub_le_of_norm_fderiv_le hd' hbd h0 hx).trans
    exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (mem_ball.mp hx).le)
      (by positivity)
  have hdiff (x : E m) (hx : x ∈ s) :
      ‖fderiv ℝ u x - fderiv ℝ u 0‖ ≤ m * (m * (C * A) * ρ) :=
    opBound _ (by positivity) (fun i => hp i x hx)
  have ht := (convex_ball (0 : E m) ρ).norm_image_sub_le_of_norm_fderiv_le' hd hdiff h0 hy
  rw [sub_zero] at ht
  apply ht.trans
  calc
    _ ≤ (m : ℝ) * (m * (C * A) * ρ) * ρ :=
      mul_le_mul_of_nonneg_left (by simpa [dist_zero_right] using (mem_ball.mp hy).le)
        (by positivity)
    _ = (m * (m * C)) * ρ ^ 2 * A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) (sq_nonneg _)) ha

private lemma testLimit (j : Fin q) (φ : E m → ℝ) (h : D.IsTest φ) :
    ∃ ψ : E m → E q, D.IsTest ψ ∧
    ∃ F : Lp (Jacobian m q) 2 D.measure →L[ℝ] ℝ,
      ∀ a : Lp (Jacobian m q) 2 D.measure,
      F a = (∑ i, ∫ x, a x i j * partialD φ i x ∂D.measure) ∧
      F a = ∫ x, ⟪jacobian ψ x, a x⟫_ℝ ∂D.measure := by
  let e : E q := EuclideanSpace.single j 1
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  let ψ := L ∘ φ
  refine ⟨ψ, ⟨L.contDiff.comp h.1, h.2.1.comp_left (map_zero L),
    (tsupport_comp_subset (map_zero L) φ).trans h.2.2⟩, ?_⟩
  let P (i : Fin m) : Jacobian m q →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (PiLp.proj 2 _ i)
  have hd (i : Fin m) : MemLp (partialD φ i) 2 D.measure := by
    have hc : Continuous (partialD φ i) :=
      (h.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hc.memLp_of_hasCompactSupport (h.2.1.fderiv_apply ℝ _)
  let d (i : Fin m) := (hd i).toLp (partialD φ i)
  let F (i : Fin m) := (innerSL ℝ (d i)).comp ((P i).compLpL 2 D.measure)
  refine ⟨∑ i, F i, fun a => ?_⟩
  have he (i : Fin m) :
      (fun x => ⟪d i x, ((P i).compLpL 2 D.measure a) x⟫_ℝ) =ᵐ[D.measure]
        fun x => a x i j * partialD φ i x := by
    filter_upwards [(hd i).coeFn_toLp, (P i).coeFn_compLpL a] with x hx hy
    change ⟪(hd i).toLp (partialD φ i) x, _⟫_ℝ = _
    rw [hx, hy, Real.inner_apply]
    exact mul_comm _ _
  have hs : (∑ i, F i) a = ∑ i, ∫ x, a x i j * partialD φ i x ∂D.measure := by
    rw [sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact (L2.inner_def (𝕜 := ℝ) (d i) ((P i).compLpL 2 D.measure a)).trans
      (integral_congr_ae (he i))
  refine ⟨hs, hs.trans ?_⟩
  rw [← integral_finsetSum _ (fun i _ =>
    (L2.integrable_inner (𝕜 := ℝ) (d i) ((P i).compLpL 2 D.measure a)).congr (he i))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change _ = ⟪fderiv ℝ (L ∘ φ) x (EuclideanSpace.single i 1), a x i⟫_ℝ
  rw [fderiv_comp x L.differentiableAt (h.1.differentiable (by simp) x), L.fderiv]
  change _ = ⟪partialD φ i x • e, a x i⟫_ℝ
  simp [real_inner_smul_left, e, EuclideanSpace.inner_single_left, mul_comm]

set_option maxHeartbeats 800000 in
theorem approximation : HarmonicApproxSpec.approximation := by
  intro m q D _ C₀ _ τ hτ
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra bad
  have hb (n : ℕ) := (show ¬ _ from fun hn => bad ⟨ε n, by unfold ε; positivity, hn⟩)
  simp only [not_forall, Classical.not_imp] at hb
  choose g hg he hr hno using hb
  obtain ⟨V, hV, _⟩ := closedGraph D q (D.W12 q) (.inl rfl)
  have hv (w : D.Pair q) : w ∈ V ↔ w ∈ D.W12 q := by
    change w ∈ (↑V : Set _) ↔ _
    rw [hV]
  let c := fun n => ⨍ x, (g n).fst x ∂D.measure
  let z := fun n => g n - shift D (c n)
  have hz (n) : z n ∈ D.W12 q := (hv _).mp
    (V.sub_mem ((hv _).mpr (hg n)) ((hv _).mpr (shift_mem D (c n))))
  have hzg (n) : (z n).snd = (g n).snd := sub_zero _
  have hze (n) : ‖(z n).snd‖ ^ 2 ≤ C₀ := by rw [hzg]; exact he n
  obtain ⟨v, σ, hw, hσ, hf, hd, _⟩ :=
    meanZeroCompactness D z C₀ hz (fun n => centered D (g n)) hze
  have hvE : ‖v.snd‖ ^ 2 ≤ C₀ := by
    by_contra! h
    obtain ⟨n, hn⟩ := (energy_lsc D (z ∘ σ) v hd C₀ h).exists
    exact hn.not_ge (hze (σ n))
  have hweak (j : Fin q) (φ : E m → ℝ) (hφ : D.IsTest φ) :
      ∑ i, (∫ x, v.snd x i j * partialD φ i x ∂D.measure) = 0 := by
    obtain ⟨ψ, hψ, F, hF⟩ := testLimit D j φ hφ
    let B := ⨆ x : D.domain, ‖jacobian ψ x‖
    have ht : Tendsto (fun n => ε (σ n) * B) atTop (𝓝 0) := by
      simpa using (hε.comp hσ.tendsto_atTop).mul_const B
    have hl : |F v.snd| ≤ 0 := by
      apply le_of_tendsto_of_tendsto (hd F).abs ht
      refine Eventually.of_forall fun n => ?_
      dsimp only
      rw [hzg, (hF _).2]
      exact hr (σ n) ψ hψ
    exact (hF v.snd).1.symm.trans (abs_nonpos_iff.mp hl)
  have ht : Tendsto (fun n => ‖(z (σ n)).fst - v.fst‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((hf.sub_const v.fst).norm.pow 2)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hτ)).exists
  let w := v + shift D (c (σ n))
  have hw' : w ∈ D.W12 q := (hv _).mp
    (V.add_mem ((hv _).mpr hw) ((hv _).mpr (shift_mem D _)))
  have hs : w.snd = v.snd := add_zero _
  have hrep := HarmonicKernel.weakRepresentative D w hw' (by rw [hs]; exact hweak)
  apply hno (σ n)
  refine ⟨w, hw', hrep, by rw [hs]; exact hvE, ?_⟩
  have hsub : (g (σ n)).fst - w.fst = (z (σ n)).fst - v.fst := by
    change (g (σ n)).fst - (v.fst + (shift D (c (σ n))).fst) =
      (g (σ n)).fst - (shift D (c (σ n))).fst - v.fst
    abel
  rw [hsub]
  exact hn.le

end A056.HarmonicApprox
