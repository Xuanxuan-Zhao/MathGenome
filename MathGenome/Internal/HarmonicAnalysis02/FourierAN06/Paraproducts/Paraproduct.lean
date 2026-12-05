import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Paraproducts.Paraproduct
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Paraproducts.ParaproductEmbedding
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ConstantTests
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Paraproducts.ParaproductKernel
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace SchwartzMap FourierTransform

namespace FourierAN06.Paraproducts

open FourierAN06.Testing.Reproducing
open FourierAN06.Testing (Cutoff Test meanZeroTests scaleCutoff scaleCutoff_apply)
open Specs.FourierAN06.Paraproducts
  (BMOParaproduct ParaproductStandardKernel ParaproductSymbolConstantInvariant)

open private convolution_sub_constant convolution_reflected scale_pos_ae
  scaleConvolution_measurable scale_norm_le
  centeredCube closedBall_subset_centeredCube convolution_congr_right cube_oscillation_L2
  testAsL2_ae
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Paraproducts.ParaproductEmbedding
open private integral_scale_pair schwartz_norm_sub_le
  weighted_integrable_iff fourier_real_of_even from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels
open private scaleCutoff_eventually_eq_one scaleCutoff_norm_le integral_star
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ConstantTests

open AN06.Geometry (Cube cubeSet measurableSet_cubeSet isCompact_cubeSet)
open FourierAN06.Testing (cubeMean cubeBMOENorm cubeL2MeanOscillationBound
  cubeMeanOscillationFormula cubeMeanOscillation_le_cubeBMOENorm)
open private volumeReal_cube volumeReal_cube_pos from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.CubeBMO
open Specs.FourierAN06.Paraproducts (testAsL2)

variable {d : ℕ}

local notation "conv" => FourierAN06.Testing.Reproducing.convolution

private instance : SigmaFinite scaleMeasure := by unfold scaleMeasure; infer_instance

theorem paraproductSymbolConstantInvariant_conditional : ParaproductSymbolConstantInvariant := by
  intro d K b c t ht x
  simpa only [Specs.FourierAN06.Paraproducts.Q, sub_neg_eq_add] using
    convolution_sub_constant K.ψ K.reproducing.normalized.support
    K.reproducing.normalized.meanZero ht x b.property (-c)

/-- The defining paraproduct integral, including its specialization to tests, is
invariant under adding a constant to the symbol. -/
theorem paraproductIntegral_add_constant (K : Kernels d) (b : Symbol d) (c : ℂ)
    (f g : Space d → ℂ) :
    let b' : Symbol d := ⟨fun x => b.val x + c, b.property.add (locallyIntegrable_const c)⟩
    (∫ t, (∫ x, pairingIntegrand K b' f g x t) ∂scaleMeasure) =
      ∫ t, (∫ x, pairingIntegrand K b f g x t) ∂scaleMeasure := by
  dsimp only
  apply integral_congr_ae
  filter_upwards [scale_pos_ae] with t ht
  congr 1
  funext x
  change Q K t (fun y => b.val y + c) x * P K t f x * star (Q K t g x) =
    Q K t b.val x * P K t f x * star (Q K t g x)
  exact congrArg (fun z => z * P K t f x * star (Q K t g x))
    (paraproductSymbolConstantInvariant_conditional K b c t ht x)

private theorem convolution_rescale (H : Kernel d) {t : ℝ} (ht : 0 < t)
    (v : Space d → ℂ) (x : Space d) :
    conv (scale H t) v x = ∫ u, H u * v (x - t • u) :=
  integral_scale_pair H ht (fun u => v (x - u))

private theorem test_schwartz (g : Test d) :
    ∃ G : Kernel d, ∀ x, G x = g x :=
  ⟨g.hasCompactSupport.toSchwartzMap g.contDiff, fun _ => rfl⟩

private theorem integrable_moment (H : Kernel d) :
    Integrable (fun x => ‖H x‖ * ‖x‖) := by
  simpa [mul_comm] using (H.integrable_pow_mul volume 1)

private theorem scaledConvolution_norm_le (H : Kernel d) {t : ℝ} (ht : 0 < t)
    {v : Space d → ℂ} (hv : Continuous v)
    {C : ℝ} (hC : ∀ x, ‖v x‖ ≤ C) (x : Space d) :
    ‖conv (scale H t) v x‖ ≤ C * ∫ u, ‖H u‖ := by
  rw [convolution_rescale H ht, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ ?_ ?_)
  · apply (H.integrable.mul_bdd (g := fun u : Space d => v (x - t • u)) ?_
      (.of_forall fun u => hC (x - t • u))).norm
    exact (hv.comp (by fun_prop)).aestronglyMeasurable
  · exact H.integrable.norm.const_mul _
  · intro u
    change ‖H u * v (x - t • u)‖ ≤ C * ‖H u‖
    rw [norm_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

private theorem scaledConvolution_cancel_bound (H : Kernel d)
    (hs : tsupport H ⊆ closedBall 0 1) (hm : ∫ x, H x = 0)
    {t : ℝ} (ht : 0 < t) {v : Space d → ℂ} (hv : LocallyIntegrable v volume)
    {L : ℝ} (hL : ∀ x y, ‖v x - v y‖ ≤ L * ‖x - y‖) (x : Space d) :
    ‖conv (scale H t) v x‖ ≤ L * t * ∫ u, ‖H u‖ * ‖u‖ := by
  rw [← convolution_sub_constant H hs hm ht x hv (v x), convolution_rescale H ht,
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ?_ ?_)
  · exact .of_forall fun _ => norm_nonneg _
  · exact (integrable_moment H).const_mul _
  · filter_upwards with u
    change ‖H u * (v (x - t • u) - v x)‖ ≤ L * t * (‖H u‖ * ‖u‖)
    rw [norm_mul]
    have h := hL (x - t • u) x
    rw [show x - t • u - x = -(t • u) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le] at h
    calc
      _ ≤ ‖H u‖ * (L * (t * ‖u‖)) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by ring

private theorem scaledConvolution_cutoff_eventually (H : Kernel d)
    (hs : tsupport H ⊆ closedBall 0 1) (χ : Cutoff d)
    {t : ℝ} (ht : 0 < t) (x : Space d) :
    ∀ᶠ R : ℝ in atTop,
      conv (scale H t) (scaleCutoff χ R) x = ∫ u, H u := by
  filter_upwards [scaleCutoff_eventually_eq_one χ (‖x‖ + t)] with R hR
  rw [convolution_rescale H ht]
  congr 1
  funext u
  by_cases hu : ‖u‖ ≤ 1
  · rw [hR _ ?_, mul_one]
    calc
      ‖x - t • u‖ ≤ ‖x‖ + ‖t • u‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + t := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        linarith [mul_le_mul_of_nonneg_left hu ht.le]
  · have hzero : H u = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hu (by simpa [mem_closedBall, dist_zero_right] using hs h))
    simp [hzero]

private theorem cutoff_difference (χ : Cutoff d) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, 1 ≤ R → ∀ x y : Space d,
      ‖scaleCutoff χ R x - scaleCutoff χ R y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨H, hH⟩ := test_schwartz (scaleCutoff χ 1)
  refine ⟨SchwartzMap.seminorm ℝ 0 1 H, apply_nonneg _ _, ?_⟩
  intro R hR x y
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have h (z : Space d) : H (R⁻¹ • z) = scaleCutoff χ R z := by
    rw [hH, scaleCutoff_apply χ one_ne_zero, scaleCutoff_apply χ hRpos.ne', inv_one,
      one_smul]
  rw [← h x, ← h y]
  refine (schwartz_norm_sub_le H _ _).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
  have hr : R⁻¹ ≤ 1 := (inv_le_one₀ hRpos).2 hR
  calc
    _ ≤ SchwartzMap.seminorm ℝ 0 1 H * (1 * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
        (apply_nonneg _ _)
    _ = _ := by rw [one_mul]

private theorem compactSupport_radius {v : Space d → ℂ} (hv : HasCompactSupport v) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x : Space d, A < ‖x‖ → v x = 0 := by
  obtain ⟨r, hr⟩ := hv.isBounded.subset_closedBall (0 : Space d)
  refine ⟨max 1 r, le_max_left .., fun x hx => image_eq_zero_of_notMem_tsupport ?_⟩
  intro h
  exact not_lt_of_ge (le_max_right (1 : ℝ) r) ((by
    simpa [mem_closedBall, dist_zero_right] using hr h : ‖x‖ ≤ r).trans_lt' hx)

private theorem scaledKernel_support {H : Kernel d} {A : ℝ}
    (hA : ∀ x : Space d, A < ‖x‖ → H x = 0)
    {t : ℝ} (ht : 0 < t) {x : Space d} (hx : A * t < ‖x‖) : scale H t x = 0 := by
  unfold scale
  rw [hA (t⁻¹ • x) ?_, smul_zero]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), ← div_eq_inv_mul]
  exact (lt_div_iff₀ ht).2 hx

private theorem scaledConvolution_support {H : Kernel d} {A B : ℝ}
    (hA : ∀ x : Space d, A < ‖x‖ → H x = 0)
    {v : Space d → ℂ} (hB : ∀ x, B < ‖x‖ → v x = 0)
    {t : ℝ} (ht : 0 < t) {x : Space d} (hx : B + A * t < ‖x‖) :
    conv (scale H t) v x = 0 := by
  rw [convolution_reflected]
  trans ∫ _ : Space d, (0 : ℂ)
  · congr 1
    funext y
    by_cases hy : B < ‖y‖
    · rw [hB y hy, mul_zero]
    · have hxy : A * t < ‖x - y‖ := by linarith [norm_sub_le x y, norm_le_norm_sub_add x y]
      rw [scaledKernel_support hA ht hxy, zero_mul]
  · simp

private theorem scaledKernel_difference (H : Kernel d) {t : ℝ} (ht : 0 < t)
    (x y : Space d) :
    ‖scale H t x - scale H t y‖ ≤
      ((t ^ d)⁻¹ * t⁻¹) * SchwartzMap.seminorm ℝ 0 1 H * ‖x - y‖ := by
  rw [scale, scale, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (schwartz_norm_sub_le H _ _) (by positivity)).trans ?_
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  ring_nf
  exact le_rfl

private theorem scaledConvolution_large_bound (H G : Kernel d) (hG : ∫ x, G x = 0)
    {t : ℝ} (ht : 0 < t) (x : Space d) :
    ‖conv (scale H t) G x‖ ≤
      ((t ^ d)⁻¹ * t⁻¹) * SchwartzMap.seminorm ℝ 0 1 H * ∫ y, ‖G y‖ * ‖y‖ := by
  have he : conv (scale H t) G x =
      ∫ y, (scale H t (x - y) - scale H t x) * G y := by
    rw [convolution_reflected]
    simp only [sub_mul]
    rw [integral_sub, integral_const_mul, hG, mul_zero, sub_zero]
    · exact G.integrable.bdd_mul ((dilate H ht.ne').continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
        (.of_forall fun y => scale_norm_le H ht (x - y))
    · exact G.integrable.const_mul _
  rw [he, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ?_ ?_)
  · exact .of_forall fun _ => norm_nonneg _
  · exact (integrable_moment G).const_mul _
  · filter_upwards with y
    change ‖(scale H t (x - y) - scale H t x) * G y‖ ≤
      ((t ^ d)⁻¹ * t⁻¹) * SchwartzMap.seminorm ℝ 0 1 H * (‖G y‖ * ‖y‖)
    rw [norm_mul]
    have h := scaledKernel_difference H ht (x - y) x
    rw [show x - y - x = -y by abel, norm_neg] at h
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = _ := by ring

private theorem integral_norm_le_of_ball {v : Space d → ℂ}
    (hv : AEStronglyMeasurable v volume) {r A : ℝ}
    (hs : ∀ x, r < ‖x‖ → v x = 0) (hA : ∀ x, ‖v x‖ ≤ A) :
    Integrable v volume ∧
      (∫ x, ‖v x‖) ≤ A * volume.real (closedBall (0 : Space d) r) := by
  let s := closedBall (0 : Space d) r
  let F := s.indicator (fun _ => A)
  have hF : Integrable F volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hVF : ∀ x, ‖v x‖ ≤ F x := by
    intro x
    by_cases hx : x ∈ s
    · simpa only [F, indicator_of_mem hx] using hA x
    · have hxr : r < ‖x‖ := lt_of_not_ge (fun h => hx (by simpa [s, mem_closedBall,
        dist_zero_right] using h))
      simp [F, indicator_of_notMem hx, hs x hxr]
  have hi : Integrable v volume := hF.mono' hv (.of_forall hVF)
  refine ⟨hi, (integral_mono hi.norm hF hVF).trans_eq ?_⟩
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]

private theorem scaledConvolution_measurable_slice (H : Kernel d)
    {g : Space d → ℂ} (hg : AEStronglyMeasurable g volume) (t : ℝ) :
    Measurable (conv (scale H t) g) := by
  have hm : Measurable (fun x : Space d => (x, t)) :=
    measurable_id.prodMk measurable_const
  simpa only [Function.comp_def] using (scaleConvolution_measurable H hg).comp hm

private theorem testConvolution_L1_bounds (H : Kernel d)
    (hs : tsupport H ⊆ closedBall 0 1) (g : meanZeroTests d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      Integrable (conv (scale H t) g.val) volume ∧
      (∫ x, ‖conv (scale H t) g.val x‖) ≤
        C * (if t ≤ 1 then 1 else t⁻¹) ∧
      ((∫ x, H x = 0) →
        (∫ x, ‖conv (scale H t) g.val x‖) ≤
          C * (if t ≤ 1 then t else t⁻¹)) := by
  obtain ⟨G, hG⟩ := test_schwartz g.val
  have hg : (g.val : Space d → ℂ) = G := funext fun x => (hG x).symm
  have hm : ∫ x, G x = 0 := by
    rw [← show (g.val : Space d → ℂ) = ⇑G from hg]
    exact (FourierAN06.Testing.mem_meanZeroTests g.val).1 g.property
  simp_rw [hg]
  obtain ⟨B, hB, hBsup⟩ := compactSupport_radius g.val.hasCompactSupport
  rw [hg] at hBsup
  have hHsup (x : Space d) (hx : 1 < ‖x‖) : H x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => by
      have h' : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hs h
      exact (not_lt_of_ge h') hx)
  let V := volume.real (closedBall (0 : Space d) (B + 1))
  let C₀ := SchwartzMap.seminorm ℝ 0 0 G * ∫ u, ‖H u‖
  let C₁ := SchwartzMap.seminorm ℝ 0 1 G * ∫ u, ‖H u‖ * ‖u‖
  let C₂ := SchwartzMap.seminorm ℝ 0 1 H * ∫ u, ‖G u‖ * ‖u‖
  have hV : 0 ≤ V := measureReal_nonneg
  have hC₀ : 0 ≤ C₀ := mul_nonneg (apply_nonneg _ _) (integral_nonneg fun _ => norm_nonneg _)
  have hC₁ : 0 ≤ C₁ := mul_nonneg (apply_nonneg _ _) (integral_nonneg fun _ => by positivity)
  have hC₂ : 0 ≤ C₂ := mul_nonneg (apply_nonneg _ _) (integral_nonneg fun _ => by positivity)
  refine ⟨(C₀ + C₁ + C₂) * V, by positivity, ?_⟩
  intro t ht
  have hmes := (scaledConvolution_measurable_slice H G.continuous.aestronglyMeasurable t).aestronglyMeasurable (μ := volume)
  by_cases hsmall : t ≤ 1
  · simp only [ite_eq_left hsmall]
    have hsup (x : Space d) (hx : B + 1 < ‖x‖) :
        conv (scale H t) G x = 0 :=
      scaledConvolution_support hHsup hBsup ht (by linarith)
    have h₀ := integral_norm_le_of_ball hmes hsup
      (scaledConvolution_norm_le H ht G.continuous (G.norm_le_seminorm ℝ))
    refine ⟨h₀.1, ?_, fun hzero => ?_⟩
    · rw [mul_one]
      exact h₀.2.trans (mul_le_mul_of_nonneg_right (by linarith) hV)
    · have h₁ := integral_norm_le_of_ball hmes hsup (fun x => by
        simpa only [C₁, mul_right_comm] using
          scaledConvolution_cancel_bound H hs hzero ht
            G.integrable.locallyIntegrable (schwartz_norm_sub_le G) x :
            ∀ x, ‖conv (scale H t) G x‖ ≤ C₁ * t)
      calc
        _ ≤ (C₁ * t) * V := h₁.2
        _ = (C₁ * V) * t := by ring
        _ ≤ _ := by gcongr; linarith
  · simp only [ite_eq_right hsmall]
    have ht₁ : 1 ≤ t := le_of_lt (lt_of_not_ge hsmall)
    have hsup (x : Space d) (hx : (B + 1) * t < ‖x‖) :
        conv (scale H t) G x = 0 :=
      scaledConvolution_support hHsup hBsup ht (by
        have hb := mul_le_mul_of_nonneg_left ht₁ (zero_le_one.trans hB)
        rw [mul_one] at hb
        linarith)
    have h₂ := integral_norm_le_of_ball hmes hsup (fun x => by
      simpa only [C₂, mul_assoc] using scaledConvolution_large_bound H G hm ht x :
        ∀ x, ‖conv (scale H t) G x‖ ≤ (t ^ d)⁻¹ * t⁻¹ * C₂)
    have hvol : volume.real (closedBall (0 : Space d) ((B + 1) * t)) = t ^ d * V := by
      unfold V
      rw [Measure.addHaar_real_closedBall' volume (0 : Space d)
        (r := (B + 1) * t) (by positivity),
        Measure.addHaar_real_closedBall' volume (0 : Space d)
        (r := B + 1) (by positivity), finrank_euclideanSpace, Fintype.card_fin, mul_pow]
      ring
    have hc : (t ^ d)⁻¹ * t⁻¹ * C₂ *
        volume.real (closedBall (0 : Space d) ((B + 1) * t)) = C₂ * V * t⁻¹ := by
      rw [hvol]
      field_simp
    have hle := h₂.2.trans (hc.le.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show C₂ ≤ C₀ + C₁ + C₂ by linarith) hV) (by positivity)))
    exact ⟨h₂.1, hle, fun _ => hle⟩

private theorem cutoffScaleEnvelope_integrable :
    Integrable (fun t : ℝ => if t ≤ 1 then t else t⁻¹) scaleMeasure := by
  rw [weighted_integrable_iff, show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro h; by_cases ht : t ≤ 1
      · exact Or.inl ⟨h, ht⟩
      · exact Or.inr (lt_of_not_ge ht)
    · rintro (h | h)
      · exact h.1
      · exact zero_lt_one.trans h]
  apply IntegrableOn.union
  · apply (integrableOn_const (μ := volume) (C := (1 : ℝ)) (s := Ioc (0 : ℝ) 1)
      (by simp)).congr_fun _ measurableSet_Ioc
    intro t ht
    simp [ite_eq_left ht.2, ht.1.ne']
  · apply (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num)
      (c := 1) zero_lt_one).congr_fun _ measurableSet_Ioi
    intro t ht
    have hp : 0 ≤ t := zero_le_one.trans ht.le
    simp only [ite_eq_right (not_le_of_gt ht.out), smul_eq_mul]
    rw [Real.rpow_neg hp, Real.rpow_two, pow_two, mul_inv]

private theorem tendsto_integrated_cutoff {F : ℝ → Space d → ℝ → ℂ}
    {f : Space d → ℝ → ℂ} {w : Space d → ℝ → ℝ} {C : ℝ}
    (hm : ∀ R, Measurable (fun p : Space d × ℝ => F R p.1 p.2))
    (hwi : ∀ t, 0 < t → Integrable (fun x => w x t) volume)
    (hw : ∀ t, 0 < t → (∫ x, w x t) ≤ C * (if t ≤ 1 then t else t⁻¹))
    (hbound : ∀ R, 1 ≤ R → ∀ t, 0 < t → ∀ x, ‖F R x t‖ ≤ w x t)
    (hlim : ∀ t, 0 < t → ∀ x, ∀ᶠ R in atTop, F R x t = f x t) :
    Tendsto (fun R => ∫ t, (∫ x, F R x t) ∂scaleMeasure) atTop
      (𝓝 (∫ t, (∫ x, f x t) ∂scaleMeasure)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => C * (if t ≤ 1 then t else t⁻¹))
  · refine .of_forall fun R => ?_
    have hh : StronglyMeasurable (uncurry (fun t x => F R x t)) :=
      ((hm R).comp measurable_swap).stronglyMeasurable
    exact hh.integral_prod_right.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    filter_upwards [scale_pos_ae] with t ht
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg ?_ (hwi t ht) ?_).trans (hw t ht))
    · exact .of_forall fun _ => norm_nonneg _
    · exact .of_forall (hbound R hR t ht)
  · exact cutoffScaleEnvelope_integrable.const_mul _
  · filter_upwards [scale_pos_ae] with t ht
    apply tendsto_integral_filter_of_dominated_convergence (fun x => w x t)
    · exact .of_forall fun R =>
        ((hm R).comp (measurable_id.prodMk (measurable_const (a := t)))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact .of_forall (hbound R hR t ht)
    · exact hwi t ht
    · exact .of_forall fun x =>
        tendsto_const_nhds.congr' ((hlim t ht x).mono fun _ h => h.symm)

private theorem pairing_cutoff_left (K : Kernels d) (b : Symbol d)
    {A : ℝ} (hA : 0 ≤ A) (hQ : ∀ t, 0 < t → ∀ x, ‖Q K t b.val x‖ ≤ A)
    (χ : Cutoff d) (g : meanZeroTests d) :
    Tendsto (fun R => pairing K b (scaleCutoff χ R) g.val) atTop
      (𝓝 (∫ t, (∫ x, Q K t b.val x * star (Q K t g.val x)) ∂scaleMeasure)) := by
  obtain ⟨C, hC, hc⟩ := scaleCutoff_norm_le χ
  obtain ⟨D, _, hD⟩ := testConvolution_L1_bounds K.ψ K.reproducing.normalized.support g
  let M := A * (C * ∫ u, ‖K.φ u‖)
  have hM : 0 ≤ M := mul_nonneg hA (mul_nonneg hC (integral_nonneg fun _ => norm_nonneg _))
  apply tendsto_integrated_cutoff
    (F := fun R x t => pairingIntegrand K b (scaleCutoff χ R) g.val x t)
    (f := fun x t => Q K t b.val x * star (Q K t g.val x))
    (w := fun x t => M * ‖Q K t g.val x‖) (C := M * D)
  · intro R
    exact ((scaleConvolution_measurable K.ψ b.property.aestronglyMeasurable).mul
      (scaleConvolution_measurable K.φ (scaleCutoff χ R).continuous.aestronglyMeasurable)).mul
      (continuous_star.measurable.comp
        (scaleConvolution_measurable K.ψ g.val.continuous.aestronglyMeasurable))
  · intro t ht
    exact (hD t ht).1.norm.const_mul _
  · intro t ht
    change (∫ x, M * ‖conv (scale K.ψ t) g.val x‖) ≤ _
    rw [integral_const_mul, mul_assoc (a := M) (b := D)]
    exact mul_le_mul_of_nonneg_left ((hD t ht).2.2 K.reproducing.normalized.meanZero) hM
  · intro R _ t ht x
    have hp := scaledConvolution_norm_le K.φ ht (scaleCutoff χ R).continuous (hc R) x
    change ‖Q K t b.val x * P K t (scaleCutoff χ R) x * star (Q K t g.val x)‖ ≤ _
    simp only [norm_mul, norm_star, M]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hQ t ht x) hp (norm_nonneg _) hA) (norm_nonneg _)
  · intro t ht x
    filter_upwards [scaledConvolution_cutoff_eventually K.φ K.averaging.2.1 χ ht x] with R hR
    change Q K t b.val x * P K t (scaleCutoff χ R) x * star (Q K t g.val x) = _
    rw [show P K t (scaleCutoff χ R) x = 1 from hR.trans K.averaging.2.2, mul_one]

private theorem pairing_cutoff_right (K : Kernels d) (b : Symbol d)
    {A : ℝ} (hA : 0 ≤ A) (hQ : ∀ t, 0 < t → ∀ x, ‖Q K t b.val x‖ ≤ A)
    (χ : Cutoff d) (g : meanZeroTests d) :
    Tendsto (fun R => pairing K b g.val (scaleCutoff χ R)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := scaleCutoff_norm_le χ
  obtain ⟨L, hL, hl⟩ := cutoff_difference χ
  obtain ⟨D, _, hD⟩ := testConvolution_L1_bounds K.φ K.averaging.2.1 g
  let B₀ := C * ∫ u, ‖K.ψ u‖
  let B₁ := L * ∫ u, ‖K.ψ u‖ * ‖u‖
  let M := A * (B₀ + B₁)
  have hB₀ : 0 ≤ B₀ := mul_nonneg hC (integral_nonneg fun _ => norm_nonneg _)
  have hB₁ : 0 ≤ B₁ := mul_nonneg hL (integral_nonneg fun _ => by positivity)
  have hM : 0 ≤ M := mul_nonneg hA (add_nonneg hB₀ hB₁)
  have hmain : Tendsto (fun R => pairing K b g.val (scaleCutoff χ R)) atTop
      (𝓝 (∫ t, (∫ x : Space d, (0 : ℂ)) ∂scaleMeasure)) := by
    apply tendsto_integrated_cutoff
      (F := fun R x t => pairingIntegrand K b g.val (scaleCutoff χ R) x t)
      (f := fun _ _ => 0)
      (w := fun x t => (M * (if t ≤ 1 then t else 1)) * ‖P K t g.val x‖)
      (C := M * D)
      (d := d)
    · intro R
      exact ((scaleConvolution_measurable K.ψ b.property.aestronglyMeasurable).mul
        (scaleConvolution_measurable K.φ g.val.continuous.aestronglyMeasurable)).mul
        (continuous_star.measurable.comp
          (scaleConvolution_measurable K.ψ (scaleCutoff χ R).continuous.aestronglyMeasurable))
    · intro t ht
      exact (hD t ht).1.norm.const_mul _
    · intro t ht
      change (∫ x, (M * (if t ≤ 1 then t else 1)) * ‖conv (scale K.φ t) g.val x‖) ≤ _
      rw [integral_const_mul]
      by_cases ht₁ : t ≤ 1
      · simp only [ite_eq_left ht₁]
        calc
          _ ≤ (M * t) * D :=
            mul_le_mul_of_nonneg_left (by simpa [ht₁] using (hD t ht).2.1) (mul_nonneg hM ht.le)
          _ = _ := by ring
      · simp only [ite_eq_right ht₁, mul_one]
        rw [mul_assoc (a := M) (b := D)]
        exact mul_le_mul_of_nonneg_left (by simpa [ht₁] using (hD t ht).2.1) hM
    · intro R hR t ht x
      have hcut : ‖Q K t (scaleCutoff χ R) x‖ ≤ (B₀ + B₁) * (if t ≤ 1 then t else 1) := by
        split
        · have h := scaledConvolution_cancel_bound K.ψ K.reproducing.normalized.support
            K.reproducing.normalized.meanZero ht
            (scaleCutoff χ R).continuous.locallyIntegrable (hl R hR) x
          apply h.trans
          calc
            _ = B₁ * t := by unfold B₁; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₀) ht.le
        · rw [mul_one]
          exact (scaledConvolution_norm_le K.ψ ht (scaleCutoff χ R).continuous (hc R) x).trans
            (le_add_of_nonneg_right hB₁)
      change ‖Q K t b.val x * P K t g.val x * star (Q K t (scaleCutoff χ R) x)‖ ≤ _
      rw [norm_mul, norm_mul, norm_star, mul_right_comm]
      calc
        _ ≤ A * ((B₀ + B₁) * (if t ≤ 1 then t else 1)) * ‖P K t g.val x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hQ t ht x) hcut (norm_nonneg _) hA) (norm_nonneg _)
        _ = _ := by simp only [M, mul_assoc]
    · intro t ht x
      filter_upwards [scaledConvolution_cutoff_eventually K.ψ K.reproducing.normalized.support χ ht x] with R hR
      change Q K t b.val x * P K t g.val x * star (Q K t (scaleCutoff χ R) x) = 0
      rw [show Q K t (scaleCutoff χ R) x = 0 from hR.trans K.reproducing.normalized.meanZero,
        star_zero, mul_zero]
  simpa only [integral_zero] using hmain

private theorem convolutionL2_inner_swap (H : Kernel d) (hr : IsReal H) (he : IsEven H)
    {t : ℝ} (ht : 0 < t) (f g : L2 d) :
    ⟪convolutionL2 H t g, f⟫_ℂ = ⟪g, convolutionL2 H t f⟫_ℂ := by
  rw [← (Lp.fourierTransformₗᵢ (Space d) ℂ).inner_map_map (convolutionL2 H t g) f,
     ← (Lp.fourierTransformₗᵢ (Space d) ℂ).inner_map_map g (convolutionL2 H t f)]
  change ⟪(𝓕 (convolutionL2 H t g) : L2 d), (𝓕 f : L2 d)⟫_ℂ =
    ⟪(𝓕 g : L2 d), (𝓕 (convolutionL2 H t f) : L2 d)⟫_ℂ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fourier_convolutionL2 H ht g, fourier_convolutionL2 H ht f] with ξ hg hf
  rw [RCLike.inner_apply, RCLike.inner_apply, hg, hf]
  have hreal : star (𝓕 H (t • ξ)) = 𝓕 H (t • ξ) := by
    have hh := fourier_real_of_even hr he (t • ξ)
    apply Complex.ext
    · simp
    · change -(𝓕 H (t • ξ)).im = (𝓕 H (t • ξ)).im
      change (𝓕 H (t • ξ)).im = 0 at hh
      rw [hh, neg_zero]
  change (𝓕 f : L2 d) ξ * star (𝓕 H (t • ξ) * (𝓕 g : L2 d) ξ) =
    𝓕 H (t • ξ) * (𝓕 f : L2 d) ξ * star ((𝓕 g : L2 d) ξ)
  rw [star_mul, hreal]
  ring

private theorem symbol_L2_on_cube (hd : 0 < d) (b : Symbol d)
    (hb : cubeBMOENorm b.val < ∞) (J : Cube d) :
    ∃ f : L2 d, (f : Space d → ℂ) =ᵐ[volume] (cubeSet J).indicator b.val := by
  obtain ⟨C, hC, hbound⟩ := cubeL2MeanOscillationBound d hd
  obtain ⟨f, hf, _⟩ := cube_oscillation_L2 C hC hbound b hb J
  let c := cubeMean b.val J
  have hg : MemLp ((cubeSet J).indicator (fun _ => c)) 2 volume :=
    memLp_indicator_const 2 (measurableSet_cubeSet J).nullMeasurableSet _
      (Or.inr (isCompact_cubeSet J).measure_lt_top.ne)
  refine ⟨f + hg.toLp _, ?_⟩
  filter_upwards [Lp.coeFn_add f (hg.toLp _), hf, hg.coeFn_toLp] with x ha hf' hg'
  rw [ha]
  change f x + hg.toLp _ x = _
  rw [hf', hg']
  by_cases hx : x ∈ cubeSet J <;> simp [hx, c]

private theorem convolutionL2_test_ae (H : Kernel d) {t : ℝ} (ht : 0 < t) (g : Test d) :
    ((convolutionL2 H t (testAsL2 g) : L2 d) : Space d → ℂ) =ᵐ[volume] conv (scale H t) g := by
  apply (convolution_memL2 d H t ht (testAsL2 g)).2.trans
  exact .of_forall (convolution_congr_right _ (testAsL2_ae g))

private theorem convolution_localize (H : Kernel d) {A t : ℝ}
    (hA : ∀ x : Space d, A < ‖x‖ → H x = 0) (ht : 0 < t)
    {s : Set (Space d)} {v : Space d → ℂ} {x : Space d}
    (hsub : closedBall x (A * t) ⊆ s) :
    conv (scale H t) (s.indicator v) x = conv (scale H t) v x := by
  rw [convolution_reflected, convolution_reflected]
  congr 1
  funext y
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy]
  · have hh : A * t < ‖x - y‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact lt_of_not_ge (fun h => hy (hsub h))
    simp only [scaledKernel_support hA ht hh, zero_mul]

private theorem inner_L2_eq_integral (f g : L2 d) :
    ⟪g, f⟫_ℂ = ∫ x, f x * star (g x) := by
  rw [MeasureTheory.L2.inner_def]
  congr 1

private def smoothingPairing (H : Kernel d) (b : Symbol d) (g : Test d) (t : ℝ) : ℂ :=
  ∫ x, b.val x * star (conv (scale H t) g x)

private theorem finite_reproducing_pairing (K : Kernels d) (b : Symbol d)
    (hb : cubeBMOENorm b.val < ∞) (g : Test d) {a R : ℝ} (ha : 0 < a) (haR : a < R) :
    (∫ t in Ioc a R, (∫ x, Q K t b.val x * star (Q K t g x)) ∂scaleMeasure) =
      smoothingPairing K.Φ b g a - smoothingPairing K.Φ b g R := by
  have hR : 0 < R := ha.trans haR
  obtain ⟨B, hB, hBg⟩ := compactSupport_radius g.hasCompactSupport
  obtain ⟨A, hA, hAΦ⟩ := compactSupport_radius K.reproducing.compactSupport
  have hψ (x : Space d) (hx : 1 < ‖x‖) : K.ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx.not_ge (by
      simpa [mem_closedBall, dist_zero_right] using K.reproducing.normalized.support h))
  let r := B + (A + 2) * R
  have hr : 0 < r := by dsimp [r]; positivity
  let J := centeredCube (0 : Space d) (2 * r) (by positivity)
  have hsub : closedBall (0 : Space d) r ⊆ cubeSet J :=
    closedBall_subset_centeredCube (0 : Space d) hr
  obtain ⟨f, hf⟩ := symbol_L2_on_cube K.dimension_pos b hb J
  let G := testAsL2 g
  let L : L2 d →L⋆[ℂ] ℂ := (innerSL ℂ).flip f
  obtain ⟨hi, he⟩ := reproduce_L2_window d K.reproducing a R ha haR G
  have hW :
      (∫ t in Ioc a R, L (convolutionL2 K.ψ t (convolutionL2 K.ψ t G)) ∂scaleMeasure) =
        L (convolutionL2 K.Φ a G) - L (convolutionL2 K.Φ R G) := by
    rw [ContinuousLinearMap.integral_comp_commSL RCLike.conj_smul L hi, he, map_sub]
  have hleft (t : ℝ) (ht : t ∈ Ioc a R) :
      (∫ x, Q K t b.val x * star (Q K t g x)) =
        L (convolutionL2 K.ψ t (convolutionL2 K.ψ t G)) := by
    have ht₀ := ha.trans ht.1
    change _ = ⟪convolutionL2 K.ψ t (convolutionL2 K.ψ t G), f⟫_ℂ
    rw [convolutionL2_inner_swap K.ψ K.reproducing.normalized.real
      K.reproducing.normalized.even ht₀, inner_L2_eq_integral]
    apply integral_congr_ae
    filter_upwards [(convolution_memL2 d K.ψ t ht₀ f).2,
      convolutionL2_test_ae K.ψ ht₀ g] with x hx₁ hx₂
    rw [hx₁, hx₂]
    change conv (scale K.ψ t) b.val x * star (conv (scale K.ψ t) g x) = _
    by_cases hx : ‖x‖ ≤ B + 1 * t
    · have hJ : closedBall x (1 * t) ⊆ cubeSet J := by
        intro y hy
        apply hsub
        rw [mem_closedBall, dist_zero_right]
        rw [mem_closedBall, dist_eq_norm] at hy
        have hnorm := norm_sub_le y x
        have hy' := norm_le_norm_sub_add y x
        have hR' : 0 ≤ A * R := by positivity
        unfold r
        linarith [ht.2]
      rw [convolution_congr_right _ hf, convolution_localize K.ψ hψ ht₀ hJ]
    · rw [scaledConvolution_support hψ hBg ht₀ (lt_of_not_ge hx), star_zero, mul_zero, mul_zero]
  have hright (t : ℝ) (ht : 0 < t) (htR : t ≤ R) :
      L (convolutionL2 K.Φ t G) = smoothingPairing K.Φ b g t := by
    change ⟪convolutionL2 K.Φ t G, f⟫_ℂ = _
    rw [inner_L2_eq_integral, smoothingPairing]
    apply integral_congr_ae
    filter_upwards [hf, convolutionL2_test_ae K.Φ ht g] with x hx₁ hx₂
    rw [hx₁, hx₂]
    by_cases hx : ‖x‖ ≤ B + A * t
    · have hmem : x ∈ cubeSet J := hsub (by
        rw [mem_closedBall, dist_zero_right]
        unfold r
        have hAt := mul_le_mul_of_nonneg_left htR (zero_le_one.trans hA)
        linarith)
      rw [indicator_of_mem hmem]
    · rw [scaledConvolution_support hAΦ hBg ht (lt_of_not_ge hx), star_zero, mul_zero, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc hleft, hW, hright a ha haR.le, hright R hR le_rfl]

private theorem tendsto_scaledConvolution_zero (H : Kernel d) (hm : ∫ u, H u = 1)
    (G : Kernel d) (x : Space d) :
    Tendsto (fun t => conv (scale H t) G x) (𝓝[>] (0 : ℝ)) (𝓝 (G x)) := by
  have hF : Tendsto (fun t : ℝ => ∫ u, H u * G (x - t • u)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u, H u * G x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun u => ‖H u‖ * SchwartzMap.seminorm ℝ 0 0 G)
    · exact .of_forall fun t => (show Continuous (fun u : Space d => H u * G (x - t • u))
        from H.continuous.mul (G.continuous.comp (by fun_prop))).aestronglyMeasurable
    · exact .of_forall fun t => .of_forall fun u => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (G.norm_le_seminorm ℝ _) (norm_nonneg _)
    · exact H.integrable.norm.mul_const _
    · refine .of_forall fun u => ?_
      have hc : Continuous (fun t : ℝ => H u * G (x - t • u)) :=
        continuous_const.mul (G.continuous.comp (by fun_prop))
      simpa using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  rw [integral_mul_const, hm, one_mul] at hF
  apply hF.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (convolution_rescale H ht.out (G : Space d → ℂ) x).symm

private theorem tendsto_smoothingPairing_zero (H : Kernel d) (hH : HasCompactSupport H)
    (hm : ∫ x, H x = 1) (b : Symbol d) (g : Test d) :
    Tendsto (smoothingPairing H b g) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, b.val x * star (g x))) := by
  obtain ⟨G, hG⟩ := test_schwartz g
  have hg : (g : Space d → ℂ) = G := funext fun x => (hG x).symm
  obtain ⟨A, hA, hAs⟩ := compactSupport_radius hH
  obtain ⟨B, _, hBs⟩ := compactSupport_radius g.hasCompactSupport
  rw [hg] at hBs
  let s := closedBall (0 : Space d) (B + A)
  have hloc : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 :=
    Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)
      ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have heq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      smoothingPairing H b g t = ∫ x in s, b.val x * star (conv (scale H t) G x) := by
    filter_upwards [hloc] with t ht
    rw [smoothingPairing, hg, ← integral_indicator measurableSet_closedBall]
    congr 1
    funext x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
    · have hxx : B + A < ‖x‖ := lt_of_not_ge (fun h => hx (by
        simpa [s, mem_closedBall, dist_zero_right] using h))
      rw [indicator_of_notMem hx, scaledConvolution_support hAs hBs ht.1
        (lt_of_le_of_lt (by
          have h := mul_le_mul_of_nonneg_left ht.2 (zero_le_one.trans hA)
          linarith) hxx), star_zero, mul_zero]
  apply Tendsto.congr' (Filter.EventuallyEq.symm heq)
  have he : (∫ x, b.val x * star (g x)) = ∫ x in s, b.val x * star (G x) := by
    simp_rw [← hG]
    rw [← integral_indicator measurableSet_closedBall]
    congr 1
    funext x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
    · have hxx : B + A < ‖x‖ := lt_of_not_ge (fun h => hx (by
        simpa [s, mem_closedBall, dist_zero_right] using h))
      rw [indicator_of_notMem hx, hBs _ (by linarith), star_zero, mul_zero]
  rw [he]
  let C := SchwartzMap.seminorm ℝ 0 0 G * ∫ u, ‖H u‖
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun t x => b.val x * star (conv (scale H t) G x)) (fun x => ‖b.val x‖ * C)
  · refine .of_forall fun t => b.property.aestronglyMeasurable.restrict.mul ?_
    exact (continuous_star.measurable.comp
      (scaledConvolution_measurable_slice H G.continuous.aestronglyMeasurable t)).aestronglyMeasurable
  · filter_upwards [hloc] with t ht
    refine .of_forall fun x => ?_
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left
      (scaledConvolution_norm_le H ht.1 G.continuous (G.norm_le_seminorm ℝ) x) (norm_nonneg _)
  · exact (b.property.integrableOn_isCompact (isCompact_closedBall _ _)).norm.mul_const _
  · exact .of_forall fun x =>
      tendsto_const_nhds.mul (continuous_star.continuousAt.tendsto.comp
        (tendsto_scaledConvolution_zero H hm G x))

private theorem cube_oscillation_L1 (b : Symbol d) (hb : cubeBMOENorm b.val < ∞) (J : Cube d) :
    (∫ x in cubeSet J, ‖b.val x - cubeMean b.val J‖) ≤
      volume.real (cubeSet J) * (cubeBMOENorm b.val).toReal := by
  have h := cubeMeanOscillation_le_cubeBMOENorm b.val J
  rw [cubeMeanOscillationFormula b.val b.property] at h
  have h' := ENNReal.toReal_mono hb.ne h
  rw [ENNReal.toReal_ofReal (by positivity)] at h'
  rw [← div_eq_inv_mul, div_le_iff₀ (volumeReal_cube_pos J)] at h'
  simpa only [mul_comm] using h'

private theorem tendsto_smoothingPairing_top (H : Kernel d) (hH : HasCompactSupport H)
    (b : Symbol d) (hb : cubeBMOENorm b.val < ∞) (g : meanZeroTests d) :
    Tendsto (smoothingPairing H b g.val) atTop (𝓝 0) := by
  obtain ⟨G, hG⟩ := test_schwartz g.val
  have hg : (g.val : Space d → ℂ) = G := funext fun x => (hG x).symm
  have hGzero : ∫ x, G x = 0 := by
    simp_rw [hG]
    exact (FourierAN06.Testing.mem_meanZeroTests g.val).1 g.property
  obtain ⟨A, hA, hAs⟩ := compactSupport_radius hH
  obtain ⟨B, hB, hBs⟩ := compactSupport_radius g.val.hasCompactSupport
  rw [hg] at hBs
  let C := SchwartzMap.seminorm ℝ 0 1 H * ∫ x, ‖G x‖ * ‖x‖
  have hC : 0 ≤ C := mul_nonneg (apply_nonneg _ _) (integral_nonneg fun _ => by positivity)
  let D := C * (2 * (B + A)) ^ d * (cubeBMOENorm b.val).toReal
  apply squeeze_zero_norm'
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := zero_lt_one.trans_le hR
    let r := (B + A) * R
    have hr : 0 < r := by dsimp [r]; positivity
    let J := centeredCube (0 : Space d) (2 * r) (by positivity)
    let s := cubeSet J
    have hs : MeasurableSet s := measurableSet_cubeSet J
    have hB_R : B + A * R ≤ r := by
      dsimp [r]
      have hh := mul_le_mul_of_nonneg_left hR (zero_le_one.trans hB)
      linarith
    have hsup (x : Space d) (hx : x ∉ s) : conv (scale H R) G x = 0 := by
      apply scaledConvolution_support hAs hBs hRpos
      apply hB_R.trans_lt
      apply lt_of_not_ge
      intro h
      exact hx (closedBall_subset_centeredCube (0 : Space d) hr (by
        simpa [mem_closedBall, dist_zero_right] using h))
    have hJ (v : Space d → ℂ) :
        (∫ x, v x * star (conv (scale H R) G x)) =
          ∫ x in s, v x * star (conv (scale H R) G x) := by
      rw [← integral_indicator hs]
      congr 1
      funext x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, hsup x hx, star_zero, mul_zero]
    have hz : ∫ x, conv (scale H R) G x = 0 := by
      change ∫ x, (MeasureTheory.convolution (scale H R)
        (G : Space d → ℂ) (ContinuousLinearMap.mul ℂ ℂ) volume) x = 0
      rw [integral_convolution (ContinuousLinearMap.mul ℂ ℂ)
        (show Integrable (scale H R) volume from (dilate H hRpos.ne').integrable)
        G.integrable, hGzero, map_zero]
    let c := cubeMean b.val J
    have hv : IntegrableOn (fun x => b.val x - c) s :=
      (b.property.sub (locallyIntegrable_const c)).integrableOn_isCompact (isCompact_cubeSet J)
    have hq := (scaledConvolution_measurable_slice H G.continuous.aestronglyMeasurable R)
    let M := (R ^ d)⁻¹ * R⁻¹ * C
    have hM : 0 ≤ M := by positivity
    have hMbound (x : Space d) : ‖star (conv (scale H R) G x)‖ ≤ M := by
      rw [norm_star]
      simpa only [M, C, mul_assoc] using scaledConvolution_large_bound H G hGzero hRpos x
    have hq_meas : AEStronglyMeasurable (fun x => star (conv (scale H R) G x)) (volume.restrict s) :=
      (continuous_star.measurable.comp hq).aestronglyMeasurable
    have hconst : (∫ x in s, c * star (conv (scale H R) G x)) = 0 := by
      rw [← hJ (fun _ => c), integral_const_mul, integral_star, hz, star_zero, mul_zero]
    have hsub :
        smoothingPairing H b g.val R = ∫ x in s, (b.val x - c) * star (conv (scale H R) G x) := by
      rw [smoothingPairing, hg, hJ b.val]
      simp only [sub_mul]
      rw [integral_sub, hconst, sub_zero]
      · exact (b.property.integrableOn_isCompact (isCompact_cubeSet J)).mul_bdd hq_meas
          (.of_forall hMbound)
      · exact ((integrableOn_const (isCompact_cubeSet J).measure_lt_top.ne :
          IntegrableOn (fun _ => c) s)).mul_bdd hq_meas (.of_forall hMbound)
    rw [hsub]
    calc
      _ ≤ ∫ x in s, M * ‖b.val x - c‖ := by
        apply norm_integral_le_of_norm_le (hv.norm.const_mul _)
        exact .of_forall fun x => by
          rw [norm_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hMbound x) (norm_nonneg _)
      _ = M * ∫ x in s, ‖b.val x - c‖ := integral_const_mul _ _
      _ ≤ M * (volume.real s * (cubeBMOENorm b.val).toReal) :=
        mul_le_mul_of_nonneg_left (cube_oscillation_L1 b hb J) hM
      _ = D * R⁻¹ := by
        change M * (volume.real (cubeSet J) * (cubeBMOENorm b.val).toReal) = _
        rw [volumeReal_cube]
        change M * ((2 * r)^d * (cubeBMOENorm b.val).toReal) = _
        dsimp only [r, M, D]
        rw [show 2 * ((B + A) * R) = (2 * (B + A)) * R by ring, mul_pow]
        field_simp
  · simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul D

private theorem full_reproducing_pairing (K : Kernels d) (b : Symbol d)
    (hb : cubeBMOENorm b.val < ∞) {A : ℝ} (hA : 0 ≤ A)
    (hQ : ∀ t, 0 < t → ∀ x, ‖Q K t b.val x‖ ≤ A) (g : meanZeroTests d) :
    (∫ t, (∫ x, Q K t b.val x * star (Q K t g.val x)) ∂scaleMeasure) =
      ∫ x, b.val x * star (g.val x) := by
  let a := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let R := fun n : ℕ => (n : ℝ) + 2
  let F := fun t : ℝ => ∫ x, Q K t b.val x * star (Q K t g.val x)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haR (n : ℕ) : a n < R n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ha' : a n ≤ 1 := by
      dsimp [a]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
      linarith
    exact ha'.trans_lt (by dsimp [R]; linarith)
  have halim : Tendsto a atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall ha⟩
  have hRlim : Tendsto R atTop atTop :=
    (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hF : Measurable F := by
    have hQb := scaleConvolution_measurable K.ψ b.property.aestronglyMeasurable
    have hQg := scaleConvolution_measurable K.ψ g.val.continuous.aestronglyMeasurable
    have hsm : StronglyMeasurable
        (uncurry (fun t x => Q K t b.val x * star (Q K t g.val x))) :=
      ((hQb.mul (continuous_star.measurable.comp hQg)).comp measurable_swap).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  obtain ⟨D, _, hg⟩ := testConvolution_L1_bounds K.ψ K.reproducing.normalized.support g
  have hbound (t : ℝ) (ht : 0 < t) : ‖F t‖ ≤ (A * D) * (if t ≤ 1 then t else t⁻¹) := by
    calc
      _ ≤ ∫ x, A * ‖Q K t g.val x‖ := by
        apply norm_integral_le_of_norm_le ((hg t ht).1.norm.const_mul A)
        refine .of_forall fun x => ?_
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right (hQ t ht x) (norm_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul, mul_assoc (a := A) (b := D)]
        exact mul_le_mul_of_nonneg_left ((hg t ht).2.2 K.reproducing.normalized.meanZero) hA
  have hlim : Tendsto (fun n => ∫ t in Ioc (a n) (R n), F t ∂scaleMeasure)
      atTop (𝓝 (∫ t, F t ∂scaleMeasure)) := by
    simp_rw [← integral_indicator measurableSet_Ioc]
    apply tendsto_integral_of_dominated_convergence (fun t : ℝ => (A * D) * (if t ≤ 1 then t else t⁻¹))
    · exact fun n => (hF.indicator measurableSet_Ioc).aestronglyMeasurable
    · exact cutoffScaleEnvelope_integrable.const_mul _
    · intro n
      filter_upwards [scale_pos_ae] with t ht
      by_cases he : t ∈ Ioc (a n) (R n)
      · rw [indicator_of_mem he]
        exact hbound t ht
      · rw [indicator_of_notMem he, norm_zero]
        exact (norm_nonneg _).trans (hbound t ht)
    · filter_upwards [scale_pos_ae] with t ht
      apply tendsto_const_nhds.congr'
      filter_upwards [(halim.mono_right nhdsWithin_le_nhds).eventually (eventually_lt_nhds ht),
        hRlim.eventually (eventually_ge_atTop t)] with n h₁ h₂
      exact (indicator_of_mem (show t ∈ Ioc (a n) (R n) from ⟨h₁, h₂⟩) F).symm
  have hsmall := (tendsto_smoothingPairing_zero K.Φ K.reproducing.compactSupport
    K.reproducing.mass_one b g.val).comp halim
  have hlarge := (tendsto_smoothingPairing_top K.Φ K.reproducing.compactSupport b hb g).comp hRlim
  have hlim' : Tendsto (fun n => ∫ t in Ioc (a n) (R n), F t ∂scaleMeasure)
      atTop (𝓝 (∫ x, b.val x * star (g.val x))) := by
    rw [← sub_zero (∫ x, b.val x * star (g.val x))]
    exact (hsmall.sub hlarge).congr fun n =>
      (finite_reproducing_pairing K b hb g.val (ha n) (haR n)).symm
  exact tendsto_nhds_unique hlim hlim'

/-- The bounded standard paraproduct has the two constant-test limits of
AN06-C06-06, conditional on the standard-kernel theorem. -/
theorem bmoParaproduct_conditional (hkernel : ParaproductStandardKernel) : BMOParaproduct := by
  intro d K
  obtain ⟨C, hC, hKS⟩ := hkernel K
  obtain ⟨A, hA, hBQ⟩ := bmoConvolutionBound K
  refine ⟨C, hC, fun b hb => ?_⟩
  obtain ⟨T, S, hT, hL2, hpair, hα, hconst, hk, hweak⟩ := hKS b hb
  refine ⟨T, S, hT, hL2, hpair, hα, hconst, hk, hweak, ?_⟩
  let M := A * (cubeBMOENorm b.val).toReal
  have hM : 0 ≤ M := mul_nonneg hA.le ENNReal.toReal_nonneg
  have hQ : ∀ t, 0 < t → ∀ x, ‖Q K t b.val x‖ ≤ M := hBQ b hb
  intro χ g
  constructor
  · have h := pairing_cutoff_left K b hM hQ χ g
    rw [full_reproducing_pairing K b hb hM hQ g] at h
    exact h.congr (fun R => (hpair (scaleCutoff χ R) g.val).2.symm)
  · have h := continuous_star.continuousAt.tendsto.comp (pairing_cutoff_right K b hM hQ χ g)
    have hs : star (0 : ℂ) = 0 := star_zero _
    rw [hs] at h
    exact h.congr (fun R => congrArg star (hpair g.val (scaleCutoff χ R)).2.symm)

end FourierAN06.Paraproducts

theorem _root_.«FourierAN06».«Paraproducts».«bmoParaproduct» : _root_.«Specs».«FourierAN06».«Paraproducts».«BMOParaproduct» :=
  @_root_.«FourierAN06».«Paraproducts».«bmoParaproduct_conditional» (@_root_.«FourierAN06».«Paraproducts».«paraproductStandardKernel»)
theorem _root_.«FourierAN06».«Paraproducts».«paraproductSymbolConstantInvariant» : _root_.«Specs».«FourierAN06».«Paraproducts».«ParaproductSymbolConstantInvariant» :=
  @_root_.«FourierAN06».«Paraproducts».«paraproductSymbolConstantInvariant_conditional»
