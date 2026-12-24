import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcbeurling
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.CauchyKernel
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.MultiplierL2
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace YeChenII.Qcbeurling

open DiskSpec QcSpec MultiplierL2Spec CauchyKernelSpec

local instance : planeArea.IsAddHaarMeasure :=
  inferInstanceAs (volume : Measure ℂ).IsAddHaarMeasure

theorem beurling_isometric : QcbeurlingSpec.beurling_isometric_type :=
  beurling.norm_map

private theorem exists_smooth_approx {u : ℂ → ℂ} (hu : MemLp u 2 planeArea)
    {K : Set ℂ} (hK : IsCompact K) (hs : ∀ᵐ z ∂planeArea, z ∉ K → u z = 0) :
    ∃ S > 0, ∃ f : ℕ → ℂ → ℂ,
      (∀ᵐ z ∂planeArea, z ∉ closedBall 0 S → u z = 0) ∧
      (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n) ∧ tsupport (f n) ⊆ closedBall 0 S) ∧
      Tendsto (fun n => eLpNorm (f n - u) 2 planeArea) atTop (𝓝 0) := by
  obtain ⟨S, hS, hKS⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
  let U : Opens ℂ := ⟨ball 0 S, isOpen_ball⟩
  let ε (n : ℕ) := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hε (n : ℕ) : 0 < ε n := ENNReal.ofReal_pos.mpr (by positivity)
  choose f hf using fun n => Mollify.dense_plane_tests U (hu.restrict (ball 0 S)) (ε n) (hε n)
  have heq (n : ℕ) :
      eLpNorm ((f n : ℂ → ℂ) - u) 2 planeArea =
        eLpNorm ((f n : ℂ → ℂ) - u) 2 (planeArea.restrict (ball 0 S)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict isOpen_ball.measurableSet.nullMeasurableSet]
    apply eLpNorm_congr_ae
    filter_upwards [hs] with z hz
    by_cases hzU : z ∈ ball (0 : ℂ) S
    · simp [hzU]
    · have hφ : f n z = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hzU ((f n).tsupport_subset h))
      simp [hzU, hφ, hz (fun h => hzU (hKS h))]
  refine ⟨S, hS, fun n => f n, ?_, fun n => ⟨(f n).contDiff, (f n).hasCompactSupport,
    (f n).tsupport_subset.trans ball_subset_closedBall⟩, ?_⟩
  · filter_upwards [hs] with z hz h
    exact hz (fun h' => h (ball_subset_closedBall (hKS h')))
  · have ht : Tendsto ε atTop (𝓝 0) := by
      simpa [ε] using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    intro n
    change eLpNorm ((f n : ℂ → ℂ) - u) 2 planeArea ≤ ε n
    rw [heq, eLpNorm_sub_comm]
    exact (hf n).le

private theorem tendsto_test_integrals {f : ℕ → ℂ → ℂ} {g h : ℂ → ℂ} {V : Set ℂ}
    (hf : ∀ n, MemLp (f n) 2 (planeArea.restrict V))
    (hg : MemLp g 2 (planeArea.restrict V)) (hh : MemLp h 2 (planeArea.restrict V))
    (hV : support h ⊆ V)
    (ht : Tendsto (fun n => eLpNorm (f n - g) 2 (planeArea.restrict V)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * h x ∂planeArea) atTop
      (𝓝 (∫ x, g x * h x ∂planeArea)) := by
  let μ := planeArea.restrict V
  let B := ContinuousLinearMap.mul ℂ ℂ
  let P := (B.lpPairing μ 2 2).flip (hh.toLp h)
  have hP {v : ℂ → ℂ} (hv : MemLp v 2 μ) : P (hv.toLp v) = ∫ x, v x * h x ∂planeArea := by
    change B.lpPairing μ 2 2 (hv.toLp v) (hh.toLp h) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    calc
      _ = ∫ x, v x * h x ∂μ := integral_congr_ae (hv.coeFn_toLp.mul hh.coeFn_toLp)
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [notMem_support.mp (fun hs => hx (hV hs)), mul_zero]
  have ht' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr ht
  rw [← hP hg]
  exact ((P.continuous.tendsto _).comp ht').congr fun n => hP (hf n)

private theorem integrable_mul_compact {v : ℂ → ℂ} (hv : LocallyIntegrable v planeArea)
    {h : ℂ → ℂ} (hh : Continuous h) (hcs : HasCompactSupport h) :
    Integrable (fun x => v x * h x) planeArea :=
  hv.integrable_smul_right_of_hasCompactSupport hh hcs

private theorem pair_linear {v a b : ℂ → ℂ}
    (ha : Integrable (fun x => v x * a x) planeArea)
    (hb : Integrable (fun x => v x * b x) planeArea) (c d : ℂ) :
    (∫ x, v x * (c * a x + d * b x) ∂planeArea) =
      c * (∫ x, v x * a x ∂planeArea) + d * (∫ x, v x * b x ∂planeArea) := by
  calc
    _ = ∫ x, c * (v x * a x) + d * (v x * b x) ∂planeArea :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    _ = _ := by rw [integral_add (ha.const_mul c) (hb.const_mul d), integral_const_mul,
      integral_const_mul]

private theorem partial_continuous {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (e : ℂ) :
    Continuous (planePartial e v) :=
  (hv.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem partial_compact {v : ℂ → ℂ} (hv : HasCompactSupport v) (e : ℂ) :
    HasCompactSupport (planePartial e v) :=
  hv.fderiv_apply ℝ e

private theorem smooth_integration_by_parts {v φ : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (c d : ℂ) :
    (∫ x, (c * planePartial 1 v x + d * planePartial Complex.I v x) * φ x ∂planeArea) =
      -(∫ x, v x * (c * planePartial 1 φ x + d * planePartial Complex.I φ x) ∂planeArea) := by
  -- Compact support is supplied by the test in both integrations.
  have hleft (e : ℂ) := integrable_mul_compact (partial_continuous hv e).locallyIntegrable
    hφ.continuous hcs
  have hright (e : ℂ) := integrable_mul_compact hv.continuous.locallyIntegrable
    (partial_continuous hφ e) (partial_compact hcs e)
  have ibp (e : ℂ) :
      (∫ x, φ x * planePartial e v x ∂planeArea) =
        -(∫ x, v x * planePartial e φ x ∂planeArea) := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e)
      (hleft e) (hright e) (integrable_mul_compact hv.continuous.locallyIntegrable hφ.continuous hcs)
      (fun x _ => hv.differentiable (by simp) x) (fun x _ => hφ.differentiable (by simp) x)
    simpa only [QcSpec.planePartial, neg_neg, mul_comm (fderiv ℝ v _ e)] using congrArg Neg.neg h.symm
  conv_lhs => arg 2; ext x; rw [mul_comm]
  rw [pair_linear (by simpa only [mul_comm (φ _)] using hleft 1)
      (by simpa only [mul_comm (φ _)] using hleft Complex.I),
    pair_linear (hright 1) (hright Complex.I), ibp 1, ibp Complex.I]
  ring


private def combinedPartial (c d : ℂ) (v : ℂ → ℂ) (x : ℂ) : ℂ :=
  c * planePartial 1 v x + d * planePartial Complex.I v x

private theorem dz_combined (v : ℂ → ℂ) : combinedPartial (1 / 2) (-Complex.I / 2) v = planeDz v := by
  funext x
  unfold combinedPartial QcSpec.planeDz QcSpec.wirtingerZ
  ring

private theorem dbar_combined (v : ℂ → ℂ) : combinedPartial (1 / 2) (Complex.I / 2) v = planeDbar v := by
  funext x
  unfold combinedPartial QcSpec.planeDbar QcSpec.wirtingerBar
  ring

private theorem combined_continuous {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (c d : ℂ) :
    Continuous (combinedPartial c d φ) :=
  (continuous_const.mul (partial_continuous hφ 1)).add
    (continuous_const.mul (partial_continuous hφ Complex.I))

private theorem combined_support (φ : ℂ → ℂ) (c d : ℂ) :
    support (combinedPartial c d φ) ⊆ tsupport φ := by
  intro x hx
  by_contra h
  have hz (e : ℂ) : planePartial e φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun he => h ((tsupport_fderiv_apply_subset ℝ e) he))
  exact hx (by simp [combinedPartial, hz])

private theorem loc_integrable_of_ball_L2 {g : ℂ → ℂ}
    (hg : ∀ R > 0, MemLp g 2 (planeArea.restrict (ball 0 R))) : LocallyIntegrable g planeArea := by
  intro z
  let R := ‖z‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hz : z ∈ ball (0 : ℂ) R := by simp [R, mem_ball, dist_zero_right]
  let : IsFiniteMeasure (planeArea.restrict (ball (0 : ℂ) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact ⟨ball 0 R, isOpen_ball.mem_nhds hz, (hg R hR).integrable (by norm_num)⟩

private theorem smooth_dz_Lp {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hcs : HasCompactSupport v)
    (hu : MemLp v 2 planeArea) (hdz : MemLp (planeDz (transform v)) 2 planeArea) :
    hdz.toLp _ = beurling (hu.toLp v) := by
  obtain ⟨hs, hb⟩ := CauchyKernel.smooth_transform v hv hcs
  obtain ⟨R, hR, C, hC, hdec⟩ := CauchyKernel.smooth_transform_decay v hv hcs
  have hbLp : MemLp (planeDbar (transform v)) 2 planeArea := hb.symm ▸ hu
  have hEq := MultiplierL2.decaying_derivatives beurling MultiplierL2.fourier_beurling
    (transform v) hs ⟨C, R + 1, by positivity, by positivity, fun z hz =>
      (hdec z (by linarith)).1⟩ hdz hbLp
  have hbEq : hbLp.toLp _ = hu.toLp v :=
    MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun hb))
  exact hEq.trans (congrArg beurling hbEq)

private theorem pass_test_identity
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ n R, 0 < R → MemLp (f n) 2 (planeArea.restrict (ball 0 R)))
    (hg : ∀ R > 0, MemLp g 2 (planeArea.restrict (ball 0 R)))
    (ht : ∀ R > 0, Tendsto (fun n => eLpNorm (f n - g) 2 (planeArea.restrict (ball 0 R)))
      atTop (𝓝 0))
    (hfs : ∀ n, ContDiff ℝ ∞ (f n))
    {k : ℂ → ℂ} (hk : MemLp k 2 planeArea)
    (c d : ℂ)
    (hkn : ∀ n, MemLp (combinedPartial c d (f n)) 2 planeArea)
    (hkt : Tendsto (fun n => eLpNorm (combinedPartial c d (f n) - k) 2 planeArea)
      atTop (𝓝 0))
    (φ : PlaneTest (⊤ : Opens ℂ) ℂ) :
    planeTestPairing univ k φ = -planeTestPairing univ g (combinedPartial c d φ) := by
  obtain ⟨R, hR, hφR⟩ := φ.hasCompactSupport.isBounded.subset_ball_lt 0 (0 : ℂ)
  have hφGlobal : MemLp (φ : ℂ → ℂ) 2 planeArea :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have ha := tendsto_test_integrals (V := univ)
    (f := fun n => combinedPartial c d (f n)) (g := k) (h := (φ : ℂ → ℂ))
    (by simpa only [Measure.restrict_univ] using hkn)
    (hk.restrict _) (hφGlobal.restrict _) (subset_univ _)
    (by simpa only [Measure.restrict_univ] using hkt)
  have hsupport := combined_support (φ : ℂ → ℂ) c d
  have hφL : MemLp (combinedPartial c d φ) 2 (planeArea.restrict (ball 0 R)) :=
    (combined_continuous φ.contDiff c d).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsupport
        (isClosed_tsupport _)))
  have hb := tendsto_test_integrals (fun n => hf n R hR) (hg R hR) hφL
    (hsupport.trans hφR) (ht R hR)
  simp only [planeTestPairing, Measure.restrict_univ]
  exact tendsto_nhds_unique ha (hb.neg.congr fun n =>
    (smooth_integration_by_parts (hfs n) φ.contDiff φ.hasCompactSupport c d).symm)

private theorem locallyL2_of_ball {v : ℂ → ℂ}
    (hv : ∀ R > 0, MemLp v 2 (planeArea.restrict (ball 0 R))) :
    PlaneLocallyL2 univ v := by
  intro K hK _
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
  exact (hv R hR).mono_measure (Measure.restrict_mono hKR le_rfl)

private theorem sobolev_of_wirtinger {v a b : ℂ → ℂ}
    (hv : PlaneLocallyL2 univ v)
    (ha : MemLp a 2 planeArea) (hb : MemLp b 2 planeArea)
    (hZ : HasWeakDz univ v a) (hBar : HasWeakDbar univ v b) :
    W12Loc (𝕜 := ℂ) univ v := by
  have hder (e c d : ℂ) (he : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ →
      planePartial e φ = fun x => c * planeDz φ x + d * planeDbar φ x) :
      HasWeakPartial univ e v (fun x => c * a x + d * b x) := by
    have hg : MemLp (fun x => c * a x + d * b x) 2 planeArea :=
      (ha.const_mul c).add (hb.const_mul d)
    refine ⟨isOpen_univ, hZ.2.1, (hg.locallyIntegrable (by norm_num)).locallyIntegrableOn univ, fun φ _ => ?_⟩
    have haφ := integrable_mul_compact (ha.locallyIntegrable (by norm_num))
      φ.continuous φ.hasCompactSupport
    have hbφ := integrable_mul_compact (hb.locallyIntegrable (by norm_num))
      φ.continuous φ.hasCompactSupport
    have hvL : LocallyIntegrable v planeArea := locallyIntegrableOn_univ.mp hZ.2.1
    have htest (s t : ℂ) : Integrable (fun x => v x * combinedPartial s t φ x) planeArea :=
      integrable_mul_compact hvL (combined_continuous φ.contDiff s t)
        (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
          (closure_minimal (combined_support _ _ _) (isClosed_tsupport _)))
    have h1 := hZ.2.2.2 φ (subset_univ _)
    have h2 := hBar.2.2.2 φ (subset_univ _)
    simp only [planeTestPairing, Measure.restrict_univ] at h1 h2 ⊢
    rw [he φ φ.contDiff]
    change (∫ x, (c * a x + d * b x) * φ x ∂planeArea) = _
    conv_lhs => arg 2; ext x; rw [mul_comm]
    rw [pair_linear (by simpa only [mul_comm (φ _)] using haφ)
      (by simpa only [mul_comm (φ _)] using hbφ),
      pair_linear (by simpa only [dz_combined] using htest (1 / 2) (-Complex.I / 2))
        (by simpa only [dbar_combined] using htest (1 / 2) (Complex.I / 2))]
    simp_rw [mul_comm (φ _)]
    rw [h1, h2]
    ring
  have hx (φ : ℂ → ℂ) : planePartial 1 φ = fun x => 1 * planeDz φ x + 1 * planeDbar φ x := by
    funext x
    unfold QcSpec.planeDz QcSpec.planeDbar QcSpec.wirtingerZ QcSpec.wirtingerBar
    ring
  have hy (φ : ℂ → ℂ) : planePartial Complex.I φ =
      fun x => Complex.I * planeDz φ x + (-Complex.I) * planeDbar φ x := by
    funext x
    unfold QcSpec.planeDz QcSpec.planeDbar QcSpec.wirtingerZ QcSpec.wirtingerBar
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨_, _, hv, ?_, ?_, hder 1 1 1 (fun φ _ => hx φ),
    hder Complex.I Complex.I (-Complex.I) (fun φ _ => hy φ)⟩
  · exact fun K _ _ => ((ha.const_mul 1).add (hb.const_mul 1)).restrict K
  · exact fun K _ _ => ((ha.const_mul Complex.I).add (hb.const_mul (-Complex.I))).restrict K

theorem weak_derivatives : QcbeurlingSpec.weak_derivatives_type := by
  intro u hu hsupport
  obtain ⟨K, hK, hzero⟩ := hsupport
  obtain ⟨S, hS, f, hsu, hf, ht⟩ := exists_smooth_approx hu hK hzero
  have hfn (n : ℕ) : MemLp (f n) 2 planeArea :=
    (hf n).1.continuous.memLp_of_hasCompactSupport (hf n).2.1
  have hsf (n : ℕ) : ∀ᵐ z ∂planeArea, z ∉ closedBall 0 S → f n z = 0 :=
    Eventually.of_forall fun _ hz => image_eq_zero_of_notMem_tsupport (fun h => hz ((hf n).2.2 h))
  let v := transform u
  let vn n := transform (f n)
  let a : ℂ → ℂ := beurling (hu.toLp u)
  have ha : MemLp a 2 planeArea := Lp.memLp _
  have hv (R : ℝ) (hR : 0 < R) : MemLp v 2 (planeArea.restrict (ball 0 R)) :=
    (CauchyKernel.local_L2_bound R S hR hS u hu hsu).1
  have hvn (n : ℕ) (R : ℝ) (hR : 0 < R) : MemLp (vn n) 2 (planeArea.restrict (ball 0 R)) :=
    (CauchyKernel.local_L2_bound R S hR hS (f n) (hfn n) (hsf n)).1
  have hvt (R : ℝ) (hR : 0 < R) :
      Tendsto (fun n => eLpNorm (vn n - v) 2 (planeArea.restrict (ball 0 R))) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * (R + S))) ht (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
    intro n
    exact CauchyKernel.local_L2_continuity R S hR hS (f n) u (hfn n) hu (hsf n) hsu
  have hsv (n : ℕ) := CauchyKernel.smooth_transform (f n) (hf n).1 (hf n).2.1
  have hzn (n : ℕ) : MemLp (planeDz (vn n)) 2 planeArea :=
    (CauchyKernel.smooth_transform_derivatives_L2 (f n) (hf n).1 (hf n).2.1).1
  have hbn (n : ℕ) : MemLp (planeDbar (vn n)) 2 planeArea := (hsv n).2.symm ▸ hfn n
  have hbt : Tendsto (fun n => eLpNorm (planeDbar (vn n) - u) 2 planeArea) atTop (𝓝 0) :=
    ht.congr fun n => by rw [(hsv n).2]
  have hzt : Tendsto (fun n => eLpNorm (planeDz (vn n) - a) 2 planeArea) atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hzn a ha).mp
    rw [Lp.toLp_coeFn]
    have htLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hfn u hu).mpr ht
    exact ((beurling.continuous.tendsto _).comp htLp).congr fun n =>
      (smooth_dz_Lp (hf n).1 (hf n).2.1 (hfn n) (hzn n)).symm
  have hvL := (loc_integrable_of_ball_L2 hv).locallyIntegrableOn univ
  have hZ : HasWeakDz univ v a := by
    refine ⟨isOpen_univ, hvL, (ha.locallyIntegrable (by norm_num)).locallyIntegrableOn univ, fun φ _ => ?_⟩
    simpa only [dz_combined] using pass_test_identity hvn hv hvt (fun n => (hsv n).1)
      ha (1 / 2) (-Complex.I / 2) (by simpa only [dz_combined] using hzn)
      (by simpa only [dz_combined] using hzt) φ
  have hBar : HasWeakDbar univ v u := by
    refine ⟨isOpen_univ, hvL, (hu.locallyIntegrable (by norm_num)).locallyIntegrableOn univ, fun φ _ => ?_⟩
    simpa only [dbar_combined] using pass_test_identity hvn hv hvt (fun n => (hsv n).1)
      hu (1 / 2) (Complex.I / 2) (by simpa only [dbar_combined] using hbn)
      (by simpa only [dbar_combined] using hbt) φ
  exact ⟨hZ, hBar, sobolev_of_wirtinger (locallyL2_of_ball hv) ha hu hZ hBar⟩

end YeChenII.Qcbeurling
