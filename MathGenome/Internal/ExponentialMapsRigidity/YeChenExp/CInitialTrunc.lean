import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CInitialTrunc
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHarmonicBoundary
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncBorel
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open Set Filter MeasureTheory D12Complex Metric InnerProductSpace
open scoped Topology ENNReal ContDiff Laplacian

namespace YeChenExp

open Specs.YeChenExp.CInitialTrunc

local notation "G" => Specs.YeChenExp.Green.planeGreen
open private chainComponent_eq truncatedComponent_domain planeGreen_nonneg
  planeGreen_continuousAt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncBorel
open private chain_riemann from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz
open private laplacian_continuousOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHarmonicBoundary

private theorem disk_normalization {V : Set ℂ} (hV : IsChainDomain V) :
    BiholomorphicPair unitDisk V (normalizedRiemannPair V 0).1
      (normalizedRiemannPair V 0).2 ∧ (normalizedRiemannPair V 0).1 0 = 0 := by
  have h := normalized_riemann_pair (chain_riemann hV)
  exact ⟨by simpa only [chainComponent_eq hV] using h.2.1, h.2.2.1⟩

private theorem centered_green_exterior {V : Set ℂ} (hV : IsChainDomain V)
    {r : ℝ} (hr : 0 < r) (hs : conformalRadius V 0 / r ≤ 1 / 16)
    {z : ℂ} (hz : r / 4 ≤ ‖z‖) :
    G V 0 z ≤ 4 * Real.sqrt (conformalRadius V 0 / r) := by
  by_cases hmem : z ∈ V
  · let ψ := (normalizedRiemannPair V 0).1
    let φ := (normalizedRiemannPair V 0).2
    obtain ⟨hp, hψ⟩ := disk_normalization hV
    change BiholomorphicPair unitDisk V ψ φ at hp
    change ψ 0 = 0 at hψ
    have hzero : z ≠ 0 := by rintro rfl; simp at hz; linarith
    have hp' := (normalized_riemann_pair (chain_riemann hV)).2.1
    have hg := planeGreen_eq_riemann (chain_riemann hV)
      hp' hψ (chainComponent_eq hV |>.symm ▸ hmem) hzero
    change G V 0 z = -Real.log ‖φ z‖ at hg
    let d := deriv ψ 0
    have hR : 0 < conformalRadius V 0 := conformalRadius_pos (chain_riemann hV)
    have hd : conformalRadius V 0 = ‖d‖ :=
      conformalRadius_eq_norm_deriv (chain_riemann hV)
        hp' hψ
    have hd0 : d ≠ 0 := by
      intro he
      rw [hd, he, norm_zero] at hR
      exact (lt_irrefl _) hR
    have hinj : InjOn ψ unitDisk := fun a ha b hb hab => by
      rw [← hp.2.2.2.2.1 ha, ← hp.2.2.2.2.1 hb, hab]
    let f : ℂ → ℂ := fun w => d⁻¹ * ψ w
    have hf : UnivalentOn unitDisk f :=
      ⟨⟨hp.1.1, fun w hw => (hp.1.2 w hw).const_mul _⟩,
        fun a ha b hb hab => hinj ha hb (mul_left_cancel₀ (inv_ne_zero hd0) hab)⟩
    have hf0 : f 0 = 0 := by simp [f, hψ]
    have hdiff := hp.1.2 0 (show (0 : ℂ) ∈ unitDisk by exact mem_ball_self zero_lt_one)
    have hf1 : deriv f 0 = 1 := by
      rw [(hdiff.hasDerivAt.const_mul d⁻¹).deriv, ← show d = deriv ψ 0 from rfl,
        inv_mul_cancel₀ hd0]
    have hw := hp.2.2.2.2.2 hmem
    have hm := hp.2.2.2.1
    have htmem : φ z ∈ unitDisk := hm hmem
    let t := ‖φ z‖
    have ht : t < 1 := mem_ball_zero_iff.mp htmem
    have ht0 : 0 ≤ t := norm_nonneg _
    have h := (koebe_growth f hf hf0 hf1 (φ z) htmem).2
    change ‖d⁻¹ * ψ (φ z)‖ ≤ t / (1 - t)^2 at h
    rw [hw, norm_mul, norm_inv, ← hd, ← div_eq_inv_mul] at h
    have hx := (div_le_iff₀ hR).mp h
    rw [div_mul_eq_mul_div] at hx
    have hx := (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr ht))).mp hx
    have hs0 : 0 ≤ conformalRadius V 0 / r := (div_pos hR hr).le
    have hsq : (1 - t)^2 ≤ 4 * (conformalRadius V 0 / r) := by
      have h₁ := mul_le_mul_of_nonneg_right hz (sq_nonneg (1 - t))
      have h₂ : t * conformalRadius V 0 ≤ conformalRadius V 0 := by nlinarith
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hr).2
      nlinarith [h₁, h₂, hx]
    have hb : 1 - t ≤ 2 * Real.sqrt (conformalRadius V 0 / r) := by
      have h₁ := Real.sq_sqrt hs0
      have h₂ := Real.sqrt_nonneg (conformalRadius V 0 / r)
      nlinarith
    have hsmall : Real.sqrt (conformalRadius V 0 / r) ≤ 1 / 4 :=
      (Real.sqrt_le_iff).2 ⟨by norm_num, by simpa only [show (1 / 4 : ℝ)^2 = 1 / 16 by norm_num] using hs⟩
    have ht' : 1 / 2 ≤ t := by linarith
    have htpos : 0 < t := by linarith
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr htpos)
    rw [Real.log_inv] at hl
    rw [hg]
    change -Real.log t ≤ _
    calc
      -Real.log t ≤ t⁻¹ - 1 := hl
      _ = (1 - t) / t := by field_simp
      _ ≤ 2 * (1 - t) := (div_le_iff₀ htpos).2 (by nlinarith)
      _ ≤ 4 * Real.sqrt (conformalRadius V 0 / r) := by linarith
  · rw [planeGreen_zero (by simpa [chainComponent_eq hV] using hmem)]
    positivity

private theorem green_boundary_average {V O : Set ℂ}
    (hV : IsChainDomain V) (hO : IsChainDomain O) (hsub : O ⊆ V)
    (μ : Measure ℂ) (hμ : μ.support ⊆ frontier O)
    (hmean : ∀ u : ℂ → ℝ, ContinuousOn u (closure O) → HarmonicOn O u →
      (∫ z, u z ∂μ) = u 0) :
    Real.log (conformalRadius V 0 / conformalRadius O 0) = ∫ z, G V 0 z ∂μ := by
  let u : Set ℂ → ℂ → ℝ := fun W z =>
    if z = 0 then Real.log (conformalRadius W 0) else G W 0 z + Real.log ‖z - 0‖
  have hregV : HarmonicOn V (u V) := by
    simpa only [chainComponent_eq hV] using planeGreen_regular_part (chain_riemann hV)
  have hregO : HarmonicOn O (u O) := by
    simpa only [chainComponent_eq hO] using planeGreen_regular_part (chain_riemann hO)
  have hh : HarmonicOn O (fun z => u V z - u O z) := by
    apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hO.1).2
    exact (((HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hV.1).1 hregV).mono hsub).sub
      ((HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hO.1).1 hregO)
  have hc : ContinuousOn (fun z => u V z - u O z) (closure O) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst z
      exact ((hh.2.1.continuousOn 0 hO.2.2.2).continuousAt
        (hO.1.mem_nhds hO.2.2.2)).continuousWithinAt
    · have hcV := planeGreen_continuousAt hV hz0
      have hcO := planeGreen_continuousAt hO hz0
      have heq : (fun w => u V w - u O w) =ᶠ[𝓝 z] (fun w => G V 0 w - G O 0 w) := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [u, hw]
      exact ((hcV.sub hcO).congr heq.symm).continuousWithinAt
  have h := hmean _ hc hh
  have heq : ∀ᵐ z ∂μ, u V z - u O z = G V 0 z := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with z hz
    have hzO : z ∉ O := fun hm => (hμ hz).2 (hO.1.interior_eq.symm ▸ hm)
    have hz0 : z ≠ 0 := fun e => hzO (e.symm ▸ hO.2.2.2)
    have hG : G O 0 z = 0 := planeGreen_zero (by rwa [chainComponent_eq hO])
    simp [u, hz0, hG]
  rw [integral_congr_ae heq] at h
  rw [Real.log_div (conformalRadius_pos (chain_riemann hV)).ne'
    (conformalRadius_pos (chain_riemann hO)).ne']
  simpa [u] using h.symm

private theorem truncated_frontier {V : Set ℂ} {r : ℝ}
    (hV : IsOpen V) (hzero : (0 : ℂ) ∈ V) (hr : 0 < r) :
    frontier (connectedComponentIn (V ∩ ball (0 : ℂ) (r / 2)) 0) ∩ V ⊆
      sphere 0 (r / 2) := by
  let O := connectedComponentIn (V ∩ ball (0 : ℂ) (r / 2)) 0
  have hO : O ⊆ V ∩ ball 0 (r / 2) := connectedComponentIn_subset _ _
  intro z hz
  have hcl : z ∈ closure (ball (0 : ℂ) (r / 2)) :=
    closure_mono (hO.trans inter_subset_right) hz.1.1
  have hd := mem_closedBall.mp (closure_ball_subset_closedBall hcl)
  apply mem_sphere.mpr (le_antisymm hd (le_of_not_gt fun h => ?_))
  have hz' : z ∈ V ∩ ball 0 (r / 2) := ⟨hz.2, mem_ball.mpr h⟩
  have h0 : (0 : ℂ) ∈ V ∩ ball 0 (r / 2) :=
    ⟨hzero, mem_ball_self (by linarith)⟩
  rw [connectedComponentIn_eq_image h0] at hz
  have hclosed := isClosed_connectedComponent (x := (⟨0, h0⟩ : ↥(V ∩ ball 0 (r / 2))))
  have hm : (⟨z, hz'⟩ : ↥(V ∩ ball 0 (r / 2))) ∈ connectedComponent ⟨0, h0⟩ :=
    (Topology.IsEmbedding.subtypeVal.isInducing.isClosed_iff').mp hclosed _ hz.1.1
  have ho : IsOpen (Subtype.val '' connectedComponent (⟨0, h0⟩ : ↥(V ∩ ball 0 (r / 2)))) := by
    rw [← connectedComponentIn_eq_image h0]
    exact (hV.inter isOpen_ball).connectedComponentIn
  exact hz.1.2 (ho.interior_eq.symm ▸ mem_image_of_mem Subtype.val hm)

private theorem scaled_radial_cutoff :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ r : ℝ, 0 < r →
      ∃ η : ℂ → ℝ, ContDiff ℝ ∞ η ∧ (∀ z, 0 ≤ η z ∧ η z ≤ 1) ∧
        (∀ z, ‖z‖ ≤ r / 4 → η z = 0) ∧
        (∀ z, r / 2 ≤ ‖z‖ → η z = 1) ∧
        (∀ z, ‖z‖ < r / 4 → Δ η z = 0) ∧
        (∀ z, |Δ η z| ≤ M / r ^ 2) := by
  let b : ContDiffBump (0 : ℂ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let χ : ℂ → ℝ := fun z => 1 - b z
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub b.contDiff
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_num)
  have hχ0 (z : ℂ) (hz : ‖z‖ ≤ 1 / 4) : χ z = 0 := by
    have hb := b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz)
    simp [χ, hb]
  have hχ1 (z : ℂ) (hz : 1 / 2 ≤ ‖z‖) : χ z = 1 := by
    have hb := b.zero_of_le_dist (by simpa only [dist_zero_right] using hz)
    simp [χ, hb]
  have hcont : Continuous (Δ χ) :=
    continuousOn_univ.mp (laplacian_continuousOn isOpen_univ hχ2.contDiffOn)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).bddAbove_image
    hcont.abs.continuousOn
  let M := max 1 B
  have hM : 1 ≤ M := le_max_left _ _
  have hbound (z : ℂ) : |Δ χ z| ≤ M := by
    by_cases hz : ‖z‖ ≤ 1 / 2
    · exact (hB (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hz))).trans (le_max_right _ _)
    · have he : χ =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hz)]
          with w hw
        exact hχ1 w hw.le
      rw [(laplacian_congr_nhds he).eq_of_nhds, laplacian_const, Pi.zero_apply, abs_zero]
      exact zero_le_one.trans hM
  refine ⟨M, hM, fun r hr => ?_⟩
  let η : ℂ → ℝ := fun z => χ (r⁻¹ • z)
  have hη : ContDiff ℝ ∞ η := hχ.comp (contDiff_id.const_smul _)
  have hn (z : ℂ) : ‖r⁻¹ • z‖ = ‖z‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), div_eq_inv_mul]
  have hη0 (z : ℂ) (hz : ‖z‖ ≤ r / 4) : η z = 0 := by
    apply hχ0
    rw [hn, div_le_iff₀ hr]
    linarith
  have hη1 (z : ℂ) (hz : r / 2 ≤ ‖z‖) : η z = 1 := by
    apply hχ1
    rw [hn, le_div_iff₀ hr]
    linarith
  refine ⟨η, hη, fun z => ⟨sub_nonneg.mpr b.le_one, sub_le_self _ b.nonneg⟩, hη0, hη1,
    fun z hz => ?_, fun z => ?_⟩
  · have he : η =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      exact hη0 w hw.le
    rw [(laplacian_congr_nhds he).eq_of_nhds, laplacian_const, Pi.zero_apply]
  · have hd : iteratedFDeriv ℝ 2 η =
        fun w => r⁻¹ ^ 2 • iteratedFDeriv ℝ 2 χ (r⁻¹ • w) :=
      iteratedFDeriv_comp_const_smul r⁻¹ hχ2
    have hl : Δ η z = r⁻¹ ^ 2 * Δ χ (r⁻¹ • z) := by
      rw [laplacian_eq_iteratedFDeriv_complexPlane η, laplacian_eq_iteratedFDeriv_complexPlane χ, hd]
      simp only [smul_apply, smul_eq_mul]
      ring
    rw [hl, abs_mul, abs_of_nonneg (sq_nonneg _), div_eq_inv_mul, inv_pow]
    exact mul_le_mul_of_nonneg_left (hbound _) (by positivity)

private theorem harmonic_mass_cut {V O : Set ℂ} (hV : IsChainDomain V)
    (hO : IsChainDomain O) (hsub : O ⊆ V) {r M : ℝ} (hr : 0 < r) (hM : 1 ≤ M)
    (hball : O ⊆ ball 0 (r / 2)) {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηrange : ∀ z, 0 ≤ η z ∧ η z ≤ 1) (hη0 : η 0 = 0)
    (hη1 : ∀ z, r / 2 ≤ ‖z‖ → η z = 1)
    (hΔ0 : ∀ z, ‖z‖ < r / 4 → Δ η z = 0)
    (hΔ : ∀ z, |Δ η z| ≤ M / r ^ 2)
    (hs : conformalRadius V 0 / r ≤ 1 / 16)
    (μ : ProbabilityMeasure ℂ)
    (hformula : IntegrableOn (fun z => G O 0 z * Δ η z) O planeArea ∧
      (∫ z, η z ∂(μ : Measure ℂ)) = η 0 + (2 * Real.pi)⁻¹ *
        ∫ z in O, G O 0 z * Δ η z ∂planeArea) :
    (μ : Measure ℂ).real (sphere 0 (r / 2)) ≤ M / 2 * Real.sqrt (conformalRadius V 0 / r) := by
  let S := sphere (0 : ℂ) (r / 2)
  let B := ball (0 : ℂ) (r / 2)
  let q := Real.sqrt (conformalRadius V 0 / r)
  let F := 4 * q * (M / r ^ 2)
  have hF : 0 ≤ F := by dsimp [F, q]; positivity
  have hηint : Integrable η (μ : Measure ℂ) :=
    (integrable_const (1 : ℝ)).mono' hη.continuous.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs, abs_of_nonneg (hηrange z).1]
        using (hηrange z).2)
  have hI : Integrable (S.indicator (fun _ => (1 : ℝ))) (μ : Measure ℂ) :=
    (integrable_const _).indicator isClosed_sphere.measurableSet
  have hmass : (μ : Measure ℂ).real S ≤ ∫ z, η z ∂(μ : Measure ℂ) := by
    rw [← integral_indicator_one isClosed_sphere.measurableSet]
    apply integral_mono hI hηint
    intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz, hη1 z]
      exact (mem_sphere_zero_iff_norm.mp hz).ge
    · simpa [indicator_of_notMem hz] using (hηrange z).1
  have hcomp : (∫ z in O, G O 0 z * Δ η z ∂planeArea) ≤ ∫ z in B, F ∂planeArea := by
    rw [← integral_indicator hO.1.measurableSet, ← integral_indicator isOpen_ball.measurableSet]
    apply integral_mono (hformula.1.integrable_indicator hO.1.measurableSet)
      ((integrableOn_const (s := B) (μ := planeArea) (C := F) (measure_ball_lt_top.ne)).integrable_indicator
        isOpen_ball.measurableSet)
    intro z
    by_cases hz : z ∈ O
    · rw [indicator_of_mem hz, indicator_of_mem (hball hz)]
      by_cases hrad : ‖z‖ < r / 4
      · simpa [hΔ0 z hrad] using hF
      · have hG := (planeGreen_mono (chain_riemann hO) (chain_riemann hV)
          (y := z) hsub).trans (centered_green_exterior hV hr hs (le_of_not_gt hrad))
        calc
          G O 0 z * Δ η z ≤ G O 0 z * (M / r ^ 2) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hΔ z)) (planeGreen_nonneg hO z)
          _ ≤ F := mul_le_mul_of_nonneg_right hG (by positivity)
    · rw [indicator_of_notMem hz]
      exact indicator_nonneg (fun _ _ => hF) _
  have hvol : planeArea.real B = (r / 2) ^ 2 * Real.pi := by
    change (volume (ball (0 : ℂ) (r / 2))).toReal = _
    rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    simp
  calc
    (μ : Measure ℂ).real S ≤ ∫ z, η z ∂(μ : Measure ℂ) := hmass
    _ = (2 * Real.pi)⁻¹ * ∫ z in O, G O 0 z * Δ η z ∂planeArea := by
      rw [hformula.2, hη0, zero_add]
    _ ≤ (2 * Real.pi)⁻¹ * ∫ z in B, F ∂planeArea :=
      mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ = M / 2 * q := by
      rw [setIntegral_const, hvol]
      dsimp [F]
      field_simp [hr.ne', Real.pi_ne_zero]
      ring

private theorem large_ratio_initial_loss {V : Set ℂ} (hV : IsChainDomain V)
    {r : ℝ} (hr : 0 < r)
    (hO : IsChainDomain (connectedComponentIn (V ∩ ball 0 (r / 2)) 0))
    (hs : 1 / 16 ≤ conformalRadius V 0 / r) :
    Real.log (conformalRadius V 0 /
      conformalRadius (connectedComponentIn (V ∩ ball 0 (r / 2)) 0) 0) ≤
        66 * (conformalRadius V 0 / r) := by
  let R := conformalRadius V 0
  let O := connectedComponentIn (V ∩ ball 0 (r / 2)) 0
  let a := min (R / 4) (r / 2)
  have hR : 0 < R := conformalRadius_pos (chain_riemann hV)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hOb : ball (0 : ℂ) a ⊆ O := by
    obtain ⟨hp, hψ⟩ := disk_normalization hV
    let ψ := (normalizedRiemannPair V 0).1
    change BiholomorphicPair unitDisk V ψ _ at hp
    change ψ 0 = 0 at hψ
    have hinj : InjOn ψ unitDisk := fun x hx y hy he => by
      rw [← hp.2.2.2.2.1 hx, ← hp.2.2.2.2.1 hy, he]
    have hq := quarter ψ 0 1 zero_lt_one ⟨hp.1, hinj⟩
    have hd : R = ‖deriv ψ 0‖ := conformalRadius_eq_norm_deriv (chain_riemann hV)
      (normalized_riemann_pair (chain_riemann hV)).2.1 hψ
    rw [hψ, one_mul, ← hd] at hq
    have hsub : ball 0 a ⊆ V ∩ ball 0 (r / 2) :=
      subset_inter ((ball_subset_ball (min_le_left _ _)).trans
        (hq.trans hp.2.2.1.image_subset)) (ball_subset_ball (min_le_right _ _))
    exact (convex_ball (0 : ℂ) a).isPreconnected.subset_connectedComponentIn
      (mem_ball_self ha) hsub
  have hdist : a ≤ infDist (0 : ℂ) (frontier O) := by
    apply (le_infDist (nonempty_frontier_iff.mpr ⟨⟨0, hO.2.2.2⟩, hO.2.2.1⟩)).2
    intro z hz
    by_contra! hn
    have hz' : z ∈ ball (0 : ℂ) a := mem_ball.mpr (by simpa only [dist_comm (0 : ℂ) z] using hn)
    exact hz.2 (hO.1.interior_eq.symm ▸ hOb hz')
  have hlow := hdist.trans (conformalRadius_boundary_bounds hO.1 hO.2.1 hO.2.2.1 hO.2.2.2).1
  have hpos := conformalRadius_pos (chain_riemann hO)
  have hratio : R / conformalRadius O 0 ≤ 4 + 2 * (R / r) := by
    refine (div_le_div_of_nonneg_left hR.le ha hlow).trans ?_
    dsimp [a]
    rcases le_total (R / 4) (r / 2) with h | h
    · rw [min_eq_left h, show R / (R / 4) = 4 by field_simp]
      linarith [div_pos hR hr]
    · rw [min_eq_right h, show R / (r / 2) = 2 * (R / r) by ring]
      linarith
  calc
    Real.log (R / conformalRadius O 0) ≤ R / conformalRadius O 0 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hR hpos)
    _ ≤ 66 * (R / r) := by linarith

theorem chainInitialTruncation : chainInitialTruncation_type := by
  obtain ⟨M, hM, hcut⟩ := scaled_radial_cutoff
  let C : ℝ := 66 + 4 * M
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro n Ω U hΩ hU r hr
  have htime : chainTime Ω 0 = 0 := by
    change Real.log (chainInitialRadius Ω / chainInitialRadius Ω) = 0
    have hp : 0 < chainInitialRadius Ω := conformalRadius_pos (chain_riemann (hΩ.2 0))
    rw [div_self hp.ne', Real.log_one]
  have hinit : U (chainTime Ω 0) = Ω 0 := hU.2.2 0
  rw [htime] at hinit
  let V := U 0
  let O := chainTruncatedComponent U r 0
  have hV : IsChainDomain V := by
    change IsChainDomain (U 0)
    rw [hinit]
    exact hΩ.2 0
  have hO : IsChainDomain O := truncatedComponent_domain hr hV
  have hsub : O ⊆ V := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hball : O ⊆ ball 0 (r / 2) := (connectedComponentIn_subset _ _).trans inter_subset_right
  have hR : conformalRadius V 0 = chainInitialRadius Ω := by rw [show V = Ω 0 from hinit]; rfl
  let s := conformalRadius V 0 / r
  have hs0 : 0 ≤ s := (div_pos (conformalRadius_pos (chain_riemann hV)) hr).le
  obtain ⟨hp, hψ⟩ := disk_normalization hO
  obtain ⟨μ, hμlim, hμsup, hmean, hgreen⟩ :=
    harmonicMeasureAtZero hO.1 hO.2.1 (isBounded_ball.subset hball) hO.2.2.2 hp hψ
  have havg := green_boundary_average hV hO hsub (μ : Measure ℂ) hμsup hmean
  change Real.log (conformalRadius V 0 / conformalRadius O 0) = _ at havg
  have small (hs : s ≤ 1 / 16) :
      (∀ z : ℂ, r / 4 ≤ ‖z‖ → G V 0 z ≤ 4 * Real.sqrt s) ∧
      (μ : Measure ℂ).real (sphere 0 (r / 2)) ≤ M / 2 * Real.sqrt s := by
    obtain ⟨η, hη, hηrange, hη0, hη1, hΔ0, hΔ⟩ := hcut r hr
    exact ⟨fun _ hz => centered_green_exterior hV hr hs hz,
      harmonic_mass_cut hV hO hsub hr hM hball hη hηrange
        (hη0 0 (by simp; linarith)) hη1 hΔ0 hΔ hs μ
        (hgreen univ η isOpen_univ (subset_univ _) hη.contDiffOn)⟩
  have hloss : Real.log (conformalRadius V 0 / conformalRadius O 0) ≤ C * s := by
    by_cases hs : s ≤ 1 / 16
    · rw [havg]
      obtain ⟨hG, hmass⟩ := small hs
      let S := sphere (0 : ℂ) (r / 2)
      let F := 4 * Real.sqrt s
      have hGae : G V 0 ≤ᵐ[(μ : Measure ℂ)] S.indicator (fun _ => F) := by
        filter_upwards [Measure.support_mem_ae (μ := (μ : Measure ℂ))] with z hz
        have hf := hμsup hz
        by_cases hzS : z ∈ S
        · rw [indicator_of_mem hzS]
          exact hG z (by rw [mem_sphere_zero_iff_norm.mp hzS]; linarith)
        · rw [indicator_of_notMem hzS]
          have hzV : z ∉ V := fun hzV =>
            hzS (truncated_frontier hV.1 hV.2.2.2 hr ⟨hf, hzV⟩)
          rw [planeGreen_zero (by rwa [chainComponent_eq hV])]
      calc
        (∫ z, G V 0 z ∂(μ : Measure ℂ)) ≤
            ∫ z, S.indicator (fun _ => F) z ∂(μ : Measure ℂ) :=
          integral_mono_of_nonneg (ae_of_all _ (planeGreen_nonneg hV))
            ((integrable_const _).indicator isClosed_sphere.measurableSet) hGae
        _ = (μ : Measure ℂ).real S * F := by
          rw [integral_indicator_const _ isClosed_sphere.measurableSet, smul_eq_mul]
        _ ≤ (M / 2 * Real.sqrt s) * F :=
          mul_le_mul_of_nonneg_right hmass (by dsimp [F]; positivity)
        _ = (2 * M) * s := by
          dsimp [F]
          calc
            _ = (2 * M) * (Real.sqrt s) ^ 2 := by ring
            _ = _ := by rw [Real.sq_sqrt hs0]
        _ ≤ C * s := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hs0
    · exact (large_ratio_initial_loss hV hr hO (le_of_not_ge hs)).trans
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hs0)
  have hs_eq : s = chainInitialRadius Ω / r := by dsimp [s]; rw [hR]
  refine ⟨μ, hμlim, hμsup, havg, ?_, ?_⟩
  · rw [← hs_eq]
    exact hloss
  · rw [← hs_eq]
    intro hs
    obtain ⟨hG, hmass⟩ := small hs
    refine ⟨fun z hz => (hG z hz).trans ?_, hmass.trans ?_⟩ <;>
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg s) <;>
      dsimp [C] <;> linarith

end YeChenExp
