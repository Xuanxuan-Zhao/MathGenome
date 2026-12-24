import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.SmoothEnergy
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereTopology
import Mathlib.Analysis.Complex.Polynomial.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section

open MeasureTheory Set Filter D12Complex
open scoped ContDiff ENNReal ComplexConjugate Distributions Topology

namespace YeChenExp

abbrev IsSmoothSphereDiffeomorphism := Specs.YeChenExp.SmoothEnergy.IsSmoothSphereDiffeomorphism

open Specs.YeChenExp.SmoothEnergy
open private columns_of_clm classical_partial_pairing from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates

private abbrev dz (A : ℂ →L[ℝ] ℂ) := wirtinger (A 1) (A Complex.I)
private abbrev dbar (A : ℂ →L[ℝ] ℂ) := wirtingerBar (A 1) (A Complex.I)

private theorem apply_eq_wirtinger (A : ℂ →L[ℝ] ℂ) (z : ℂ) :
    A z = dz A * z + dbar A * conj z := by
  rw [← columns_of_clm A z]
  unfold dz dbar
  simp only [WeakCoordinates.columns, Specs.YeChenExp.WeakCoordinates.columns,
    Specs.YeChenExp.WeakData.wirtinger, Specs.YeChenExp.WeakData.wirtingerBar]
  apply Complex.ext <;> simp [Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring

private theorem det_wirtinger (A : ℂ →L[ℝ] ℂ) :
    A.det = ‖dz A‖ ^ 2 - ‖dbar A‖ ^ 2 := by
  change A.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.coe_basisOneI_repr, ContinuousLinearMap.coe_coe]
  unfold dz dbar
  change _ = ‖(A 1 - Complex.I * A Complex.I) / 2‖ ^ 2 -
    ‖(A 1 + Complex.I * A Complex.I) / 2‖ ^ 2
  simp only [Complex.sq_norm]
  rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_ofNat]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private theorem hilbertSchmidt_wirtinger (A : ℂ →L[ℝ] ℂ) :
    ‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2 = 2 * (‖dz A‖ ^ 2 + ‖dbar A‖ ^ 2) := by
  have h := sphericalHilbertSchmidtSq_columns 0 0 (A 1) (A Complex.I)
  simpa [sphericalHilbertSchmidtSq, Specs.YeChenExp.WeakData.sphericalHilbertSchmidtSq,
    sphericalScale, Specs.YeChenExp.WeakData.sphericalScale] using h.symm

private theorem norm_le_wirtinger (A : ℂ →L[ℝ] ℂ) :
    ‖A‖ ≤ ‖dz A‖ + ‖dbar A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  rw [apply_eq_wirtinger]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_conj, add_mul])

theorem beltrami_differential_bound : beltrami_differential_bound_type := by
  intro A b k hk hb h
  change dbar A = b * dz A at h
  let p := ‖dz A‖
  let q := ‖dbar A‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hqp : q ≤ k * p := by
    dsimp [p, q]
    rw [h, norm_mul]
    exact mul_le_mul_of_nonneg_right hb hp
  have hqp' : q ≤ p := hqp.trans (by nlinarith)
  have hdet : A.det = (p + q) * (p - q) := by rw [det_wirtinger]; dsimp [p,q]; ring
  have hnorm : ‖A‖ ^ 2 ≤ (p + q) ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_wirtinger A) 2
  have hmul := mul_le_mul_of_nonneg_left hqp (show 0 ≤ p + q by positivity)
  have hsq : (p + q) ^ 2 ≤ ((1 + k) / (1 - k)) * A.det := by
    rw [hdet, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hk)]
    nlinarith
  refine ⟨hnorm.trans hsq, ?_⟩
  rw [hilbertSchmidt_wirtinger]
  change 2 * (p ^ 2 + q ^ 2) ≤ _
  have hsmall : (p - q) ^ 2 ≤ A.det := by
    rw [hdet]
    nlinarith [mul_nonneg (sub_nonneg.mpr hqp') hq]
  linarith [show 2 * (p ^ 2 + q ^ 2) = (p + q) ^ 2 + (p - q) ^ 2 by ring,
    add_mul ((1 + k) / (1 - k)) 1 A.det]

private theorem norm_eq_wirtinger (A : ℂ →L[ℝ] ℂ) :
    ‖A‖ = ‖dz A‖ + ‖dbar A‖ := by
  apply le_antisymm (norm_le_wirtinger A)
  let p := dz A
  let q := dbar A
  have hle (z : ℂ) (hz : ‖z‖ = 1) : ‖A z‖ ≤ ‖A‖ := by
    simpa only [hz, mul_one] using A.le_opNorm z
  by_cases hp : p = 0
  · simpa [apply_eq_wirtinger A 1, show dz A = 0 from hp] using hle 1 (by simp)
  by_cases hq : q = 0
  · simpa [apply_eq_wirtinger A 1, show dbar A = 0 from hq] using hle 1 (by simp)
  let r := ‖p‖ / ‖q‖
  have hr : 0 < r := div_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hq)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((r : ℂ) * q / p) (n := 2) (by decide)
  have hz1 : ‖z‖ = 1 := by
    have hn := congrArg (fun x : ℂ => ‖x‖) hz
    simp only [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr] at hn
    have hc : r * ‖q‖ = ‖p‖ := div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hq)
    rw [hc, div_self (norm_ne_zero_iff.mpr hp)] at hn
    nlinarith [norm_nonneg z]
  have hzc : z * conj z = 1 := by
    rw [mul_comm z (conj z), ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz1]
    simp
  have heq : p * z = (r : ℂ) * (q * conj z) := by
    have h := (eq_div_iff hp).mp hz
    calc
      p * z = (z ^ 2 * p) * conj z := by
        linear_combination -(p * z) * hzc
      _ = _ := by rw [h]; ring
  have hn : ‖A z‖ = ‖p‖ + ‖q‖ := by
    rw [apply_eq_wirtinger]
    change ‖p * z + q * conj z‖ = _
    rw [heq, ← add_one_mul, norm_mul, norm_mul, Complex.norm_conj, hz1, mul_one,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < r + 1)]
    dsimp [r]
    rw [add_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hq), one_mul]
  exact hn ▸ hle z hz1

private theorem det_mul_of_comp_eq_id {A B : ℂ →L[ℝ] ℂ}
    (h : B.comp A = ContinuousLinearMap.id ℝ ℂ) : B.det * A.det = 1 := by
  change B.toLinearMap.det * A.toLinearMap.det = 1
  rw [← LinearMap.det_comp]
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L.det) h |>.trans LinearMap.det_id

private theorem inverse_wirtinger {A B : ℂ →L[ℝ] ℂ}
    (h : B.comp A = ContinuousLinearMap.id ℝ ℂ) (hJ : 0 < A.det) :
    dz B = conj (dz A) / (A.det : ℂ) ∧ dbar B = -dbar A / (A.det : ℂ) := by
  let p := dz A
  let q := dbar A
  let J : ℂ := (A.det : ℝ)
  have hJ0 : J ≠ 0 := Complex.ofReal_ne_zero.mpr hJ.ne'
  have hsurj : Function.Surjective A := by
    apply (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp
    intro u v huv
    have hadd (z : ℂ) : B (A z) = z := DFunLike.congr_fun h z
    change A u = A v at huv
    rw [← hadd u, ← hadd v, huv]
  have hB (w : ℂ) : B w = (conj p * w - q * conj w) / J := by
    obtain ⟨z, rfl⟩ := hsurj w
    have hBA : B (A z) = z := DFunLike.congr_fun h z
    have hdelta : J = conj p * p - q * conj q := by
      rw [← Complex.normSq_eq_conj_mul_self, mul_comm q (conj q), ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sub]
      exact congrArg Complex.ofReal (det_wirtinger A)
    rw [hBA, eq_div_iff hJ0, apply_eq_wirtinger, hdelta]
    change _ = conj p * (p * z + q * conj z) - q * conj (p * z + q * conj z)
    simp only [map_add, map_mul, starRingEnd_apply, star_star]
    ring
  have h1 := hB 1
  have hI := hB Complex.I
  simp only [map_one (starRingEnd ℂ), mul_one] at h1
  rw [Complex.conj_I, mul_neg] at hI
  constructor
  · change (B 1 - Complex.I * B Complex.I) / 2 = conj p / J
    rw [h1, hI]
    field_simp [hJ0]
    ring_nf
    rw [Complex.I_sq]
    ring
  · change (B 1 + Complex.I * B Complex.I) / 2 = -q / J
    rw [h1, hI]
    field_simp [hJ0]
    ring_nf
    rw [Complex.I_sq]
    ring

theorem inverse_differential_distortion : inverse_differential_distortion_type := by
  intro A B h hA
  obtain ⟨hp, hq⟩ := inverse_wirtinger h hA
  have hB : B.det = 1 / A.det := (eq_div_iff hA.ne').mpr (det_mul_of_comp_eq_id h)
  rw [norm_eq_wirtinger B, hp, hq, norm_div, norm_div, norm_neg, Complex.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA, ← add_div,
    ← norm_eq_wirtinger A, hB]
  field_simp [hA.ne']

private theorem weak_partial_eq_fderiv {U : Set ℂ} {f g : ℂ → ℂ} {e : ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : HasWeakPartialOn U e f g) :
    g =ᵐ[planeArea.restrict U] fun z => fderiv ℝ f z e := by
  obtain ⟨hU, _, hgint, hweak⟩ := hg
  let v : ℂ → ℂ := fun z => fderiv ℝ f z e
  have hv : LocallyIntegrableOn v U planeArea :=
    ((hf.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.clm_apply
      continuousOn_const).locallyIntegrableOn hU.measurableSet
  change g =ᵐ[planeArea.restrict U] v
  rw [← sub_ae_eq_zero]
  apply (ae_restrict_iff' hU.measurableSet).mpr
  apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hgint.sub hv)
  intro ψ hψ hc hs
  let Ω : TopologicalSpace.Opens ℂ := ⟨U, hU⟩
  let T : 𝓓(Ω, ℝ) := ⟨ψ, hψ, hc, hs⟩
  let φ : ℂ → ℂ := fun z => (ψ z : ℂ)
  have hsupport : tsupport φ = tsupport ψ := by
    unfold tsupport
    congr 1
    ext z
    simp [φ, Function.mem_support]
  have hφ : IsWeakTest U φ := ⟨Complex.ofRealCLM.contDiff.comp hψ, by simpa only [HasCompactSupport, hsupport] using hc,
    hsupport ▸ hs⟩
  have hw := hweak φ hφ
  have hclass := classical_partial_pairing e hU hf hφ
  have hrestrict {w : ℂ → ℂ} (hw0 : ∀ z ∉ tsupport φ, w z = 0) :
      ∫ z in U, w z ∂planeArea = ∫ z in tsupport φ, w z ∂planeArea := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => hw0 z (fun h => hz (hφ.2.2 h))),
      setIntegral_eq_integral_of_forall_compl_eq_zero hw0]
  have h0 z (hz : z ∉ tsupport φ) : φ z = 0 :=
    Function.notMem_support.mp (fun h => hz (subset_tsupport _ h))
  have h1 z (hz : z ∉ tsupport φ) : fderiv ℝ φ z e = 0 := by
    by_contra h
    exact hz (support_fderiv_subset ℝ (show fderiv ℝ φ z ≠ 0 from
      fun h' => h (by simp [h'])))
  rw [hrestrict (fun z hz => by simp [h0 z hz]), hrestrict (fun z hz => by simp [h1 z hz])]
    at hw
  change ∫ z, T z • (g z - v z) ∂planeArea = 0
  simp_rw [smul_sub]
  rw [integral_sub (T.integrable_smul hgint) (T.integrable_smul hv), sub_eq_zero]
  simp_rw [show ∀ z, T z = ψ z from fun _ => rfl, Complex.real_smul]
  simp_rw [show ∀ z (w : ℂ), (ψ z : ℂ) * w = w * φ z from fun _ _ => mul_comm _ _]
  have hconvert (a : ℂ → ℂ) : (∫ z in tsupport φ, a z * φ z ∂planeArea) =
      ∫ z, a z * φ z ∂planeArea :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [h0 z hz])
  rw [← hconvert g, ← hconvert v]
  exact hw.trans hclass.symm

private theorem isOpen_chartMapDomain (H : Sphere ≃ₜ Sphere) (c d : SphereChart) :
    IsOpen (chartMapDomain H c d) := by
  have hsource : IsOpen (sphereChart d).source := by
    cases d
    · exact finiteChart_homeomorph.1
    · exact infinityChart_homeomorph.1
  have hcont : Continuous (sphereChart c).symm := by
    cases c
    · exact continuous_sphereFinite
    · exact continuous_infinityParametrization
  have ht : IsOpen (sphereChart c).target := by
    cases c
    · exact isOpen_univ
    · exact isOpen_univ
  exact ht.inter ((hsource.preimage H.continuous).preimage hcont)

private theorem chartMap_mem_symm {H : Sphere ≃ₜ Sphere} {c d : SphereChart} {z : ℂ}
    (hz : z ∈ chartMapDomain H c d) :
    chartMap H c d z ∈ chartMapDomain H.symm d c := by
  obtain ⟨hz₁, hz₂⟩ := hz
  change H ((sphereChart c).symm z) ∈ (sphereChart d).source at hz₂
  refine ⟨(sphereChart d).map_source hz₂, ?_⟩
  change H.symm ((sphereChart d).symm ((sphereChart d) (H ((sphereChart c).symm z)))) ∈ (sphereChart c).source
  rw [(sphereChart d).left_inv hz₂, H.symm_apply_apply]
  exact (sphereChart c).map_target hz₁

private theorem chartMap_symm_apply {H : Sphere ≃ₜ Sphere} {c d : SphereChart} {z : ℂ}
    (hz : z ∈ chartMapDomain H c d) :
    chartMap H.symm d c (chartMap H c d z) = z := by
  obtain ⟨hz₁, hz₂⟩ := hz
  change H ((sphereChart c).symm z) ∈ (sphereChart d).source at hz₂
  change (sphereChart c) (H.symm ((sphereChart d).symm
    ((sphereChart d) (H ((sphereChart c).symm z))))) = z
  rw [(sphereChart d).left_inv hz₂, H.symm_apply_apply, (sphereChart c).right_inv hz₁]

private theorem fderiv_chartMap_comp {H : Sphere ≃ₜ Sphere}
    (hH : IsSmoothSphereDiffeomorphism H) {c d : SphereChart} {z : ℂ}
    (hz : z ∈ chartMapDomain H c d) :
    (fderiv ℝ (chartMap H.symm d c) (chartMap H c d z)).comp
      (fderiv ℝ (chartMap H c d) z) = ContinuousLinearMap.id ℝ ℂ := by
  have hfo := (isOpen_chartMapDomain H c d).mem_nhds hz
  have hf := ((hH.1 c d).differentiableOn (by simp) z hz).differentiableAt hfo
  have hw := chartMap_mem_symm hz
  have hg := ((hH.2 d c).differentiableOn (by simp) _ hw).differentiableAt
    ((isOpen_chartMapDomain H.symm d c).mem_nhds hw)
  have heq : (chartMap H.symm d c ∘ chartMap H c d) =ᶠ[𝓝 z] id :=
    Filter.mem_of_superset hfo (fun w hw => chartMap_symm_apply hw)
  exact ((hg.hasFDerivAt.comp z hf.hasFDerivAt).congr_of_eventuallyEq heq.symm).unique
    (hasFDerivAt_id z)

private theorem ae_classical_beltrami {H : Sphere ≃ₜ Sphere}
    {β : SphereBeltramiCoefficient} (hH : IsSmoothSphereDiffeomorphism H)
    (heq : SolvesSphereBeltrami H β) (c d : SphereChart) :
    ∀ᵐ z ∂planeArea.restrict (chartMapDomain H c d),
      dbar (fderiv ℝ (chartMap H c d) z) =
      beltramiInChart c β z * dz (fderiv ℝ (chartMap H c d) z) := by
  obtain ⟨dx, dy, hgrad, hβ⟩ := heq c d
  filter_upwards [weak_partial_eq_fderiv (hH.1 c d) hgrad.2.2.2.1,
    weak_partial_eq_fderiv (hH.1 c d) hgrad.2.2.2.2, hβ] with z hx hy hz
  simpa only [hx, hy] using hz

theorem smooth_sphere_beltrami_distortion : smooth_sphere_beltrami_distortion_type := by
  intro H β k hH _ heq hb hk c d
  have hb' := (beltrami_chart_bound c β k).mpr hb
  filter_upwards [ae_classical_beltrami hH heq c d, ae_restrict_of_ae hb'] with z hz hbz
  exact (beltrami_differential_bound _ _ _ hk hbz hz).1

private theorem pointwise_wirtinger_bound {H : Sphere ≃ₜ Sphere}
    {β : SphereBeltramiCoefficient} {k : ℝ} (hH : IsSmoothSphereDiffeomorphism H)
    (heq : SolvesSphereBeltrami H β) (hb : BeltramiBound β k)
    {c d : SphereChart} {z : ℂ} (hz : z ∈ chartMapDomain H c d) :
    ‖dbar (fderiv ℝ (chartMap H c d) z)‖ ≤ k * ‖dz (fderiv ℝ (chartMap H c d) z)‖ := by
  let U := chartMapDomain H c d
  let A := fderiv ℝ (chartMap H c d)
  let a : ℂ → ℝ := fun w => k * ‖dz (A w)‖ - ‖dbar (A w)‖
  have hU : IsOpen U := isOpen_chartMapDomain H c d
  have hA : ContinuousOn A U :=
    ((hH.1 c d).fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn
  have h1 := hA.clm_apply (g := fun _ => (1 : ℂ)) continuousOn_const
  have hI := hA.clm_apply (g := fun _ => Complex.I) continuousOn_const
  have ha : ContinuousOn a U := by
    dsimp [a, dz, dbar, wirtinger, wirtingerBar, Specs.YeChenExp.WeakData.wirtinger,
      Specs.YeChenExp.WeakData.wirtingerBar]
    exact (continuousOn_const.mul ((h1.sub (continuousOn_const.mul hI)).div_const _).norm).sub
      (((h1.add (continuousOn_const.mul hI)).div_const _).norm)
  have hm : ∀ᵐ w ∂planeArea.restrict U, 0 ≤ a w := by
    filter_upwards [ae_classical_beltrami hH heq c d,
      ae_restrict_of_ae ((beltrami_chart_bound c β k).mpr hb)] with w hw hβ
    dsimp only [a, A]
    rw [hw, norm_mul, sub_nonneg]
    exact mul_le_mul_of_nonneg_right hβ (norm_nonneg _)
  have hopen : IsOpen (U ∩ a ⁻¹' Iio 0) := ha.isOpen_inter_preimage hU isOpen_Iio
  have hempty : U ∩ a ⁻¹' Iio 0 = ∅ := by
    apply (hopen.ae_eq_empty_iff_eq (μ := planeArea)).mp
    filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hm] with w hw
    apply propext
    change (w ∈ U ∩ a ⁻¹' Iio 0) ↔ False
    exact iff_false_intro (fun hw' => (not_lt_of_ge (hw hw'.1)) hw'.2)
  apply sub_nonneg.mp
  change 0 ≤ a z
  by_contra! h
  have hh : z ∈ U ∩ a ⁻¹' Iio 0 := ⟨hz, h⟩
  rw [hempty] at hh
  exact hh

private theorem hilbertSchmidt_bound_of_wirtinger (A : ℂ →L[ℝ] ℂ) {k : ℝ} (hk : k < 1)
    (h : ‖dbar A‖ ≤ k * ‖dz A‖) (hJ : A.det ≠ 0) :
    ‖A 1‖ ^ 2 + ‖A Complex.I‖ ^ 2 ≤ (((1 + k) / (1 - k)) + 1) * |A.det| := by
  have hp : dz A ≠ 0 := by
    intro hp
    have hq : dbar A = 0 := by simpa [hp] using h
    exact hJ (by simp [det_wirtinger, hp, hq])
  have hb : ‖dbar A / dz A‖ ≤ k := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hp)]
    exact h
  have hdet_nonneg : 0 ≤ A.det := by
    rw [det_wirtinger, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (by nlinarith [norm_nonneg (dz A)])) 2
  rw [abs_of_nonneg hdet_nonneg]
  exact (beltrami_differential_bound A (dbar A / dz A) k hk hb
    (div_mul_cancel₀ _ hp).symm).2

private theorem pointwise_wirtinger_bound_inverse {H : Sphere ≃ₜ Sphere}
    {β : SphereBeltramiCoefficient} {k : ℝ} (hH : IsSmoothSphereDiffeomorphism H)
    (heq : SolvesSphereBeltrami H β) (hb : BeltramiBound β k) (hk : k < 1)
    {c d : SphereChart} {w : ℂ} (hw : w ∈ chartMapDomain H.symm d c) :
    ‖dbar (fderiv ℝ (chartMap H.symm d c) w)‖ ≤
      k * ‖dz (fderiv ℝ (chartMap H.symm d c) w)‖ := by
  let z := chartMap H.symm d c w
  have hz : z ∈ chartMapDomain H c d := chartMap_mem_symm (H := H.symm) hw
  have hzw : chartMap H c d z = w := chartMap_symm_apply (H := H.symm) hw
  let A := fderiv ℝ (chartMap H c d) z
  let B := fderiv ℝ (chartMap H.symm d c) w
  have hcomp : B.comp A = ContinuousLinearMap.id ℝ ℂ := by
    simpa only [hzw] using fderiv_chartMap_comp hH hz
  have hnorm : ‖dbar A‖ ≤ k * ‖dz A‖ := pointwise_wirtinger_bound hH heq hb hz
  have hd : 0 < A.det := by
    have hprod : B.det * A.det ≠ 0 := by
      rw [det_mul_of_comp_eq_id hcomp]
      exact one_ne_zero
    have hne : A.det ≠ 0 := (mul_ne_zero_iff.mp hprod).2
    have hl : ‖dbar A‖ ≤ ‖dz A‖ := hnorm.trans (by nlinarith [norm_nonneg (dz A)])
    have hn : 0 ≤ A.det := by
      rw [det_wirtinger, sub_nonneg]
      exact pow_le_pow_left₀ (norm_nonneg _) hl 2
    exact lt_of_le_of_ne hn (Ne.symm hne)
  obtain ⟨hp, hq⟩ := inverse_wirtinger hcomp hd
  change ‖dbar B‖ ≤ k * ‖dz B‖
  rw [hp, hq, norm_div, norm_div, norm_neg, Complex.norm_conj,
    ← mul_div_assoc, div_le_div_iff_of_pos_right (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hd.ne'))]
  exact hnorm

private theorem sphericalArea_singleton (s : Sphere) : sphericalArea {s} = 0 := by
  induction s using OnePoint.rec with
  | infty => exact sphericalArea_infty
  | coe z =>
    change sphericalArea {sphereFinite z} = 0
    rw [← image_singleton, sphericalArea_finite]
    exact setLIntegral_measure_zero _ _ (measure_singleton z)

private theorem energy_finite_chart (H : Sphere ≃ₜ Sphere) :
    smoothSphericalDirichletEnergy H =
      ∫⁻ z in chartMapDomain H .finite .finite, ENNReal.ofReal
        (sphericalScale (chartMap H .finite .finite z) ^ 2 *
          (‖fderiv ℝ (chartMap H .finite .finite) z 1‖ ^ 2 +
            ‖fderiv ℝ (chartMap H .finite .finite) z Complex.I‖ ^ 2)) ∂planeArea := by
  classical
  let S := finiteChart.source ∩ H ⁻¹' finiteChart.source
  have hS : MeasurableSet S := finiteChart_homeomorph.1.measurableSet.inter
    (finiteChart_homeomorph.1.measurableSet.preimage H.continuous.measurable)
  have hae : finiteChart.source =ᵐ[sphericalArea] S := by
    have hn : ∀ᵐ s ∂sphericalArea, s ∉ ({H.symm sphereInfty} : Set Sphere) :=
      ae_iff.mpr (by simpa using sphericalArea_singleton (H.symm sphereInfty))
    filter_upwards [hn] with s hs
    apply propext
    have hmem : H s ∈ finiteChart.source := by
      change H s ≠ sphereInfty
      intro he
      exact hs (mem_singleton_iff.mpr (H.symm_apply_apply s ▸ congrArg H.symm he))
    exact ⟨fun h => ⟨h, hmem⟩, fun h => h.1⟩
  let f := chartMap H .finite .finite
  let A := fderiv ℝ f
  let F : Sphere → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (sphericalHilbertSchmidtSq (finiteChart s) (finiteChart (H s))
      (dz (A (finiteChart s))) (dbar (A (finiteChart s))))
  have hre : smoothSphericalDirichletEnergy H = ∫⁻ s in S, F s ∂sphericalArea := by
    unfold smoothSphericalDirichletEnergy Specs.YeChenExp.WeakData.smoothSphericalDirichletEnergy
      Specs.YeChenExp.WeakData.sphericalDirichletEnergy
    rw [setLIntegral_congr hae]
    apply setLIntegral_congr_fun hS
    intro s hs
    have hs' : H s ≠ sphereInfty := hs.2
    simp only [ite_eq_right (fun h => (hs' h).elim)]
    rfl
  rw [hre]
  let e : MeasurableEmbedding sphereFinite := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  change (∫⁻ s in S, F s ∂Measure.map sphereFinite
    (planeArea.withDensity sphericalAreaDensity)) = _
  rw [Measure.restrict_map e.measurable hS, e.lintegral_map]
  have hpre : sphereFinite ⁻¹' S = chartMapDomain H .finite .finite := by
    ext z
    change (sphereFinite z ∈ finiteChart.source ∧ H (sphereFinite z) ∈ finiteChart.source) ↔
      (z ∈ (univ : Set ℂ) ∧ H (sphereFinite z) ∈ finiteChart.source)
    simp only [mem_univ, true_and]
    exact and_iff_right (OnePoint.coe_ne_infty z)
  rw [hpre]
  have hdensity : Measurable sphericalAreaDensity := by
    unfold sphericalAreaDensity Specs.YeChenExp.Base.sphericalAreaDensity
    fun_prop
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable planeArea hdensity _
    (isOpen_chartMapDomain H .finite .finite).measurableSet
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply setLIntegral_congr_fun (isOpen_chartMapDomain H .finite .finite).measurableSet
  intro z _
  have hscale : sphericalScale z ≠ 0 := by
    change 1 / (1 + ‖z‖ ^ 2) ≠ 0
    positivity
  change ENNReal.ofReal (sphericalScale z ^ 2) * F (sphereFinite z) =
    ENNReal.ofReal _
  dsimp only [F]
  rw [show finiteChart (sphereFinite z) = z from finiteCoordinate_sphereFinite z,
    show finiteChart (H (sphereFinite z)) = f z from rfl,
    sphericalHilbertSchmidtSq_columns, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp [hscale]
  rfl

private theorem energy_le_of_differential_bound (H : Sphere ≃ₜ Sphere) (C : ℝ)
    (hH : ContDiffOn ℝ ∞ (chartMap H .finite .finite) (chartMapDomain H .finite .finite))
    (hbound : ∀ z ∈ chartMapDomain H .finite .finite,
      ‖fderiv ℝ (chartMap H .finite .finite) z 1‖ ^ 2 +
        ‖fderiv ℝ (chartMap H .finite .finite) z Complex.I‖ ^ 2 ≤
      C * |Jac (chartMap H .finite .finite) z|) :
    smoothSphericalDirichletEnergy H ≤ ENNReal.ofReal C * sphericalArea univ := by
  let U := chartMapDomain H .finite .finite
  let f := chartMap H .finite .finite
  let V := chartMapDomain H.symm .finite .finite
  have hfV : f '' U = V := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact chartMap_mem_symm hz
    · intro w hw
      exact ⟨chartMap H.symm .finite .finite w, chartMap_mem_symm (H := H.symm) hw,
        chartMap_symm_apply (H := H.symm) hw⟩
  have hU := isOpen_chartMapDomain H .finite .finite
  have hi : InjOn f U := by
    intro z hz w hw he
    rw [← chartMap_symm_apply (H := H) hz, ← chartMap_symm_apply (H := H) hw]
    exact congrArg (chartMap H.symm .finite .finite) he
  have hcov := plane_change U U f (hH.differentiableOn (by simp)) hU subset_rfl
    hU.measurableSet.nullMeasurableSet hi sphericalAreaDensity
  rw [hfV, ← sphericalArea_finite] at hcov
  rw [energy_finite_chart]
  have hmono : sphericalArea (sphereFinite '' V) ≤ sphericalArea univ :=
    measure_mono (subset_univ _)
  refine le_trans ?_ (mul_le_mul_right hmono (ENNReal.ofReal C))
  rw [hcov, ← lintegral_const_mul']
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    rw [← mul_assoc, ← ENNReal.ofReal_mul' (abs_nonneg _),
      show sphericalAreaDensity (chartMap H .finite .finite z) =
        ENNReal.ofReal (sphericalScale (chartMap H .finite .finite z) ^ 2) from rfl,
      ← ENNReal.ofReal_mul' (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm (C * |Jac (chartMap H .finite .finite) z|)]
    exact mul_le_mul_of_nonneg_left (hbound z hz) (sq_nonneg _)
  · exact ENNReal.ofReal_ne_top

theorem smooth_sphere_beltrami_energy : smooth_sphere_beltrami_energy_type := by
  intro H β k hH _ hEq hb hk
  constructor
  · apply energy_le_of_differential_bound H _ (hH.1 _ _)
    intro z hz
    apply hilbertSchmidt_bound_of_wirtinger _ hk (pointwise_wirtinger_bound hH hEq hb hz)
    have hd := det_mul_of_comp_eq_id (fderiv_chartMap_comp hH hz)
    exact fun h => by rw [h, mul_zero] at hd; exact zero_ne_one hd
  · apply energy_le_of_differential_bound H.symm _ (hH.2 _ _)
    intro w hw
    apply hilbertSchmidt_bound_of_wirtinger _ hk
      (pointwise_wirtinger_bound_inverse hH hEq hb hk hw)
    have hd := det_mul_of_comp_eq_id (fderiv_chartMap_comp (H := H.symm) ⟨hH.2, hH.1⟩ hw)
    exact fun h => by rw [h, mul_zero] at hd; exact zero_ne_one hd

end YeChenExp
