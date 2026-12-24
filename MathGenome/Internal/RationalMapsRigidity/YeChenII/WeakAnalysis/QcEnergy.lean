import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.QcEnergy
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcdefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII
open QcEnergySpec

private def complexLinearPart (L : ℂ →L[ℝ] ℂ) : ℂ := wirtingerZ (L 1) (L Complex.I)

private def complexAntilinearPart (L : ℂ →L[ℝ] ℂ) : ℂ := wirtingerBar (L 1) (L Complex.I)

private theorem realLinear_split (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    L w = complexLinearPart L * w + complexAntilinearPart L * conj w := by
  have hw : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := by simp
  conv_lhs => rw [← hw]
  have hr : ∀ t : ℝ, L (t : ℂ) = t • L 1 := by
    intro t
    simpa using L.map_smul t (1 : ℂ)
  rw [map_add, hr, ← Complex.real_smul, map_smul]
  simp only [complexLinearPart, complexAntilinearPart, QcSpec.wirtingerZ, QcSpec.wirtingerBar]
  apply Complex.ext <;>
    simp [Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im] <;> ring

private theorem realLinear_det (L : ℂ →L[ℝ] ℂ) :
    L.det = ‖complexLinearPart L‖ ^ 2 - ‖complexAntilinearPart L‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [complexLinearPart, complexAntilinearPart, QcSpec.wirtingerZ, QcSpec.wirtingerBar,
    Complex.sq_norm, Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply, Complex.mul_re, Complex.mul_im]
  ring

private theorem realLinear_energy (L : ℂ →L[ℝ] ℂ) :
    ‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2 =
      2 * (‖complexLinearPart L‖ ^ 2 + ‖complexAntilinearPart L‖ ^ 2) := by
  simp only [complexLinearPart, complexAntilinearPart, QcSpec.wirtingerZ, QcSpec.wirtingerBar,
    Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

private theorem realLinear_inverse (L M : ℂ →L[ℝ] ℂ)
    (hML : M.comp L = ContinuousLinearMap.id ℝ ℂ) (hL : 0 < L.det) (k : ℝ)
    (hkL : ‖complexAntilinearPart L‖ ≤ k * ‖complexLinearPart L‖) :
    0 < M.det ∧ ‖complexAntilinearPart M‖ ≤ k * ‖complexLinearPart M‖ := by
  have hprod : M.det * L.det = 1 := by
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using
      congrArg ContinuousLinearMap.det hML
  refine ⟨(pos_iff_pos_of_mul_pos (hprod ▸ zero_lt_one)).2 hL, ?_⟩
  let a := complexLinearPart L
  let b := complexAntilinearPart L
  let D := (L.det : ℂ)
  have hD : D ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hconjD : conj D = D := Complex.conj_ofReal _
  have hDj : a * conj a - b * conj b = D := by
    unfold D
    rw [realLinear_det, Complex.sq_norm, Complex.sq_norm, Complex.ofReal_sub,
      Complex.mul_conj, Complex.mul_conj]
  have hformula (w : ℂ) : M w = (conj a * w - b * conj w) / D := by
    let v := (conj a * w - b * conj w) / D
    have hv : L v = w := by
      rw [realLinear_split]
      change a * v + b * conj v = w
      dsimp [v]
      rw [map_div₀, map_sub, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj, hconjD]
      calc
        _ = (w * (a * conj a - b * conj b)) / D := by ring
        _ = w := by rw [hDj, mul_div_cancel_right₀ _ hD]
    have h := DFunLike.congr_fun hML v
    change M (L v) = v at h
    rwa [hv] at h
  have hMa : complexLinearPart M = conj a / D := by
    simp only [complexLinearPart, QcSpec.wirtingerZ]
    rw [hformula, hformula]
    simp only [map_one, mul_one, Complex.conj_I]
    have hI := Complex.I_mul_I
    field_simp [hD]
    linear_combination -(conj a + b) * hI
  have hMb : complexAntilinearPart M = -b / D := by
    simp only [complexAntilinearPart, QcSpec.wirtingerBar]
    rw [hformula, hformula]
    simp only [map_one, mul_one, Complex.conj_I]
    have hI := Complex.I_mul_I
    field_simp [hD]
    linear_combination (conj a + b) * hI
  rw [hMa, hMb, norm_div, norm_div, norm_neg, Complex.norm_conj, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hkL (norm_nonneg _)

private theorem stretch_bound (L : ℂ →L[ℝ] ℂ) {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1)
    (hL : ‖complexAntilinearPart L‖ ≤ k * ‖complexLinearPart L‖)
    (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖L u‖ ≤ (1 + k) / (1 - k) * ‖L v‖ := by
  let A := ‖complexLinearPart L‖
  let B := ‖complexAntilinearPart L‖
  have hmax : ‖L u‖ ≤ A + B := by
    rw [realLinear_split]
    simpa [A, B, norm_mul, hu, Complex.norm_conj] using
      norm_add_le (complexLinearPart L * u) (complexAntilinearPart L * conj u)
  have hmin : A - B ≤ ‖L v‖ := by
    rw [realLinear_split]
    simpa [A, B, norm_mul, hv, Complex.norm_conj, norm_neg, sub_neg_eq_add] using
      norm_sub_norm_le (complexLinearPart L * v) (-(complexAntilinearPart L * conj v))
  have hlow : (1 - k) * A ≤ ‖L v‖ := by linarith
  have hupp : ‖L u‖ ≤ (1 + k) * A := by linarith
  have hkpos : 0 < 1 - k := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hkpos]
  nlinarith [mul_le_mul_of_nonneg_left hlow (show 0 ≤ 1 + k by positivity),
    mul_le_mul_of_nonneg_right hupp hkpos.le]

private theorem hs_energy_bound (L : ℂ →L[ℝ] ℂ) {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1)
    (hL : ‖complexAntilinearPart L‖ ≤ k * ‖complexLinearPart L‖) :
    ‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2 ≤ ((1 + k) / (1 - k) + 1) * L.det := by
  rw [realLinear_energy, realLinear_det]
  let A := ‖complexLinearPart L‖
  let B := ‖complexAntilinearPart L‖
  change 2 * (A ^ 2 + B ^ 2) ≤ ((1 + k) / (1 - k) + 1) * (A ^ 2 - B ^ 2)
  have hden : 0 < 1 - k := by linarith
  have hconst : (1 + k) / (1 - k) + 1 = 2 / (1 - k) := by
    field_simp
    ring
  rw [hconst, div_mul_eq_mul_div, le_div_iff₀ hden]
  have hBB : B * B ≤ (k * A) * B :=
    mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  have hsq : 0 ≤ k * (A - B) ^ 2 := mul_nonneg hk (sq_nonneg _)
  nlinarith only [hBB, hsq]

open private eventually_comp_coordinates from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem inverse_chart_derivative (H : S ≃ₜ S)
    (hH : SmoothInSphereCharts H) (hG : SmoothInSphereCharts H.symm)
    (c d : SphereCoordinate) (x : S)
    (hc : x ∈ (sphereCoordinate c).source) (hd : H x ∈ (sphereCoordinate d).source) :
    (fderiv ℝ (sphereMapIn H.symm d c) (sphereCoordinate d (H x))).comp
      (fderiv ℝ (sphereMapIn H c d) (sphereCoordinate c x)) =
      ContinuousLinearMap.id ℝ ℂ := by
  have hi : H.symm (H x) = x := H.symm_apply_apply x
  have hgc : H.symm (H x) ∈ (sphereCoordinate c).source := hi.symm ▸ hc
  have h₁ := (hH c d x hc hd).differentiableAt (by simp)
  have h₂ := (hG d c (H x) hd hgc).differentiableAt (by simp)
  have he : sphereMapIn H c d (sphereCoordinate c x) = sphereCoordinate d (H x) :=
    congrArg (fun y => sphereCoordinate d (H y)) ((sphereCoordinate c).left_inv hc)
  have h₂' : HasFDerivAt (QcSpec.sphereMapIn H.symm d c)
      (fderiv ℝ (QcSpec.sphereMapIn H.symm d c) (sphereCoordinate d (H x)))
      (QcSpec.sphereMapIn H c d (sphereCoordinate c x)) := by
    rw [show QcSpec.sphereMapIn H c d (sphereCoordinate c x) = sphereCoordinate d (H x) from he]
    exact h₂.hasFDerivAt
  have hcomp := h₂'.comp (sphereCoordinate c x) h₁.hasFDerivAt
  have heq := eventually_comp_coordinates
    (M := .sphere) (N := .sphere) (P := .sphere) (c := c) (d := d) (e := c)
    (f := H) (g := H.symm) H.continuous.continuousAt hc hd
  have hid : (sphereMapIn H.symm d c ∘ sphereMapIn H c d) =ᶠ[𝓝 (sphereCoordinate c x)] id := by
    filter_upwards [heq.symm] with z hz
    change _ = sphereCoordinate c (H.symm (H ((sphereCoordinate c).symm z))) at hz
    refine hz.trans ?_
    rw [H.symm_apply_apply, (sphereCoordinate c).right_inv
      (show z ∈ (sphereCoordinate c).target by cases c <;> trivial)]
    rfl
  simpa using (hcomp.congr_of_eventuallyEq hid.symm).fderiv.symm

private theorem inverse_beltrami_bound (H : S ≃ₜ S) (k : ℝ)
    (hH : SmoothInSphereCharts H) (hG : SmoothInSphereCharts H.symm)
    (hpos : PositiveInSphereCharts H) (hkH : BeltramiBound k H) :
    PositiveInSphereCharts H.symm ∧ BeltramiBound k H.symm := by
  have h (c d : SphereCoordinate) (y : S) (hc : y ∈ (sphereCoordinate c).source)
      (hd : H.symm y ∈ (sphereCoordinate d).source) :
      0 < (fderiv ℝ (sphereMapIn H.symm c d) (sphereCoordinate c y)).det ∧
      ‖planeDbar (sphereMapIn H.symm c d) (sphereCoordinate c y)‖ ≤
        k * ‖planeDz (sphereMapIn H.symm c d) (sphereCoordinate c y)‖ := by
    have hy : H (H.symm y) ∈ (sphereCoordinate c).source := by simpa using hc
    have hi := inverse_chart_derivative H hH hG d c (H.symm y) hd hy
    rw [H.apply_symm_apply] at hi
    exact realLinear_inverse _ _ hi (hpos d c _ hd hy) k (hkH d c _ hd hy)
  exact ⟨fun c d y hc hd => (h c d y hc hd).1, fun c d y hc hd => (h c d y hc hd).2⟩

private theorem chart_ratio (H : S → S) {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1)
    (hh : BeltramiBound k H) :
    SingularValueRatioLE ((1 + k) / (1 - k)) H := by
  intro c d x hc hd
  exact stretch_bound _ hk hk' (hh c d x hc hd)

private theorem smooth_sphere_energy (H : S ≃ₜ S) {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1)
    (hH : SmoothInSphereCharts H) (hpos : PositiveInSphereCharts H)
    (hkH : BeltramiBound k H) :
    sphericalDirichletEnergy H ≤
      ENNReal.ofReal ((1 + k) / (1 - k) + 1) * sphericalArea univ := by
  classical
  let C := (1 + k) / (1 - k) + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let s : Set ℂ := {z | H (sphereFinite z) ≠ sphereInfty}
  let f := sphereMapIn H .finite .finite
  let W : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (sphericalDensity z ^ 2)
  have hW : Measurable W :=
    (show Continuous (fun z => sphericalDensity z ^ 2) from by
      change Continuous (fun z : ℂ => ((1 + ‖z‖ ^ 2)⁻¹ : ℝ) ^ 2)
      exact ((continuous_const.add (continuous_norm.pow 2)).inv₀ (fun z => (show 0 < (1 : ℝ) + ‖z‖ ^ 2 by positivity).ne')).pow 2
    ).measurable.ennreal_ofReal
  have hs : MeasurableSet s :=
    ((isClosed_singleton.preimage (H.continuous.comp D12Complex.continuous_sphereFinite)).isOpen_compl).measurableSet
  have hsnull : sᶜ.Subsingleton := by
    intro z hz w hw
    have hz' : H (sphereFinite z) = sphereInfty := not_ne_iff.mp hz
    have hw' : H (sphereFinite w) = sphereInfty := not_ne_iff.mp hw
    exact OnePoint.coe_injective (H.injective (hz'.trans hw'.symm))
  have hsfull : DiskSpec.planeArea.restrict s = DiskSpec.planeArea :=
    Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ z ∂(volume : Measure ℂ), z ∈ s from
        by simpa using hsnull.countable.ae_notMem (volume : Measure ℂ))
  have hc (z : ℂ) : sphereFinite z ∈ (sphereCoordinate .finite).source :=
    OnePoint.coe_ne_infty z
  have hzcoord (z : ℂ) : sphereCoordinate .finite (sphereFinite z) = z :=
    (sphereCoordinate .finite).right_inv (show z ∈ (sphereCoordinate .finite).target by trivial)
  have hd (z : ℂ) (hz : z ∈ s) : H (sphereFinite z) ∈ (sphereCoordinate .finite).source := hz
  have hf_diff (z : ℂ) (hz : z ∈ s) : DifferentiableAt ℝ f z := by
    simpa only [hzcoord] using (hH .finite .finite (sphereFinite z) (hc z) (hd z hz)).differentiableAt (by simp)
  have h_inj : InjOn f s := by
    intro z hz w hw he
    apply OnePoint.coe_injective
    apply H.injective
    exact (sphereCoordinate .finite).injOn (hd z hz) (hd w hw) he
  have harea := (Change.plane_change f s (fderiv ℝ f) hs h_inj
    (fun z hz => (hf_diff z hz).hasFDerivAt.hasFDerivWithinAt)).2.1
  have hall : (∫⁻ z, W z ∂planeArea) ≤ sphericalArea univ := by
    have he := (Change.chart_area (M := .sphere) .finite univ MeasurableSet.univ
      (by trivial)).2 (fun _ => 1) measurable_const
    have he' : sphericalArea (sphereFinite '' (univ : Set ℂ)) = ∫⁻ z, W z ∂planeArea := by
      rw [setLIntegral_one] at he
      change DiskSpec.sphericalArea (DiskSpec.sphereFinite '' univ) =
        ∫⁻ z in univ, W z * 1 ∂DiskSpec.planeArea at he
      simpa only [mul_one, Measure.restrict_univ] using he
    rw [← he']
    exact measure_mono (subset_univ _)
  calc
    sphericalDirichletEnergy H ≤ ∫⁻ z in s,
        ENNReal.ofReal |(fderiv ℝ f z).det| * (ENNReal.ofReal C * W (f z)) ∂planeArea := by
      simp only [QcSpec.sphericalDirichletEnergy, QcSpec.sphericalDirichletEnergyFrom]
      conv_lhs => rw [← hsfull]
      refine setLIntegral_mono' hs ?_
      intro z hz
      have hzb : ‖complexAntilinearPart (fderiv ℝ f z)‖ ≤
          k * ‖complexLinearPart (fderiv ℝ f z)‖ := by
        change ‖QcSpec.planeDbar f z‖ ≤ k * ‖QcSpec.planeDz f z‖
        simpa only [hzcoord] using hkH .finite .finite (sphereFinite z) (hc z) (hd z hz)
      have hzp : 0 < (fderiv ℝ f z).det := by
        simpa only [hzcoord] using hpos .finite .finite (sphereFinite z) (hc z) (hd z hz)
      simp only [ite_eq_right (show H (DiskSpec.sphereFinite z) ≠ DiskSpec.sphereInfty from hz)]
      change ENNReal.ofReal (sphericalDensity (f z) ^ 2 *
        (‖fderiv ℝ f z 1‖ ^ 2 + ‖fderiv ℝ f z Complex.I‖ ^ 2)) ≤ _
      dsimp only [W]
      rw [abs_of_pos hzp, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hzp.le]
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_left (hs_energy_bound _ hk hk' hzb)
        (sq_nonneg (sphericalDensity (f z)))
      dsimp [C]
      convert hh using 1
      ring
    _ = ∫⁻ y in f '' s, ENNReal.ofReal C * W y ∂planeArea := (harea (fun y => ENNReal.ofReal C * W y)).symm
    _ ≤ ∫⁻ y, ENNReal.ofReal C * W y ∂planeArea := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal C * (∫⁻ y, W y ∂planeArea) := lintegral_const_mul _ hW
    _ ≤ ENNReal.ofReal C * sphericalArea univ := by gcongr

theorem smooth_qc_energy : smooth_qc_energy_type := by
  intro H k hk hk' hH hG hpos hb
  obtain ⟨hpos', hb'⟩ := inverse_beltrami_bound H k hH hG hpos hb
  exact ⟨chart_ratio H hk hk' hb, chart_ratio H.symm hk hk' hb',
    smooth_sphere_energy H hk hk' hH hpos hb,
    smooth_sphere_energy H.symm hk hk' hG hpos' hb'⟩

/-- The variational chart bound compares the largest and smallest singular values
of the real differential in Mathlib's descending order. -/
theorem singular_values_le_of_chart_ratio {H : S → S} {K : ℝ}
    (h : SingularValueRatioLE K H) :
    InSphereCharts H (fun f z =>
      (fderiv ℝ f z).toLinearMap.singularValues 0 ≤
        K * (fderiv ℝ f z).toLinearMap.singularValues 1) := by
  intro c d x hc hd
  let L := (fderiv ℝ (QcSpec.sphereMapIn H c d) (sphereCoordinate c x)).toLinearMap
  let T := L.adjoint ∘ₗ L
  have hT : T.IsSymmetric := L.isSymmetric_adjoint_comp_self
  let b := hT.eigenvectorBasis Complex.finrank_real_complex
  have hb (i : Fin 2) : ‖b i‖ = 1 := b.norm_eq_one i
  have hs (i : Fin 2) : ‖L (b i)‖ = L.singularValues i := by
    have he : T (b i) = hT.eigenvalues Complex.finrank_real_complex i • b i :=
      hT.apply_eigenvectorBasis Complex.finrank_real_complex i
    have he' : ‖L (b i)‖ ^ 2 = hT.eigenvalues Complex.finrank_real_complex i := by
      calc
        _ = ⟪L (b i), L (b i)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪b i, T (b i)⟫_ℝ := (L.adjoint_inner_right _ _).symm
        _ = _ := by rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hb]; ring
    rw [← L.sq_singularValues_fin Complex.finrank_real_complex i] at he'
    exact (sq_eq_sq₀ (norm_nonneg _) (L.singularValues_nonneg _)).mp he'
  have hstretch : ‖L (b 0)‖ ≤ K * ‖L (b 1)‖ :=
    h c d x hc hd (b 0) (b 1) (hb 0) (hb 1)
  rw [hs, hs] at hstretch
  exact hstretch

end YeChenII
