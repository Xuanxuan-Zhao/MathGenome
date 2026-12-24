import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.GreenFormula
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.RegularJordan
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ChartRegionStokes
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

noncomputable section

open Set MeasureTheory Filter Metric ContinuousLinearMap
open scoped ContDiff Topology Manifold Convolution
open P202Specs.PlanarRegionTopology P202Specs.ChartRegionStokes
open P202.ChartRegionStokes

namespace YeChenII

private theorem compactExtension (R : PlanarRegion) {U : Set Plane}
    (hU : IsOpen U) (hRU : R.carrier ⊆ U) {omega : OneForm}
    (ho : ContDiffOn ℝ 1 omega U) :
    ∃ eta : OneForm, ContDiff ℝ 1 eta ∧ HasCompactSupport eta ∧
      ∀ x ∈ R.carrier, eta =ᶠ[𝓝 x] omega := by
  obtain ⟨K, hK, hKclosed, hRK, hKU⟩ :=
    exists_compact_closed_between R.compact_closure hU hRU
  obtain ⟨f, hf, hfzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ, Plane))
      (n := (⊤ : ℕ∞)) isClosed_closure hRK
  have hs : tsupport (f : Plane → ℝ) ⊆ K :=
    closure_minimal (fun x hx => by
      by_contra hn
      exact hx (hfzero x hn)) hKclosed
  have hfs : HasCompactSupport (f : Plane → ℝ) := hK.of_isClosed_subset isClosed_closure hs
  refine ⟨fun x => f x • omega x, ?_, hfs.smul_right, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (f : Plane → ℝ)
    · exact (((contMDiff_iff_contDiff.mp f.contMDiff).of_le (by simp)).contDiffAt).smul
        (ho.contDiffAt (hU.mem_nhds (hKU (hs hx))))
    · apply (contDiffAt_const (c := (0 : Plane →L[ℝ] ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  · intro x hx
    filter_upwards [hf.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [hy]

private def smoothingBump (n : ℕ) : ContDiffBump (0 : Plane) where
  rOut := 1 / ((n : ℝ) + 1)
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

private def mollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (n : ℕ) : Plane → E :=
  (smoothingBump n).normed volume ⋆[lsmul ℝ ℝ, volume] f

private theorem mollify_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Plane → E) (hf : Continuous f) (x : Plane) :
    Tendsto (fun n => mollify f n x) atTop (𝓝 (f x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous
    tendsto_one_div_add_atTop_nhds_zero_nat hf x

private theorem mollify_eventually_dist_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Plane → E} (hf : UniformContinuous f) :
    ∀ᶠ n : ℕ in atTop, ∀ x, dist (mollify f n x) (f x) ≤ 1 := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hf 1 zero_lt_one
  have ht : Tendsto (fun n => (smoothingBump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn x
  exact (smoothingBump n).dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    (fun y hy => (h (lt_trans (mem_ball.mp hy) hn)).le)

private theorem mollify_smooth {eta : OneForm} (he : Continuous eta) (n : ℕ) :
    ContDiff ℝ ∞ (mollify eta n) :=
  (smoothingBump n).hasCompactSupport_normed.contDiff_convolution_left _
    (smoothingBump n).contDiff_normed he.locallyIntegrable

private theorem fderiv_mollify {eta : OneForm} (he : ContDiff ℝ 1 eta)
    (hc : HasCompactSupport eta) (n : ℕ) (x : Plane) :
    fderiv ℝ (mollify eta n) x = mollify (fderiv ℝ eta) n x := by
  exact (hc.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ)
    (smoothingBump n).continuous_normed.locallyIntegrable he x).fderiv

private theorem stokes_compact_c1 (R : PlanarRegion)
    (s : Fin R.boundaryCount → ℝ) (hs : IsInducedBoundaryOrientation R s)
    {eta : OneForm} (he : ContDiff ℝ 1 eta) (hc : HasCompactSupport eta) :
    bulkIntegral R eta = boundaryIntegral R eta s := by
  have hconst := fun n => P202.ChartRegionStokes.stokes R univ (mollify eta n)
    isOpen_univ (subset_univ _) (mollify_smooth he.continuous n).contDiffOn s hs
  have hd := he.continuous_fderiv one_ne_zero
  have hdu := (hc.fderiv ℝ).uniformContinuous_of_continuous hd
  have heu := hc.uniformContinuous_of_continuous he.continuous
  have hbulk : Tendsto (fun n => bulkIntegral R (mollify eta n)) atTop
      (𝓝 (bulkIntegral R eta)) := by
    obtain ⟨M, hM⟩ := R.compact_closure.exists_bound_of_continuousOn hd.continuousOn
    apply tendsto_integral_filter_of_dominated_convergence
      (fun _ => (M + 1) * ‖coordinateFrame 0‖ * ‖coordinateFrame 1‖ +
        (M + 1) * ‖coordinateFrame 1‖ * ‖coordinateFrame 0‖)
    · exact Eventually.of_forall fun n =>
        (hconst n).1.aestronglyMeasurable
    · filter_upwards [mollify_eventually_dist_le_one (f := fderiv ℝ eta) hdu] with n hn
      filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with x hx
      have hb : ‖fderiv ℝ (mollify eta n) x‖ ≤ M + 1 := by
        rw [fderiv_mollify he hc]
        exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (hM x hx)
          (by rw [← dist_eq_norm, dist_comm]; exact hn x))
      unfold exteriorCoefficient
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      all_goals
        exact ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)))
    · exact integrableOn_const R.compact_closure.measure_ne_top
    · exact Eventually.of_forall fun x => by
        simp only [exteriorCoefficient, fderiv_mollify he hc]
        have h (v w : Plane) : Tendsto (fun n => mollify (fderiv ℝ eta) n x v w)
            atTop (𝓝 (fderiv ℝ eta x v w)) :=
          ((apply ℝ ℝ w).comp (apply ℝ (Plane →L[ℝ] ℝ) v)).continuous.continuousAt.tendsto.comp
            (mollify_tendsto _ hd x)
        exact (h _ _).sub (h _ _)
  have hcomponent (j : Fin R.boundaryCount) :
      Tendsto (fun n => componentIntegral (mollify eta n) (R.curve j)) atTop
        (𝓝 (componentIntegral eta (R.curve j))) := by
    obtain ⟨M, hM⟩ := R.compact_closure.exists_bound_of_continuousOn
      he.continuous.continuousOn
    obtain ⟨L, hL⟩ := realLift_deriv_bounded (R.curve j)
    simp only [componentIntegral, intervalIntegral.integral_of_le zero_le_one]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (M + 1) * L)
    · exact Eventually.of_forall fun n => ((hconst n).2.1 j).1.aestronglyMeasurable
    · filter_upwards [mollify_eventually_dist_le_one heu] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' := Ioc_subset_Icc_self ht
      have hb : ‖mollify eta n (realLift (R.curve j).parametrization t)‖ ≤ M + 1 :=
          (norm_le_norm_add_norm_sub _ _).trans
            (add_le_add (hM _ (realLift_mem_carrier R j t))
              (by simpa only [dist_eq_norm, norm_sub_rev] using hn (realLift (R.curve j).parametrization t)))
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (realLift_mem_carrier R j t))
      have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL t ht')
      unfold boundaryIntegrand
      split
      · simpa using mul_nonneg (by linarith : 0 ≤ M + 1) hL0
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hb (hL t ht') (norm_nonneg _) (by linarith))
    · exact integrableOn_const ((measure_mono Ioc_subset_Icc_self).trans_lt
        (isCompact_Icc.measure_lt_top : volume (Icc (0 : ℝ) 1) < ⊤)).ne
    · exact Eventually.of_forall fun t => by
        unfold boundaryIntegrand
        split
        · exact tendsto_const_nhds
        · exact (apply ℝ ℝ (deriv (realLift (R.curve j).parametrization) t)).continuous.continuousAt.tendsto.comp
            (mollify_tendsto eta he.continuous _)
  have hbdry : Tendsto (fun n => boundaryIntegral R (mollify eta n) s) atTop
      (𝓝 (boundaryIntegral R eta s)) := by
    unfold boundaryIntegral
    exact tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.mul (hcomponent j))
  exact tendsto_nhds_unique hbulk (hbdry.congr (fun n => (hconst n).2.2.symm))

theorem greenFormula : GreenFormulaSpec.greenFormula_type := by
  intro R U omega hU hRU ho s hs
  obtain ⟨eta, he, hc, heq⟩ := compactExtension R hU hRU ho
  obtain ⟨hbulk, hbdry⟩ := integrals_eq_of_eventuallyEq R heq s
  have hd := ho.continuousOn_fderiv_of_isOpen hU (by simp)
  refine ⟨?_, boundary_integrable R hRU ho.continuousOn, ?_⟩
  · apply ContinuousOn.integrableOn_compact R.compact_closure
    exact ((hd.clm_apply continuousOn_const |>.clm_apply continuousOn_const).sub
      (hd.clm_apply continuousOn_const |>.clm_apply continuousOn_const)).mono hRU
  · exact hbulk.symm.trans ((stokes_compact_c1 R s hs he hc).trans hbdry)

theorem greenSphereChart : GreenFormulaSpec.greenSphereChart_type := by
  intro S C o c hc _ R U omega hU hRU _ ho s hs
  exact greenFormula R U _ hU hRU ho s hs

private abbrev coordProjection (j : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj 2 (𝕜 := ℝ) (β := fun _ : Fin 2 => ℝ) j

private def coefficientForm (P Q : Plane → ℝ) : OneForm := fun x =>
  P x • coordProjection 0 + Q x • coordProjection 1

private theorem coefficientForm_c1 {P Q : Plane → ℝ} {U : Set Plane}
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    ContDiffOn ℝ 1 (coefficientForm P Q) U :=
  (hP.smul contDiffOn_const).add (hQ.smul contDiffOn_const)

private theorem coefficientForm_apply (P Q : Plane → ℝ) (x v : Plane) :
    coefficientForm P Q x v = P x * v 0 + Q x * v 1 := rfl

private theorem coefficientForm_exterior {P Q : Plane → ℝ} {x : Plane}
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x) :
    exteriorCoefficient (coefficientForm P Q) x =
      fderiv ℝ Q x (coordinateFrame 0) - fderiv ℝ P x (coordinateFrame 1) := by
  have h := (hP.hasFDerivAt.smul_const (coordProjection 0)).add
    (hQ.hasFDerivAt.smul_const (coordProjection 1))
  unfold exteriorCoefficient
  rw [show fderiv ℝ (coefficientForm P Q) x = _ from h.fderiv]
  simp [coordinateFrame, coordProjection]

private theorem frame_decompose (x : Plane) :
    x = x 0 • coordinateFrame 0 + x 1 • coordinateFrame 1 := by
  ext j
  fin_cases j <;> simp [coordinateFrame]

theorem greenIntegrationByParts : GreenFormulaSpec.greenIntegrationByParts_type := by
  intro R U u V hU hRU hu hV s hs
  let P : Plane → ℝ := fun x => -(u x * V x 1)
  let Q : Plane → ℝ := fun x => u x * V x 0
  have hv (i : Fin 2) : ContDiffOn ℝ 1 (fun x => V x i) U :=
    (coordProjection i).contDiff.comp_contDiffOn hV
  obtain ⟨_, _, h⟩ := greenFormula R U (coefficientForm P Q) hU hRU
    (coefficientForm_c1 (hu.mul (hv 1) |>.neg) (hu.mul (hv 0))) s hs
  refine Eq.trans ?_ (h.trans ?_)
  · apply setIntegral_congr_fun isClosed_closure.measurableSet
    intro x hx
    have hn := hU.mem_nhds (hRU hx)
    have hu' := (hu.contDiffAt hn).differentiableAt one_ne_zero
    have hV' := (hV.contDiffAt hn).differentiableAt one_ne_zero
    have hcomponent (j : Fin 2) :
        HasFDerivAt (fun y => V y j) ((coordProjection j).comp (fderiv ℝ V x)) x :=
      (coordProjection j).hasFDerivAt.comp x hV'.hasFDerivAt
    have hp := (hu'.hasFDerivAt.mul (hcomponent 1)).neg
    have hq := hu'.hasFDerivAt.mul (hcomponent 0)
    change _ = exteriorCoefficient (coefficientForm P Q) x
    have hex := coefficientForm_exterior (P := P) (Q := Q) hp.differentiableAt hq.differentiableAt
    rw [hex,
      show fderiv ℝ Q x = _ from hq.fderiv, show fderiv ℝ P x = _ from hp.fderiv]
    have he := congrArg (fderiv ℝ u x) (frame_decompose (V x))
    simp only [map_add, map_smul, smul_eq_mul] at he
    simp [GreenFormulaSpec.divergence, he, coordProjection]
    ring
  · unfold boundaryIntegral
    apply Finset.sum_congr rfl
    intro j _
    rw [componentIntegral_eq_unmasked]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp [coefficientForm_apply, P, Q, GreenFormulaSpec.outwardFlux]
    ring

private abbrev complexCoordinates := GreenFormulaSpec.coordinates

private theorem coordinates_apply (v : Plane) : complexCoordinates v = v 0 + v 1 * Complex.I := by
  change Complex.equivRealProdCLM.symm (v 0, v 1) = _
  exact Complex.equivRealProdCLM_symm_apply _

private theorem coordinates_frame_zero : complexCoordinates (coordinateFrame 0) = 1 := by
  simp [coordinates_apply, coordinateFrame]

private theorem coordinates_frame_one : complexCoordinates (coordinateFrame 1) = Complex.I := by
  simp [coordinates_apply, coordinateFrame]

private theorem coordinates_preserve_volume : MeasurePreserving complexCoordinates := by
  let e : Plane ≃ₗᵢ[ℝ] ℂ :=
    { complexCoordinates.toLinearEquiv with
      norm_map' := fun v => by
        have h : ‖complexCoordinates v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [Complex.sq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp [coordinates_apply, Complex.normSq_apply, Real.norm_eq_abs, pow_two]
        change ‖complexCoordinates v‖ = ‖v‖
        nlinarith [norm_nonneg (complexCoordinates v), norm_nonneg v] }
  exact e.measurePreserving

private theorem contourIntegrable (R : PlanarRegion) {U : Set ℂ} {F : ℂ → ℂ}
    (hRU : complexCoordinates '' R.carrier ⊆ U) (hF : ContinuousOn F U)
    (j : Fin R.boundaryCount) :
    IntervalIntegrable (fun t => F (complexCoordinates (realLift (R.curve j).parametrization t)) *
      complexCoordinates (deriv (realLift (R.curve j).parametrization) t)) volume 0 1 := by
  let c := R.curve j
  have hcont : Continuous (fun t => F (complexCoordinates (realLift c.parametrization t))) :=
    hF.comp_continuous (complexCoordinates.continuous.comp (realLift_continuous c))
      (fun t => hRU (mem_image_of_mem _ (realLift_mem_carrier R j t)))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn : ContinuousOn _ (Icc (0 : ℝ) 1))
  obtain ⟨L, hL⟩ := realLift_deriv_bounded c
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
  apply (integrableOn_const (C := M * (‖complexCoordinates.toContinuousLinearMap‖ * L))
    (μ := volume) (s := Icc (0 : ℝ) 1) isCompact_Icc.measure_ne_top).mono'
  · exact (hcont.measurable.mul (complexCoordinates.continuous.measurable.comp
      (measurable_deriv _))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul]
    exact mul_le_mul (hM t ht)
      ((complexCoordinates.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hL t ht) (norm_nonneg _)))
      (norm_nonneg _) ((norm_nonneg _).trans (hM t ht))

theorem greenDbar : GreenFormulaSpec.greenDbar_type := by
  intro R U F hU hRU hF s hs
  let W := complexCoordinates ⁻¹' U
  let G : Plane → ℂ := fun x =>
    Complex.I * fderiv ℝ F (complexCoordinates x) 1 -
      fderiv ℝ F (complexCoordinates x) Complex.I
  have hW : IsOpen W := hU.preimage complexCoordinates.continuous
  have hRW : R.carrier ⊆ W := fun x hx => hRU (mem_image_of_mem _ hx)
  have hd := (hF.continuousOn_fderiv_of_isOpen hU (by simp)).comp
    complexCoordinates.continuous.continuousOn (mapsTo_preimage _ _)
  have hG : IntegrableOn G R.carrier := by
    apply ContinuousOn.integrableOn_compact R.compact_closure
    exact ((continuousOn_const.mul (hd.clm_apply continuousOn_const)).sub
      (hd.clm_apply continuousOn_const)).mono hRW
  have hi := contourIntegrable R hRU hF.continuousOn
  have hcontour : (∫ x in R.carrier, G x) = GreenFormulaSpec.contourDz R F s := by
    have hproj (A : ℂ →L[ℝ] ℝ) :
        A (∫ x in R.carrier, G x) = A (GreenFormulaSpec.contourDz R F s) := by
      let B : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) Complex.I
      let P : Plane → ℝ := fun x => A (F (complexCoordinates x))
      let Q : Plane → ℝ := fun x => A (B (F (complexCoordinates x)))
      have hpull : ContDiffOn ℝ 1 (fun x => F (complexCoordinates x)) W :=
        hF.comp complexCoordinates.contDiff.contDiffOn (mapsTo_preimage _ _)
      obtain ⟨_, _, h⟩ := greenFormula R W (coefficientForm P Q) hW hRW
        (coefficientForm_c1 (A.contDiff.comp_contDiffOn hpull)
          ((A.comp B).contDiff.comp_contDiffOn hpull)) s hs
      rw [← A.integral_comp_comm hG]
      refine Eq.trans ?_ (h.trans ?_)
      · apply setIntegral_congr_fun isClosed_closure.measurableSet
        intro x hx
        have hf := ((hF.contDiffAt (hU.mem_nhds (hRW hx))).differentiableAt
          one_ne_zero).hasFDerivAt
        have hpf : HasFDerivAt P _ x :=
          A.hasFDerivAt.comp x (hf.comp x complexCoordinates.hasFDerivAt)
        have hqf : HasFDerivAt Q _ x :=
          (A.comp B).hasFDerivAt.comp x (hf.comp x complexCoordinates.hasFDerivAt)
        rw [coefficientForm_exterior hpf.differentiableAt hqf.differentiableAt,
          hpf.fderiv, hqf.fderiv]
        simp [G, B, coordinates_frame_zero, coordinates_frame_one]
      · simp only [GreenFormulaSpec.contourDz, map_sum, map_smul, boundaryIntegral]
        apply Finset.sum_congr rfl
        intro j _
        rw [componentIntegral_eq_unmasked, ← A.intervalIntegral_comp_comm (hi j)]
        congr 1
        apply intervalIntegral.integral_congr
        intro t _
        let z := F (complexCoordinates (realLift (R.curve j).parametrization t))
        let v := deriv (realLift (R.curve j).parametrization) t
        change coefficientForm P Q (realLift (R.curve j).parametrization t) v =
          A (z * complexCoordinates v)
        have hz : z * complexCoordinates v = v 0 • z + v 1 • (Complex.I * z) := by
          rw [coordinates_apply]
          simp [Complex.real_smul]
          ring
        rw [coefficientForm_apply, hz, map_add, map_smul, map_smul]
        simp [P, Q, B, z, mul_comm]
    apply Complex.ext
    · exact hproj Complex.reCLM
    · exact hproj Complex.imCLM
  have hm : MeasurableEmbedding complexCoordinates :=
    complexCoordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  change (∫ z in complexCoordinates '' R.carrier, GreenFormulaSpec.dbar F z) = _
  rw [coordinates_preserve_volume.setIntegral_image_emb hm]
  have hmul : (2 * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hpoint (x : Plane) :
      G x = (2 * Complex.I) * GreenFormulaSpec.dbar F (complexCoordinates x) := by
    simp only [G, GreenFormulaSpec.dbar]
    field_simp
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  rw [← hcontour, show G = _ from funext hpoint, integral_const_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hmul, one_mul]

theorem greenSignedArea : GreenFormulaSpec.greenSignedArea_type := by
  intro R s hs
  have h := greenDbar R univ Complex.conjCLE isOpen_univ (subset_univ _)
    Complex.conjCLE.contDiff.contDiffOn s hs
  have hd (z : ℂ) : GreenFormulaSpec.dbar Complex.conjCLE z = 1 := by
    unfold GreenFormulaSpec.dbar
    rw [Complex.conjCLE.fderiv]
    simp
  change (∫ z in complexCoordinates '' R.carrier,
    GreenFormulaSpec.dbar (Complex.conjCLE : ℂ → ℂ) z ∂DiskSpec.planeArea) = _ at h
  rw [show GreenFormulaSpec.dbar (Complex.conjCLE : ℂ → ℂ) = (fun _ => 1) from funext hd, setIntegral_const] at h
  have hc : (Complex.conjCLE : ℂ → ℂ) = fun z => (starRingEnd ℂ) z :=
    funext Complex.conjCLE_apply
  simpa only [Measure.real, Complex.real_smul, mul_one, hc] using h

/-- The piecewise smooth boundary is planar area-null, including all joins. -/
theorem greenBoundaryNull (R : PlanarRegion) (s : Fin R.boundaryCount → ℝ)
    (hs : IsInducedBoundaryOrientation R s) : volume R.boundary = 0 := by
  classical
  let G (x : R.boundary) :=
    (P202.BoundaryGraphDirections.boundaryGraphDirections R s hs x x.property).some
  have hc : IsCompact R.boundary :=
    R.compact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨T, hT⟩ := hc.elim_finite_subcover (fun x => (G x).neighborhood)
    (fun x => (G x).open_neighborhood)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (G ⟨x, hx⟩).mem_neighborhood⟩)
  have hnull (x : R.boundary) : volume (R.boundary ∩ (G x).neighborhood) = 0 := by
    let g := (G x).graphs 0
    rw [g.boundary_eq]
    apply measure_mono_null inter_subset_left
    apply measure_mono_null (t := P202Specs.ContinuousGraphFlux.graph 0 g.arc.axis g.height)
    · rintro _ ⟨z, hz, rfl⟩
      change z 1 = g.height (z 0) at hz
      exact ⟨z 0, by simp [P202Specs.ContinuousGraphFlux.frame, g.frame.formula, ← hz]⟩
    · exact P202.ContinuousGraphFlux.graph_null 0 _ g.arc.unit_axis _ g.continuous_height
  apply measure_mono_null (t := ⋃ x : T, R.boundary ∩ (G x).neighborhood)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hT hx)
    obtain ⟨hiT, hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hiT⟩, hx, hix⟩
  · exact measure_iUnion_null fun x => hnull x

theorem greenDomain_ae_eq_carrier (R : PlanarRegion) (s : Fin R.boundaryCount → ℝ)
    (hs : IsInducedBoundaryOrientation R s) : R.domain =ᵐ[(volume : Measure Plane)] R.carrier := by
  have hn : ∀ᵐ z : Plane ∂volume, z ∉ R.boundary := by
    simpa [ae_iff] using greenBoundaryNull R s hs
  filter_upwards [hn] with z hz
  simp only [PlanarRegion.carrier, closure_eq_self_union_frontier, mem_union]
  exact propext (or_iff_left (show z ∉ frontier R.domain from hz)).symm

theorem greenComplexDomain_ae_eq_carrier (R : PlanarRegion) (s : Fin R.boundaryCount → ℝ)
    (hs : IsInducedBoundaryOrientation R s) :
    complexCoordinates '' R.domain =ᵐ[DiskSpec.planeArea] complexCoordinates '' R.carrier := by
  rw [DiskSpec.planeArea, ← coordinates_preserve_volume.map_eq]
  apply (ae_map_iff complexCoordinates.continuous.measurable.aemeasurable ?_).2
  · filter_upwards [greenDomain_ae_eq_carrier R s hs] with z hz
    simpa [complexCoordinates.injective.mem_set_image] using hz
  · have h₁ : MeasurableSet (complexCoordinates '' R.domain) :=
      (complexCoordinates.toHomeomorph.isOpenMap _ R.open_domain).measurableSet
    have h₂ : MeasurableSet (complexCoordinates '' R.carrier) :=
      (R.compact_closure.image complexCoordinates.continuous).isClosed.measurableSet
    simpa only [eq_iff_iff, mem_image] using h₁.iff h₂

theorem greenSphericalIntegrationByParts :
    GreenFormulaSpec.greenSphericalIntegrationByParts_type := by
  intro R U u V hU hRU hu hV s hs
  let a := GreenFormulaSpec.chartAreaDensity
  have ha_pos (x : Plane) : 0 < a x := by
    unfold a GreenFormulaSpec.chartAreaDensity DiskSpec.sphericalDensity
    positivity
  have ha : ContDiffOn ℝ 1 a U := by
    unfold a GreenFormulaSpec.chartAreaDensity DiskSpec.sphericalDensity
    have hn : ContDiffOn ℝ 1 (fun x : Plane => 1 + ‖complexCoordinates x‖ ^ 2) U :=
      contDiffOn_const.add ((complexCoordinates.contDiff : ContDiff ℝ 1 _).contDiffOn.norm_sq ℂ)
    exact (hn.inv (fun x _ => by positivity)).pow 2
  let W : Plane → Plane := fun x => a x • V x
  have h := greenIntegrationByParts R U u W hU hRU hu (ha.smul hV) s hs
  refine Eq.trans ?_ (h.trans ?_)
  · apply setIntegral_congr_fun isClosed_closure.measurableSet
    intro x _
    change a x * (u x * (GreenFormulaSpec.divergence W x / a x) +
      fderiv ℝ u x (V x)) =
        u x * GreenFormulaSpec.divergence W x + fderiv ℝ u x (W x)
    rw [show W x = a x • V x from rfl, map_smul, smul_eq_mul]
    field_simp [(ha_pos x).ne']
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp [GreenFormulaSpec.outwardFlux, W]
    ring

/-- The complex Green formula with integration over the open domain. -/
theorem greenDbar_domain (R : PlanarRegion) (U : Set ℂ) (F : ℂ → ℂ)
    (hU : IsOpen U) (hRU : GreenFormulaSpec.coordinates '' R.carrier ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) (s : Fin R.boundaryCount → ℝ)
    (hs : IsInducedBoundaryOrientation R s) :
    (∫ z in GreenFormulaSpec.coordinates '' R.domain,
      GreenFormulaSpec.dbar F z ∂DiskSpec.planeArea) =
        (2 * Complex.I)⁻¹ * GreenFormulaSpec.contourDz R F s := by
  rw [Measure.restrict_congr_set (greenComplexDomain_ae_eq_carrier R s hs)]
  exact greenDbar R U F hU hRU hF s hs

/-- Signed area of the open domain with the induced boundary orientation. -/
theorem greenSignedArea_domain (R : PlanarRegion) (s : Fin R.boundaryCount → ℝ)
    (hs : IsInducedBoundaryOrientation R s) :
    ((DiskSpec.planeArea (GreenFormulaSpec.coordinates '' R.domain)).toReal : ℂ) =
      (2 * Complex.I)⁻¹ * GreenFormulaSpec.contourDz R (fun z => (starRingEnd ℂ) z) s := by
  rw [measure_congr (greenComplexDomain_ae_eq_carrier R s hs)]
  exact greenSignedArea R s hs

private theorem connected_neighborhood_sides {U N A B : Set Plane} {p : Plane}
    (hU : IsOpen U) (hN : IsOpen N) (hpN : p ∈ N)
    (hp : p ∈ closure U) (hp' : p ∈ closure (closure U)ᶜ)
    (hA : IsConnected A) (hB : IsConnected B)
    (hsplit : N \ frontier U = A ∪ B) :
    IsConnected (N ∩ U) ∧ IsConnected (N \ closure U) := by
  have hselect (X : Set Plane) (hX : IsConnected X) (hsub : X ⊆ A ∪ B) :
      X ⊆ U ∨ X ⊆ (closure U)ᶜ := by
    apply P202.PlanarRegionTopology.connected_frontier_dichotomy hU hX.isPreconnected
    rw [Set.disjoint_left]
    intro x hx
    exact (show x ∈ N \ frontier U from hsplit ▸ hsub hx).2
  obtain ⟨u, huN, hu⟩ := mem_closure_iff.mp hp N hN hpN
  obtain ⟨v, hvN, hv⟩ := mem_closure_iff.mp hp' N hN hpN
  have huAB : u ∈ A ∪ B := hsplit ▸
    (show u ∈ N \ frontier U from ⟨huN, by rw [hU.frontier_eq]; exact fun h => h.2 hu⟩)
  have hvAB : v ∈ A ∪ B := hsplit ▸
    (show v ∈ N \ frontier U from ⟨hvN, fun h => hv (frontier_subset_closure h)⟩)
  have hswap (X Y : Set Plane) (hX : IsConnected X) (hY : IsConnected Y)
      (hXu : X ⊆ U) (hYv : Y ⊆ (closure U)ᶜ)
      (hXY : N \ frontier U = X ∪ Y) :
      IsConnected (N ∩ U) ∧ IsConnected (N \ closure U) := by
    have hi : N ∩ U = X := by
      ext x
      constructor
      · rintro ⟨hxN, hxU⟩
        have hx : x ∈ X ∪ Y := hXY ▸
          (show x ∈ N \ frontier U from
            ⟨hxN, by rw [hU.frontier_eq]; exact fun h => h.2 hxU⟩)
        exact hx.elim id (fun hy => (hYv hy (subset_closure hxU)).elim)
      · intro hx
        exact ⟨(show x ∈ N \ frontier U from hXY.symm ▸ Or.inl hx).1, hXu hx⟩
    have ho : N \ closure U = Y := by
      ext x
      constructor
      · rintro ⟨hxN, hxU⟩
        have hx : x ∈ X ∪ Y := hXY ▸
          (show x ∈ N \ frontier U from ⟨hxN, fun h => hxU (frontier_subset_closure h)⟩)
        exact hx.elim (fun h => (hxU (subset_closure (hXu h))).elim) id
      · intro hx
        exact ⟨(show x ∈ N \ frontier U from hXY.symm ▸ Or.inr hx).1, hYv hx⟩
    exact ⟨hi.symm ▸ hX, ho.symm ▸ hY⟩
  rcases hselect A hA subset_union_left with hAu | hAv <;>
    rcases hselect B hB subset_union_right with hBu | hBv
  · exact (hv (subset_closure (hvAB.elim (fun h => hAu h) (fun h => hBu h)))).elim
  · exact hswap A B hA hB hAu hBv hsplit
  · exact hswap B A hB hA hBu hAv (hsplit.trans (union_comm A B))
  · exact ((huAB.elim (fun h => hAv h) (fun h => hBv h)) (subset_closure hu)).elim

private theorem exterior_accumulates (D : GreenFormulaSpec.GreenRegionData)
    (i : Fin D.boundaryCount) {p : Plane} (hp : p ∈ (D.curve i).trace) :
    p ∈ closure (closure D.domain)ᶜ := by
  obtain ⟨A, B, hA, hB, _, _, _, _, hd, hu, hfA, hfB⟩ :=
    P202.PlanarRegionComponents.planarJordanSeparation (D.curve i)
  have hsub : D.domain ⊆ A ∪ B := by
    rw [hu]
    intro x hx hxt
    have hxf : x ∈ frontier D.domain := D.frontier_eq.symm ▸ mem_iUnion.mpr ⟨i, hxt⟩
    rw [D.open_domain.frontier_eq] at hxf
    exact hxf.2 hx
  rcases D.connected_domain.isPreconnected.subset_or_subset hA hB hd hsub with h | h
  · have hBext : B ⊆ (closure D.domain)ᶜ := by
      have hc := closure_minimal (h.trans (disjoint_left.mp hd : A ⊆ Bᶜ)) hB.isClosed_compl
      exact fun _ hx hy => hc hy hx
    exact closure_mono hBext (frontier_subset_closure (hfB.symm ▸ hp))
  · have hAext : A ⊆ (closure D.domain)ᶜ := by
      have hc := closure_minimal (h.trans (disjoint_left.mp hd.symm : B ⊆ Aᶜ)) hA.isClosed_compl
      exact fun _ hx hy => hc hy hx
    exact closure_mono hAext (frontier_subset_closure (hfA.symm ▸ hp))

private theorem regularBoundary_oneSided (D : GreenFormulaSpec.GreenRegionData) :
    LocallyOneSided D.domain := by
  classical
  intro p hp O hO hpO
  obtain ⟨i, q, hq⟩ := mem_iUnion.mp (D.frontier_eq ▸ hp)
  obtain ⟨W, a, e, ha, heSource, he, _⟩ :=
    P202.PlanarRegionTopology.curve_bicollar (D.curve i)
  have hzero (w : ParameterCircle) : e (w, 0) = (D.curve i).parametrization w := by simp [he]
  have hzeroSource (w : ParameterCircle) : (w, 0) ∈ e.source := by
    rw [heSource]
    exact ⟨mem_univ _, neg_lt_zero.mpr ha, ha⟩
  let others : Set Plane := ⋃ j : {j : Fin D.boundaryCount // j ≠ i}, (D.curve j.val).trace
  have hclosed : IsClosed others := isClosed_iUnion_of_finite fun j =>
    (P202.PlanarRegionTopology.compact_trace (D.curve j.val)).isClosed
  have hpothers : p ∉ others := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (D.disjoint_curves j.property) hj ⟨q, hq⟩
  have heq : e (q, 0) = p := (hzero q).trans hq
  have hnear : e.source ∩ e ⁻¹' (O \ others) ∈ 𝓝 (q, (0 : ℝ)) :=
    (e.isOpen_inter_preimage (hO.inter hclosed.isOpen_compl)).mem_nhds
      ⟨hzeroSource q, by rw [mem_preimage, heq]; exact ⟨hpO, hpothers⟩⟩
  obtain ⟨J, hJ, K, hK, hJK⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective q
  have hcoe : Continuous (fun x : ℝ => (x : ParameterCircle)) := AddCircle.continuous_mk' 1
  have hnearJ : (fun x : ℝ => (x : ParameterCircle)) ⁻¹' J ∈ 𝓝 t := by
    apply hcoe.continuousAt
    simpa only [ht] using hJ
  obtain ⟨d, hd, hdJ⟩ := Metric.mem_nhds_iff.mp hnearJ
  obtain ⟨b, hb, hbK⟩ := Metric.mem_nhds_iff.mp hK
  let I : Set ParameterCircle := (fun x : ℝ => (x : ParameterCircle)) '' Ioo (t - d) (t + d)
  have hIo : IsOpen I := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hqI : q ∈ I := ⟨t, ⟨by linarith, by linarith⟩, ht⟩
  have hIc : IsConnected I := (isConnected_Ioo (by linarith : t - d < t + d)).image _
    hcoe.continuousOn
  have hIJ : I ⊆ J := by
    rintro _ ⟨x, hx, rfl⟩
    apply hdJ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let T := I ×ˢ Ioo (-b) b
  have hT : T ⊆ e.source ∩ e ⁻¹' (O \ others) := by
    intro z hz
    apply hJK
    refine ⟨hIJ hz.1, hbK ?_⟩
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using hz.2
  let N := e '' T
  let A := e '' (I ×ˢ Ioo 0 b)
  let B := e '' (I ×ˢ Ioo (-b) 0)
  have hTs : T ⊆ e.source := hT.trans inter_subset_left
  have hNo : IsOpen N := by
    change IsOpen (e '' T)
    rw [← inter_eq_right.mpr hTs]
    exact e.isOpen_image_source_inter (hIo.prod isOpen_Ioo)
  have hpN : p ∈ N := ⟨(q, 0), ⟨hqI, neg_lt_zero.mpr hb, hb⟩, heq⟩
  have hNO : N ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hT hz).2.1
  have hboundary (z : ParameterCircle × ℝ) (hz : z ∈ T) :
      e z ∈ frontier D.domain ↔ z.2 = 0 := by
    constructor
    · intro h
      obtain ⟨j, w, hw⟩ := mem_iUnion.mp (D.frontier_eq ▸ h)
      have hji : j = i := by
        by_contra hj
        exact (hT hz).2.2 (mem_iUnion.mpr ⟨⟨j, hj⟩, w, hw⟩)
      subst j
      exact congrArg Prod.snd (e.injOn (hTs hz) (hzeroSource w) (hw.symm.trans (hzero w).symm))
    · intro hz0
      rw [D.frontier_eq, show z = (z.1, 0) from Prod.ext rfl hz0, hzero]
      exact mem_iUnion.mpr ⟨i, mem_range_self _⟩
  have hAT : I ×ˢ Ioo 0 b ⊆ T :=
    fun z hz => ⟨hz.1, (neg_lt_zero.mpr hb).trans hz.2.1, hz.2.2⟩
  have hBT : I ×ˢ Ioo (-b) 0 ⊆ T :=
    fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hb⟩
  have hsplit : N \ frontier D.domain = A ∪ B := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hnf⟩
      rcases lt_or_gt_of_ne (fun h => hnf ((hboundary z hz).2 h)) with hneg | hpos
      · exact Or.inr ⟨z, ⟨hz.1, hz.2.1, hneg⟩, rfl⟩
      · exact Or.inl ⟨z, ⟨hz.1, hpos, hz.2.2⟩, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨⟨z, hAT hz, rfl⟩, fun hf => hz.2.1.ne' ((hboundary z (hAT hz)).1 hf)⟩
      · exact ⟨⟨z, hBT hz, rfl⟩, fun hf => hz.2.2.ne ((hboundary z (hBT hz)).1 hf)⟩
  have hAc : IsConnected A := (hIc.prod (isConnected_Ioo hb)).image e
    (e.continuousOn.mono (hAT.trans hTs))
  have hBc : IsConnected B := (hIc.prod (isConnected_Ioo (neg_lt_zero.mpr hb))).image e
    (e.continuousOn.mono (hBT.trans hTs))
  exact ⟨N, hNo, hpN, hNO, connected_neighborhood_sides D.open_domain hNo hpN
    (frontier_subset_closure hp) (exterior_accumulates D i ⟨q, hq⟩) hAc hBc hsplit⟩

theorem greenRegularBoundary : GreenFormulaSpec.greenRegularBoundary_type := by
  intro D
  let h := regularBoundary_oneSided D
  let R := D.toPlanarRegion h
  obtain ⟨s, hs⟩ := (P202.PlanarRegionTopology.regionCollarAndOrientation R).2
  refine ⟨h, s, hs, ?_, ?_, ?_, greenSignedArea_domain R s hs, ?_, ?_⟩
  · intro U omega hU hRU hω
    exact greenFormula R U omega hU hRU hω s hs
  · intro U u V hU hRU hu hV
    have heq := Measure.restrict_congr_set (greenDomain_ae_eq_carrier R s hs)
    change volume.restrict D.domain = volume.restrict R.carrier at heq
    rw [heq]
    exact greenIntegrationByParts R U u V hU hRU hu hV s hs
  · intro U F hU hRU hF
    exact greenDbar_domain R U F hU hRU hF s hs
  · intro U u V hU hRU hu hV
    have heq := Measure.restrict_congr_set (greenDomain_ae_eq_carrier R s hs)
    change volume.restrict D.domain = volume.restrict R.carrier at heq
    rw [heq]
    exact greenSphericalIntegrationByParts R U u V hU hRU hu hV s hs
  · intro S C o c hc hpositive U omega hU hRU htarget hω
    exact greenSphereChart S C o c hc hpositive R U omega hU hRU htarget hω s hs

private theorem roundJordanCurve (p : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ c : RegularJordanCurve, c.trace = sphere p r := by
  let E := Complex.orthonormalBasisOneI.repr.symm
  let e := E.toContinuousLinearEquiv
  let a := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let γ : C(ParameterCircle, Plane) :=
    ⟨fun q => e.symm (e p + (r : ℂ) * (a q : ℂ)), by fun_prop⟩
  have hγ : realLift γ = fun t => e.symm (circleMap (e p) r (2 * Real.pi * t)) := by
    funext t
    change e.symm (e p + (r : ℂ) * (a (t : ParameterCircle) : ℂ)) = _
    simp [a, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp,
      circleMap]
  have hγsmooth : ContDiff ℝ ∞ (realLift γ) := by
    rw [hγ]
    exact e.symm.contDiff.comp (contDiff_circleMap _ _ |>.comp (by fun_prop))
  have hγreg (t : ℝ) : deriv (realLift γ) t ≠ 0 := by
    have hd : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hder := (e.symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_circleMap (e p) r (2 * Real.pi * t)).scomp t hd)
    have hdγ : HasDerivAt (realLift γ) _ t := hγ.symm ▸
      (show HasDerivAt (fun y => e.symm (circleMap (e p) r (2 * Real.pi * y))) _ t from hder)
    rw [hdγ.deriv]
    apply e.symm.map_ne_zero_iff.mpr
    apply smul_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    apply mul_ne_zero _ Complex.I_ne_zero
    intro hz
    have hn := norm_circleMap_zero r (2 * Real.pi * t)
    rw [hz, norm_zero, abs_of_pos hr] at hn
    exact hr.ne' hn.symm
  let c : RegularJordanCurve :=
    { parametrization := γ
      injective := by
        intro u v huv
        apply a.injective
        apply Subtype.ext
        have he := add_left_cancel (e.symm.injective huv)
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') he
      joins := ∅
      smooth_off_joins := fun _ _ => hγsmooth.contDiffAt
      regular_joins := by
        intro t
        refine ⟨1, realLift γ, realLift γ, zero_lt_one, hγsmooth.contDiffOn,
          hγsmooth.contDiffOn, fun _ _ => rfl, fun _ _ => rfl, hγreg t, hγreg t, ?_⟩
        intro hn
        have hne : NormedSpace.normalize (deriv (realLift γ) t) ≠ 0 :=
          fun h => hγreg t ((NormedSpace.normalize_eq_zero_iff _).mp h)
        apply smul_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) hne
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hn }
  refine ⟨c, ?_⟩
  have htrace : c.trace = range (realLift γ) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective q
      exact ⟨t, by change γ (t : ParameterCircle) = γ q; rw [ht]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(t : ParameterCircle), rfl⟩
  rw [htrace, hγ]
  have hs : Function.Surjective (fun t : ℝ => 2 * Real.pi * t) := by
    intro θ
    exact ⟨θ / (2 * Real.pi), mul_div_cancel₀ _ (by positivity)⟩
  change Set.range (e.symm ∘ circleMap (e p) r ∘ (fun t => 2 * Real.pi * t)) = _
  rw [Set.range_comp, Set.range_comp, hs.range_eq, image_univ, range_circleMap, abs_of_pos hr]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    change dist (E.symm z) p = r
    rw [← E.dist_map, E.apply_symm_apply]
    exact hz
  · intro hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    change dist (E x) (E p) = r
    simpa only [E.dist_map] using (mem_sphere.mp hx)

theorem greenRoundDisk : GreenFormulaSpec.greenRoundDisk_type := by
  intro p r hr
  obtain ⟨c, hc⟩ := roundJordanCurve p hr
  let D : GreenFormulaSpec.GreenRegionData :=
    { domain := ball p r
      open_domain := isOpen_ball
      connected_domain := ⟨⟨p, mem_ball_self hr⟩, (convex_ball p r).isPreconnected⟩
      bounded_domain := isBounded_ball
      boundaryCount := 1
      boundaryCount_pos := le_rfl
      curve := fun _ => c
      disjoint_curves := fun _ _ h => (h (Subsingleton.elim _ _)).elim
      frontier_eq := by rw [iUnion_const, hc, frontier_ball p hr.ne'] }
  exact ⟨D, rfl, rfl, greenRegularBoundary D⟩

private theorem annulus_connected (p : Plane) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    IsConnected (ball p R \ closedBall p r) := by
  have hs : IsConnected (sphere (0 : Plane) 1) :=
    isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one
  let f : ℝ × Plane → Plane := fun z => p + z.1 • z.2
  have him : f '' (Ioo r R ×ˢ sphere (0 : Plane) 1) = ball p R \ closedBall p r := by
    ext x
    constructor
    · rintro ⟨⟨d, y⟩, ⟨hd, hy⟩, rfl⟩
      have hy' : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
      have he : dist (f (d, y)) p = d := by
        simp [f, dist_eq_norm, norm_smul, hy', Real.norm_eq_abs, abs_of_pos (hr.trans hd.1)]
      exact ⟨by simpa only [mem_ball, he] using hd.2,
        by simpa only [mem_closedBall, he, not_le] using hd.1⟩
    · intro hx
      have hx' : ‖x - p‖ ∈ Ioo r R := ⟨lt_of_not_ge (fun h => hx.2 (by
        simpa only [mem_closedBall, dist_eq_norm] using h)),
        by simpa only [mem_ball, dist_eq_norm] using hx.1⟩
      have hne : ‖x - p‖ ≠ 0 := (hr.trans hx'.1).ne'
      refine ⟨(‖x - p‖, ‖x - p‖⁻¹ • (x - p)), ⟨hx', ?_⟩, ?_⟩
      · simp [norm_smul, inv_mul_cancel₀ hne]
      · dsimp [f]
        rw [smul_smul, mul_inv_cancel₀ hne, one_smul, add_sub_cancel]
  rw [← him]
  exact ((isConnected_Ioo hR).prod hs).image f (by fun_prop)

private theorem diskExcision_connected {U : Set Plane} (hU : IsOpen U) (hconn : IsConnected U)
    (p : Plane) {r : ℝ} (hr : 0 < r) (hball : closedBall p r ⊆ U) :
    IsConnected (U \ closedBall p r) := by
  obtain ⟨δ, hδ, ht⟩ := (isCompact_closedBall p r).exists_thickening_subset_open hU hball
  rw [thickening_closedBall hδ hr.le] at ht
  let A := U \ closedBall p r
  let T := ball p (δ + r) \ closedBall p r
  have hA : IsOpen A := hU.sdiff isClosed_closedBall
  have hTA : T ⊆ A := fun _ hx => ⟨ht hx.1, hx.2⟩
  have hTc : IsConnected T := annulus_connected p hr (by linarith)
  obtain ⟨x, hx⟩ := hTc.nonempty
  let C := connectedComponentIn A x
  have hxC : x ∈ C := mem_connectedComponentIn (hTA hx)
  have hTC : T ⊆ C := hTc.isPreconnected.subset_connectedComponentIn hx hTA
  have hCA : C ⊆ A := connectedComponentIn_subset _ _
  have hCo : IsOpen C := hA.connectedComponentIn
  have hrest : IsOpen (A \ C) := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    refine mem_of_superset ((hA.connectedComponentIn (x := y)).mem_nhds
      (mem_connectedComponentIn hy.1)) ?_
    intro z hz
    refine ⟨connectedComponentIn_subset _ _ hz, ?_⟩
    intro hzC
    apply hy.2
    change y ∈ connectedComponentIn A x
    rw [connectedComponentIn_eq hzC, ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hy.1
  have hcov : U ⊆ (C ∪ ball p (δ + r)) ∪ (A \ C) := by
    intro y hy
    by_cases h : y ∈ C
    · exact Or.inl (Or.inl h)
    by_cases h' : y ∈ closedBall p r
    · exact Or.inl (Or.inr (mem_ball.mpr (by linarith [mem_closedBall.mp h'])))
    · exact Or.inr ⟨⟨hy, h'⟩, h⟩
  have hdis : Disjoint (C ∪ ball p (δ + r)) (A \ C) := by
    rw [disjoint_left]
    intro y hy hy'
    exact hy'.2 (hy.elim id (fun h => hTC ⟨h, hy'.1.2⟩))
  have hall : U ⊆ C ∪ ball p (δ + r) := by
    rcases hconn.isPreconnected.subset_or_subset (hCo.union isOpen_ball) hrest hdis hcov with h | h
    · exact h
    · exact (h ((hCA hxC).1) |>.2 hxC).elim
  have hAC : A ⊆ C := fun _ hy => (hall hy.1).elim id (fun h => hTC ⟨h, hy.2⟩)
  rw [show U \ closedBall p r = C from hAC.antisymm hCA]
  exact isConnected_connectedComponentIn_iff.mpr (hTA hx)

private theorem diskExcision_frontier {U : Set Plane} (hU : IsOpen U)
    (p : Plane) {r : ℝ} (hr : 0 < r) (hball : closedBall p r ⊆ U) :
    frontier (U \ closedBall p r) = frontier U ∪ sphere p r := by
  let B := closedBall p r
  have hB : IsClosed B := isClosed_closedBall
  have hfront : frontier Bᶜ = sphere p r := by
    rw [frontier_compl, frontier_closedBall p hr.ne']
  apply Subset.antisymm
  · rw [sdiff_eq]
    refine (frontier_inter_subset U Bᶜ).trans ?_
    rw [hfront]
    exact union_subset_union inter_subset_left inter_subset_right
  · intro x hx
    rw [(hU.sdiff hB).frontier_eq]
    rcases hx with hx | hx
    · rw [hU.frontier_eq] at hx
      refine ⟨_root_.mem_closure_iff.mpr ?_, fun h => hx.2 h.1⟩
      intro O hO hxO
      have hxB : x ∈ Bᶜ := fun h => hx.2 (hball h)
      obtain ⟨y, ⟨hyO, hyB⟩, hyU⟩ :=
        _root_.mem_closure_iff.mp hx.1 (O ∩ Bᶜ) (hO.inter hB.isOpen_compl) ⟨hxO, hxB⟩
      exact ⟨y, hyO, hyU, hyB⟩
    · have hxU : x ∈ U := hball (sphere_subset_closedBall hx)
      refine ⟨_root_.mem_closure_iff.mpr ?_, fun h => h.2 (sphere_subset_closedBall hx)⟩
      intro O hO hxO
      obtain ⟨y, ⟨hyO, hyU⟩, hyB⟩ := _root_.mem_closure_iff.mp
        (frontier_subset_closure (hfront.symm ▸ hx)) (O ∩ U) (hO.inter hU) ⟨hxO, hxU⟩
      exact ⟨y, hyO, hyU, hyB⟩

theorem greenExcisedDisk : GreenFormulaSpec.greenExcisedDisk_type := by
  intro D p r hr hball
  obtain ⟨c, hc⟩ := roundJordanCurve p hr
  have hd (i : Fin D.boundaryCount) : Disjoint c.trace (D.curve i).trace := by
    rw [hc, disjoint_left]
    intro x hx hi
    have hf : x ∈ frontier D.domain := D.frontier_eq.symm ▸ mem_iUnion.mpr ⟨i, hi⟩
    exact ((D.open_domain.frontier_eq ▸ hf).2) (hball (sphere_subset_closedBall hx))
  let E : GreenFormulaSpec.GreenRegionData :=
    { domain := D.domain \ closedBall p r
      open_domain := D.open_domain.sdiff isClosed_closedBall
      connected_domain := diskExcision_connected D.open_domain D.connected_domain p hr hball
      bounded_domain := D.bounded_domain.subset sdiff_subset
      boundaryCount := D.boundaryCount + 1
      boundaryCount_pos := Nat.succ_pos _
      curve := Fin.cases c D.curve
      disjoint_curves := by
        intro i j h
        revert h
        refine Fin.cases ?_ (fun i => ?_) i
        · refine Fin.cases (fun h => (h rfl).elim) (fun j _ => hd j) j
        · refine Fin.cases (fun _ => (hd i).symm) (fun j h => ?_) j
          exact D.disjoint_curves (fun h' => h (congrArg Fin.succ h'))
      frontier_eq := by
        rw [diskExcision_frontier D.open_domain p hr hball, D.frontier_eq,
          iUnion_fin_add_one_eq_iUnion_succ, union_comm]
        change sphere p r ∪ (⋃ i, (D.curve i).trace) =
          c.trace ∪ (⋃ i, (D.curve i).trace)
        rw [hc] }
  exact ⟨E, rfl, rfl, fun i => ⟨i.succ, rfl⟩, ⟨0, hc⟩, greenRegularBoundary E⟩

end YeChenII
