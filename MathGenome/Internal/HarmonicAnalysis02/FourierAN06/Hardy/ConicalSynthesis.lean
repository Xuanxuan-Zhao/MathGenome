import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.ConicalSynthesis
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.TentDecomposition
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.AtomicSynthesis
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyFixedMaximal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.Tannery
import Batteries.Tactic.OpenPrivate

/-! Synthesis of the Whitney pieces in the converse of AN06-C06-09. -/

noncomputable section

open Set MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false

open scoped ENNReal NNReal Topology SchwartzMap InnerProductSpace

namespace FourierAN06.Hardy.ConicalSynthesis

open RealHardyDefinitions ConicalSquareDefinition
open FourierAN06.Testing.Reproducing
open Specs.FourierAN06.Hardy.ConicalSynthesis
open ExpandedFA.PartIV.HardyFixedMaximalSpec (kernelTest)

open private restrictedDeriv from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels
open private tendsto_schwartz_of_restrictedDeriv tsupport_subset_closedBall_of_vanishes
  vanishes_of_tsupport_subset convolution_reflected L2_norm_sq from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels

variable {d : ℕ}

private theorem scale_eq_zero_of_le_dist {ψ : Schwartz d}
    (hψ : tsupport ψ ⊆ Metric.closedBall 0 1) (t : Scale) {x : Euclidean d}
    (hx : t.val ≤ ‖x‖) : scale ψ t.val x = 0 := by
  have heq : ψ (t.val⁻¹ • x) = 0 := by
    have hn : 1 ≤ ‖t.val⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr t.property.le), ← div_eq_inv_mul,
        le_div_iff₀ t.property, one_mul]
      exact hx
    have hs : Function.support (ψ : Euclidean d → ℂ) ⊆ Metric.ball 0 1 := by
      have hsub := ψ.continuous.isOpen_support.subset_interior_iff.mpr
        ((subset_tsupport _).trans hψ)
      rwa [interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)] at hsub
    by_contra hz
    exact (not_lt_of_ge hn) (by
      simpa [Metric.mem_ball, dist_zero_right] using hs hz)
  rw [scale, heq, smul_zero]

/-- Joint continuity of the reflected and translated dilation in the Schwartz topology. -/
theorem continuous_kernelTest_of_unit_support (ψ : Schwartz d)
    (hψ : tsupport ψ ⊆ Metric.closedBall 0 1) :
    Continuous (fun z : UpperHalfSpace d => kernelTest ψ z.2 z.1) := by
  classical
  rw [continuous_iff_continuousAt]
  intro z
  let R : ℝ := ‖z.1‖ + z.2.val + 2
  have hloc : ∀ᶠ w : UpperHalfSpace d in 𝓝 z, ‖w.1‖ + w.2.val < R :=
    ((continuous_fst.norm.add (continuous_subtype_val.comp continuous_snd)).continuousAt :
      ContinuousAt (fun w : UpperHalfSpace d => ‖w.1‖ + w.2.val) z).eventually_lt
      continuousAt_const (by dsimp [R]; linarith)
  have hbound (w : UpperHalfSpace d) (hw : ‖w.1‖ + w.2.val ≤ R)
      (x : Euclidean d) (hx : x ∉ Metric.closedBall 0 R) : kernelTest ψ w.2 w.1 x = 0 := by
    rw [kernelTest_apply]
    change scale ψ w.2.val (w.1 - x) = 0
    apply scale_eq_zero_of_le_dist hψ w.2
    have h' := norm_le_norm_add_norm_sub w.1 x
    have hx' : R < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    linarith
  apply tendsto_schwartz_of_restrictedDeriv (R := R) (by dsimp [R]; linarith [norm_nonneg z.1, z.2.property])
  · filter_upwards [hloc] with w hw
    apply tsupport_subset_closedBall_of_vanishes
    intro x hx
    rw [sub_apply, hbound w hw.le x hx, hbound z (by dsimp [R]; linarith) x hx,
      sub_self]
  · intro n
    let V := Euclidean d [×n]→L[ℝ] ℂ
    let B := Metric.closedBall (0 : Euclidean d) R
    have hj : Continuous (fun p : UpperHalfSpace d × Euclidean d =>
        iteratedFDeriv ℝ n (kernelTest ψ p.1.2 p.1.1 : Euclidean d → ℂ) p.2) := by
      let l (t : Scale) : Euclidean d →L[ℝ] Euclidean d :=
        (-t.val⁻¹) • ContinuousLinearMap.id ℝ _
      have he (p : UpperHalfSpace d × Euclidean d) :
          iteratedFDeriv ℝ n (kernelTest ψ p.1.2 p.1.1 : Euclidean d → ℂ) p.2 =
            (p.1.2.val ^ d)⁻¹ •
              (iteratedFDeriv ℝ n ψ (p.1.2.val⁻¹ • (p.1.1 - p.2))).compContinuousLinearMap
                (fun _ => l p.1.2) := by
        let a := p.1.2.val⁻¹ • p.1.1
        have hf : (kernelTest ψ p.1.2 p.1.1 : Euclidean d → ℂ) =
            fun x => (p.1.2.val ^ d)⁻¹ • ψ (a + l p.1.2 x) := by
          funext x
          rw [kernelTest_apply]
          congr 2
          simp [a, l, sub_eq_add_neg, neg_smul]
        have hc : ContDiff ℝ n (fun x => ψ (a + x)) :=
          (ψ.smooth n).comp (contDiff_const.add contDiff_id)
        rw [hf]
        change iteratedFDeriv ℝ n ((p.1.2.val ^ d)⁻¹ • ((fun x => ψ (a + x)) ∘ l p.1.2))
          p.2 = _
        rw [iteratedFDeriv_const_smul_apply (hc.comp (l p.1.2).contDiff).contDiffAt,
          (l p.1.2).iteratedFDeriv_comp_right hc p.2 le_rfl]
        rw [iteratedFDeriv_comp_add_left]
        congr 3
        simp [a, l, sub_eq_add_neg, neg_smul]
      simp_rw [he]
      have ht : Continuous (fun p : UpperHalfSpace d × Euclidean d => p.1.2.val⁻¹) :=
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).inv₀
          (fun p => p.1.2.property.ne')
      have ht' : Continuous (fun p : UpperHalfSpace d × Euclidean d => (p.1.2.val ^ d)⁻¹) :=
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).pow d).inv₀
          (fun p => pow_ne_zero _ p.1.2.property.ne')
      let M := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin n => Euclidean d) (fun _ => Euclidean d) ℂ
      exact ht'.smul ((M.cont.comp (continuous_pi fun _ => ht.neg.smul
        continuous_const)).clm_apply
        ((ψ.smooth'.continuous_iteratedFDeriv (by simp)).comp
          (ht.smul ((continuous_fst.comp continuous_fst).sub continuous_snd))))
    let D (w : UpperHalfSpace d) : C(B, V) :=
      ⟨fun x => iteratedFDeriv ℝ n (kernelTest ψ w.2 w.1 : Euclidean d → ℂ) x.val,
        hj.comp (continuous_const.prodMk continuous_subtype_val)⟩
    have hD : Continuous D := ContinuousMap.continuous_of_continuous_uncurry _ <|
      hj.comp ((continuous_fst : Continuous (Prod.fst : UpperHalfSpace d × B → _)).prodMk
        (continuous_subtype_val.comp continuous_snd))
    exact ((ContinuousMap.isometryEquivBoundedOfCompact B V).continuous.comp hD).continuousAt

private theorem map_synthesis_scale :
    Measure.map (Subtype.val : Scale → ℝ) (ConicalSquareDefinition.scaleMeasure 1) =
      FourierAN06.Testing.Reproducing.scaleMeasure := by
  have he : MeasurableEmbedding (Subtype.val : Scale → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hvol : Measure.map (Subtype.val : Scale → ℝ) scaleVolume =
      (volume : Measure ℝ).restrict (Ioi 0) :=
    map_comap_subtype_coe measurableSet_Ioi volume
  ext s hs
  change Measure.map (Subtype.val : Scale → ℝ)
    (scaleVolume.withDensity fun t => ENNReal.ofReal (t.val ^ (1 : ℕ))⁻¹) s =
      ((volume.restrict (Ioi 0)).withDensity fun t : ℝ => ENNReal.ofReal t⁻¹) s
  rw [Measure.map_apply he.measurable hs, withDensity_apply _ hs,
    withDensity_apply _ (he.measurable hs), ← hvol, he.restrict_map, he.lintegral_map]
  simp only [pow_one]

private theorem analysisValue_eq_pairing (ψ : Schwartz d) (h : L2 d)
    (z : UpperHalfSpace d) :
    analysisValue ψ h z =
      (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2
        ((kernelTest ψ z.2 z.1).toLp 2 volume) h := by
  change convolution (dilate ψ z.2.property.ne') h z.1 = _
  rw [convolution_reflected, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(kernelTest ψ z.2 z.1).coeFn_toLp 2 volume] with x hx
  rw [ContinuousLinearMap.mul_apply', hx, kernelTest_apply]
  rfl

/-- Jointly continuous representative of the analysis operator on L². -/
theorem continuous_analysisValue (ψ : Schwartz d)
    (hψ : tsupport ψ ⊆ Metric.closedBall 0 1) (h : L2 d) :
    Continuous (analysisValue ψ h) := by
  rw [show analysisValue ψ h = _ from funext (analysisValue_eq_pairing ψ h)]
  exact (((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2).continuous.comp
    ((SchwartzMap.toLpCLM ℂ ℂ 2 volume).continuous.comp
      (continuous_kernelTest_of_unit_support ψ hψ))).clm_apply continuous_const

private theorem norm_sq_lp_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def]
  change Complex.reCLM (∫ x, inner ℂ (f x) (f x) ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (Eventually.of_forall fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)

private theorem analysisValue_memLp (hd : 0 < d) (ψ : Schwartz d)
    (hψ : IsNormalizedKernel ψ) (h : L2 d) :
    ∃ hm : MemLp (analysisValue ψ h) 2 (synthesisMeasure d),
      ‖hm.toLp (analysisValue ψ h)‖ = ‖h‖ := by
  let μ := synthesisMeasure d
  let σ := ConicalSquareDefinition.scaleMeasure 1
  let ν := FourierAN06.Testing.Reproducing.scaleMeasure
  let P : UpperHalfSpace d → ℝ := fun z => ‖analysisValue ψ h z‖ ^ 2
  have hσ : Measure.map (Subtype.val : Scale → ℝ) σ = ν := map_synthesis_scale
  have he : MeasurableEmbedding (Subtype.val : Scale → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hslice (t : Scale) :
      Integrable (fun y => P (y, t)) volume ∧
        (∫ y, P (y, t) ∂volume) = ‖convolutionL2 ψ t.val h‖ ^ 2 := by
    have hq := (convolution_memL2 d ψ t.val t.property h)
    rw [L2_norm_sq]
    exact ⟨(memLp_two_iff_integrable_sq_norm hq.1.aestronglyMeasurable).mp hq.1,
      integral_congr_ae (hq.2.mono fun y hy => congrArg (fun q : ℂ => ‖q‖ ^ 2) hy.symm)⟩
  have hnorm : Integrable (fun t : Scale => ‖convolutionL2 ψ t.val h‖ ^ 2) σ := by
    have H : Integrable (fun t : ℝ => ‖convolutionL2 ψ t h‖ ^ 2) (Measure.map Subtype.val σ) := by
      rw [hσ]
      exact (square_identity_L2 d hd ψ hψ h).1
    exact he.integrable_map_iff.mp H
  have hP : Integrable P μ := by
    change Integrable P ((volume : Measure (Euclidean d)).prod σ)
    apply (integrable_prod_iff' ((continuous_analysisValue ψ hψ.support h).norm.pow
      2).aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun t => (hslice t).1, hnorm.congr ?_⟩
    apply Eventually.of_forall
    intro t
    change ‖convolutionL2 ψ t.val h‖ ^ 2 = ∫ y, ‖P (y, t)‖ ∂volume
    simpa only [P, Real.norm_of_nonneg (sq_nonneg _)] using (hslice t).2.symm
  have hm : MemLp (analysisValue ψ h) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (continuous_analysisValue ψ hψ.support h).aestronglyMeasurable).mpr hP
  refine ⟨hm, ?_⟩
  have H : ‖hm.toLp (analysisValue ψ h)‖ ^ 2 = ‖h‖ ^ 2 := calc
    _ = ∫ z, P z ∂μ := by
      rw [norm_sq_lp_two]
      exact integral_congr_ae ((hm.coeFn_toLp).mono
        fun z hz => congrArg (fun q : ℂ => ‖q‖ ^ 2) hz)
    _ = ∫ t : Scale, (∫ y, P (y, t) ∂volume) ∂σ := integral_prod_symm P hP
    _ = ∫ t : Scale, ‖convolutionL2 ψ t.val h‖ ^ 2 ∂σ :=
      integral_congr_ae (Eventually.of_forall fun t => (hslice t).2)
    _ = ∫ t : ℝ, ‖convolutionL2 ψ t h‖ ^ 2 ∂ν := by
      rw [← hσ, he.integral_map]
    _ = _ := (square_identity_L2 d hd ψ hψ h).2
  nlinarith [norm_nonneg (hm.toLp (analysisValue ψ h)), norm_nonneg h]

private def analysisIsometry (hd : 0 < d) (ψ : Schwartz d)
    (hψ : IsNormalizedKernel ψ) : L2 d →ₗᵢ[ℂ] Lp ℂ 2 (synthesisMeasure d) where
  toFun h := (analysisValue_memLp hd ψ hψ h).choose.toLp (analysisValue ψ h)
  map_add' h g := by
    apply Lp.ext
    filter_upwards [(analysisValue_memLp hd ψ hψ (h + g)).choose.coeFn_toLp,
      (analysisValue_memLp hd ψ hψ h).choose.coeFn_toLp,
      (analysisValue_memLp hd ψ hψ g).choose.coeFn_toLp,
      Lp.coeFn_add ((analysisValue_memLp hd ψ hψ h).choose.toLp _)
        ((analysisValue_memLp hd ψ hψ g).choose.toLp _)] with z hz hh hg hadd
    rw [hz, hadd]
    change analysisValue ψ (h + g) z = _ + _
    rw [hh, hg, analysisValue_eq_pairing, analysisValue_eq_pairing ψ h,
      analysisValue_eq_pairing ψ g, map_add]
  map_smul' c h := by
    apply Lp.ext
    filter_upwards [(analysisValue_memLp hd ψ hψ (c • h)).choose.coeFn_toLp,
      (analysisValue_memLp hd ψ hψ h).choose.coeFn_toLp,
      Lp.coeFn_smul c ((analysisValue_memLp hd ψ hψ h).choose.toLp _)] with z hz hh hs
    simp only [RingHom.id_apply]
    rw [hz, hs]
    change analysisValue ψ (c • h) z = c • _
    rw [hh, analysisValue_eq_pairing, analysisValue_eq_pairing ψ h]
    exact map_smul _ _ _
  norm_map' h := (analysisValue_memLp hd ψ hψ h).choose_spec

private theorem analysisIsometry_ae (hd : 0 < d) (ψ : Schwartz d)
    (hψ : IsNormalizedKernel ψ) (h : L2 d) :
    ((analysisIsometry hd ψ hψ h : Lp ℂ 2 (synthesisMeasure d)) : UpperHalfSpace d → ℂ)
      =ᵐ[synthesisMeasure d] analysisValue ψ h :=
  (analysisValue_memLp hd ψ hψ h).choose.coeFn_toLp

open scoped ComplexConjugate

private theorem analysisValue_conj (ψ : Schwartz d) (hr : IsReal ψ) (h : L2 d)
    (z : UpperHalfSpace d) :
    analysisValue ψ ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp h) z =
      conj (analysisValue ψ h z) := by
  change convolution (dilate ψ z.2.property.ne') _ z.1 =
    conj (convolution (dilate ψ z.2.property.ne') h z.1)
  rw [convolution_reflected, convolution_reflected, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [(Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp h] with x hx
  have hk : conj (scale ψ z.2.val (z.1 - x)) = scale ψ z.2.val (z.1 - x) := by
    apply Complex.conj_eq_iff_im.mpr
    rw [scale, Complex.smul_im, hr, smul_zero]
  change scale ψ z.2.val (z.1 - x) * _ = conj (scale ψ z.2.val (z.1 - x) * h x)
  rw [hx, map_mul, hk]
  rfl

theorem exists_l2_synthesis : L2Synthesis := by
  intro d hd ψ hψ
  let A := (analysisIsometry hd ψ hψ).toContinuousLinearMap
  let S := ContinuousLinearMap.adjoint A
  refine ⟨S, ?_, fun G h => ⟨(Lp.memLp G).integrable_mul
    (analysisValue_memLp hd ψ hψ h).choose, ?_⟩⟩
  · change ‖ContinuousLinearMap.adjoint A‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    exact LinearIsometry.norm_toContinuousLinearMap_le _
  · let hc : L2 d := (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp h
    have hAdj := ContinuousLinearMap.adjoint_inner_right A hc G
    change inner ℂ hc (S G) = inner ℂ (A hc) G at hAdj
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hAdj
    calc
      _ = ∫ x, inner ℂ (hc x) (S G x) ∂volume := by
        apply integral_congr_ae
        filter_upwards [(Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp h] with x hx
        change hc x = conj (h x) at hx
        rw [RCLike.inner_apply, hx]
        simp
      _ = ∫ z, inner ℂ (A hc z) (G z) ∂synthesisMeasure d := hAdj
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [analysisIsometry_ae hd ψ hψ hc] with z hz
        change A hc z = analysisValue ψ hc z at hz
        rw [RCLike.inner_apply, hz, analysisValue_conj ψ hψ.real h z]
        simp


open private integral_scale_pair from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels

private theorem scale_even {ψ : Schwartz d} (hψ : IsEven ψ) (t : ℝ) (x : Euclidean d) :
    scale ψ t (-x) = scale ψ t x := by
  rw [scale, scale, smul_neg, hψ]

private theorem analysisValue_integral (ψ : Schwartz d) (h : L2 d) (z : UpperHalfSpace d) :
    analysisValue ψ h z = ∫ x, scale ψ z.2.val (z.1 - x) * h x ∂volume :=
  convolution_reflected (dilate ψ z.2.property.ne') h z.1

private theorem analysisValue_congr_on_ball {ψ : Schwartz d}
    (hψ : tsupport ψ ⊆ Metric.closedBall 0 1) (h : L2 d) (q : Euclidean d → ℂ)
    (z : UpperHalfSpace d) (heq : ∀ᵐ x ∂volume, x ∈ Metric.ball z.1 z.2.val → h x = q x) :
    analysisValue ψ h z = ∫ x, scale ψ z.2.val (z.1 - x) * q x ∂volume := by
  rw [analysisValue_integral]
  apply integral_congr_ae
  filter_upwards [heq] with x hx
  by_cases hx' : x ∈ Metric.ball z.1 z.2.val
  · rw [hx hx']
  · have hle : z.2.val ≤ ‖z.1 - x‖ := by
      simpa [Metric.mem_ball, dist_comm x z.1, dist_eq_norm] using hx'
    simp only [scale_eq_zero_of_le_dist hψ z.2 hle, zero_mul]

private abbrev Synthesizes (ψ : Schwartz d) (S : Lp ℂ 2 (synthesisMeasure d) →L[ℂ] L2 d) :=
  ∀ (G : Lp ℂ 2 (synthesisMeasure d)) (h : L2 d),
    Integrable (fun z => G z * analysisValue ψ h z) (synthesisMeasure d) ∧
    (∫ x, S G x * h x ∂volume) = ∫ z, G z * analysisValue ψ h z ∂synthesisMeasure d

private theorem synthesis_pairing_eq_zero {ψ : Schwartz d}
    {S : Lp ℂ 2 (synthesisMeasure d) →L[ℂ] L2 d} (hS : Synthesizes ψ S)
    {G : Lp ℂ 2 (synthesisMeasure d)} {P : Set (UpperHalfSpace d)}
    (hG : ∀ᵐ z ∂synthesisMeasure d, z ∉ P → G z = 0)
    (h : L2 d) (hvanish : ∀ z ∈ P, analysisValue ψ h z = 0) :
    (∫ x, S G x * h x ∂volume) = 0 := by
  rw [(hS G h).2]
  apply integral_eq_zero_of_ae
  filter_upwards [hG] with z hz
  by_cases hz' : z ∈ P
  · rw [hvanish z hz', mul_zero]; rfl
  · rw [hz hz', zero_mul]; rfl

private theorem synthesis_ae_support {ψ : Schwartz d}
    (hψ : tsupport ψ ⊆ Metric.closedBall 0 1)
    {S : Lp ℂ 2 (synthesisMeasure d) →L[ℂ] L2 d} (hS : Synthesizes ψ S)
    {G : Lp ℂ 2 (synthesisMeasure d)} {P : Set (UpperHalfSpace d)} {D : Set (Euclidean d)}
    (hG : ∀ᵐ z ∂synthesisMeasure d, z ∉ P → G z = 0)
    (hD : MeasurableSet D) (hPD : ∀ z ∈ P, Metric.ball z.1 z.2.val ⊆ D) :
    ∀ᵐ x ∂volume, x ∉ D → S G x = 0 := by
  let K := Dᶜ
  let u := S G
  have hK : MeasurableSet K := hD.compl
  have hm : MemLp (K.indicator fun x => conj (u x)) 2 volume :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (Lp.memLp u)).indicator hK.nullMeasurableSet
  let h := hm.toLp _
  have hi : (∫ x, u x * h x ∂volume) = 0 := by
    apply synthesis_pairing_eq_zero hS hG
    intro z hz
    rw [analysisValue_congr_on_ball hψ h 0 z]
    · simp only [Pi.zero_apply, mul_zero, integral_zero]
    · filter_upwards [hm.coeFn_toLp] with x hx hball
      have hnot : x ∉ K := by simpa [K] using hPD z hz hball
      exact hx.trans (indicator_of_notMem hnot _)
  have hn : (∫ x in K, ‖u x‖ ^ 2 ∂volume) = 0 := by
    have he : (∫ x, u x * h x ∂volume) = ∫ x in K, inner ℂ (u x) (u x) ∂volume := by
      rw [← integral_indicator hK]
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with x hx
      by_cases hmem : x ∈ K
      · rw [hx, indicator_of_mem hmem, indicator_of_mem hmem, RCLike.inner_apply]
      · rw [hx, indicator_of_notMem hmem, indicator_of_notMem hmem, mul_zero]
    have hI := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u u).integrableOn (s := K)
    have hreal := congrArg Complex.reCLM (he.symm.trans hi)
    rw [← Complex.reCLM.integral_comp_comm hI] at hreal
    change (∫ x in K, (inner ℂ (u x) (u x)).re) = (0 : ℂ).re at hreal
    have heq (x : Euclidean d) : (inner ℂ (u x) (u x)).re = ‖u x‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm
    simpa only [heq, Complex.zero_re] using hreal
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hzero := (integral_eq_zero_iff_of_nonneg
    (fun x : Euclidean d => sq_nonneg ‖u x‖) (hsq.integrableOn (s := K))).mp hn
  change ∀ᵐ x ∂(volume.restrict K), ‖u x‖ ^ 2 = 0 at hzero
  rw [ae_restrict_iff' hK] at hzero
  exact hzero.mono fun x hx hmem => by simpa using hx hmem

private theorem continuous_monomial (α : Fin d → ℕ) : Continuous (monomial α) := by
  apply continuous_finsetProd
  intro i _
  exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).pow _

/-- Vanishing moments are invariant under translation and positive dilation. -/
private theorem integral_scale_monomial_eq_zero {ψ : Schwartz d} {m : ℕ}
    (hsupp : tsupport ψ ⊆ Metric.closedBall 0 1)
    (hψ : IsEven ψ) (hm : FourierAN06.Testing.Reproducing.HasVanishingMoments ψ m)
    (z : UpperHalfSpace d) (α : Fin d → ℕ) (hα : (∑ i, α i) ≤ m) :
    (∫ x, scale ψ z.2.val (z.1 - x) * monomial α x ∂volume) = 0 := by
  classical
  have he (x : Euclidean d) : scale ψ z.2.val (z.1 - x) =
      scale ψ z.2.val (x - z.1) := by rw [← neg_sub, scale_even hψ]
  simp_rw [he]
  rw [← integral_add_right_eq_self (fun x : Euclidean d =>
    scale ψ z.2.val (x - z.1) * monomial α x) z.1]
  simp only [add_sub_cancel_right]
  rw [integral_scale_pair ψ z.2.property (fun x => monomial α (x + z.1))]
  let B := (i : Fin d) → Fin (α i + 1)
  let c (β : B) : ℂ := ∏ i,
    (z.2.val : ℂ) ^ (β i : ℕ) * (z.1 i : ℂ) ^ (α i - (β i : ℕ)) *
      (Nat.choose (α i) (β i : ℕ) : ℂ)
  have hexp (x : Euclidean d) : monomial α (z.2.val • x + z.1) =
      ∑ β : B, c β * monomial (fun i => (β i : ℕ)) x := by
    change (∏ i, ((z.2.val • x + z.1) i : ℂ) ^ α i) = _
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, add_pow, ← Fin.sum_univ_eq_sum_range, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro β _
    change _ = (∏ i, _) * (∏ i, _)
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_pow]
    ring
  simp_rw [hexp, Finset.mul_sum, mul_left_comm (ψ _)]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro β _
    have hz : (∫ x, ψ x * monomial (fun i => (β i : ℕ)) x) = 0 :=
      hm _ ((Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (β i).isLt).trans hα)
    rw [integral_const_mul, hz, mul_zero]
  · intro β _
    have hs : HasCompactSupport (ψ : Euclidean d → ℂ) :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsupp
    exact ((ψ.continuous.mul (continuous_monomial _)).integrable_of_hasCompactSupport
      hs.mul_right).const_mul _

private theorem synthesis_moments {ψ : Schwartz d} (hψ : IsNormalizedKernel ψ)
    {m : ℕ} (hm : FourierAN06.Testing.Reproducing.HasVanishingMoments ψ m)
    {S : Lp ℂ 2 (synthesisMeasure d) →L[ℂ] L2 d} (hS : Synthesizes ψ S)
    {G : Lp ℂ 2 (synthesisMeasure d)} {P : Set (UpperHalfSpace d)} {D : Set (Euclidean d)}
    (hG : ∀ᵐ z ∂synthesisMeasure d, z ∉ P → G z = 0)
    (hD : IsCompact D) (hPD : ∀ z ∈ P, Metric.ball z.1 z.2.val ⊆ D) :
    RealHardyDefinitions.HasVanishingMoments m (S G) := by
  intro α hα
  let q := monomial α
  have hQ : Continuous q := continuous_monomial α
  obtain ⟨C, hC⟩ := hD.exists_bound_of_continuousOn hQ.continuousOn
  have hmeas := hD.measurableSet
  have : IsFiniteMeasure ((volume : Measure (Euclidean d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  have hq : MemLp (D.indicator q) 2 volume :=
    (memLp_indicator_iff_restrict hmeas.nullMeasurableSet).mpr
      (MemLp.of_bound hQ.aestronglyMeasurable C ((ae_restrict_mem hmeas).mono hC))
  have hsz := synthesis_ae_support hψ.support hS hG hmeas hPD
  have hi : (∫ x, S G x * hq.toLp (D.indicator q) x ∂volume) = 0 := by
    apply synthesis_pairing_eq_zero hS hG
    intro z hz
    rw [analysisValue_congr_on_ball hψ.support _ q z]
    · exact integral_scale_monomial_eq_zero hψ.support hψ.even hm z α hα
    · filter_upwards [hq.coeFn_toLp] with x hx hx'
      exact hx.trans (indicator_of_mem (hPD z hz hx') _)
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [hq.coeFn_toLp, hsz] with x hx hsx
  by_cases hx' : x ∈ D
  · rw [hx, indicator_of_mem hx', mul_comm]
  · rw [hsx hx', zero_mul, mul_zero]


open scoped ContDiff BoundedContinuousFunction
open ExpandedFA.PartIV.HardyFixedMaximal (SchwartzJet schwartzJetMap schwartzJetMap_apply
  tempered_schwartzJet_factorization schwartzJetMap_kernel_integral_transpose
  kernelTest_schwartzJet_integrable schwartz_clm_translated_integrable
  temperedConvolve_transpose_of_jet_integral tempered_regularization)

private theorem translated_integral_fderiv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure E} {w : E → ℝ} (hw : Integrable w μ) (v : SchwartzMap E F)
    (t : ℝ) (x : E) :
    fderiv ℝ (fun y => ∫ z, w z • v (y + t • z) ∂μ) x =
      ∫ z, w z • fderiv ℝ v (x + t • z) ∂μ := by
  apply HasFDerivAt.fderiv
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (F := fun (y z : E) => w z • v (y + t • z))
    (F' := fun (y z : E) => w z • fderiv ℝ v (y + t • z))
    (bound := fun z => ‖w z‖ * SchwartzMap.seminorm ℝ 0 1 v) univ_mem
  · exact Eventually.of_forall fun y => hw.aestronglyMeasurable.smul
      (v.continuous.comp (by fun_prop)).aestronglyMeasurable
  · refine (hw.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 v)).mono' (hw.aestronglyMeasurable.smul
      (v.continuous.comp (by fun_prop)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ v _) (norm_nonneg _))
  · exact hw.aestronglyMeasurable.smul
      (((v.smooth 1).continuous_fderiv (by simp)).comp (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun z y _ => ?_
    rw [norm_smul, ← norm_iteratedFDeriv_one]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ v 1 _) (norm_nonneg _)
  · exact hw.norm.mul_const _
  · refine Eventually.of_forall fun z y _ => ?_
    exact (((v.differentiableAt : DifferentiableAt ℝ (v : E → F) _).hasFDerivAt.comp y
      ((hasFDerivAt_id y).add_const (t • z)))).const_smul (w z)

private theorem translated_integral_iteratedFDeriv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure E} {w : E → ℝ} (hw : Integrable w μ) (v : SchwartzMap E F)
    (t : ℝ) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun y => ∫ z, w z • v (y + t • z) ∂μ) x =
      ∫ z, w z • iteratedFDeriv ℝ n v (x + t • z) ∂μ := by
  induction n generalizing F with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    have hi : Integrable (fun z => w z • v (x + t • z)) μ :=
      (hw.norm.mul_const _).mono' (hw.aestronglyMeasurable.smul
        (v.continuous.comp (by fun_prop)).aestronglyMeasurable)
        (Eventually.of_forall fun z => (norm_smul _ _).trans_le
          (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ v _) (norm_nonneg _)))
    change L (∫ z, w z • v (x + t • z) ∂μ) = _
    rw [← L.integral_comp_comm hi]
    simp only [map_smul]
    rfl
  | succ n ih =>
    let dv := SchwartzMap.fderivCLM ℝ E F v
    let L := (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have he : fderiv ℝ (fun y => ∫ z, w z • v (y + t • z) ∂μ) =
        fun y => ∫ z, w z • dv (y + t • z) ∂μ :=
      funext fun y => translated_integral_fderiv hw v t y
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, he]
    rw [ih dv]
    have hi : Integrable (fun z => w z • iteratedFDeriv ℝ n dv (x + t • z)) μ :=
      (hw.norm.mul_const _).mono' (hw.aestronglyMeasurable.smul
        ((dv.smooth'.continuous_iteratedFDeriv (by simp)).comp (by fun_prop)).aestronglyMeasurable)
        (Eventually.of_forall fun z => (norm_smul _ _).trans_le
          (mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ dv n _)
            (norm_nonneg _)))
    change L (∫ z, w z • iteratedFDeriv ℝ n dv (x + t • z) ∂μ) = _
    rw [← L.integral_comp_comm hi]
    simp only [map_smul]
    rfl

private theorem kernelConvolution_dilate_as_translations (H v : Schwartz d)
    (ht : IsEven H) (t : Scale) (x : Euclidean d) :
    kernelConvolution (dilate H t.property.ne') v x =
      ∫ z, H z * v (x + t.val • z) ∂volume := by
  rw [kernelConvolution_apply]
  change (∫ z, scale H t.val z * v (x - z) ∂volume) = _
  rw [integral_scale_pair H t.property (fun z => v (x - z))]
  rw [← integral_neg_eq_self (fun z : Euclidean d => H z * v (x - t.val • z))]
  simp only [show ∀ y, H (-y) = H y from ht, smul_neg, sub_neg_eq_add]

/-- Moving the convolution from a tempered distribution to its Schwartz test. -/
theorem transpose_convolve (H v : Schwartz d) (hr : IsReal H) (he : IsEven H)
    (u : Tempered d) (t : Scale) :
    Integrable (fun x => v x * Q H u t x) volume ∧
    (∫ x, v x * Q H u t x ∂volume) =
      u (kernelConvolution (dilate H t.property.ne') v) := by
  let θ := kernelConvolution (dilate H t.property.ne') v
  have hi : Integrable (fun x => v x • u (kernelTest H t x)) :=
    kernelTest_schwartzJet_integrable H v u t
  refine ⟨hi, ?_⟩
  obtain ⟨s, L, hL⟩ := tempered_schwartzJet_factorization u
  let J := schwartzJetMap (𝕜 := ℂ) s
  have hJi := kernelTest_schwartzJet_integrable H v J t
  have hJt := schwartz_clm_translated_integrable H v J t.val
  apply temperedConvolve_transpose_of_jet_integral H v θ u t J.toLinearMap L hL hJi
  change (∫ x, v x • schwartzJetMap s (kernelTest H t x)) = schwartzJetMap s θ
  rw [schwartzJetMap_kernel_integral_transpose s H v t hJi hJt]
  ext a x
  let ev : SchwartzJet ℂ s →L[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ x).comp (ContinuousLinearMap.proj a)
  change ev (∫ z, H z • J (SchwartzMap.compSubConstCLM ℂ (-(t.val • z)) v)) =
    J θ a x
  rw [← ev.integral_comp_comm hJt]
  let W := (ExpandedFA.Fourier.monomial a.val.weight x : ℂ)
  let V := fun j => ExpandedFA.Fourier.basisVector (a.val.directions j)
  have hjet (z : Euclidean d) :
      J (SchwartzMap.compSubConstCLM ℂ (-(t.val • z)) v) a x =
        W * iteratedFDeriv ℝ a.val.order v (x + t.val • z) V := by
    rw [schwartzJetMap_apply]
    congr 1
    change iteratedFDeriv ℝ a.val.order (fun y => v (y - -(t.val • z))) x V = _
    rw [iteratedFDeriv_comp_sub, sub_neg_eq_add]
  have hR : ∀ z : Euclidean d, ((H z).re : ℂ) = H z :=
    fun z => Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hr z))
  have hw : Integrable (fun z => (H z).re) volume := Complex.reCLM.integrable_comp H.integrable
  have hθ : (θ : Euclidean d → ℂ) = fun y => ∫ z, (H z).re • v (y + t.val • z) := by
    funext y
    rw [kernelConvolution_dilate_as_translations H v he t y]
    simp only [Complex.real_smul, hR]
  change (∫ z, H z * J (SchwartzMap.compSubConstCLM ℂ (-(t.val • z)) v) a x) = J θ a x
  simp_rw [hjet, mul_left_comm (H _), integral_const_mul]
  change _ = schwartzJetMap s θ a x
  rw [schwartzJetMap_apply, hθ]
  change _ = W * iteratedFDeriv ℝ a.val.order
    (fun y => ∫ z, (H z).re • v (y + t.val • z)) x V
  rw [translated_integral_iteratedFDeriv hw v, ContinuousMultilinearMap.integral_apply]
  · simp only [smul_apply, Complex.real_smul, hR]
  · refine (hw.norm.mul_const (SchwartzMap.seminorm ℝ 0 a.val.order v)).mono' (hw.aestronglyMeasurable.smul
      ((v.smooth'.continuous_iteratedFDeriv (by simp)).comp (by fun_prop)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ v _ _)
        (norm_nonneg _))


open scoped FourierTransform

private def convolutionTestCLM (v : Schwartz d) : Schwartz d →L[ℂ] Schwartz d :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ).flip v

@[simp] private theorem convolutionTestCLM_apply (v H : Schwartz d) :
    convolutionTestCLM v H = kernelConvolution H v :=
  SchwartzMap.convolution_flip _ _ _

private theorem kernelConvolution_assoc (H K v : Schwartz d) :
    kernelConvolution H (kernelConvolution K v) =
      kernelConvolution (kernelConvolution H K) v := by
  apply (FourierTransform.fourierCLE ℂ (Schwartz d)).injective
  ext x
  change (𝓕 (kernelConvolution H (kernelConvolution K v)) : Schwartz d) x =
    (𝓕 (kernelConvolution (kernelConvolution H K) v) : Schwartz d) x
  simp only [kernelConvolution, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
    ContinuousLinearMap.mul_apply', mul_assoc]

private theorem continuous_dilate_positive (ψ : Schwartz d)
    (hψ : tsupport ψ ⊆ Metric.closedBall 0 1) :
    Continuous (fun t : Scale => dilate ψ t.property.ne') := by
  let R : Schwartz d →L[ℂ] Schwartz d := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := Euclidean d)).toContinuousLinearEquiv
  have he : (fun t : Scale => dilate ψ t.property.ne') =
      fun t => R (kernelTest ψ t (0 : Euclidean d)) := by
    funext t
    ext x
    rw [dilate_apply]
    change scale ψ t.val x = kernelTest ψ t 0 (-x)
    rw [kernelTest_apply, zero_sub, neg_neg]
    rfl
  rw [he]
  exact R.continuous.comp ((continuous_kernelTest_of_unit_support ψ hψ).comp
    (continuous_const.prodMk continuous_id))

private theorem analysisValue_schwartz (ψ v : Schwartz d) (z : UpperHalfSpace d) :
    analysisValue ψ (v.toLp 2 volume) z =
      kernelConvolution (dilate ψ z.2.property.ne') v z.1 := by
  rw [analysisValue_integral, kernelConvolution_apply]
  rw [convolution_reflected (dilate ψ z.2.property.ne') v z.1]
  exact integral_congr_ae ((v.coeFn_toLp 2 volume).mono
    fun x hx => congrArg (scale ψ z.2.val (z.1 - x) * ·) hx)

private def scaleInterval (a b : ℝ) : Set Scale := Subtype.val ⁻¹' Ioc a b

private theorem compact_closed_scales {a b : ℝ} (ha : 0 < a) :
    IsCompact ((Subtype.val : Scale → ℝ) ⁻¹' Icc a b) := by
  apply (Topology.IsEmbedding.subtypeVal (p := fun t : ℝ => 0 < t)).isCompact_iff.mpr
  have he : (Subtype.val : Scale → ℝ) '' (Subtype.val ⁻¹' Icc a b) = Icc a b := by
    ext t
    exact ⟨fun ⟨r, hr, he⟩ => he ▸ hr,
      fun ht => ⟨⟨t, ha.trans_le ht.1⟩, ht, rfl⟩⟩
  rw [he]
  exact isCompact_Icc

private theorem measurableSet_scaleInterval (a b : ℝ) : MeasurableSet (scaleInterval a b) :=
  measurable_subtype_coe measurableSet_Ioc

private theorem setIntegral_scaleInterval {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℝ → X) (a b : ℝ) :
    (∫ t in scaleInterval a b, g t.val ∂ConicalSquareDefinition.scaleMeasure 1) =
      ∫ t in Ioc a b, g t ∂FourierAN06.Testing.Reproducing.scaleMeasure := by
  have he : MeasurableEmbedding (Subtype.val : Scale → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  rw [← map_synthesis_scale, he.setIntegral_map]
  rfl

open private integrableOn_const_scaleMeasure from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels

private theorem measure_scaleInterval_lt_top {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ConicalSquareDefinition.scaleMeasure 1 (scaleInterval a b) < ⊤ := by
  have h := (integrableOn_const_iff (by simp : ‖(1 : ℝ)‖ₑ ≠ ⊤)).mp
    (integrableOn_const_scaleMeasure ha hab 1)
  have h := h.resolve_left (by simp)
  rwa [← map_synthesis_scale, Measure.map_apply measurable_subtype_coe measurableSet_Ioc] at h

private theorem convolve_polynomial_bound {ψ : Schwartz d}
    (hψ : tsupport ψ ⊆ Metric.closedBall 0 1) (f : Tempered d)
    {a b : ℝ} (ha : 0 < a) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (t : Scale), t.val ∈ Icc a b →
      ∀ y : Euclidean d, ‖Q ψ f t y‖ ≤ C * (1 + ‖y‖) ^ k := by
  classical
  let E := Euclidean d
  let q := (normSeminorm ℂ ℂ).comp f.toLinearMap
  obtain ⟨s, C, _, hs⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ)
    q (continuous_norm.comp f.continuous)
  let k := s.sup Prod.fst
  let p := schwartzSeminormFamily ℝ E ℂ
  let J (t : Scale) := kernelTest ψ t (0 : E)
  have hJ : Continuous J := (continuous_kernelTest_of_unit_support ψ hψ).comp
    (continuous_const.prodMk continuous_id)
  let M (i : ℕ × ℕ) (t : Scale) := 2 ^ i.1 * (Finset.Iic i).sup p (J t)
  let B (t : Scale) := ∑ i ∈ s, M i t
  have hsup (r : Finset (ℕ × ℕ)) : Continuous (⇑(r.sup p) : Schwartz d → ℝ) := by
    induction r using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, Seminorm.bot_eq_zero, FunLike.coe_zero]
      exact continuous_zero
    | @insert j r hj ih =>
      rw [Finset.sup_insert]
      exact ((schwartz_withSeminorms ℝ E ℂ).continuous_seminorm j).sup ih
  have hMc (i : ℕ × ℕ) : Continuous (M i) := ((hsup _).comp hJ).const_mul _
  have hBc : Continuous B := continuous_finsetSum _ (fun i _ => hMc i)
  obtain ⟨D, hD⟩ := (compact_closed_scales (b := b) ha).exists_bound_of_continuousOn
    hBc.continuousOn
  let D' := max D 0
  refine ⟨k, C * D', mul_nonneg (by positivity) (le_max_right _ _), ?_⟩
  intro t ht y
  have hnorm (i : ℕ × ℕ) : 0 ≤ M i t := by dsimp [M]; positivity
  have hBD : B t ≤ D' := (le_abs_self _).trans <|
    ((Real.norm_eq_abs _).symm.trans_le (hD t ht)).trans (le_max_left _ _)
  have he : kernelTest ψ t y = SchwartzMap.compSubConstCLM ℝ y (J t) := by
    ext x
    rw [SchwartzMap.compSubConstCLM_apply, kernelTest_apply, kernelTest_apply, zero_sub, neg_sub]
  calc
    ‖Q ψ f t y‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E ℂ) (kernelTest ψ t y) := hs _
    _ ≤ C * (D' * (1 + ‖y‖) ^ k) := by
      gcongr
      apply Seminorm.finset_sup_apply_le (by positivity)
      intro i hi
      rw [he]
      calc
        _ ≤ M i t * (1 + ‖y‖) ^ i.1 :=
          SchwartzMap.translation_seminorm_growth (J t) i.1 i.2 y
        _ ≤ D' * (1 + ‖y‖) ^ k := by
          gcongr
          · exact (Finset.single_le_sum (fun j _ => hnorm j) hi).trans hBD
          · exact le_add_of_nonneg_right (norm_nonneg _)
          · exact Finset.le_sup (f := Prod.fst) hi
    _ = _ := by ring

private theorem analysis_schwartz_uniform_decay {ψ : Schwartz d}
    (hψ : tsupport ψ ⊆ Metric.closedBall 0 1) (v : Schwartz d)
    {a b : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : Scale), t.val ∈ Icc a b →
      ∀ y : Euclidean d, (1 + ‖y‖) ^ n * ‖analysisValue ψ (v.toLp 2 volume) (y, t)‖ ≤ C := by
  let K (t : Scale) := convolutionTestCLM v (dilate ψ t.property.ne')
  have hK : Continuous K := (convolutionTestCLM v).continuous.comp (continuous_dilate_positive ψ hψ)
  let S := SchwartzMap.seminorm ℝ 0 0 + SchwartzMap.seminorm ℝ n 0
    (E := Euclidean d) (F := ℂ)
  have hS : Continuous S := ((schwartz_withSeminorms ℝ (Euclidean d) ℂ).continuous_seminorm (0, 0)).add
    ((schwartz_withSeminorms ℝ (Euclidean d) ℂ).continuous_seminorm (n, 0))
  obtain ⟨C, hC⟩ := (compact_closed_scales (b := b) ha).exists_bound_of_continuousOn
    (hS.comp hK).continuousOn
  refine ⟨2 ^ (n - 1) * max C 0, by positivity, ?_⟩
  intro t ht y
  rw [analysisValue_schwartz, ← convolutionTestCLM_apply]
  have hpow := add_pow_le (show 0 ≤ (1 : ℝ) by norm_num) (norm_nonneg y) n
  rw [one_pow] at hpow
  calc
    _ ≤ (2 ^ (n - 1) * (1 + ‖y‖ ^ n)) * ‖K t y‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 2 ^ (n - 1) * (‖K t y‖ + ‖y‖ ^ n * ‖K t y‖) := by ring
    _ ≤ 2 ^ (n - 1) * S (K t) := mul_le_mul_of_nonneg_left
      (add_le_add (SchwartzMap.norm_le_seminorm ℝ (K t) y)
        (SchwartzMap.norm_pow_mul_le_seminorm ℝ (K t) n y)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (((Real.norm_eq_abs _).symm.trans_le (hC t ht)).trans
        (le_max_left _ _))) (by positivity)

private def synthesisWindow (d : ℕ) (a b : ℝ) : Set (UpperHalfSpace d) :=
  Prod.snd ⁻¹' scaleInterval a b

private theorem synthesisWindow_measurable (d : ℕ) (a b : ℝ) :
    MeasurableSet (synthesisWindow d a b) :=
  measurable_snd (measurableSet_scaleInterval a b)

private theorem restrict_synthesis_window (d : ℕ) (a b : ℝ) :
    (synthesisMeasure d).restrict (synthesisWindow d a b) =
      (volume : Measure (Euclidean d)).prod
        ((ConicalSquareDefinition.scaleMeasure 1).restrict (scaleInterval a b)) := by
  rw [← Measure.restrict_univ (μ := (volume : Measure (Euclidean d))), Measure.prod_restrict,
    univ_prod]
  rfl

private theorem continuous_tempered_analysis (ψ : Schwartz d)
    (hψ : tsupport ψ ⊆ Metric.closedBall 0 1) (f : Tempered d) :
    Continuous (fun z : UpperHalfSpace d => Q ψ f z.2 z.1) :=
  f.continuous.comp (continuous_kernelTest_of_unit_support ψ hψ)

private theorem integrableOn_analysis_pairing_window (ψ : Schwartz d)
    (hψ : tsupport ψ ⊆ Metric.closedBall 0 1) (f : Tempered d) (v : Schwartz d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IntegrableOn (fun z : UpperHalfSpace d => Q ψ f z.2 z.1 * analysisValue ψ (v.toLp 2 volume) z)
      (synthesisWindow d a b) (synthesisMeasure d) := by
  obtain ⟨k, C, hC, hF⟩ := convolve_polynomial_bound hψ f (b := b) ha
  let n := d + 1
  obtain ⟨D, hD, hV⟩ := analysis_schwartz_uniform_decay hψ v (b := b) ha (k + n)
  let σ := (ConicalSquareDefinition.scaleMeasure 1).restrict (scaleInterval a b)
  have hpow : Integrable (fun y : Euclidean d => ((1 + ‖y‖) ^ n)⁻¹) volume := by
    have hdim : (Module.finrank ℝ (Euclidean d) : ℝ) < (n : ℝ) := by
      simp [n, finrank_euclideanSpace]
    refine (integrable_one_add_norm (μ := (volume : Measure (Euclidean d))) hdim).congr
      (Eventually.of_forall fun y => ?_)
    change (1 + ‖y‖) ^ (-(n : ℝ)) = _
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hσ : Integrable (fun _ : Scale => C * D) σ :=
    integrableOn_const (measure_scaleInterval_lt_top ha hab).ne
  change Integrable _ ((synthesisMeasure d).restrict (synthesisWindow d a b))
  rw [restrict_synthesis_window]
  refine (hpow.mul_prod hσ).mono' (((continuous_tempered_analysis ψ hψ f).mul
    (continuous_analysisValue ψ hψ (v.toLp 2 volume))).aestronglyMeasurable) ?_
  have hmem : ∀ᵐ z ∂((volume : Measure (Euclidean d)).prod σ), z.2 ∈ scaleInterval a b :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Euclidean d))) (ν := σ)).ae
      (ae_restrict_mem (measurableSet_scaleInterval a b))
  filter_upwards [hmem] with z hz
  have hzc : z.2.val ∈ Icc a b := Ioc_subset_Icc_self hz
  change ‖Q ψ f z.2 z.1 * analysisValue ψ (v.toLp 2 volume) z‖ ≤ _
  rw [norm_mul]
  have h1 : 0 < 1 + ‖z.1‖ := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos h1 _)]
  calc
    _ ≤ (C * (1 + ‖z.1‖) ^ k * ‖analysisValue ψ (v.toLp 2 volume) z‖) *
        (1 + ‖z.1‖) ^ n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hF _ hzc _) (norm_nonneg _))
        (pow_nonneg h1.le _)
    _ = C * ((1 + ‖z.1‖) ^ (k + n) * ‖analysisValue ψ (v.toLp 2 volume) z‖) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hV _ hzc _) hC


private theorem kernelConvolution_dilate (H K : Schwartz d) (t : Scale) :
    kernelConvolution (dilate H t.property.ne') (dilate K t.property.ne') =
      dilate (kernelConvolution H K) t.property.ne' := by
  ext x
  rw [kernelConvolution_apply, dilate_apply]
  exact convolution_scale H K t.property x

/-- The finite scale reconstruction after testing against a Schwartz function. -/
theorem reproduce_test_window {ψ Φ : Schwartz d} (hpair : IsReproducingPair ψ Φ)
    (f : Tempered d) (v : Schwartz d) (a b : Scale) (hab : a.val < b.val) :
    (∫ z in synthesisWindow d a.val b.val,
      Q ψ f z.2 z.1 * analysisValue ψ (v.toLp 2 volume) z ∂synthesisMeasure d) =
      (∫ x, v x * Q Φ f a x ∂volume) - (∫ x, v x * Q Φ f b x ∂volume) := by
  let L : Schwartz d →L[ℝ] ℂ := (f.comp (convolutionTestCLM v)).restrictScalars ℝ
  let g : ℝ → ℂ := fun t => L (dilateKernel (kernelConvolution ψ ψ) t)
  have hInt := integrableOn_analysis_pairing_window ψ hpair.normalized.support f v a.property hab
  rw [IntegrableOn, restrict_synthesis_window] at hInt
  rw [restrict_synthesis_window, integral_prod_symm _ hInt]
  have he (t : Scale) :
      (∫ y, Q ψ f t y * analysisValue ψ (v.toLp 2 volume) (y, t) ∂volume) = g t.val := by
    let K := dilate ψ t.property.ne'
    have hconv := transpose_convolve ψ (kernelConvolution K v)
      hpair.normalized.real hpair.normalized.even f t
    calc
      _ = ∫ y, kernelConvolution K v y * Q ψ f t y ∂volume := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change Q ψ f t y * analysisValue ψ (v.toLp 2 volume) (y, t) = _
          rw [analysisValue_schwartz, mul_comm]
      _ = f (kernelConvolution K (kernelConvolution K v)) := hconv.2
      _ = f (kernelConvolution (dilate (kernelConvolution ψ ψ) t.property.ne') v) := by
        rw [kernelConvolution_assoc, kernelConvolution_dilate]
      _ = _ := by
        change _ = L (dilateKernel (kernelConvolution ψ ψ) t.val)
        rw [dilateKernel, dite_eq_left t.property.ne']
        exact congrArg f (convolutionTestCLM_apply _ _).symm
  calc
    _ = ∫ t in scaleInterval a.val b.val, g t.val ∂ConicalSquareDefinition.scaleMeasure 1 :=
      integral_congr_ae (Eventually.of_forall he)
    _ = ∫ t in Ioc a.val b.val, g t ∂FourierAN06.Testing.Reproducing.scaleMeasure :=
      setIntegral_scaleInterval g a.val b.val
    _ = L (dilate Φ a.property.ne' - dilate Φ b.property.ne') :=
      (reproduce_schwartz_window hpair a.property hab L).2
    _ = _ := by
      rw [map_sub, (transpose_convolve Φ v hpair.real hpair.even f a).2,
        (transpose_convolve Φ v hpair.real hpair.even f b).2]
      change f (convolutionTestCLM v (dilate Φ a.property.ne')) -
        f (convolutionTestCLM v (dilate Φ b.property.ne')) = _
      simp only [convolutionTestCLM_apply]


open AN06.Geometry (Cube cubeSet isCompact_cubeSet volume_cubeSet)
open ExpandedFA.PartIV.HardyWhitney (DyadicCube)
open Whitney (halfOpenCube closedDilate)
open TentDecomposition (energy height conicalMass piece)
open Specs.FourierAN06.Hardy.TentDecomposition (Decomposition)

private def dilatedCube (I : DyadicCube d) (L : ℝ) (hL : 0 < L) : Cube d :=
  (WithLp.toLp 2 I.center, ⟨L * I.side, mul_pos hL I.side_pos⟩)

private theorem cubeSet_dilatedCube (I : DyadicCube d) (L : ℝ) (hL : 0 < L) :
    cubeSet (dilatedCube I L hL) = closedDilate I L := by
  ext x
  change (∀ i, |x i - I.center i| ≤ (L * I.side) / 2) ↔
    dist (WithLp.ofLp x) I.center ≤ (L * I.side) / 2
  rw [dist_pi_le_iff (by positivity [I.side_pos] : 0 ≤ (L * I.side) / 2)]
  simp only [Real.dist_eq]

private theorem volume_half_open (I : DyadicCube d) :
    volume (halfOpenCube I) = ENNReal.ofReal I.side ^ d := by
  unfold halfOpenCube
  rw [AN06.Geometry.volume_dyadicBox]
  change (ENNReal.ofReal (1 * I.side)) ^ d = _
  rw [one_mul]

private theorem volume_dilated_cube (I : DyadicCube d) (L : ℝ) (hL : 0 < L) :
    volume (cubeSet (dilatedCube I L hL)) = ENNReal.ofReal L ^ d * volume (halfOpenCube I) := by
  rw [volume_cubeSet, volume_half_open]
  change (ENNReal.ofReal (L * I.side)) ^ d = _
  rw [ENNReal.ofReal_mul hL.le, mul_pow]

private theorem indic_eLpNorm_eq_energy {F : UpperHalfSpace d → ℂ} (hF : Measurable F)
    {P : Set (UpperHalfSpace d)} (hP : MeasurableSet P) :
    eLpNorm (P.indicator F) 2 (synthesisMeasure d) = energy F P ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    (hF.indicator hP).aestronglyMeasurable, ENNReal.toReal_ofNat]
  congr 1
  change (∫⁻ z, ‖P.indicator F z‖ₑ ^ (2 : ℝ) ∂synthesisMeasure d) =
    ∫⁻ z in P, ‖F z‖ₑ ^ (2 : ℕ) ∂synthesisMeasure d
  rw [← lintegral_indicator hP]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ P
  · simp [hz, ENNReal.rpow_ofNat]
  · simp [hz]

private theorem pow_half_mul_sq {A H W : ℝ≥0∞} :
    (A * H ^ (2 : ℕ) * W) ^ (1 / 2 : ℝ) = A ^ (1 / 2 : ℝ) * H * W ^ (1 / 2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

private theorem synthesize_atom {F : UpperHalfSpace d → ℂ} (hF : Measurable F)
    {ψ : Schwartz d} (hψ : IsNormalizedKernel ψ)
    {m : ℕ} (hm : FourierAN06.Testing.Reproducing.HasVanishingMoments ψ m)
    {S : Lp ℂ 2 (synthesisMeasure d) →L[ℂ] L2 d} (hS : Synthesizes ψ S) (hnorm : ‖S‖ ≤ 1)
    {p : ℝ} (hp : 0 < p) (I : Cube d) {P : Set (UpperHalfSpace d)} (hP : MeasurableSet P)
    (hPI : ∀ z ∈ P, Metric.ball z.1 z.2.val ⊆ cubeSet I)
    {M : ℝ≥0∞} (hM : 0 < M) (hMt : M < ⊤)
    (hE : energy F P ^ (1 / 2 : ℝ) ≤ M * (volume (cubeSet I)) ^ (1 / 2 : ℝ)) :
    ∃ a : Euclidean d → ℂ,
      IsAtom p 2 m I a ∧
      ∀ v : Schwartz d,
        IntegrableOn (fun z => F z * analysisValue ψ (v.toLp 2 volume) z)
          P (synthesisMeasure d) ∧
        ((M * (volume (cubeSet I)) ^ p⁻¹).toReal : ℂ) * (∫ x, v x * a x ∂volume) =
          ∫ z in P, F z * analysisValue ψ (v.toLp 2 volume) z ∂synthesisMeasure d := by
  let W := volume (cubeSet I)
  have hW : 0 < W := by
    simp only [W, volume_cubeSet]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr I.2.property).ne')
  have hWt : W < ⊤ := (isCompact_cubeSet I).measure_lt_top
  let e := M * W ^ p⁻¹
  let c : ℂ := e.toReal
  have he : 0 < e := pos_iff_ne_zero.mpr (mul_ne_zero hM.ne' (ENNReal.rpow_pos hW hWt.ne).ne')
  have het : e < ⊤ :=
    ENNReal.mul_lt_top hMt (ENNReal.rpow_lt_top_of_nonneg (by positivity) hWt.ne)
  have hc : ‖c‖ₑ = e := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal het.ne]
  have hc0 : c ≠ 0 := by
    intro h
    exact he.ne' (by simpa only [h, enorm_zero] using hc.symm)
  have hmem : MemLp (P.indicator F) 2 (synthesisMeasure d) := by
    rw [memLp_iff, indic_eLpNorm_eq_energy hF hP]
    exact hE.trans_lt (ENNReal.mul_lt_top hMt
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hWt.ne))
  let G := hmem.toLp (P.indicator F)
  let u := S G
  have hG : ∀ᵐ z ∂synthesisMeasure d, z ∉ P → G z = 0 :=
    hmem.coeFn_toLp.mono fun z hz hn => hz.trans (indicator_of_notMem hn _)
  have hu : eLpNorm u 2 volume ≤ M * W ^ (1 / 2 : ℝ) := by
    rw [← Lp.enorm_def]
    calc
      ‖u‖ₑ ≤ ‖G‖ₑ := enorm_le_iff_norm_le.mpr <| (S.le_opNorm G).trans
        (by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg G))
      _ = energy F P ^ (1 / 2 : ℝ) := by
        rw [Lp.enorm_toLp, indic_eLpNorm_eq_energy hF hP]
      _ ≤ _ := hE
  let a : Euclidean d → ℂ := c⁻¹ • (u : Euclidean d → ℂ)
  have hs : ∀ᵐ x ∂volume, x ∉ cubeSet I → u x = 0 :=
    synthesis_ae_support hψ.support hS hG (isCompact_cubeSet I).measurableSet hPI
  have huMom := synthesis_moments hψ hm hS hG (isCompact_cubeSet I) hPI
  refine ⟨a, ⟨Or.inl rfl, hs.mono (fun x hx hx' => by simp [a, hx hx']),
    (Lp.memLp u).const_smul c⁻¹, ?_, ?_⟩, ?_⟩
  · have htwo : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    rw [htwo]
    change eLpNorm (c⁻¹ • (u : Euclidean d → ℂ)) 2 volume ≤ W ^ (1 / 2 - p⁻¹)
    rw [eLpNorm_const_smul, enorm_inv hc0, hc]
    have heq : e * W ^ (1 / 2 - p⁻¹) = M * W ^ (1 / 2 : ℝ) := by
      change (M * W ^ p⁻¹) * W ^ (1 / 2 - p⁻¹) = _
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hW.ne' hWt.ne]
      congr 2
      ring
    rw [← heq] at hu
    exact (mul_le_mul_right hu e⁻¹).trans_eq (by
      rw [← mul_assoc, mul_comm e⁻¹ e, ENNReal.mul_inv_cancel he.ne' het.ne, one_mul])
  · intro α hα
    change (∫ x, monomial α x * (c⁻¹ * u x) ∂volume) = 0
    have hz (x : Euclidean d) : monomial α x * (c⁻¹ * u x) =
        c⁻¹ * (monomial α x * u x) := mul_left_comm _ _ _
    simp_rw [hz, integral_const_mul]
    exact mul_eq_zero.mpr (Or.inr (huMom α hα))
  · intro v
    have hco : (fun z => G z * analysisValue ψ (v.toLp 2 volume) z) =ᵐ[synthesisMeasure d]
        P.indicator (fun z => F z * analysisValue ψ (v.toLp 2 volume) z) := by
      filter_upwards [hmem.coeFn_toLp] with z hz
      rw [hz, indicator_mul_left]
    refine ⟨(integrable_indicator_iff hP).mp ((hS G _).1.congr hco), ?_⟩
    change c * (∫ x, v x * (c⁻¹ * u x) ∂volume) = _
    have hz (x : Euclidean d) : v x * (c⁻¹ * u x) = c⁻¹ * (v x * u x) :=
      mul_left_comm _ _ _
    simp_rw [hz, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    calc
      _ = ∫ x, u x * v.toLp 2 volume x ∂volume := by
        apply integral_congr_ae
        filter_upwards [v.coeFn_toLp 2 volume] with x hx
        rw [hx, mul_comm]
      _ = ∫ z, G z * analysisValue ψ (v.toLp 2 volume) z ∂synthesisMeasure d := (hS G _).2
      _ = _ := by
        rw [← integral_indicator hP]
        exact integral_congr_ae hco


private def lowerScale (n : ℕ) : Scale := ⟨((n : ℝ) + 1)⁻¹, by positivity⟩

private def upperScale (n : ℕ) : Scale := ⟨(n : ℝ) + 2, by positivity⟩

private theorem lowerScale_lt_upperScale (n : ℕ) : (lowerScale n).val < (upperScale n).val := by
  change ((n : ℝ) + 1)⁻¹ < (n : ℝ) + 2
  have h : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem upperScale_tendsto : Tendsto (fun n => (upperScale n).val) atTop atTop :=
  tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop

private theorem lowerScale_tendsto : Tendsto (fun n => (lowerScale n).val) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private def expandingWindow (d : ℕ) (n : ℕ) : Set (UpperHalfSpace d) :=
  synthesisWindow d (lowerScale n).val (upperScale n).val

private theorem eventually_mem_expandingWindow (z : UpperHalfSpace d) :
    ∀ᶠ n in atTop, z ∈ expandingWindow d n := by
  filter_upwards [lowerScale_tendsto.eventually (Iio_mem_nhds z.2.property),
    tendsto_atTop.mp upperScale_tendsto z.2.val] with n hl hu
  exact ⟨hl, hu⟩

private theorem tendsto_setIntegral_expandingWindow {g : UpperHalfSpace d → ℂ}
    {μ : Measure (UpperHalfSpace d)} {P : Set (UpperHalfSpace d)}
    (hg : IntegrableOn g P μ) :
    Tendsto (fun n => ∫ z in P ∩ expandingWindow d n, g z ∂μ) atTop
      (𝓝 (∫ z in P, g z ∂μ)) := by
  have hW (n : ℕ) : MeasurableSet (expandingWindow d n) := synthesisWindow_measurable _ _ _
  have hlim := tendsto_integral_of_dominated_convergence
    (μ := μ.restrict P) (F := fun n => (expandingWindow d n).indicator g) (f := g)
    (fun z => ‖g z‖) (fun n => hg.aestronglyMeasurable.indicator (hW n)) hg.norm
    (fun n => Eventually.of_forall fun z => norm_indicator_le_norm_self g z)
    (Eventually.of_forall fun z => tendsto_const_nhds.congr' ((eventually_mem_expandingWindow z).mono
      fun n hn => (indicator_of_mem hn _).symm))
  convert hlim using 2
  rw [integral_indicator (hW _), Measure.restrict_restrict (hW _), inter_comm]

private theorem tendsto_reproduce_test_window {ψ Φ : Schwartz d}
    (hpair : IsReproducingPair ψ Φ) (hd : 0 < d)
    (f : Tempered d) (hLow : LowFrequencyVanishes Φ f) (v : Schwartz d) :
    Tendsto (fun n => ∫ z in expandingWindow d n,
      Q ψ f z.2 z.1 * analysisValue ψ (v.toLp 2 volume) z ∂synthesisMeasure d)
      atTop (𝓝 (f v)) := by
  have hsmall := (tempered_regularization hd Φ f).2 v
  rw [hpair.mass_one, one_mul] at hsmall
  have hlarge := (hLow v).comp (tendsto_comap_iff.mpr upperScale_tendsto)
  have hlim := hsmall.sub hlarge
  rw [sub_zero] at hlim
  exact hlim.congr fun n => (reproduce_test_window hpair f v _ _ (lowerScale_lt_upperScale n)).symm

open private sum_rpow_le from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.AtomicSynthesis

private theorem summable_norm_coefficients {ι : Type} {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    {c : ι → ℂ} (hc : (∑' i, ‖c i‖ₑ ^ p) < ⊤) : Summable (fun i => ‖c i‖) := by
  have hsum : (∑' i, ‖c i‖ₑ) ^ p ≤ ∑' i, ‖c i‖ₑ ^ p := by
    have hlim : Tendsto (fun s : Finset ι => ∑ i ∈ s, ‖c i‖ₑ) atTop
        (𝓝 (∑' i, ‖c i‖ₑ)) := ENNReal.summable.hasSum
    apply le_of_tendsto' (hlim.ennrpow_const p)
    intro s
    exact (sum_rpow_le hp hp₁ s _).trans (ENNReal.sum_le_tsum _)
  have hn := (ENNReal.rpow_lt_top_iff_of_pos hp).mp (hsum.trans_lt hc)
  simpa only [enorm_eq_nnnorm, ENNReal.tsum_coe_ne_top_iff_summable_coe, coe_nnnorm] using hn.ne

private theorem indexed_expansion_to_sequence {ι : Type} [Countable ι]
    {p : ℝ} {m : ℕ} (hp : 0 < p) (c : ι → ℂ) (a : ι → Euclidean d → ℂ) (f : Tempered d)
    (ha : ∀ i, ∃ I : Cube d, IsAtom p 2 m I (a i))
    (hc : (∑' i, ‖c i‖ₑ ^ p) < ⊤)
    (hs : ∀ v : Schwartz d, HasSum (fun i => c i * (∫ x, v x * a i x ∂volume)) (f v)) :
    ∃ (c' : ℕ → ℂ) (a' : ℕ → Euclidean d → ℂ),
      IsAtomicExpansion p 2 m c' a' f ∧ coefficientPSum p c' = ∑' i, ‖c i‖ₑ ^ p := by
  classical
  obtain ⟨j, hj⟩ := exists_injective_nat ι
  let c' : ℕ → ℂ := Function.extend j c (fun _ => 0)
  let a' : ℕ → Euclidean d → ℂ := Function.extend j a (fun _ _ => 0)
  have hzero (n : ℕ) (hn : n ∉ range j) : c' n = 0 ∧ a' n = 0 :=
    ⟨Function.extend_apply' c (fun _ => 0) n hn,
      Function.extend_apply' a (fun _ _ => 0) n hn⟩
  have hcj (i : ι) : c' (j i) = c i := hj.extend_apply c (fun _ => 0) i
  have haj (i : ι) : a' (j i) = a i := hj.extend_apply a (fun _ _ => 0) i
  have extend_sum {X : Type} [AddCommMonoid X] [TopologicalSpace X]
      {g : ℕ → X} {x : X} (h : HasSum (g ∘ j) x)
      (hg : ∀ n ∉ range j, g n = 0) : HasSum g x := by
    apply (hasSum_subtype_iff_of_support_subset (s := range j) (fun n hn => by
      by_contra hjn
      exact hn (hg n hjn))).mp
    exact (Equiv.ofInjective j hj).hasSum_iff.mp h
  have hpack : coefficientPSum p c' = ∑' i, ‖c i‖ₑ ^ p := by
    change (∑' n : ℕ, ‖c' n‖ₑ ^ p) = _
    apply HasSum.tsum_eq
    apply extend_sum (g := fun n => ‖c' n‖ₑ ^ p)
    · have he : (fun n : ℕ => ‖c' n‖ₑ ^ p) ∘ j = fun i => ‖c i‖ₑ ^ p :=
        funext fun i => congrArg (fun z : ℂ => ‖z‖ₑ ^ p) (hcj i)
      rw [he]
      exact ENNReal.summable.hasSum
    · intro n hn
      simp [(hzero n hn).1, ENNReal.zero_rpow_of_pos hp]
  refine ⟨c', a', ⟨?_, hpack.trans_lt hc, ?_⟩, hpack⟩
  · intro n
    by_cases hn : n ∈ range j
    · obtain ⟨i, rfl⟩ := hn
      rw [haj]
      exact ha i
    · rw [(hzero n hn).2]
      refine ⟨(0, ⟨1, one_pos⟩), Or.inl rfl, Eventually.of_forall fun _ _ => rfl,
        MemLp.zero, ?_, ?_⟩
      · rw [eLpNorm_zero]
        exact bot_le
      · intro α _
        simp
  · intro v
    apply HasSum.tendsto_sum_nat
    apply extend_sum (g := fun n => c' n * (∫ x, v x * a' n x ∂volume))
    · have he : (fun n => c' n * (∫ x, v x * a' n x ∂volume)) ∘ j =
          fun i => c i * (∫ x, v x * a i x ∂volume) := by
        funext i
        change c' (j i) * (∫ x, v x * a' (j i) x ∂volume) = _
        rw [hcj, haj]
      rw [he]
      exact hs v
    · intro n hn
      simp [(hzero n hn).1]


private theorem height_pos_lt_top (k : ℤ) : 0 < height k ∧ height k < ⊤ :=
  ⟨ENNReal.ofReal_pos.mpr (zpow_pos (by norm_num) _), ENNReal.ofReal_lt_top⟩

private theorem enCoeff {p : ℝ} (hp : 0 < p) {M W : ℝ≥0∞} (hM : M < ⊤) (hW : W < ⊤) :
    ‖((M * W ^ p⁻¹).toReal : ℂ)‖ₑ ^ p = M ^ p * W := by
  have hfinite : M * W ^ p⁻¹ < ⊤ :=
    ENNReal.mul_lt_top hM (ENNReal.rpow_lt_top_of_nonneg (by positivity) hW.ne)
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hfinite.ne, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_inv_rpow hp.ne']

theorem atomic_expansion_from_square_function : AtomicExpansionFromSquareFunction := by
  classical
  intro d hd p hp hp₁ ψ Φ hpair hm
  obtain ⟨L, A, hL, hA, hAt, hDecomp⟩ := TentDecomposition.exists_decomposition d hd
  obtain ⟨B, hB, hBt, hdec⟩ := hDecomp p hp hp₁
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let D := ENNReal.ofReal L ^ d
  have hD : 1 ≤ D := by
    change 1 ≤ ENNReal.ofReal L ^ d
    exact one_le_pow₀ (by simpa using ENNReal.ofReal_le_ofReal hL)
  have hDt : D < ⊤ := ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  let C := A ^ (p / 2) * D * B
  have hC : 0 < C :=
    pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (ENNReal.rpow_pos hA hAt.ne).ne'
      (zero_lt_one.trans_le hD).ne') hB.ne')
  have hCt : C < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hAt.ne) hDt) hBt
  refine ⟨C, hC, hCt, ?_⟩
  intro f hf hLow
  let F : UpperHalfSpace d → ℂ := fun z => Q ψ f z.2 z.1
  have hF : Continuous F := continuous_tempered_analysis ψ hpair.normalized.support f
  have hf' : conicalMass p F < ⊤ := hf
  obtain ⟨cubes, hW⟩ := hdec F hF hf'
  obtain ⟨S, hS₁, hS⟩ := exists_l2_synthesis hd ψ hpair.normalized
  obtain ⟨J, _, hJ⟩ := AtomicSynthesis.atomPairingBound hd hp hp₁
  let ι := Σ k, cubes k
  have : ∀ k : ℤ, Countable (cubes k) := fun k => (hW.countable k).to_subtype
  have : Countable ι := inferInstanceAs (Countable (Σ k, cubes k))
  let I (i : ι) := dilatedCube i.2.val L hL0
  let P (i : ι) := piece F i.1 i.2.val
  let M (i : ι) := A ^ (1 / 2 : ℝ) * height i.1
  let c (i : ι) : ℂ := (M i * (volume (cubeSet (I i))) ^ p⁻¹).toReal
  have hM (i : ι) : 0 < M i :=
    pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.rpow_pos hA hAt.ne).ne'
      (height_pos_lt_top i.1).1.ne')
  have hMt (i : ι) : M i < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hAt.ne)
      (height_pos_lt_top i.1).2
  have hpack : (∑' i : ι, ‖c i‖ₑ ^ p) ≤ C * conicalMass p F := by
    have hcoef (i : ι) : ‖c i‖ₑ ^ p =
        (A ^ (p / 2) * D) * (height i.1 ^ p * volume (halfOpenCube i.2.val)) := by
      change ‖(((M i) * volume (cubeSet (I i)) ^ p⁻¹).toReal : ℂ)‖ₑ ^ p = _
      rw [enCoeff hp (hMt i) (isCompact_cubeSet (I i)).measure_lt_top]
      change (A ^ (1 / 2 : ℝ) * height i.1) ^ p * volume (cubeSet (dilatedCube i.2.val L hL0)) = _
      rw [volume_dilated_cube, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul]
      rw [show (1 / 2 : ℝ) * p = p / 2 by ring]
      exact mul_mul_mul_comm _ _ _ _
    simp_rw [hcoef, ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_sigma']
    exact (mul_le_mul_right hW.coefficient_bound (A ^ (p / 2) * D)).trans_eq
      (by simp only [C, mul_assoc])
  have hpackt : (∑' i : ι, ‖c i‖ₑ ^ p) < ⊤ :=
    hpack.trans_lt (ENNReal.mul_lt_top hCt hf')
  have hexists (W : Set (UpperHalfSpace d)) (hWm : MeasurableSet W) (i : ι) :
      ∃ a : Euclidean d → ℂ,
        IsAtom p 2 (cancellationOrder d p) (I i) a ∧
        ∀ v : Schwartz d,
          IntegrableOn (fun z => F z * analysisValue ψ (v.toLp 2 volume) z)
            (P i ∩ W) (synthesisMeasure d) ∧
          c i * (∫ x, v x * a x ∂volume) =
            ∫ z in P i ∩ W, F z * analysisValue ψ (v.toLp 2 volume) z ∂synthesisMeasure d := by
    have hFoot (z : UpperHalfSpace d) (hz : z ∈ P i ∩ W) :
        Metric.ball z.1 z.2.val ⊆ cubeSet (I i) := by
      change _ ⊆ cubeSet (dilatedCube i.2.val L hL0)
      rw [cubeSet_dilatedCube]
      exact hW.footprint i.1 i.2 z hz.1
    apply synthesize_atom hF.measurable hpair.normalized hm hS hS₁ hp (I i)
      ((hW.measurable_pieces i).inter hWm) hFoot (hM i) (hMt i)
    have hE : energy F (P i ∩ W) ≤ A * height i.1 ^ (2 : ℕ) * volume (halfOpenCube i.2.val) :=
      (lintegral_mono_set inter_subset_left).trans (hW.energy_bound i.1 i.2)
    have hvol : volume (halfOpenCube i.2.val) ≤ volume (cubeSet (I i)) := by
      change _ ≤ volume (cubeSet (dilatedCube i.2.val L hL0))
      rw [volume_dilated_cube]
      conv_lhs => rw [← one_mul (volume (halfOpenCube i.2.val))]
      exact mul_le_mul_left hD _
    calc
      _ ≤ (A * height i.1 ^ (2 : ℕ) * volume (halfOpenCube i.2.val)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hE (by norm_num)
      _ = M i * volume (halfOpenCube i.2.val) ^ (1 / 2 : ℝ) := pow_half_mul_sq
      _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow hvol (by norm_num)) _
  choose a ha ha_pair using hexists univ MeasurableSet.univ
  choose aW haW haW_pair using fun n =>
    hexists (expandingWindow d n) (synthesisWindow_measurable _ _ _)
  have hseries (v : Schwartz d) :
      HasSum (fun i => c i * (∫ x, v x * a i x ∂volume)) (f v) := by
    let g : UpperHalfSpace d → ℂ := fun z => F z * analysisValue ψ (v.toLp 2 volume) z
    let q (i : ι) := c i * (∫ x, v x * a i x ∂volume)
    let qW (n : ℕ) (i : ι) := c i * (∫ x, v x * aW n i x ∂volume)
    have hq (i : ι) : q i = ∫ z in P i, g z ∂synthesisMeasure d := by
      simpa only [inter_univ] using (ha_pair i v).2
    have hqW (n : ℕ) (i : ι) :
        qW n i = ∫ z in P i ∩ expandingWindow d n, g z ∂synthesisMeasure d :=
      (haW_pair n i v).2
    have hqLim (i : ι) : Tendsto (fun n => qW n i) atTop (𝓝 (q i)) := by
      simp_rw [hqW, hq i]
      exact tendsto_setIntegral_expandingWindow (g := g) (P := P i) (by
        simpa only [inter_univ] using (ha_pair i v).1)
    have hdom : Summable (fun i : ι => ‖c i‖ * J v) :=
      (summable_norm_coefficients hp hp₁ hpackt).mul_right _
    have hqBound (i : ι) : ‖q i‖ ≤ ‖c i‖ * J v := by
      change ‖c i * (∫ x, v x * a i x ∂volume)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hJ (ha i) v) (norm_nonneg _)
    have hqWBound (n : ℕ) (i : ι) : ‖qW n i‖ ≤ ‖c i‖ * J v := by
      change ‖c i * (∫ x, v x * aW n i x ∂volume)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hJ (haW n i) v) (norm_nonneg _)
    have hlim := tendsto_tsum_of_dominated_convergence hdom hqLim
      (Eventually.of_forall hqWBound)
    have he (n : ℕ) : (∑' i, qW n i) = ∫ z in expandingWindow d n, g z ∂synthesisMeasure d := by
      let W := expandingWindow d n
      let R (i : ι) := P i ∩ W
      have hWm : MeasurableSet W := synthesisWindow_measurable _ _ _
      have hR (i : ι) : MeasurableSet (R i) := (hW.measurable_pieces i).inter hWm
      have hsub : (⋃ i, R i) ⊆ W := iUnion_subset (fun _ => inter_subset_right)
      have hi := integrableOn_analysis_pairing_window ψ hpair.normalized.support f v
        (lowerScale n).property (lowerScale_lt_upperScale n)
      have hseriesW := hasSum_integral_iUnion (s := R) hR
        (fun i j hij => (hW.disjoint_pieces hij).mono inter_subset_left inter_subset_left)
        (hi.mono_set hsub)
      simp_rw [hqW]
      rw [hseriesW.tsum_eq]
      rw [← integral_indicator (MeasurableSet.iUnion hR), ← integral_indicator hWm]
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ ⋃ i, R i
      · rw [indicator_of_mem hz, indicator_of_mem (hsub hz)]
      · rw [indicator_of_notMem hz]
        by_cases hzw : z ∈ W
        · rw [indicator_of_mem hzw]
          have hz0 : F z = 0 := by
            by_contra hn
            obtain ⟨k, I', hI'⟩ := hW.cover_nonzero z hn
            exact hz (mem_iUnion.mpr ⟨⟨k, I'⟩, hI', hzw⟩)
          change 0 = F z * _
          rw [hz0, zero_mul]
        · rw [indicator_of_notMem hzw]
    have htsum : (∑' i, q i) = f v :=
      tendsto_nhds_unique (hlim.congr he) (tendsto_reproduce_test_window hpair hd f hLow v)
    exact htsum ▸ (hdom.of_norm_bounded hqBound).hasSum
  obtain ⟨c', a', hExpansion, hSum⟩ := indexed_expansion_to_sequence hp c a f
    (fun i => ⟨I i, ha i⟩) hpackt hseries
  exact ⟨c', a', hExpansion, hSum.trans_le hpack⟩

end FourierAN06.Hardy.ConicalSynthesis
