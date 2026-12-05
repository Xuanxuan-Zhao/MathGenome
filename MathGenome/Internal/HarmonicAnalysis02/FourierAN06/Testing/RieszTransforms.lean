import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.RieszTransforms
import MathGenome.Internal.FourierSobolev.P102.U3.RieszTransforms
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.HomogeneousPrincipalValue

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal ContDiff FourierTransform

namespace FourierAN06.Testing.RieszTransforms

open Specs.FourierAN06.Testing.RieszTransforms
open Specs.AN06.SingularIntegrals (SmoothL2Action HomogeneousKernel)
open Specs.AN06.SingularIntegrals.HilbertOperator (lineIsometry hilbertKernel)
open P102.Specs.U3 (Euclidean)
open P102.Specs.U3.Riesz (F2 IsMultiplier kernelValue symbolValue truncation)
open P102.U2.CZWeak (Operator Extension Compatible WeakBound)
open P102.U2.CZLpData (Exponent StrongOperator)
open P102.Specs.U3.RieszTransforms (Convergence)

abbrev rieszL2 : rieszL2Type := @P102.U3.Riesz.rieszL2

private theorem canonical_result {d : ℕ} (hd : 1 ≤ d) {j : Fin d}
    (h : P102.Specs.U3.RieszTransforms.Result d j) : Result j (rieszL2 j) := by
  obtain ⟨T, S, R, C₁, C, hmul, hnorm, hcompat, hweak, huniq, hbound, hagree,
    hpair, hend, hconv, hmuluniq⟩ := h
  have heq := P102.U3.Riesz.multiplier_unique d hd j 0 0 T (rieszL2 j)
    (hmul 0) (P102.U3.RieszTransforms.canonical_multiplier hd j 0)
  subst T
  exact ⟨hmul, hnorm, hmuluniq, S, R, C₁, C, hcompat, hweak, huniq,
    hbound, hagree, hpair, hend, hconv⟩

theorem full_theorem : fullTheorem := by
  intro d hd j
  exact canonical_result hd (P102.U3.RieszTransforms.full_theorem d hd j)

theorem radial_truncation_eq : radialTruncationEq := by
  intro d j ε f x
  exact P102.U3.RieszTransforms.truncation_eq j ε f x

private theorem homogeneous_kernel {d : ℕ} (hd : 1 ≤ d) (j : Fin d) :
    HomogeneousKernel (complexKernel j) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((P102.U3.Riesz.kernel_smooth d hd j).of_le (by simp))
  · intro r hr z _
    simpa [complexKernel, zpow_neg, zpow_natCast, RCLike.real_smul_eq_coe_mul] using
      congrArg (fun t : ℝ => (t : ℂ)) (P102.U3.Riesz.kernel_homogeneous d hd j r hr z)
  · change (∫ θ : Metric.sphere (0 : Euclidean d) 1,
      (kernelValue d j θ.val : ℂ) ∂(volume : Measure (Euclidean d)).toSphere) = 0
    rw [integral_complex_ofReal, (P102.U3.Riesz.kernel_sphere_mean d hd j).2]
    rfl

theorem kernel_representation : kernelRepresentation := by
  intro d hd j
  have hk := homogeneous_kernel hd j
  have hT : SmoothL2Action (rieszL2 j) (complexKernel j) :=
    P102.U3.RieszTransforms.smoothL2Action hd j 0 (rieszL2 j)
      (P102.U3.RieszTransforms.canonical_multiplier hd j 0)
  obtain ⟨hcz, hstd, habs⟩ :=
    AN06.SingularIntegrals.homogeneous_kernel_representation hd (complexKernel j)
      (rieszL2 j) hk hT
  refine ⟨hk, hT, hcz, hstd, ?_⟩
  intro f hf S hS hsupp
  have hmp (x : Euclidean d) := (volume : Measure (Euclidean d)).measurePreserving_sub_left x
  have hme (x : Euclidean d) := (MeasurableEquiv.subLeft x).measurableEmbedding
  refine ⟨?_, ?_⟩
  · intro x hx
    have hi := ((hmp x).integrable_comp_emb (hme x)).2 (habs f hf S hS hsupp x hx)
    simpa [Function.comp_def] using hi
  · obtain ⟨A, hA⟩ := hstd
    filter_upwards [hA.offSupport f hf S hS hsupp] with x hx hxS
    have he := (hmp x).integral_comp (hme x) (fun y => complexKernel j (x - y) * f y)
    refine (hx hxS).trans ?_
    simpa [Specs.AN06.SingularIntegrals.convolutionKernel] using he.symm

private theorem line_eq (x : ℝ) : lineIsometry x = P102.Specs.U3.Riesz.line x := by
  ext j
  exact OrthonormalBasis.singleton_repr x j

private theorem line_kernel
    (h : P102.Specs.U3.Riesz.oneDimensionalStatement) (x : ℝ) :
    complexKernel (0 : Fin 1) (lineIsometry x) = hilbertKernel x := by
  rw [line_eq]
  simp [complexKernel, h.2.1 x, hilbertKernel, one_div]

private theorem line_symbol
    (h : P102.Specs.U3.Riesz.oneDimensionalStatement) (ξ : ℝ) :
    symbolValue 1 0 (lineIsometry ξ) = -Complex.I * (Real.sign ξ : ℂ) := by
  rw [line_eq]
  exact h.2.2 ξ

private theorem preimage_line_cut (ε : ℝ) :
    lineIsometry ⁻¹' {z : Euclidean 1 | ε < ‖z‖} = {t : ℝ | ε < |t|} := by
  ext t
  change (ε < ‖lineIsometry t‖) ↔ ε < |t|
  rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs]

private theorem line_integrand
    (h : P102.Specs.U3.Riesz.oneDimensionalStatement) (f : ℝ → ℂ) (x t : ℝ) :
    complexKernel (0 : Fin 1) (lineIsometry t) *
        (f ∘ lineIsometry.symm) (lineIsometry x - lineIsometry t) =
      hilbertKernel t * f (x - t) := by
  rw [line_kernel h, ← map_sub]
  simp

theorem line_truncation_eq : lineTruncationEq := by
  intro ε f x
  have he := lineIsometry.measurePreserving.setIntegral_preimage_emb
    lineIsometry.toHomeomorph.measurableEmbedding
    (fun z => complexKernel (0 : Fin 1) z * (f ∘ lineIsometry.symm) (lineIsometry x - z))
    {z | ε < ‖z‖}
  rw [preimage_line_cut] at he
  change _ = lineTruncation ε f x
  exact he.symm.trans (integral_congr_ae (.of_forall
    (line_integrand P102.U3.RieszTransforms.hilbert_theorem.1 f x)))

private abbrev EuclideanLp (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (Euclidean 1))

private def liftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : LineLp p →L[ℂ] EuclideanLp p :=
  (Lp.compMeasurePreservingₗᵢ ℂ lineIsometry.symm
    lineIsometry.symm.measurePreserving).toContinuousLinearMap

private def restrictLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : EuclideanLp p →L[ℂ] LineLp p :=
  (Lp.compMeasurePreservingₗᵢ ℂ lineIsometry
    lineIsometry.measurePreserving).toContinuousLinearMap

private theorem restrictLp_coe {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : EuclideanLp p) :
    (restrictLp p f : ℝ → ℂ) =ᵐ[volume] f ∘ lineIsometry :=
  Lp.coeFn_compMeasurePreserving f lineIsometry.measurePreserving

private theorem liftLp_toLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → ℂ}
    (hf : MemLp f p volume) :
    liftLp p (hf.toLp f) =
      (hf.comp_measurePreserving lineIsometry.symm.measurePreserving).toLp
        (f ∘ lineIsometry.symm) := rfl

private theorem restrictLp_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : EuclideanLp p) :
    ‖restrictLp p f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f lineIsometry.measurePreserving

private theorem liftLp_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : LineLp p) :
    ‖liftLp p f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f lineIsometry.symm.measurePreserving

private def restrictClasses :
    (Euclidean 1 →ₘ[(volume : Measure (Euclidean 1))] ℂ) →ₗ[ℂ]
      (ℝ →ₘ[(volume : Measure ℝ)] ℂ) where
  toFun f := f.compMeasurePreserving lineIsometry lineIsometry.measurePreserving
  map_add' f g := by
    rcases f with ⟨f⟩
    rcases g with ⟨g⟩
    rfl
  map_smul' a f := by
    rcases f with ⟨f⟩
    rfl

private theorem restrictClasses_coe (f : Euclidean 1 →ₘ[(volume : Measure (Euclidean 1))] ℂ) :
    (restrictClasses f : ℝ → ℂ) =ᵐ[volume] f ∘ lineIsometry :=
  AEEqFun.coeFn_compMeasurePreserving f lineIsometry.measurePreserving

private theorem restrictLp_ae_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {f : EuclideanLp p} {g : EuclideanLp q}
    (h : (f : Euclidean 1 → ℂ) =ᵐ[volume] (g : Euclidean 1 → ℂ)) :
    (restrictLp p f : ℝ → ℂ) =ᵐ[volume] (restrictLp q g : ℝ → ℂ) := by
  filter_upwards [restrictLp_coe f, restrictLp_coe g,
    lineIsometry.measurePreserving.quasiMeasurePreserving.ae h] with x hx hy hxy
  simpa only [hx, hy, Function.comp_apply] using hxy

private theorem restrict_fourier (f : EuclideanLp 2) :
    Lp.fourierTransformₗᵢ ℝ ℂ (restrictLp 2 f) = restrictLp 2 (F2 1 f) := by
  let property := fun f : EuclideanLp 2 =>
    Lp.fourierTransformₗᵢ ℝ ℂ (restrictLp 2 f) = restrictLp 2 (F2 1 f)
  apply DenseRange.induction_on (p := property)
    (SchwartzMap.denseRange_toLpCLM (E := Euclidean 1) (F := ℂ)
      (μ := volume) (p := 2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (restrictLp 2).continuous)
      ((restrictLp 2).continuous.comp (F2 1).continuous)
  · intro φ
    let C := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (F := ℂ) lineIsometry.toContinuousLinearEquiv
    have hLp (ψ : SchwartzMap (Euclidean 1) ℂ) :
        restrictLp 2 (ψ.toLp 2) = (C ψ).toLp 2 := rfl
    change 𝓕 (restrictLp 2 (φ.toLp 2)) = restrictLp 2 (𝓕 (φ.toLp 2))
    rw [hLp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, hLp]
    congr 1
    ext x
    simp only [SchwartzMap.fourier_coe, C, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply]
    exact Real.fourier_comp_linearIsometry lineIsometry φ x

private theorem restrict_lift (f : LineLp 2) : restrictLp 2 (liftLp 2 f) = f := by
  apply Lp.ext
  filter_upwards [restrictLp_coe (liftLp 2 f),
    lineIsometry.measurePreserving.quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving f lineIsometry.symm.measurePreserving)] with x h₁ h₂
  simpa [Function.comp_def] using h₁.trans h₂

private theorem line_multiplier
    (hone : P102.Specs.U3.Riesz.oneDimensionalStatement)
    (hmul : IsMultiplier (0 : Fin 1) 0 (rieszL2 0)) (f : LineLp 2) :
    (Lp.fourierTransformₗᵢ ℝ ℂ (restrictLp 2 (rieszL2 0 (liftLp 2 f))) : ℝ → ℂ)
      =ᵐ[volume] fun ξ =>
        (-Complex.I * (Real.sign ξ : ℂ)) * Lp.fourierTransformₗᵢ ℝ ℂ f ξ := by
  rw [restrict_fourier, ← restrict_lift f, restrict_fourier, restrict_lift]
  let g := liftLp 2 f
  have hsym := P102.U3.Riesz.symbol_origin_ae (0 : Fin 1) 0
  filter_upwards [restrictLp_coe (F2 1 (rieszL2 0 g)), restrictLp_coe (F2 1 g),
    lineIsometry.measurePreserving.quasiMeasurePreserving.ae (hmul g),
    lineIsometry.measurePreserving.quasiMeasurePreserving.ae hsym] with ξ h₁ h₂ h₃ h₄
  change _ = _ * (restrictLp 2 (F2 1 g) : ℝ → ℂ) ξ
  rw [h₁, h₂]
  change F2 1 (rieszL2 0 g) (lineIsometry ξ) =
    _ * F2 1 g (lineIsometry ξ)
  rw [h₃, h₄]
  simp only [P102.U3.Riesz.symbol, line_symbol hone]

private theorem line_convergence
    (hone : P102.Specs.U3.Riesz.oneDimensionalStatement)
    (p : Exponent) (R : StrongOperator 1 p)
    (hR : Convergence (0 : Fin 1) p R) :
    LineConvergence p (restrictLp p.val ∘L R ∘L liftLp p.val) := by
  intro f hf
  let g := f ∘ lineIsometry.symm
  have hg : MemLp g p.val volume := hf.comp_measurePreserving lineIsometry.symm.measurePreserving
  obtain ⟨habs, hmem, hae, hnorm⟩ := hR g hg
  let v := R (hg.toLp g)
  have hv := restrictLp_coe v
  have hcut (ε : ℝ) : lineTruncation ε f = truncation (0 : Fin 1) ε g ∘ lineIsometry :=
    funext fun x => (line_truncation_eq ε f x).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε hε x
    have hi := (lineIsometry.measurePreserving.integrableOn_comp_preimage
      lineIsometry.toHomeomorph.measurableEmbedding
      (f := fun z => complexKernel (0 : Fin 1) z * g (lineIsometry x - z))
      (s := {z | ε < ‖z‖})).2 (habs ε hε (lineIsometry x))
    rw [preimage_line_cut] at hi
    exact hi.congr (.of_forall (line_integrand hone f x))
  · intro ε hε
    rw [hcut]
    exact (hmem ε hε).comp_measurePreserving lineIsometry.measurePreserving
  · filter_upwards [lineIsometry.measurePreserving.quasiMeasurePreserving.ae hae, hv]
      with x hx hval
    change Tendsto (fun ε => lineTruncation ε f x) (𝓝[>] 0)
      (𝓝 (restrictLp p.val v x))
    simpa only [hcut, hval, Function.comp_apply] using hx
  · change Tendsto (fun ε => eLpNorm (fun x => lineTruncation ε f x - restrictLp p.val v x)
        p.val volume) (𝓝[>] 0) (𝓝 0)
    refine hnorm.congr' ?_
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    filter_upwards [hpos] with ε hε
    have hmeas := (hmem ε hε).aestronglyMeasurable.sub (Lp.aestronglyMeasurable v)
    calc
      _ = eLpNorm ((fun x => truncation (0 : Fin 1) ε g x - v x) ∘ lineIsometry)
          p.val volume :=
        (eLpNorm_comp_measurePreserving hmeas lineIsometry.measurePreserving).symm
      _ = _ := by
        apply eLpNorm_congr_ae
        filter_upwards [hv] with x hx
        simp only [hcut, Function.comp_apply, hx]

private def lineWeak (S : Extension 1) : LineWeak :=
  restrictClasses.comp (S.comp (liftLp 1).toLinearMap)

private theorem line_weak_bound {S : Extension 1} {C : ℝ} (hS : WeakBound S C)
    (f : LineLp 1) (t : ℝ) (ht : 0 < t) :
    volume {x : ℝ | t < ‖lineWeak S f x‖} ≤ ENNReal.ofReal (C / t) * ENNReal.ofReal ‖f‖ := by
  have he := restrictClasses_coe (S (liftLp 1 f))
  calc
    volume {x : ℝ | t < ‖lineWeak S f x‖} =
        volume (lineIsometry ⁻¹' {x | t < ‖S (liftLp 1 f) x‖}) := by
      apply measure_congr
      filter_upwards [he] with x hx
      change (t < ‖restrictClasses (S (liftLp 1 f)) x‖) =
        (t < ‖S (liftLp 1 f) (lineIsometry x)‖)
      change restrictClasses (S (liftLp 1 f)) x = S (liftLp 1 f) (lineIsometry x) at hx
      rw [hx]
    _ = volume {x | t < ‖S (liftLp 1 f) x‖} :=
      lineIsometry.measurePreserving.measure_preimage_emb
        lineIsometry.toHomeomorph.measurableEmbedding _
    _ ≤ ENNReal.ofReal (C / t) * ENNReal.ofReal ‖liftLp 1 f‖ := hS _ t ht
    _ = _ := by rw [liftLp_norm]

theorem hilbert_theorem : hilbertTheorem := by
  obtain ⟨hone, hresult⟩ := P102.U3.RieszTransforms.hilbert_theorem
  obtain ⟨hmul, _, _, S, R, C₁, C, hcompat, hweak, _, hbound, hagree, hpair, hend, hconv⟩ :=
    canonical_result (d := 1) le_rfl hresult
  let H : LineLp 2 →L[ℂ] LineLp 2 := restrictLp 2 ∘L rieszL2 0 ∘L liftLp 2
  let A (p : Exponent) : LineStrong p := restrictLp p.val ∘L R p ∘L liftLp p.val
  refine ⟨line_kernel hone, line_symbol hone, lineIsometry.measurePreserving,
    H, lineWeak S, A, C₁, C, (fun _ => rfl), line_multiplier hone (hmul 0),
    line_weak_bound hweak, ?_, ?_, ?_, ?_, ?_, fun p => line_convergence hone p (R p) (hconv p)⟩
  · intro p
    apply ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _)
    intro f
    change ‖restrictLp p.val (R p (liftLp p.val f))‖ ≤ (C p : ℝ) * ‖f‖
    rw [restrictLp_norm, ← liftLp_norm f]
    exact (R p).le_of_opNorm_le (hbound p) _
  · intro f h₁ h₂
    let g := f ∘ lineIsometry.symm
    have hg₁ := h₁.comp_measurePreserving lineIsometry.symm.measurePreserving
    have hg₂ := h₂.comp_measurePreserving lineIsometry.symm.measurePreserving
    have he := hcompat g hg₁ hg₂
    have hclass : S (hg₁.toLp g) = (rieszL2 0 (hg₂.toLp g) :
        Euclidean 1 →ₘ[(volume : Measure (Euclidean 1))] ℂ) := he
    change (restrictClasses (S (hg₁.toLp g)) : ℝ → ℂ) =ᵐ[volume]
      (restrictLp 2 (rieszL2 0 (hg₂.toLp g)) : ℝ → ℂ)
    rw [hclass]
    rfl
  · intro p f hp h₂
    change (restrictLp p.val (R p (liftLp p.val (hp.toLp f))) : ℝ → ℂ) =ᵐ[volume]
      (restrictLp 2 (rieszL2 0 (liftLp 2 (h₂.toLp f))) : ℝ → ℂ)
    rw [liftLp_toLp, liftLp_toLp]
    exact restrictLp_ae_eq (hagree p _ _ _)
  · intro p q f hp hq
    change (restrictLp p.val (R p (liftLp p.val (hp.toLp f))) : ℝ → ℂ) =ᵐ[volume]
      (restrictLp q.val (R q (liftLp q.val (hq.toLp f))) : ℝ → ℂ)
    rw [liftLp_toLp, liftLp_toLp]
    exact restrictLp_ae_eq (hpair p q _ _ _)
  · intro p f h₁ hp
    let g := f ∘ lineIsometry.symm
    have hg₁ := h₁.comp_measurePreserving lineIsometry.symm.measurePreserving
    have hgp := hp.comp_measurePreserving lineIsometry.symm.measurePreserving
    change (restrictClasses (S (hg₁.toLp g)) : ℝ → ℂ) =ᵐ[volume]
      (restrictLp p.val (R p (hgp.toLp g)) : ℝ → ℂ)
    filter_upwards [restrictClasses_coe (S (hg₁.toLp g)), restrictLp_coe (R p (hgp.toLp g)),
      lineIsometry.measurePreserving.quasiMeasurePreserving.ae (hend p g hg₁ hgp)]
      with x h₁x hpx he
    simpa only [h₁x, hpx, Function.comp_apply] using he.symm

end FourierAN06.Testing.RieszTransforms
