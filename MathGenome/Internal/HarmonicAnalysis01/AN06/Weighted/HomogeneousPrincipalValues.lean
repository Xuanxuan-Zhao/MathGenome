import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.HomogeneousPrincipalValue
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Muckenhoupt
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.HomogeneousPrincipalValues
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.SingularMaximalTruncation
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SingularMaximalTruncation
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SingularOperator
open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace AN06.Weighted

open Specs.AN06.Geometry (Point)
open Specs.AN06.SingularIntegrals
open Specs.AN06.Weighted
open P102.U2.MaximalTruncationData (Tests)
open ExpandedFA.SingularIntegrals.StandardConvolution (testL2 testL2_coe)

noncomputable section

private theorem weightMeasure_locallyFinite {d : ℕ} {w : Point d → ℝ}
    (hw : isWeightValue w) : IsLocallyFiniteMeasure (weightMeasureValue w) := by
  constructor
  intro x
  obtain ⟨s, hs, hi⟩ := hw.2.1 x
  refine ⟨s, hs, ?_⟩
  rw [weightMeasureValue, withDensity_apply']
  refine (lintegral_mono (g := fun y => ‖w y‖ₑ) fun y => ?_).trans_lt hi.2
  change ENNReal.ofReal (w y) ≤ ‖w y‖ₑ
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private theorem convolution_radialTruncation_measurable {d : ℕ} {k f : Point d → ℂ}
    (hk : Measurable k) (hf : AEMeasurable f volume) (ε : ℝ) :
    Measurable (radialTruncation (convolutionKernel k) f ε) := by
  let U : Set (Point d × Point d) := {z | ε < ‖z.1 - z.2‖}
  have hU : MeasurableSet U :=
    measurableSet_lt measurable_const (measurable_fst.sub measurable_snd).norm
  have hmeas : Measurable (U.indicator (fun z => k (z.1 - z.2) * hf.mk f z.2)) :=
    ((hk.comp (measurable_fst.sub measurable_snd)).mul
      (hf.measurable_mk.comp measurable_snd)).indicator hU
  suffices he : radialTruncation (convolutionKernel k) f ε = fun x =>
      ∫ y : Point d, U.indicator (fun z => k (z.1 - z.2) * hf.mk f z.2) (x, y) ∂volume by
    rw [he]
    exact (hmeas.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  funext x
  have hx : MeasurableSet {y : Point d | ε < ‖x - y‖} :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id).norm
  change (∫ y in {y : Point d | ε < ‖x - y‖}, k (x - y) * f y ∂volume) =
    ∫ y : Point d, U.indicator (fun z => k (z.1 - z.2) * hf.mk f z.2) (x, y) ∂volume
  rw [← integral_indicator hx]
  apply integral_congr_ae
  filter_upwards [hf.ae_eq_mk] with y hy
  by_cases hyε : ε < ‖x - y‖ <;> simp [U, hyε, hy]

private theorem radialTruncation_sub {d : ℕ} {K : Kernel d} {f g : Point d → ℂ}
    {ε : ℝ} {x : Point d}
    (hf : IntegrableOn (fun y => K x y * f y) {y | ε < ‖x - y‖} volume)
    (hg : IntegrableOn (fun y => K x y * g y) {y | ε < ‖x - y‖} volume) :
    radialTruncation K (f - g) ε x =
      radialTruncation K f ε x - radialTruncation K g ε x := by
  unfold radialTruncation
  simp only [Pi.sub_apply, mul_sub]
  exact integral_sub hf hg

private theorem radialTruncation_enorm_le {d : ℕ} (K : Kernel d) (f : Point d → ℂ)
    {ε : ℝ} (hε : 0 < ε) (x : Point d) :
    ‖radialTruncation K f ε x‖ₑ ≤ maximalTruncation K f x :=
  le_iSup₂_of_le ε hε le_rfl

private theorem radialTruncation_norm_le {d : ℕ} {K : Kernel d} {f : Point d → ℂ}
    {ε : ℝ} (hε : 0 < ε) {x : Point d} (hx : maximalTruncation K f x < ⊤) :
    ‖radialTruncation K f ε x‖ ≤ (maximalTruncation K f x).toReal := by
  simpa only [toReal_enorm] using ENNReal.toReal_mono hx.ne (radialTruncation_enorm_le K f hε x)

private theorem ae_lt_top_of_eLpNorm_lt_top {d : ℕ} {μ : Measure (Point d)}
    {q : ℝ≥0∞} (hq : q ≠ 0) (hqt : q ≠ ⊤) {g : Point d → ℝ≥0∞}
    (hg : Measurable g) (hfin : eLpNorm g q μ < ⊤) : ∀ᵐ x ∂μ, g x < ⊤ := by
  have hint := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hq hqt hfin
  simp only [enorm_eq_self] at hint
  filter_upwards [ae_lt_top (hg.pow_const q.toReal) hint.ne] with x hx
  exact (ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hq hqt)).mp hx

private theorem eLpNorm_toReal_le {d : ℕ} {μ : Measure (Point d)}
    {q : ℝ≥0∞} {g : Point d → ℝ≥0∞} (hg : Measurable g) :
    eLpNorm (fun x => (g x).toReal) q μ ≤ eLpNorm g q μ := by
  apply eLpNorm_mono_enorm_ae hg.ennreal_toReal.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
  exact ENNReal.ofReal_toReal_le

private theorem tendsto_of_uniform_approximation
    (F : ℝ → ℂ) (G : ℕ → ℝ → ℂ) (v : ℕ → ℂ) (b : ℕ → ℝ) (l : ℂ)
    (hb : Tendsto b atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 l))
    (hG : ∀ n, Tendsto (G n) (𝓝[>] 0) (𝓝 (v n)))
    (hbound : ∀ n ε, 0 < ε → ‖F ε - G n ε‖ ≤ b n) :
    Tendsto F (𝓝[>] 0) (𝓝 l) := by
  rw [Metric.tendsto_nhds]
  intro t ht
  have ht3 : 0 < t / 3 := by positivity
  have hb' := hb.eventually (gt_mem_nhds ht3)
  have hv' := Metric.tendsto_nhds.mp hv (t / 3) ht3
  obtain ⟨n, hn, hvn⟩ := (hb'.and hv').exists
  filter_upwards [Metric.tendsto_nhds.mp (hG n) (t / 3) ht3, self_mem_nhdsWithin]
    with ε hε hpos
  have hdist := dist_triangle (F ε) (G n ε) l
  have hdist' := dist_triangle (G n ε) (v n) l
  have herror := hbound n ε hpos
  rw [dist_eq_norm (F ε) (G n ε)] at hdist
  linarith

private theorem eLpNorm_tendsto_zero_of_dominated {d : ℕ} {μ : Measure (Point d)}
    {q : ℝ≥0∞} (hq : q ≠ 0) (hqt : q ≠ ⊤)
    (F : ℝ → Point d → ℂ) (b : Point d → ℝ) (hb : MemLp b q μ)
    (hF : ∀ ε, 0 < ε → AEStronglyMeasurable (F ε) μ)
    (hbound : ∀ ε, 0 < ε → ∀ᵐ x ∂μ, ‖F ε x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun ε => F ε x) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => eLpNorm (F ε) q μ) (𝓝[>] 0) (𝓝 0) := by
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq hqt
  have hl : Tendsto (fun ε => ∫⁻ x, ‖F ε x‖ₑ ^ q.toReal ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have ht := tendsto_lintegral_filter_of_dominated_convergence'
      (μ := μ) (l := 𝓝[>] (0 : ℝ))
      (F := fun ε x => ‖F ε x‖ₑ ^ q.toReal) (f := fun _ => 0)
      (fun x => ‖b x‖ₑ ^ q.toReal)
    simp only [lintegral_zero] at ht
    apply ht
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hF ε hε).enorm.pow_const _
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [hbound ε hε] with x hx
      apply ENNReal.rpow_le_rpow _ hqpos.le
      simpa only [enorm_le_iff_norm_le, Real.norm_eq_abs] using hx.trans (le_abs_self (b x))
    · exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hq hqt hb.eLpNorm_lt_top).ne
    · filter_upwards [hlim] with x hx
      simpa only [enorm_zero, ENNReal.zero_rpow_of_pos hqpos] using hx.enorm.ennrpow_const q.toReal
  have ht := hl.ennrpow_const (1 / q.toReal)
  simp only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hqpos)] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (eLpNorm_eq_lintegral_rpow_enorm_toReal hq hqt (hF ε hε)).symm

/-- The weighted maximal bound and agreement with the L² operator imply
principal-value convergence on every weighted input. -/
theorem homogeneousWeightedPrincipalValues_conditional
    (maximalBound : SingularMaximalTruncationBound)
    (radialIntegrable : SingularWeightedRadialTruncation)
    (operatorExtension : SingularOperatorExtension) :
    HomogeneousWeightedPrincipalValues := by
  intro d hd k T hk hT p w hp hw
  let q := ENNReal.ofReal p
  let μ := weightMeasureValue w
  let K := convolutionKernel k
  have hq₁ : 1 ≤ q := by simpa [q] using hp.le
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
  have hqtop : q ≠ ⊤ := ENNReal.ofReal_ne_top
  let : Fact (1 ≤ q) := ⟨hq₁⟩
  let : IsLocallyFiniteMeasure μ := weightMeasure_locallyFinite hw.2.1
  have hμ : ae μ = ae volume := IsWeight.ae_weightMeasure_eq hw.2.1
  have hkmeas : Measurable k :=
    measurable_of_continuousOn_compl_singleton 0 hk.contDiff.continuousOn
  obtain ⟨A, hK⟩ :=
    (AN06.SingularIntegrals.homogeneous_kernel_representation hd k T hk hT).2.1
  obtain ⟨C, hC⟩ := maximalBound hd T K 1 A hK p w hp hw
  obtain ⟨S, hS, _⟩ := operatorExtension hd T K 1 A hK p w hp hw
  have hmax (g : Point d → ℂ) (hg : MemLp g q μ) :
      Measurable (maximalTruncation K g) ∧
      eLpNorm (maximalTruncation K g) q μ ≤ (C : ℝ≥0∞) * eLpNorm g q μ := hC g hg
  have hfinite (g : Point d → ℂ) (hg : MemLp g q μ) :
      eLpNorm (maximalTruncation K g) q μ < ⊤ :=
    (hmax g hg).2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)
  have hcutoff (g : Point d → ℂ) (hg : MemLp g q μ) (x : Point d) (ε : ℝ) (hε : 0 < ε) :
      IntegrableOn (fun y => K x y * g y) {y | ε < ‖x - y‖} volume :=
    (radialIntegrable hd T K 1 A hK p w hp hw g hg x).1 ε hε
  refine ⟨S, hS, ?_⟩
  intro f hf
  have hfmeas : AEMeasurable f volume :=
    hf.aemeasurable.mono_ac
      (Measure.ae_le_iff_absolutelyContinuous.mp hμ.ge)
  have hmem (ε : ℝ) (hε : 0 < ε) : MemLp (radialTruncation K f ε) q μ := by
    have hm : AEStronglyMeasurable (radialTruncation K f ε) μ :=
      (convolution_radialTruncation_measurable hkmeas hfmeas ε).aestronglyMeasurable
    apply lt_of_le_of_lt _ (hfinite f hf)
    exact eLpNorm_mono_enorm hm
      (fun x => by simpa only [enorm_eq_self] using radialTruncation_enorm_le K f hε x)
  refine ⟨hmem, ?_⟩

  -- Approximate by smooth tests in the weighted norm, and take subsequences
  -- for the maximal truncations of the errors and the operator images.
  obtain ⟨v, hv, hvl⟩ := mem_closure_iff_seq_limit.mp
    (Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := μ) (p := q) hqtop (hf.toLp f))
  choose g hg hgc hgs using hv
  let φ : ℕ → Tests d := fun n =>
    { toFun := g n
      contDiff' := hgs n
      hasCompactSupport' := hgc n
      tsupport_subset' := subset_univ _ }
  have hφ (n : ℕ) : MemLp (φ n : Point d → ℂ) q μ :=
    (φ n).continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport
  have hvφ (n : ℕ) : (hφ n).toLp (φ n) = v n := by
    apply Lp.ext
    exact (hφ n).coeFn_toLp.trans (hg n).symm
  have hφlim : Tendsto (fun n => (hφ n).toLp (φ n)) atTop (𝓝 (hf.toLp f)) := by
    simpa only [hvφ] using hvl
  have hdiff : Tendsto (fun n => eLpNorm (f - (φ n : Point d → ℂ)) q μ) atTop (𝓝 0) := by
    simp_rw [eLpNorm_sub_comm f]
    exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hφ f hf).mp hφlim
  let m : ℕ → Point d → ℝ :=
    fun n x => (maximalTruncation K (f - (φ n : Point d → ℂ)) x).toReal
  have he (n : ℕ) : MemLp (f - (φ n : Point d → ℂ)) q μ := hf.sub (hφ n)
  have hm (n : ℕ) := (hmax _ (he n)).1
  have hmn : Tendsto (fun n => eLpNorm (m n) q μ) atTop (𝓝 0) := by
    have ht : Tendsto (fun n => (C : ℝ≥0∞) * eLpNorm (f - (φ n : Point d → ℂ)) q μ)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hdiff (Or.inr ENNReal.coe_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) (fun n => (eLpNorm_toReal_le (hm n)).trans (hmax _ (he n)).2)
  have hmm : TendstoInMeasure μ m atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm hq₀ (by simpa only [sub_zero] using hmn)
  obtain ⟨a, ha, hma⟩ := hmm.exists_seq_tendsto_ae
  have hSlim := (S.continuous.tendsto (hf.toLp f)).comp hφlim
  obtain ⟨b, hb, hSb⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hSlim.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  have hfiniteErr : ∀ᵐ x ∂μ, ∀ n, maximalTruncation K (f - (φ n : Point d → ℂ)) x < ⊤ :=
    ae_all_iff.mpr fun n => ae_lt_top_of_eLpNorm_lt_top hq₀ hqtop (hm n) (hfinite _ (he n))
  have hsmooth : ∀ᵐ x ∂μ, ∀ n, Tendsto (fun ε => radialTruncation K (φ n) ε x) (𝓝[>] 0)
      (𝓝 (S ((hφ n).toLp (φ n)) x)) := by
    rw [hμ]
    apply ae_all_iff.mpr
    intro n
    have hφ₂ : MemLp (φ n : Point d → ℂ) 2 volume :=
      (φ n).continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport
    have htest : hφ₂.toLp (φ n) = testL2 (φ n) :=
      Lp.ext (hφ₂.coeFn_toLp.trans (testL2_coe (φ n)).symm)
    have hagree := hS (φ n) hφ₂ (hφ n)
    rw [htest] at hagree
    filter_upwards [hagree.trans (hT (φ n))] with x hx
    rw [hx]
    exact (AN06.SingularIntegrals.homogeneous_smooth_principal_value hd k hk (φ n) x).2
  let r : Point d → ℂ := S (hf.toLp f)
  have hae : ∀ᵐ x ∂μ, Tendsto (fun ε => radialTruncation K f ε x) (𝓝[>] 0) (𝓝 (r x)) := by
    filter_upwards [hma, hSb, hfiniteErr, hsmooth] with x hmx hSx hfx hsx
    apply tendsto_of_uniform_approximation
      (fun ε => radialTruncation K f ε x)
      (fun n ε => radialTruncation K (φ (a (b n))) ε x)
      (fun n => S ((hφ (a (b n))).toLp (φ (a (b n)))) x)
      (fun n => m (a (b n)) x) (r x) (hmx.comp hb.tendsto_atTop) hSx
      (fun n => hsx (a (b n)))
    intro n ε hε
    rw [← radialTruncation_sub (hcutoff f hf x ε hε) (hcutoff _ (hφ (a (b n))) x ε hε)]
    exact radialTruncation_norm_le hε (hfx (a (b n)))
  refine ⟨?_, by rwa [← hμ]⟩

  -- The maximal truncation and the limit give a single Lᵖ majorant.
  let M : Point d → ℝ := fun x => (maximalTruncation K f x).toReal
  have hM : MemLp M q μ :=
    (eLpNorm_toReal_le (hmax f hf).1).trans_lt (hfinite f hf)
  have hMfinite := ae_lt_top_of_eLpNorm_lt_top hq₀ hqtop (hmax f hf).1 (hfinite f hf)
  have hr : MemLp r q μ := Lp.memLp _
  apply eLpNorm_tendsto_zero_of_dominated hq₀ hqtop
    (fun ε x => radialTruncation K f ε x - r x) (fun x => M x + ‖r x‖) (hM.add hr.norm)
  · intro ε hε
    exact ((hmem ε hε).sub hr).aestronglyMeasurable
  · intro ε hε
    filter_upwards [hMfinite] with x hx
    exact (norm_sub_le _ _).trans (add_le_add (radialTruncation_norm_le hε hx) le_rfl)
  · filter_upwards [hae] with x hx
    simpa only [sub_self] using hx.sub_const (r x)

end

end AN06.Weighted

theorem _root_.«AN06».«Weighted».«homogeneousWeightedPrincipalValues» : _root_.«Specs».«AN06».«Weighted».«HomogeneousWeightedPrincipalValues» :=
  @_root_.«AN06».«Weighted».«homogeneousWeightedPrincipalValues_conditional» (@_root_.«AN06».«Weighted».«singularMaximalTruncationBound») (@_root_.«AN06».«Weighted».«singularWeightedRadialTruncation») (@_root_.«AN06».«Weighted».«singularOperatorExtension»)
