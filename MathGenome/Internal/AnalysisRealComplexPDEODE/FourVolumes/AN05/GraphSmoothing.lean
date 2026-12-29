import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphSmoothing
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.TangentialCommutator
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.HalfChartDensity

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff ENNReal Convolution
namespace FourVolumes.AN05.GraphSmoothing
open Tangential
variable {d m n : ℕ} {a b ε : ℝ} {ρ : X d → ℝ} {K : Set (X d)}
  {v : Field d m} {N : Set (Fin m)}

def dualTest (ρ : X d → ℝ) (ε : ℝ) (ψ : X d → ℝ) (x : X d) :=
  ∫ z, ψ (x + ε • z) ∂law ρ

lemma dualTest_regular (h : Kernel ρ) (ε : ℝ) {ψ : X d → ℝ}
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ContDiff ℝ ∞ (dualTest ρ ε ψ) ∧ HasCompactSupport (dualTest ρ ε ψ) := by
  let := h.prob
  let T : X d → X d := fun z => -(ε • z)
  have ht : Continuous T := by unfold T; fun_prop
  let L := ContinuousLinearMap.mul ℝ ℝ
  constructor
  · have he : dualTest ρ ε ψ = ((fun _ => (1:ℝ)) ⋆[L, (law ρ).map T] ψ) := by
      funext x
      change _ = ∫ z, (1:ℝ) * ψ (x-z) ∂(law ρ).map T
      simp only [one_mul]
      rw [integral_map (f := fun z => ψ (x-z)) ht.measurable.aemeasurable
        (hs.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable]
      simp [T,dualTest,sub_neg_eq_add]
    rw [he]
    exact hc.contDiff_convolution_right L (integrable_const _).locallyIntegrable hs
  · refine exists_compact_iff_hasCompactSupport.mp
      ⟨(fun p : X d × X d => p.1 - ε • p.2) '' (tsupport ψ ×ˢ tsupport ρ),
        (hc.isCompact.prod h.2.1.isCompact).image (by fun_prop), ?_⟩
    intro x hx
    unfold dualTest law
    rw [integral_withDensity_eq_integral_toReal_smul h.1.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport ρ
    · have hn : x + ε • z ∉ tsupport ψ := fun he =>
        hx ⟨(x + ε • z,z), ⟨he,hz⟩, add_sub_cancel_right _ _⟩
      simp [image_eq_zero_of_notMem_tsupport hn]
    simp [image_eq_zero_of_notMem_tsupport hz]

lemma pair_shift (h : Kernel ρ) (ε : ℝ) {ψ : X d → ℝ}
    (hs : Continuous ψ) (hc : HasCompactSupport ψ) {f : X d → Fiber m}
    (hf : Integrable f) (i : Fin m) :
    (∫ x, ψ x • (∫ z, f (x - ε • z) ∂law ρ) i) =
    ∫ x, dualTest ρ ε ψ x • f x i := by
  let := h.prob
  let M := (volume : Measure (X d)).prod (law ρ)
  have hm : MeasurePreserving (fun p : X d × X d => p.1 - ε • p.2) M volume := by
    have hm : Measurable (fun p : X d × X d => p.1 - ε • p.2) := by fun_prop
    refine ⟨hm, Measure.ext fun s hS => ?_⟩
    rw [Measure.map_apply hm hS, Measure.prod_apply_symm (hm hS)]
    calc
      _ = ∫⁻ _ : X d, volume s ∂law ρ := by
        apply lintegral_congr
        intro z
        exact (measurePreserving_sub_right volume (ε • z)).measure_preimage hS.nullMeasurableSet
      _ = _ := by simp
  have hi := (hm.integrable_comp hf.1).mpr hf
  let P : Fiber m →L[ℝ] ℂ := ContinuousLinearMap.proj i
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hs
  have hl : Integrable (Function.uncurry fun x z => ψ x • f (x - ε • z) i) M :=
    (P.integrable_comp hi).bdd_smul C (hs.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hC p.1)
  have hr : Integrable (Function.uncurry fun x z => ψ (x + ε • z) • f x i) M :=
    (P.integrable_comp (hf.comp_fst (law ρ))).bdd_smul C
      (hs.comp (continuous_fst.add ((continuous_const (y := ε)).smul continuous_snd))).aestronglyMeasurable
      (Eventually.of_forall fun p => hC _)
  calc
    _ = ∫ x, ∫ z, ψ x • f (x - ε • z) i ∂law ρ := by
      apply integral_congr_ae
      filter_upwards [hi.prod_right_ae] with x hx
      rw [integral_smul]
      exact congrArg (ψ x • ·) (P.integral_comp_comm hx).symm
    _ = ∫ x, ∫ z, ψ (x + ε • z) • f x i ∂law ρ := by
      rw [integral_integral_swap hl, integral_integral_swap hr]
      apply integral_congr_ae
      filter_upwards with z
      simpa using integral_sub_right_eq_self (μ := volume)
        (fun x => ψ (x + ε • z) • f x i) (ε • z)
    _ = _ := by simp_rw [dualTest,integral_smul_const]

lemma slices (hK : IsCompact K) (hv : Localized a K v) :
    ∀ᵐ t ∂volume.restrict (Ioo (-a) 0), Integrable (fun x => v (x,t)) := by
  let S := K ×ˢ Icc (-a) 0
  have hs : IsCompact S := hK.prod isCompact_Icc
  have : IsLocallyFiniteMeasure (μ d a) := by unfold μ; infer_instance
  have hi : Integrable v (μ d a) := by
    apply (((hv.1.locallyIntegrable (by norm_num)).integrableOn_isCompact hs).integrable_indicator
      hs.measurableSet).congr
    filter_upwards [hv.2, ae_restrict_mem (strip_meas (d := d) (a := a))] with p hp ht
    by_cases hx : p.1 ∈ K
    · exact indicator_of_mem (show p ∈ S from ⟨hx,Ioo_subset_Icc_self ht⟩) _
    simp [S, hx,hp hx]
  have he : μ d a = (volume : Measure (X d)).prod (volume.restrict (Ioo (-a) 0)) := by
    have he : strip d a = univ ×ˢ Ioo (-a) 0 := by ext; simp [strip]
    rw [μ,he,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
  rw [he] at hi
  exact hi.prod_left_ae

lemma trace_J (h : Kernel ρ) (ε : ℝ) (hK : IsCompact K) (hv : Localized a K v)
    (ht : TraceFree a N v) : TraceFree a N (J ρ ε v) := by
  intro i hi ψ hs hc
  obtain ⟨hd,hk⟩ := dualTest_regular h ε hs hc
  obtain ⟨g,hg,hz,he⟩ := ht i hi _ hd hk
  refine ⟨g,hg,hz,EventuallyEq.trans ?_ he⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (slices hK hv)] with t htv ht
  by_cases hb : -a < t
  · simp only [entry, hb, ite_true, Prod.swap_prod_mk, h.mean]
    exact pair_shift h ε hs.continuous hc (htv ⟨hb,ht⟩) i
  simp [entry,hb]

lemma support_J (h : Kernel ρ) (hv : Supported a b K v) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂μ d a,
      p ∉ cthickening r (K ×ˢ Icc (-b) 0) → J ρ ε v p = 0 := by
  let := h.prob
  have hs : ∀ᵐ z ∂law ρ, z ∈ tsupport ρ := by
    apply (ae_withDensity_iff h.1.continuous.measurable.ennreal_ofReal).mpr
    filter_upwards with z hz
    by_contra hn
    simp [image_eq_zero_of_notMem_tsupport hn] at hz
  filter_upwards [small_shifts hr h.2.1.isCompact] with ε he
  filter_upwards [Measure.ae_ae_of_ae_prod
    ((joint a ε (law ρ)).quasiMeasurePreserving.ae (hv.1.2.and hv.2)),
    ae_restrict_mem (strip_meas (a := a) (d := d))] with p hp ht ho
  rw [h.mean]
  apply integral_eq_zero_of_ae
  filter_upwards [hp,hs] with z hz hzs
  by_contra hn
  have hk := not_imp_comm.mp (fun hx => hz.1 hx) hn
  have hb := le_of_not_gt (fun hx => hn (hz.2 hx))
  apply ho
  exact mem_cthickening_of_dist_le p (shift p ε z) r _ ⟨hk, hb,
    (show p.2 ∈ Ioo (-a) 0 from ht).2.le⟩
    ((shift_dist p ε z).le.trans (mem_closedBall_zero_iff.mp (he z hzs)))

lemma entry_support {L : Set (Chart d)} (hv : ∀ᵐ p ∂μ d a, p ∉ L → v p = 0)
    (i : Fin m) : ∀ᵐ p ∂volume.restrict (HalfChart.inside d),
      p ∉ Prod.swap ⁻¹' L → entry a v i p = 0 := by
  have hs : MeasurePreserving (Prod.swap : HalfChart.Chart d → Chart d) volume volume := by
    rw [Measure.volume_eq_prod,Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have ht := (ae_restrict_iff' strip_meas).mp hv
  rw [ae_restrict_iff' HalfChart.inside_ms]
  filter_upwards [hs.quasiMeasurePreserving.ae ht] with p hp hin ho
  unfold entry
  split
  · rename_i hb
    rw [hp ⟨hb,hin⟩ ho]
    rfl
  · rfl

lemma approximate {L U : Set (Chart d)} (hL : IsCompact L) (hU : IsOpen U) (hLU : L ⊆ U)
    (hv : ∀ᵐ p ∂μ d a, p ∉ L → v p = 0) (ht : TraceFree a N v)
    {D : Fin m → HalfChart.Chart d → HalfChart.Chart d → ℂ}
    (hd : ∀ i, HalfChart.HOne (entry a v i) (D i)) :
    ∃ u : ℕ → Field d m, (∀ j, SmoothApprox N U (u j)) ∧
      ∀ i, HalfChart.Converges (fun j p => u j p.swap i) (entry a v i) ∧
        ∀ r, HalfChart.Converges
          (fun j p => fderiv ℝ (fun z : HalfChart.Chart d => u j z.swap i) p r) (D i r) := by
  have hk : IsCompact (Prod.swap ⁻¹' L : Set (HalfChart.Chart d)) :=
    (Homeomorph.prodComm _ _).isCompact_preimage.mpr hL
  obtain ⟨S,_,_,hS,u,hu,hz,hc⟩ := HalfChart.density N (entry a v) D _ _
    hk (hU.preimage continuous_swap) (preimage_mono hLU) hd (entry_support hv) ht
  refine ⟨fun j p i => u j i p.swap, ?_, ?_⟩
  · intro j
    refine ⟨contDiff_pi.mpr fun i => (hu j i).1.comp (contDiff_snd.prodMk contDiff_fst),
      hz j, ?_⟩
    intro p hp ho
    funext i
    exact (hu j i).2 p.swap hp (fun he => ho (hS he))
  · simpa using hc

local instance : IsLocallyFiniteMeasure (μ d a) := by unfold μ; infer_instance
def slope (ρ : X d → ℝ) (ε : ℝ) (i : Fin d) (z : X d) :=
  ε⁻¹ * fderiv ℝ ρ z (axis i)

def tangent (ρ : X d → ℝ) (ε : ℝ) (v : Field d m) (i : Fin d) : Field d m :=
  fun p => mass ρ • ∫ z, slope ρ ε i z • v (shift p ε z) ∂ν ρ

lemma slope_cont (h : Kernel ρ) (ε : ℝ) (i : Fin d) : Continuous (slope ρ ε i) :=
  continuous_const.mul ((h.1.continuous_fderiv (by simp)).clm_apply continuous_const)

lemma tangent_lp (h : Kernel ρ) (hv : MemLp v 2 (μ d a)) (ε : ℝ) (i : Fin d) :
    MemLp (tangent ρ ε v i) 2 (μ d a) := by
  let := h.probS
  let g := fun p z => slope ρ ε i z • v (shift p ε z)
  have hm : AEStronglyMeasurable (Function.uncurry g) ((μ d a).prod (ν ρ)) :=
    ((slope_cont h ε i).comp continuous_snd).aestronglyMeasurable.smul
      (hv.comp_measurePreserving (joint a ε (ν ρ))).aestronglyMeasurable
  obtain ⟨C,hC⟩ := h.2.1.isCompact.exists_bound_of_continuousOn (slope_cont h ε i).continuousOn
  have hb : eLpNorm (fun p => ∫ z, g p z ∂ν ρ) 2 (μ d a) ≤
      ENNReal.ofReal C * eLpNorm v 2 (μ d a) := by
    apply mean_bound hm
    filter_upwards [ProbabilityTheory.ae_cond_mem (μ := volume) (isClosed_tsupport ρ).measurableSet,
      hm.prodMk_right] with z hz hmz
    have eq : eLpNorm (fun p => v (shift p ε z)) 2 (μ d a) = eLpNorm v 2 (μ d a) :=
      eLpNorm_comp_measurePreserving hv.aestronglyMeasurable (mp a (ε • z))
    rw [← eq]
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmz
    filter_upwards with p
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _))
  have hh : MemLp (fun p => ∫ z, g p z ∂ν ρ) 2 (μ d a) :=
    hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.eLpNorm_lt_top)
  exact hh.const_smul (mass ρ)

variable {φ : Chart d → ℝ}
lemma slope_ibp {φ : Chart d → Fiber n} (h : Kernel ρ) (he : ε ≠ 0) (i : Fin d) (q : Chart d)
    (hs : ContDiff ℝ 1 φ) :
    (∫ z, ρ z • fderiv ℝ φ (shift q (-ε) z) (axis i,0)) =
      -(∫ z, slope ρ ε i z • φ (shift q (-ε) z)) := by
  let g := fun z => ε⁻¹ • φ (shift q (-ε) z)
  have ht : ContDiff ℝ 1 (shift q (-ε)) :=
    (contDiff_const.sub ((contDiff_const (c := -ε)).smul contDiff_id)).prodMk contDiff_const
  have hg : ContDiff ℝ 1 g := (contDiff_const (c := ε⁻¹)).smul (hs.comp ht)
  have hd (z) : fderiv ℝ g z (axis i) = fderiv ℝ φ (shift q (-ε) z) (axis i,0) := by
    have hq := (((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (-ε)).const_sub q.1).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) q.2 z)
    have h' := ((hs.differentiable one_ne_zero (shift q (-ε) z)).hasFDerivAt.comp z hq).const_smul ε⁻¹
    change HasFDerivAt g _ z at h'
    rw [h'.fderiv]
    simp only [smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, neg_smul, neg_neg]
    rw [show (ε • axis i, (0:ℝ)) = ε • (axis i, (0:ℝ)) by simp [Prod.smul_mk],
      map_smul, inv_smul_smul₀ he]
  have hc : HasCompactSupport (fun z => fderiv ℝ ρ z (axis i)) :=
    (h.2.1.fderiv ℝ).comp_left (g := fun L : X d →L[ℝ] ℝ => L (axis i)) rfl
  have hi : Integrable (fun z => fderiv ℝ ρ z (axis i) • g z) :=
    (((h.1.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      hg.continuous).integrable_of_hasCompactSupport (hc.smul_right (f' := g))
  have hj : Integrable (fun z => ρ z • fderiv ℝ g z (axis i)) :=
    (h.1.continuous.smul ((hg.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
        (h.2.1.smul_right (f' := fun z => fderiv ℝ g z (axis i)))
  have hk : Integrable (fun z => ρ z • g z) :=
    (h.1.continuous.smul hg.continuous).integrable_of_hasCompactSupport
      (h.2.1.smul_right (f' := g))
  have ibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hi hj hk
    (fun z _ => h.1.differentiable (by simp) z) (fun z _ => hg.differentiable one_ne_zero z)
  simp only [hd] at ibp
  simpa only [g,slope,smul_smul,mul_comm] using ibp

lemma tangent_matrix (h : Kernel ρ) (hv : MemLp v 2 (μ d a)) (he : ε ≠ 0)
    (i : Fin d) {M : Coeff d m n} (hs : ContDiff ℝ 1 M) (hc : HasCompactSupport M) :
    (∫ p, fderiv ℝ M p (axis i,0) (J ρ ε v p) ∂μ d a) =
      -(∫ p, M p (tangent ρ ε v i p) ∂μ d a) := by
  let := h.probS
  let k := fun p z => slope ρ ε i z • M p
  have hk : Continuous (Function.uncurry k) :=
    ((slope_cont h ε i).comp continuous_snd).smul (hs.continuous.comp continuous_fst)
  have ht : Transfer a ρ (fun p => M p (tangent ρ ε v i p))
      (fun q z => slope ρ ε i z • M (shift q (-ε) z) (v q)) := by
    refine transfer_of_kernel (ε := ε) (k := k) h hv hk hc.isCompact ?_ ?_
    · intro p hp z
      ext x j; simp [k,image_eq_zero_of_notMem_tsupport hp]
    filter_upwards [slice_mem (ν := ν ρ) hv ε] with p hp
    obtain ⟨C,hC⟩ := h.2.1.isCompact.exists_bound_of_continuousOn (slope_cont h ε i).continuousOn
    have hi := hp.bdd_smul C (slope_cont h ε i).aestronglyMeasurable
      ((ProbabilityTheory.ae_cond_mem (μ := volume) (isClosed_tsupport ρ).measurableSet).mono hC)
    unfold tangent
    change Integrable (fun z => slope ρ ε i z • v (shift p ε z)) (ν ρ) at hi
    rw [map_smul, ← (M p).integral_comp_comm hi]
    simp only [k,smul_apply,map_smul]
  have hl := transfer_J h hv ε
    (M := fun p => fderiv ℝ M p (axis i,0))
    ((hs.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    ((hc.fderiv ℝ).comp_left (g := fun L : Chart d →L[ℝ] Mat m n => L (axis i,0)) rfl)
  rw [hl.2.2, ht.2.2, ← integral_smul, ← integral_smul, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with q
  rw [h.recover _ (by intro z hz; simp [image_eq_zero_of_notMem_tsupport hz]),
      h.recover _ (by
        intro z hz
        have hz' : fderiv ℝ ρ z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun ht => hz (tsupport_fderiv_subset ℝ ht))
        simp [slope,hz'])]
  let P : Mat m n →L[ℝ] Fiber n := ContinuousLinearMap.apply ℝ _ (v q)
  have ibp := slope_ibp h he i q (P.contDiff.comp hs)
  simp only [fderiv_comp _ P.differentiableAt (hs.differentiable one_ne_zero _),
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply] at ibp
  exact ibp

lemma tangent_row (h : Kernel ρ) (hv : MemLp v 2 (μ d a)) (he : ε ≠ 0)
    (i : Fin d) {B : Coeff d m n} (hb : ContDiff ℝ 1 B)
    (hs : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∫ p, row B φ i p p (J ρ ε v p) ∂μ d a) =
      -(∫ p, φ p • B p (tangent ρ ε v i p) ∂μ d a) := by
  have eq (p : Chart d) : fderiv ℝ (fun p => φ p • B p) p (axis i,0) = row B φ i p p := by
    have hh := (hs.differentiable one_ne_zero p).hasFDerivAt.smul
      (hb.differentiable one_ne_zero p).hasFDerivAt
    change HasFDerivAt (fun p => φ p • B p) _ p at hh
    rw [hh.fderiv]
    exact add_comm _ _
  have ht := tangent_matrix h hv he i (M := fun p => φ p • B p)
    (hs.smul hb) (hc.smul_right (f' := B))
  simp_rw [eq] at ht
  exact ht

lemma act_lp {c : Coeff d m n} (hc : BoundedZero a c) (hv : MemLp v 2 (μ d a)) :
    MemLp (act c v) 2 (μ d a) := by
  obtain ⟨C,hC,hb⟩ := act_bound hc
  exact (hb v hv).trans_lt (ENNReal.mul_lt_top hC hv.eLpNorm_lt_top)

lemma compact_bound {B : Coeff d m n} (hb : Continuous B) (hc : HasCompactSupport B) :
    BoundedZero a B := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hb
  exact ⟨hb.continuousOn,C,fun p _ => hC p⟩

def residual (ρ : X d → ℝ) (ε : ℝ) (B : Fin d → Coeff d m n) (c : Coeff d m n)
    (v : Field d m) (w : Field d n) : Field d n :=
  w - act c (J ρ ε v) - ∑ i, act (B i) (tangent ρ ε v i)

lemma residual_lp (h : Kernel ρ) (hv : MemLp v 2 (μ d a)) {w : Field d n}
    (hw : MemLp w 2 (μ d a)) {B : Fin d → Coeff d m n} (hb : ∀ i, BoundedZero a (B i))
    {c : Coeff d m n} (hc : BoundedZero a c) :
    MemLp (residual ρ ε B c v w) 2 (μ d a) := by
  refine (hw.sub (act_lp hc (contraction h ε hv).1)).sub ?_
  simpa only [← Finset.sum_apply] using memLp_finsetSum Finset.univ (fun i _ => act_lp (hb i) (tangent_lp h hv ε i))


lemma residual_weak (h : Kernel ρ) (hv : MemLp v 2 (μ d a)) (he : ε ≠ 0)
    {A : Mat m n} {B : Fin d → Coeff d m n} {c : Coeff d m n} {w : Field d n}
    (hb : ∀ i, ContDiff ℝ 1 (B i)) (hk : ∀ i, HasCompactSupport (B i))
    (hc : BoundedZero a c) (hw : Graph a A B c (J ρ ε v) w)
    (hs : ContDiff ℝ ∞ φ) (ht : HasCompactSupport φ) (hu : tsupport φ ⊆ strip d a) :
    (∫ p, fderiv ℝ φ p (0,1) • A (J ρ ε v p) ∂μ d a) =
      -(∫ p, φ p • residual ρ ε B c v w p ∂μ d a) := by
  have hs' : ContDiff ℝ 1 φ := hs.of_le (by simp)
  have hi := test_integrable hw.2.1 hs.continuous ht
  have hj := test_integrable (act_lp hc hw.1) hs.continuous ht
  have ha := (transfer_const h hv ε A (φ := fun p => fderiv ℝ φ p (0,1))
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
    ((ht.fderiv ℝ).comp_left (g := fun L : Chart d →L[ℝ] ℝ => L (0,1)) rfl)).1
  have hr (i : Fin d) (_ : i ∈ Finset.univ) :=
    (transfer_J h hv ε (row_cont (hb i) hs' i) (row_compact ht (B i) i)).1
  have hd (i : Fin d) (_ : i ∈ Finset.univ) :=
    test_integrable (act_lp (compact_bound (hb i).continuous (hk i))
      (tangent_lp h hv ε i)) hs.continuous ht
  have eq := hw.2.2 φ hs ht hu
  change _ = ∫ p, φ p • act c (J ρ ε v) p - fderiv ℝ φ p (0,1) • A (J ρ ε v p) -
    ∑ i, row (B i) φ i p p (J ρ ε v p) ∂μ d a at eq
  rw [integral_sub (hj.sub' ha) (integrable_finsetSum _ hr),integral_sub hj ha,
    integral_finsetSum _ hr] at eq
  simp_rw [fun i => tangent_row h hv he i (hb i) hs' ht,Finset.sum_neg_distrib] at eq
  simp only [residual, Pi.sub_apply,Finset.sum_apply,smul_sub,Finset.smul_sum]
  rw [integral_sub (hi.sub' hj) (integrable_finsetSum _ hd),integral_sub hi hj, integral_finsetSum _ hd]
  rw [eq]
  unfold act
  abel

lemma residual_zero (h : Kernel ρ) (hv : MemLp v 2 (μ d a)) (he : ε ≠ 0)
    {B : Fin d → Coeff d m n} {c : Coeff d m n} {w : Field d n}
    (hb : ∀ i, ContDiff ℝ 1 (B i)) (hk : ∀ i, HasCompactSupport (B i))
    (hc : BoundedZero a c) (hw : Graph a 0 B c (J ρ ε v) w) :
    ∀ᵐ p ∂μ d a, residual ρ ε B c v w p = 0 := by
  have hi := residual_lp (ε := ε) h hv hw.2.1
    (fun i => compact_bound (hb i).continuous (hk i)) hc
  rw [μ,ae_restrict_iff' strip_meas]
  refine open_strip.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ ?_
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict (hi.locallyIntegrable (by norm_num))
  intro ψ hs ht hu
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := strip d a)
    (fun p hp => by simp [image_eq_zero_of_notMem_tsupport (mt (@hu p) hp)])]
  simpa [μ] using (residual_weak h hv he hb hk hc hw hs ht hu).symm

def WeakDir (a : ℝ) (v : Field d m) (r : Chart d) (w : Field d m) : Prop :=
  MemLp w 2 (μ d a) ∧ ∀ ψ : Chart d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ strip d a →
    (∫ p, fderiv ℝ ψ p r • v p ∂μ d a) = -(∫ p, ψ p • w p ∂μ d a)

lemma WeakDir.smul {r : Chart d} {w : Field d m}
    (hw : WeakDir a v r w) (c : ℝ) : WeakDir a v (c • r) (c • w) := by
  refine ⟨hw.1.const_smul c,fun ψ hs ht hu => ?_⟩
  simp only [map_smul,smul_assoc,Pi.smul_apply,smul_comm (ψ _ ) c,integral_smul,
    hw.2 ψ hs ht hu,smul_neg]

lemma WeakDir.add (hv : MemLp v 2 (μ d a)) {r s : Chart d} {w y : Field d m}
    (hr : WeakDir a v r w) (hs : WeakDir a v s y) : WeakDir a v (r+s) (w+y) := by
  refine ⟨hr.1.add hs.1,fun ψ hφ ht hu => ?_⟩
  have hi (p : Chart d) := test_integrable hv (φ := fun x => fderiv ℝ ψ x p)
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    ((ht.fderiv ℝ).comp_left (g := fun L : Chart d →L[ℝ] ℝ => L p) rfl)
  simp only [map_add,add_smul,Pi.add_apply,smul_add]
  rw [integral_add (hi r) (hi s),
    integral_add (test_integrable hr.1 hφ.continuous ht) (test_integrable hs.1 hφ.continuous ht),
    hr.2 ψ hφ ht hu, hs.2 ψ hφ ht hu, neg_add]

lemma directions (hv : MemLp v 2 (μ d a)) {w : Field d m} {y : Fin d → Field d m}
    (hw : WeakDir a v (0,1) w) (hy : ∀ i, WeakDir a v (axis i,0) (y i))
    (r : Chart d) : ∃ u, WeakDir a v r u := by
  classical
  have H (s : Finset (Fin d)) :
      ∃ u, WeakDir a v (r.2 • ((0,1) : Chart d) + ∑ i ∈ s, r.1 i • (axis i, (0:ℝ))) u := by
    induction s using Finset.induction_on with
    | empty => simpa using (show ∃ u, WeakDir a v (r.2 • (0,1)) u from ⟨_,hw.smul _⟩)
    | @insert i s hi ih =>
      obtain ⟨u,hu⟩ := ih
      rw [Finset.sum_insert hi, add_comm (r.1 i • _), ← add_assoc]
      exact ⟨_,hu.add hv ((hy i).smul _)⟩
  have eq : r.2 • ((0,1) : Chart d) + ∑ i, r.1 i • (axis i, (0:ℝ)) = r := by
    ext j
    · simp [Prod.fst_sum,Finset.sum_apply,axis,Pi.single_apply]
    · simp [Prod.snd_sum]
  simpa only [eq] using H Finset.univ

lemma all_weak (h : Kernel ρ) (hv : MemLp v 2 (μ d a)) (he : ε ≠ 0)
    {B : Fin d → Coeff d m m} {c : Coeff d m m} {w : Field d m}
    (hb : ∀ i, ContDiff ℝ 1 (B i)) (hk : ∀ i, HasCompactSupport (B i))
    (hc : BoundedZero a c) (hw : Graph a (ContinuousLinearMap.id ℝ _) B c (J ρ ε v) w)
    (r : Chart d) : ∃ u, WeakDir a (J ρ ε v) r u := by
  have hn : WeakDir a (J ρ ε v) (0,1) (residual ρ ε B c v w) :=
    ⟨residual_lp h hv hw.2.1 (fun i => compact_bound (hb i).continuous (hk i)) hc,
      fun _ hs ht hu => residual_weak h hv he hb hk hc hw hs ht hu⟩
  apply directions hw.1 hn (y := tangent ρ ε v) _ r
  intro i
  refine ⟨tangent_lp h hv ε i,fun ψ hs ht _ => ?_⟩
  let I := ContinuousLinearMap.id ℝ (Fiber m)
  have hh := tangent_row h hv he i (B := fun _ => I) contDiff_const (hs.of_le (by simp)) ht
  simpa [row,db,I] using hh

lemma WeakDir.support {r : Chart d} {w : Field d m} (hw : WeakDir a v r w)
    {L : Set (Chart d)} (hL : IsClosed L) (hv : ∀ᵐ p ∂μ d a, p ∉ L → v p = 0) :
    ∀ᵐ p ∂μ d a, p ∉ L → w p = 0 := by
  have hi := hw.1.locallyIntegrable (by norm_num)
  have hh : ∀ᵐ p ∂μ d a, p ∈ strip d a ∩ Lᶜ → w p = 0 := by
    refine (open_strip.inter hL.isOpen_compl).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.locallyIntegrableOn _) ?_
    intro ψ hs ht hu
    have he := hw.2 ψ hs ht (hu.trans inter_subset_left)
    apply neg_eq_zero.mp
    rw [← he]
    apply integral_eq_zero_of_ae
    filter_upwards [hv] with p hp
    by_cases hm : p ∈ tsupport ψ
    · simp [hp (hu hm).2]
    simp [test_outside hm]
  filter_upwards [hh,ae_restrict_mem (strip_meas (a := a) (d := d))] with p hp ht hn
  exact hp ⟨ht,hn⟩

lemma cutoff {L U : Set (Chart d)} (hL : IsCompact L) (hu : IsOpen U) (hl : L ⊆ U) :
    ∃ χ : Chart d → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ U ∧
      ∀ p ∈ L, χ =ᶠ[𝓝 p] fun _ => 1 := by
  obtain ⟨δ,hδ,hs⟩ := hL.exists_cthickening_subset_open hu hl
  obtain ⟨χ,hχ,_,hsupp,hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (isOpen_thickening (δ := δ) (E := L)) isClosed_cthickening
    (cthickening_subset_thickening' hδ (half_lt_self hδ) L)
  refine ⟨χ,hχ,?_,?_⟩
  · unfold tsupport
    rw [hsupp]
    exact (closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening).trans hs
  intro p hp
  filter_upwards [closedBall_mem_nhds p (half_pos hδ)] with q hq
  exact (hχ1 q).mp (mem_cthickening_of_dist_le q p _ _ hp hq)

abbrev lowerHalf (d : ℕ) := (volume : Measure (HalfChart.Chart d)).restrict (HalfChart.inside d)
lemma swap_volume : MeasurePreserving (Prod.swap : HalfChart.Chart d → Chart d) volume volume := by
  rw [Measure.volume_eq_prod,Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap

lemma entry_ind (a : ℝ) (v : Field d m) (i : Fin m) :
    entry a v i =ᵐ[lowerHalf d] (strip d a).indicator (fun p => v p i) ∘ Prod.swap := by
  filter_upwards [ae_restrict_mem (HalfChart.inside_ms (d := d))] with p hp
  have ht : p.1 < 0 := hp
  simp [entry,indicator,strip,ht]

lemma swap_strip :
    MeasurePreserving (Prod.swap : HalfChart.Chart d → Chart d)
      ((lowerHalf d).restrict (Prod.swap ⁻¹' strip d a)) (μ d a) := by
  rw [lowerHalf,Measure.restrict_restrict (strip_meas.preimage measurable_swap),
    inter_eq_left.mpr (show Prod.swap ⁻¹' strip d a ⊆ HalfChart.inside d from fun _ hp =>
      (show _ ∈ Ioo (-a) 0 from hp).2)]
  exact swap_volume.restrict_preimage strip_meas

lemma entry_lp (hv : MemLp v 2 (μ d a)) (i : Fin m) : MemLp (entry a v i) 2 (lowerHalf d) := by
  let P : Fiber m →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hh : MemLp (fun p => v p i) 2 (μ d a) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (P.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable) (g := v) (Eventually.of_forall fun p => P.le_opNorm (v p)) 2).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.eLpNorm_lt_top)
  rw [memLp_iff, eLpNorm_congr_ae (entry_ind a v i), ← memLp_iff]
  have he : (strip d a).indicator (fun p => v p i) ∘ Prod.swap = (Prod.swap ⁻¹' strip d a).indicator ((fun p => v p i) ∘ Prod.swap) := funext fun _ => (indicator_comp_right _).symm
  rw [he]
  apply (memLp_indicator_iff_restrict (strip_meas.preimage measurable_swap).nullMeasurableSet).mpr
  exact hh.comp_measurePreserving swap_strip

lemma entry_integral (hv : MemLp v 2 (μ d a)) (i : Fin m)
    {f : Chart d → ℝ} (hc : Continuous f) (ht : HasCompactSupport f) :
    (∫ p, f p.swap • entry a v i p ∂lowerHalf d) =
    (∫ p, f p • v p ∂μ d a) i := by
  let P : Fiber m →L[ℝ] ℂ := ContinuousLinearMap.proj i
  change _ = P _
  rw [← P.integral_comp_comm (test_integrable hv hc ht)]
  rw [← swap_strip.integral_comp MeasurableEquiv.prodComm.measurableEmbedding,
    ← integral_indicator (strip_meas.preimage measurable_swap)]
  apply integral_congr_ae
  filter_upwards [entry_ind a v i] with p hp
  rw [hp]
  by_cases hm : p.swap ∈ strip d a <;> simp [P,indicator,hm]

lemma WeakDir.half {r : Chart d} {w : Field d m} (hw : WeakDir a v r w)
    {L : Set (Chart d)} (hL : IsCompact L) (hl : L ⊆ {p | -a < p.2})
    (hv : ∀ᵐ p ∂μ d a, p ∉ L → v p = 0)
    (hs : ContDiff ℝ ∞ φ) (ht : HasCompactSupport φ) (hu : tsupport φ ⊆ {p | p.2 < 0}) :
    (∫ p, fderiv ℝ φ p r • v p ∂μ d a) = -(∫ p, φ p • w p ∂μ d a) := by
  obtain ⟨χ,hχ,hc,h1⟩ := cutoff hL (isOpen_lt continuous_const continuous_snd) hl
  have he := hw.2 (χ * φ) (hχ.mul hs) (ht.mul_left) (fun p hp =>
    ⟨hc (tsupport_mul_subset_left hp), hu (tsupport_mul_subset_right hp)⟩)
  refine Eq.trans ?_ (he.trans (congrArg Neg.neg ?_))
  · apply integral_congr_ae
    filter_upwards [hv] with p hp
    by_cases hm : p ∈ L
    · have he : χ * φ =ᶠ[𝓝 p] φ := by
        filter_upwards [h1 p hm] with x hx
        simp [hx]
      rw [he.fderiv_eq]
    simp [hp hm]
  · apply integral_congr_ae
    filter_upwards [hw.support hL.isClosed hv] with p hp
    by_cases hm : p ∈ L
    · simp [(h1 p hm).eq_of_nhds]
    simp [hp hm]

lemma hOne {L : Set (Chart d)} (hL : IsCompact L) (hl : L ⊆ {p | -a < p.2})
    (hv : MemLp v 2 (μ d a)) (hs : ∀ᵐ p ∂μ d a, p ∉ L → v p = 0)
    {D : Chart d → Field d m} (hd : ∀ r, WeakDir a v r (D r)) (i : Fin m) :
    HalfChart.HOne (entry a v i) (fun r => entry a (D r.swap) i) := by
  refine ⟨entry_lp hv i,fun r => ⟨entry_lp (hd r.swap).1 i,?_⟩⟩
  intro ψ hψ ht hu
  let S := ContinuousLinearEquiv.prodComm ℝ (X d) ℝ
  let φ := ψ ∘ S
  have hφ : ContDiff ℝ ∞ φ := hψ.comp S.contDiff
  have hc : HasCompactSupport φ := ht.comp_homeomorph S.toHomeomorph
  have hh : tsupport φ ⊆ {p | p.2 < 0} := by
    intro p hp
    apply @hu p.swap
    exact (tsupport_comp_subset_preimage ψ S.continuous) hp
  have eq := (hd r.swap).half hL hl hs hφ hc hh
  have hf (p : HalfChart.Chart d) : fderiv ℝ ψ p r = fderiv ℝ φ p.swap r.swap := by
    unfold φ
    rw [fderiv_comp _ (hψ.differentiable (by simp) _) S.differentiableAt, S.fderiv]
    rfl
  simp_rw [hf]
  rw [entry_integral hv i (f := fun p => fderiv ℝ φ p r.swap)
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    ((hc.fderiv ℝ).comp_left (g := fun L : Chart d →L[ℝ] ℝ => L r.swap) rfl),eq]
  exact congrArg Neg.neg (entry_integral (hd r.swap).1 i hφ.continuous hc).symm

lemma WeakDir.unique {w y : Field d m} {r : Chart d} (hw : WeakDir a v r w)
    (hy : WeakDir a v r y) : w =ᵐ[μ d a] y := by
  have hi := (hw.1.sub hy.1).locallyIntegrable (by norm_num)
  rw [EventuallyEq,μ,ae_restrict_iff' strip_meas]
  have hh : ∀ᵐ p ∂volume, p ∈ strip d a → (w-y) p = 0 := by
    refine open_strip.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_locallyIntegrable_restrict hi) ?_
    intro ψ hs ht hu
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := strip d a)
      (fun p hp => by simp [image_eq_zero_of_notMem_tsupport (mt (@hu p) hp)])]
    simp only [Pi.sub_apply,smul_sub]
    change (∫ x, ψ x • w x - ψ x • y x ∂μ d a) = 0
    rw [integral_sub (test_integrable hw.1 hs.continuous ht) (test_integrable hy.1 hs.continuous ht)]
    exact sub_eq_zero.mpr (neg_injective ((hw.2 ψ hs ht hu).symm.trans (hy.2 ψ hs ht hu)))
  exact hh.mono fun p hp ht => sub_eq_zero.mp (hp ht)

def Small (a : ℝ) (u : ℕ → Field d m) : Prop :=
  Tendsto (fun j => eLpNorm (u j) 2 (μ d a)) atTop (𝓝 0)

lemma Small.add {u w : ℕ → Field d m} (hu : Small a u) (hw : Small a w) :
    Small a (fun j => u j + w j) := by
  unfold Small at *
  have ht := hu.add hw
  rw [zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun _ => eLpNorm_add_le (by norm_num))

lemma Small.sum {ι : Type} (s : Finset ι) {u : ι → ℕ → Field d m}
    (hu : ∀ i, Small a (u i)) : Small a (fun j => ∑ i ∈ s, u i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Small]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i).add ih

lemma Small.apply {u : ℕ → Field d m} (hu : Small a u) {B : Coeff d m n}
    (hb : BoundedZero a B) : Small a (fun j => act B (u j)) := by
  obtain ⟨C,hC,hb⟩ := act_bound hb
  unfold Small at *
  have ht := ENNReal.Tendsto.const_mul hu (Or.inr hC.ne)
    (a := C)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hu.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ⊤ from by simp))] with j hj
  exact hb _ hj

lemma small_entries {u : ℕ → Field d m}
    (hc : ∀ i, HalfChart.Converges (fun j p => u j p.swap i) (entry a v i)) :
    Small a (fun j => u j - v) := by
  let P := ContinuousLinearMap.single ℝ (fun _ : Fin m => ℂ)
  let f := fun (i : Fin m) (j : ℕ) (p : Chart d) => u j p i - v p i
  have h1 (i : Fin m) : Tendsto (fun j => eLpNorm (f i j) 2 (μ d a)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc i)
      (fun _ => zero_le) ?_
    intro j
    have hm : MeasurableEmbedding (Prod.swap : HalfChart.Chart d → Chart d) :=
      MeasurableEquiv.prodComm.measurableEmbedding
    dsimp only
    rw [← (swap_strip (d := d) (a := a)).map_eq, hm.eLpNorm_map_measure]
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (eLpNorm_mono_measure _ (Measure.restrict_le_self))
    filter_upwards [ae_restrict_mem (μ := lowerHalf d) (strip_meas.preimage measurable_swap)]
      with p hp
    have ht : -a < p.1 := (show p.1 ∈ Ioo (-a) 0 from hp).1
    simp [f,entry,ht]
  have h2 (i : Fin m) : Small a (fun j => (P i) ∘ f i j) := by
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖P i‖) (h1 i)
      (Or.inr ENNReal.ofReal_lt_top.ne)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [(h1 i).eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ⊤ from by simp))] with j hj
    have hi : MemLp (f i j) 2 (μ d a) := hj
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((P i).continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable)
      (Eventually.of_forall fun p => (P i).le_opNorm _) _
  have eq (j : ℕ) : u j - v = ∑ i, P i ∘ f i j := by
    ext p i
    simp [Finset.sum_apply,P,Pi.single_apply,f]
  simp_rw [eq]
  exact Small.sum Finset.univ h2

def du (u : Field d m) (r : Chart d) : Field d m := fun p => fderiv ℝ u p r

lemma du_swap {u : Field d m} (hu : ContDiff ℝ ∞ u) (i : Fin m)
    (p r : HalfChart.Chart d) :
    fderiv ℝ (fun z : HalfChart.Chart d => u z.swap i) p r = du u r.swap p.swap i := by
  let P : Fiber m →L[ℝ] ℂ := ContinuousLinearMap.proj i
  let S := ContinuousLinearEquiv.prodComm ℝ ℝ (X d)
  have hh := P.hasFDerivAt.comp p
    (((hu.differentiable (by simp) (S p)).hasFDerivAt).comp p S.hasFDerivAt)
  change HasFDerivAt (fun z : HalfChart.Chart d => u z.swap i) _ p at hh
  rw [hh.fderiv]
  rfl

lemma Small.congr {u w : ℕ → Field d m} (hu : Small a u)
    (he : ∀ j, u j =ᵐ[μ d a] w j) : Small a w := by
  unfold Small at *
  simp_rw [fun j => (eLpNorm_congr_ae (he j) (p := 2)).symm]
  exact hu

lemma tangent_dir (h : Kernel ρ) (hv : MemLp v 2 (μ d a)) (he : ε ≠ 0)
    (i : Fin d) : WeakDir a (J ρ ε v) (axis i,0) (tangent ρ ε v i) := by
  refine ⟨tangent_lp h hv ε i,fun ψ hs ht _ => ?_⟩
  let I := ContinuousLinearMap.id ℝ (Fiber m)
  have hh := tangent_row h hv he i (B := fun _ => I) contDiff_const (hs.of_le (by simp)) ht
  simpa [row,db,I] using hh

lemma system_limit (h : Kernel ρ) (hv : MemLp v 2 (μ d a)) (he : ε ≠ 0)
    {A : Mat m n} {B : Fin d → Coeff d m n} {c : Coeff d m n} {w : Field d n}
    (hb : ∀ i, ContDiff ℝ 1 (B i)) (hk : ∀ i, HasCompactSupport (B i))
    (hc : BoundedZero a c) (hw : Graph a A B c (J ρ ε v) w)
    {u : ℕ → Field d m} (hu : Small a (fun j => u j - J ρ ε v))
    {D : Chart d → Field d m} (hd : ∀ r, WeakDir a (J ρ ε v) r (D r))
    (hdu : ∀ r, Small a (fun j => du (u j) r - D r)) :
    Small a (fun j => applySystem A B c (u j) - w) := by
  have hA : BoundedZero a (fun _ : Chart d => A) := ⟨continuousOn_const,‖A‖,fun _ _ => le_rfl⟩
  have hB (i) : BoundedZero a (B i) := compact_bound (hb i).continuous (hk i)
  have hN : WeakDir a (act (fun _ => A) (J ρ ε v)) (0,1) (residual ρ ε B c v w) :=
    ⟨residual_lp h hv hw.2.1 hB hc,fun _ hs ht hu => residual_weak h hv he hb hk hc hw hs ht hu⟩
  have hD : WeakDir a (act (fun _ => A) (J ρ ε v)) (0,1) (act (fun _ => A) (D (0,1))) := by
    refine ⟨act_lp hA (hd _).1,fun ψ hs ht hu => ?_⟩
    have hi := test_integrable hw.1 (φ := fun x => fderiv ℝ ψ x (0,1))
      ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((ht.fderiv ℝ).comp_left (g := fun L : Chart d →L[ℝ] ℝ => L (0,1)) rfl)
    have hj := test_integrable (hd (0,1)).1 hs.continuous ht
    have eq := congrArg A ((hd (0,1)).2 ψ hs ht hu)
    rw [map_neg,← A.integral_comp_comm hi,← A.integral_comp_comm hj] at eq
    simpa only [act,map_smul] using eq
  have hT (i : Fin d) := (hd _).unique (tangent_dir h hv he i)
  have hy := Small.sum Finset.univ (fun i => (hdu (axis i,0)).apply (hB i))
  refine (((hdu (0,1)).apply hA).add hy |>.add (hu.apply hc)).congr ?_
  intro j
  filter_upwards [hD.unique hN,ae_all_iff.mpr hT] with p hp ht
  simp only [applySystem,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,act,map_sub,du,ht,
    Finset.sum_sub_distrib]
  simp only [residual,Pi.sub_apply,Finset.sum_apply,act] at hp
  rw [hp]
  abel

lemma extensions (hK : IsCompact K) {B : Fin d → Coeff d m n}
    (hb : ∀ i, SmoothNear a K (B i)) :
    ∃ (G : Fin d → Coeff d m n) (V : Set (Chart d)), IsOpen V ∧ K ×ˢ Icc (-a) 0 ⊆ V ∧
      (∀ i, ContDiff ℝ 1 (G i)) ∧ (∀ i, HasCompactSupport (G i)) ∧
      ∀ i, EqOn (G i) (B i) V := by
  choose G r hr hg hc he using fun i => extend_coeff hK (hb i)
  refine ⟨G,⋂ i, thickening (r i) (K ×ˢ Icc (-a) 0),
    isOpen_iInter_of_finite (fun _ => isOpen_thickening),?_,hg,hc,?_⟩
  · exact subset_iInter fun i => self_subset_thickening (hr i) _
  intro i p hp
  exact he i p (thickening_subset_cthickening _ _ (mem_iInter.mp hp i))

lemma change_graph {V : Set (Chart d)} (ho : IsOpen V)
    {B G : Fin d → Coeff d m n} (he : ∀ i, EqOn (G i) (B i) V)
    (hv : ∀ᵐ p ∂μ d a, p ∉ V → v p = 0)
    {A : Mat m n} {c : Coeff d m n} {w : Field d n}
    (hw : Graph a A B c v w) : Graph a A G c v w := by
  refine ⟨hw.1,hw.2.1,fun ψ hs ht hu => (hw.2.2 ψ hs ht hu).trans ?_⟩
  apply integral_congr_ae
  filter_upwards [hv] with p hp
  by_cases hh : p ∈ V
  · have eq (i) : G i =ᶠ[𝓝 p] B i :=
      eventually_of_mem (ho.mem_nhds hh) fun _ hx => he i hx
    have hder (i) : fderiv ℝ (G i) p = fderiv ℝ (B i) p := (eq i).fderiv_eq
    simp only [db,hder,fun i => he i hh]
  simp [hp hh]

lemma change_system {V W : Set (Chart d)} (hw : IsClosed W) (hs : W ⊆ V)
    {B G : Fin d → Coeff d m n} (he : ∀ i, EqOn (G i) (B i) V)
    {u : Field d m} (hu : SmoothApprox N W u) (a : ℝ)
    (A : Mat m n) (c : Coeff d m n) :
    applySystem A G c u =ᵐ[μ d a] applySystem A B c u := by
  filter_upwards [ae_restrict_mem (strip_meas (a := a) (d := d))] with p hp
  by_cases hh : p ∈ W
  · simp only [applySystem, fun i => he i (hs hh)]
  have hz : u =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hw.isOpen_compl.mem_nhds hh,open_strip.mem_nhds hp] with q hq ht
    exact hu.2.2 q (show q.2 ∈ Ioo (-a) 0 from ht).2.le hq
  simp [applySystem,hz.fderiv_eq]

lemma SmoothApprox.mono {U V : Set (Chart d)} (hs : U ⊆ V)
    {u : Field d m} (hu : SmoothApprox N U u) : SmoothApprox N V u :=
  ⟨hu.1,hu.2.1,fun p hp ho => hu.2.2 p hp (fun h => ho (hs h))⟩

lemma two_step {u w v : Field d m} {δ η : ℝ≥0∞}
    (hδ : η + η < δ) (hu : eLpNorm (u-w) 2 (μ d a) < η)
    (hw : eLpNorm (w-v) 2 (μ d a) < η) : eLpNorm (u-v) 2 (μ d a) < δ := by
  rw [← sub_add_sub_cancel u w v]
  exact lt_of_le_of_lt ((eLpNorm_add_le (by norm_num)).trans (add_le_add hu.le hw.le)) hδ

lemma local_limit (h : Kernel ρ) (hv : MemLp v 2 (μ d a)) (he : ε ≠ 0)
    {A : Mat m n} {B B' : Fin d → Coeff d m n} {c : Coeff d m n} {w : Field d n}
    (hb : ∀ i, ContDiff ℝ 1 (B' i)) (hk : ∀ i, HasCompactSupport (B' i))
    (hc : BoundedZero a c) (hw : Graph a A B' c (J ρ ε v) w)
    {V W : Set (Chart d)} (hs : IsClosed W) (hsub : W ⊆ V)
    (heq : ∀ i, EqOn (B' i) (B i) V)
    {u : ℕ → Field d m} (hsu : ∀ j, SmoothApprox N W (u j))
    (hu : Small a (fun j => u j - J ρ ε v))
    {D : Chart d → Field d m} (hd : ∀ r, WeakDir a (J ρ ε v) r (D r))
    (hdu : ∀ r, Small a (fun j => du (u j) r - D r)) :
    Small a (fun j => applySystem A B c (u j) - w) := by
  apply (system_limit h hv he hb hk hc hw hu hd hdu).congr
  intro j
  exact (change_system hs hsub heq (hsu j) a A c).sub (EventuallyEq.refl _ _)

lemma half_small {u : ℕ → Field d m} (hs : ∀ j, ContDiff ℝ ∞ (u j))
    {D : Chart d → Field d m}
    (hc : ∀ i, ∀ r : HalfChart.Chart d, HalfChart.Converges
      (fun j p => fderiv ℝ (fun z : HalfChart.Chart d => u j z.swap i) p r)
      (entry a (D r.swap) i)) :
    ∀ r, Small a (fun j => du (u j) r - D r) := by
  intro r
  apply small_entries
  intro i
  simpa only [fun j => du_swap (hs j) i,Prod.swap_swap] using hc i r.swap

/- Both split graph equations are on the strip. The normal entries are specified
by their distributional trace, so the result also applies to other systems with
the same constant normal blocks. -/
set_option maxHeartbeats 800000 in
theorem smoothing_conditional : Expected.smoothing := by
  intro d m n a b hb hba K hK U hU hKU hUa ρ h N F G c e hF hG hc he v w y hv ht hw hy
  have ha := hb.trans hba
  obtain ⟨hwε,hvlim,hwlim⟩ := graphLimit ha hK h _ hF hc hv.1 hw
  obtain ⟨hyε,_,hylim⟩ := graphLimit ha hK h _ hG he hv.1 hy
  obtain ⟨B,V,hV,hKV,hB,hBk,hBF⟩ := extensions hK hF
  obtain ⟨C,W,hW,hKW,hC,hCk,hCG⟩ := extensions hK hG
  let S := K ×ˢ Icc (-b) 0
  have hS : IsCompact S := hK.prod isCompact_Icc
  have hsub : S ⊆ K ×ˢ Icc (-a) 0 :=
    prod_mono_right (Icc_subset_Icc (neg_le_neg hba.le) le_rfl)
  obtain ⟨r,hr,hrU⟩ := hS.exists_cthickening_subset_open (hU.inter (hV.inter hW))
    (subset_inter hKU (subset_inter (hsub.trans hKV) (hsub.trans hKW)))
  let L := cthickening (r/2) S
  let R := cthickening r S
  have hL : IsCompact L := hS.cthickening
  have hLR : L ⊆ thickening r S := cthickening_subset_thickening' hr (half_lt_self hr) S
  have hR : thickening r S ⊆ R := thickening_subset_cthickening _ _
  have hRU : R ⊆ U := hrU.trans inter_subset_left
  have hRV : R ⊆ V := hrU.trans (inter_subset_right.trans inter_subset_left)
  have hRW : R ⊆ W := hrU.trans (inter_subset_right.trans inter_subset_right)
  have hLU := hLR.trans (hR.trans hRU)
  have hsmall := support_J h hv (half_pos hr)
  have hloc {ε : ℝ} (hε : 0 < ε)
      (hs : ∀ᵐ p ∂μ d a, p ∉ L → J ρ ε v p = 0)
      (h1 : Graph a (ContinuousLinearMap.id ℝ _) F c (J ρ ε v) (output ρ F c v w ε)) :
      Graph a (ContinuousLinearMap.id ℝ _) B c (J ρ ε v) (output ρ F c v w ε) := by
    exact change_graph hV hBF (hs.mono fun p hp hn =>
      hp (fun hx => hn (hRV (hR (hLR hx))))) h1
  refine ⟨hvlim,hwlim,hylim,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin, hsmall, hwε, hyε] with ε hε hs h1 h2
    have hz := trace_J h ε hK hv.1 ht
    have h1' := hloc hε hs h1
    choose D hd using all_weak h hv.1.1 (ne_of_gt hε) hB hBk hc h1'
    have hH := hOne hL (hLU.trans hUa) h1.1 hs hd
    exact ⟨h1,h2,hz,_,hH,approximate hL hU hLU hs hz hH⟩
  intro δ hδ
  obtain ⟨t,ht0,htδ⟩ := exists_between hδ
  have hη := ENNReal.half_pos ht0.ne'
  have hδ' : t/2 + t/2 < δ := by rwa [ENNReal.add_halves]
  obtain ⟨ε,hε,hs,h1,h2,hvδ,hwδ,hyδ⟩ :=
    (((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and (hsmall.and (hwε.and (hyε.and
      ((hvlim.2.eventually (gt_mem_nhds hη)).and
        ((hwlim.2.eventually (gt_mem_nhds hη)).and
          (hylim.2.eventually (gt_mem_nhds hη))))))))).exists
  have hz := trace_J h ε hK hv.1 ht
  have h1' := hloc hε hs h1
  have h2' := change_graph hW hCG (hs.mono fun p hp hn =>
    hp (fun hx => hn (hRW (hR (hLR hx))))) h2
  choose D hd using all_weak h hv.1.1 (ne_of_gt hε) hB hBk hc h1'
  have hH := hOne hL (hLU.trans hUa) h1.1 hs hd
  obtain ⟨u,hu,hconv⟩ := approximate hL isOpen_thickening hLR hs hz hH
  have huR (j) := (hu j).mono hR
  have hu0 := small_entries (fun i => (hconv i).1)
  have hu1 := half_small (fun j => (hu j).1) (D := D) (fun i => (hconv i).2)
  have huf := local_limit h hv.1.1 (ne_of_gt hε) hB hBk hc h1'
    isClosed_cthickening hRV hBF huR hu0 hd hu1
  have hug := local_limit h hv.1.1 (ne_of_gt hε) hC hCk he h2'
    isClosed_cthickening hRW hCG huR hu0 hd hu1
  unfold Small at hu0 huf hug
  obtain ⟨j,hj,hf,hg⟩ := ((hu0.eventually (gt_mem_nhds hη)).and
    ((huf.eventually (gt_mem_nhds hη)).and (hug.eventually (gt_mem_nhds hη)))).exists
  exact ⟨u j,(huR j).mono hRU,two_step hδ' hj hvδ,two_step hδ' hf hwδ,two_step hδ' hg hyδ⟩

end FourVolumes.AN05.GraphSmoothing

theorem _root_.«FourVolumes».«AN05».«GraphSmoothing».«smoothing» : _root_.«FourVolumes».«AN05».«GraphSmoothing».«Expected».«smoothing» :=
  @_root_.«FourVolumes».«AN05».«GraphSmoothing».«smoothing_conditional»
