import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Mollify
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Distributions
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.Analysis.Convolution

noncomputable section
open MeasureTheory TopologicalSpace Filter Metric
open scoped ENNReal Topology
namespace FourVolumes.AN05.Mollify

variable {n : ℕ} {F : Type} [RCLike F] {U : Opens (Cn n)}
variable {ρ : GlobalTest n ℝ} {ε : ℝ}

theorem scaled_apply (h : 0 < ε) (x : Cn n) :
    scaledKernel F ρ ε x = (ε⁻¹ ^ (2*n)) • (ρ (ε⁻¹ • x) : F) := by
  unfold scaledKernel
  rw [dite_eq_right h.ne']
  rfl

theorem scaled_real (h : 0 < ε) (x : Cn n) :
    scaledKernel ℝ ρ ε x = (ε⁻¹ ^ (2*n)) * ρ (ε⁻¹ • x) := by
  rw [scaled_apply h]
  rfl

theorem scaled_nonneg (hρ : ProbabilityKernel ρ) (h : 0 < ε) (x : Cn n) :
    0 ≤ scaledKernel ℝ ρ ε x := by
  rw [scaled_real h]
  exact mul_nonneg (by positivity) (hρ.1 _)

theorem scaled_integral (hρ : ProbabilityKernel ρ) (h : 0 < ε) :
    (∫ x, scaledKernel ℝ ρ ε x) = 1 := by
  simp_rw [scaled_real h]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ h.le]
  have hd : Module.finrank ℝ (Cn n) = 2*n := by
    simp [Cn, Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm]
  rw [hd, smul_eq_mul, show (∫ x, ρ x) = 1 from hρ.2.2, mul_one, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero _ h.ne')]

theorem scaled_support (F : Type) [RCLike F] (hρ : ProbabilityKernel ρ) (h : 0 < ε) :
    tsupport (scaledKernel F ρ ε) ⊆ closedBall 0 ε := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have hx' : ε⁻¹ • x ∈ Function.support ρ := by
    intro he
    exact hx (by rw [scaled_apply h, he]; simp)
  have hb := hρ.2.1 (subset_closure hx')
  change Real.sqrt (∑ j, ‖((ε⁻¹ • x : Cn n) - 0) j‖ ^ 2) ≤ 1 at hb
  rw [sub_zero] at hb
  have hn : ‖(ε⁻¹ • x : Cn n)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    refine le_trans ?_ hb
    rw [← Real.sqrt_sq (norm_nonneg ((ε⁻¹ • x : Cn n) i))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg ‖(ε⁻¹ • x : Cn n) j‖) (Finset.mem_univ i))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_le_iff₀ h, mul_one] at hn
  rwa [mem_closedBall, dist_zero_right]

theorem eventually_domain (F : Type) [RCLike F] (hρ : ProbabilityKernel ρ)
    {K : Set (Cn n)} (hc : IsCompact K) (hu : K ⊆ U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), K ⊆ convolutionDomain U (scaledKernel F ρ ε) := by
  obtain ⟨δ, hd, hs⟩ := hc.exists_cthickening_subset_open U.isOpen hu
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hd)] with ε he heδ
  intro x hx y hy
  have hm := scaled_support F hρ he hy
  change x - y ∈ closedBall (0 : Cn n) ε at hm
  rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm] at hm
  exact hs (mem_cthickening_of_dist_le y x δ K hx (hm.trans (le_of_lt heδ)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞}

-- Apply the probability-space L¹ to Lᵖ bound before exchanging the two integrals.
private theorem average_bound (hp : 1 ≤ p) (ht : p < ⊤)
    (ν : Measure (Cn n)) [IsProbabilityMeasure ν]
    (g : Cn n → Cn n → E) (hg : StronglyMeasurable (Function.uncurry g))
    {b : ℝ≥0∞} (hb : ∀ᵐ y ∂ν, eLpNorm (fun x => g x y) p volume ≤ b) :
    eLpNorm (fun x => ∫ y, g x y ∂ν) p volume ≤ b := by
  have hp0 := (zero_lt_one.trans_le hp).ne'
  have hq := ENNReal.toReal_pos hp0 ht.ne
  have aux {μ : Measure (Cn n)} {f : Cn n → E} (hf : StronglyMeasurable f) :
      (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) = eLpNorm f p μ ^ p.toReal := by
    rw [eLpNorm_eq_eLpNorm' hp0 ht.ne hf.aestronglyMeasurable,
      lintegral_rpow_enorm_eq_rpow_eLpNorm' hq]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun x => ∫ y, g x y ∂ν) hp0 ht.ne
    ((hg.integral_prod_right' (ν := ν)).aestronglyMeasurable : AEStronglyMeasurable (fun x => ∫ y, g x y ∂ν) volume), one_div]
  refine le_trans (b := (b ^ p.toReal) ^ p.toReal⁻¹)
    (ENNReal.rpow_le_rpow ?_ (inv_nonneg.mpr hq.le)) (ENNReal.rpow_rpow_inv hq.ne' b).le
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖g x y‖ₑ ^ p.toReal ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [aux (f := fun y => g x y) (hg.comp_measurable (measurable_const.prodMk measurable_id))]
      exact ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans
        (lintegral_enorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le hp))) hq.le
    _ = ∫⁻ y, ∫⁻ x, ‖g x y‖ₑ ^ p.toReal ∂volume ∂ν :=
      lintegral_lintegral_swap (hg.enorm.pow_const _).aemeasurable
    _ ≤ ∫⁻ _y, b ^ p.toReal ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hb] with y hy
      rw [aux (f := fun x => g x y) (hg.comp_measurable (measurable_id.prodMk measurable_const))]
      exact ENNReal.rpow_le_rpow hy hq.le
    _ = _ := by simp

omit [NormedSpace ℝ E] in
private theorem translation_small (hp : 1 ≤ p) (ht : p < ⊤)
    {f : Cn n → E} (hf : MemLp f p volume) :
    Tendsto (fun y => eLpNorm (fun x => f (x-y) - f x) p volume) (𝓝 0) (𝓝 0) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  let u := hf.toLp f
  let a : Cn n → C(Cn n, Cn n) := fun y => ⟨fun x => x-y, by fun_prop⟩
  have ha : Continuous a := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun q : Cn n × Cn n => q.2 - q.1)
    fun_prop)
  let v := fun y : Cn n => Lp.compMeasurePreserving (a y)
    (measurePreserving_sub_right volume y) u
  have hv : Continuous v := (continuous_const (y := u)).compMeasurePreservingLp ha
    (fun y => measurePreserving_sub_right volume y) ht.ne
  have eq (y : Cn n) : ‖v y - u‖ₑ = eLpNorm (fun x => f (x-y) - f x) p volume := by
    rw [Lp.enorm_def]
    apply eLpNorm_congr_ae
    exact (Lp.coeFn_sub _ _).trans (((Lp.coeFn_compMeasurePreserving u
      (measurePreserving_sub_right volume y)).trans
      ((measurePreserving_sub_right volume y).quasiMeasurePreserving.ae hf.coeFn_toLp)).sub hf.coeFn_toLp)
  simp_rw [← eq]
  have hz : ‖v 0 - u‖ₑ = 0 := by simp [eq]
  exact hz ▸ (hv.sub continuous_const).enorm.tendsto 0

private theorem global_limit [CompleteSpace E] (hρ : ProbabilityKernel ρ)
    (hp : 1 ≤ p) (ht : p < ⊤) {f : Cn n → E}
    (hf : MemLp f p volume) (hm : StronglyMeasurable f) :
    Tendsto (fun ε => eLpNorm ((fun x =>
      ∫ y, scaledKernel ℝ ρ ε (x-y) • f y) - f) p volume) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  obtain ⟨δ, hd, hs⟩ := nhds_basis_closedBall.eventually_iff.mp
    (ENNReal.tendsto_nhds_zero.mp (translation_small hp ht hf) b hb)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hd)] with ε he heδ
  change 0 < ε at he
  let k := scaledKernel ℝ ρ ε
  let w := fun y => ENNReal.ofReal (k y)
  have hw : Measurable w := k.continuous.measurable.ennreal_ofReal
  have hw' : ∀ᵐ y ∂volume, w y < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hwk (y) : (w y).toReal = k y := ENNReal.toReal_ofReal (scaled_nonneg hρ he _)
  let ν := volume.withDensity w
  have hν : IsProbabilityMeasure ν := by
    constructor
    rw [withDensity_apply w MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (k.continuous.integrable_of_hasCompactSupport
        k.hasCompactSupport) (Eventually.of_forall (scaled_nonneg hρ he)),
      scaled_integral hρ he, ENNReal.ofReal_one]
  have eq : (fun x => ∫ y, k (x-y) • f y) - f =
      fun x => ∫ y, f (x-y) - f x ∂ν := by
    funext x
    have hi : Integrable (fun y => f (x-y)) ν := by
      rw [integrable_withDensity_iff_integrable_smul' hw hw']
      simp_rw [hwk]
      exact k.hasCompactSupport.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        k.continuous (hf.locallyIntegrable hp) x
    rw [Pi.sub_apply, integral_sub hi (integrable_const _), integral_const,
      probReal_univ, one_smul, integral_withDensity_eq_integral_toReal_smul hw hw']
    simp_rw [hwk]
    rw [← integral_sub_left_eq_self (fun y => k (x-y) • f y) volume x]
    simp
  rw [eq]
  apply average_bound hp ht ν (fun x y => f (x-y) - f x)
  · exact (hm.comp_measurable (measurable_fst.sub measurable_snd)).sub
      (hm.comp_measurable measurable_fst)
  · apply (ae_withDensity_iff hw).mpr
    refine Eventually.of_forall fun y hy => hs (closedBall_subset_closedBall
      (le_of_lt heδ) (scaled_support ℝ hρ he (subset_closure ?_)))
    intro hz
    exact hy (by simp [w, k, hz])

theorem mollifyLp {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {U : Opens (Cn n)} (ρ : GlobalTest n ℝ) (hρ : ProbabilityKernel ρ)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (ht : p < ⊤) (f : Cn n → E) (hf : memLocalLp U p f) :
    tendstoLocalLp U p (fun ε z =>
      ∫ y, scaledKernel ℝ ρ ε (z - y) • f y ∂lebesgueVolume n) (𝓝[>] (0 : ℝ)) f := by
  refine ⟨hf, ?_⟩
  intro K hc hu
  obtain ⟨δ, hd, hs⟩ := hc.exists_cthickening_subset_open U.isOpen hu
  let A := cthickening δ K
  have hA : IsCompact A := hc.cthickening
  have hcut : MemLp (A.indicator f) p volume :=
    (memLp_indicator_iff_restrict hA.measurableSet.nullMeasurableSet).mpr (hf A hA hs)
  let g := hcut.aestronglyMeasurable.mk (A.indicator f)
  have heg : A.indicator f =ᵐ[volume] g := hcut.aestronglyMeasurable.ae_eq_mk
  have hg := (memLp_congr_ae heg).mp hcut
  let F := fun (u : Cn n → E) ε (x : Cn n) =>
    ∫ y, scaledKernel ℝ ρ ε (x-y) • u y
  let μ := (volume : Measure (Cn n)).restrict K
  have hlim : Tendsto (fun ε => eLpNorm (F f ε - f) p μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro b hb
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hd), ENNReal.tendsto_nhds_zero.mp
        (global_limit hρ hp ht hg hcut.aestronglyMeasurable.stronglyMeasurable_mk) b hb] with ε he heδ hε
    have eq : F f ε - f =ᵐ[μ] F g ε - g := by
      filter_upwards [ae_restrict_mem hc.measurableSet, ae_restrict_of_ae heg] with x hx hxg
      rw [Pi.sub_apply, Pi.sub_apply, ← hxg, Set.indicator_of_mem
        (show x ∈ A from mem_cthickening_of_dist_le x x δ K hx (by simpa using hd.le))]
      congr 1
      apply integral_congr_ae
      filter_upwards [heg] with y hy
      by_cases h : scaledKernel ℝ ρ ε (x-y) = 0
      · simp [h]
      have hm := scaled_support ℝ hρ he (subset_closure (show x-y ∈
        Function.support (scaledKernel ℝ ρ ε) from h))
      rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm] at hm
      have hyA : y ∈ A := mem_cthickening_of_dist_le y x δ K hx (hm.trans (le_of_lt heδ))
      rw [← hy, Set.indicator_of_mem hyA]
    rw [eLpNorm_congr_ae eq]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hε
  refine ⟨?_, hlim⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hlim 1 zero_lt_one] with ε he
  have hfin := lt_of_le_of_lt he ENNReal.one_lt_top
  have hmem : MemLp (F f ε - f) p μ :=
    hfin
  have hadd := hmem.add (hf K hc hu)
  rw [sub_add_cancel] at hadd
  exact hadd

theorem fixed_support_near (k : GlobalTest n F) {z : Cn n}
    (hz : z ∈ convolutionDomain U k) :
    ∃ K : Compacts (Cn n), (K : Set (Cn n)) ⊆ U ∧
      ∀ᶠ x in 𝓝 z, (fun y => x-y) ⁻¹' tsupport k ⊆ K := by
  let S := (fun y => z-y) ⁻¹' tsupport k
  have hc : IsCompact S := (Homeomorph.subLeft z).isCompact_preimage.mpr k.hasCompactSupport
  obtain ⟨δ, hd, hs⟩ := hc.exists_cthickening_subset_open U.isOpen hz
  refine ⟨⟨cthickening δ S, hc.cthickening⟩, hs, ?_⟩
  filter_upwards [closedBall_mem_nhds z hd] with x hx
  intro y hy
  apply mem_cthickening_of_dist_le y (z-(x-y)) δ S
  · change z - (z - (x-y)) ∈ tsupport k
    rwa [sub_sub_cancel]
  · rw [dist_eq_norm, show y - (z-(x-y)) = x-z by abel, ← dist_eq_norm]
    exact hx

theorem domain_open (k : GlobalTest n F) : IsOpen (convolutionDomain U k) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨K, hu, hk⟩ := fixed_support_near k hz
  exact hk.mono fun _ hx => hx.trans hu


local notation "∞ₛ" => (↑(⊤ : ℕ∞) : WithTop ℕ∞)

-- Swap a fixed directional derivative past the iterated derivative one step at a time.
private theorem jet_direction {f : Cn n → F} (hf : ContDiff ℝ ∞ₛ f)
    (v : Cn n) (m : ℕ) :
    iteratedFDeriv ℝ m (fun y => fderiv ℝ f y v) =
      fun y => fderiv ℝ (iteratedFDeriv ℝ m f) y v := by
  have hd (j : ℕ) : ContDiff ℝ ∞ₛ (iteratedFDeriv ℝ j f) :=
    hf.iteratedFDeriv_right (by simp)
  induction m with
  | zero =>
    funext x
    ext a
    rw [← fderiv_continuousMultilinear_apply_const_apply
      ((hd 0).differentiable (by simp) x)]
    simp
  | succ m ih =>
    funext x
    ext a
    rw [iteratedFDeriv_succ_apply_left, ih,
      ← fderiv_continuousMultilinear_apply_const_apply
        ((hd (m+1)).differentiable (by simp) x)]
    simp_rw [iteratedFDeriv_succ_apply_left]
    have hd' : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ m f)) x :=
      ((hd m).fderiv_right (m := 1) (by simp)).differentiable (by simp) x
    rw [← fderiv_continuousMultilinear_apply_const_apply
      (hd'.clm_apply (differentiableAt_const v))]
    rw [fderiv_continuousMultilinear_apply_const_apply (hd'.clm_apply (differentiableAt_const v)),
      fderiv_continuousMultilinear_apply_const_apply (hd'.clm_apply (differentiableAt_const (a 0)))]
    simp only [fderiv_clm_apply hd' (differentiableAt_const v), fderiv_clm_apply hd' (differentiableAt_const (a 0)), fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    rw [((hd m).contDiffAt (x := x)).isSymmSndFDerivAt (by simp) (a 0) v]

private theorem uniform_remainder {f : Cn n → E} (hf : ContDiff ℝ ∞ₛ f)
    (hc : HasCompactSupport f) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ h in 𝓝 (0 : Cn n), ∀ y,
      ‖f (y-h) - f y + fderiv ℝ f y h‖ ≤ b * ‖h‖ := by
  have hu := (hc.fderiv ℝ).uniformContinuous_of_continuous (hf.continuous_fderiv (by simp))
  obtain ⟨δ, hd, he⟩ := Metric.uniformContinuous_iff.mp hu b hb
  filter_upwards [ball_mem_nhds (0 : Cn n) hd] with h hh
  intro y
  have hy : y-h ∈ ball y δ := by simpa [mem_ball, dist_eq_norm] using hh
  have H := (convex_ball y δ).norm_image_sub_le_of_norm_fderiv_le' (φ := fderiv ℝ f y) (C := b)
    (fun x _ => hf.differentiable (by simp) x)
    (fun x hx => by simpa only [dist_eq_norm] using (he (show dist x y < δ from hx)).le) (mem_ball_self hd) hy
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using H

open ContDiffMapSupportedIn in
private theorem fixed_limit {ι : Type} {l : Filter ι} {K : Compacts (Cn n)}
    (g : ι → ContDiffMapSupportedIn (Cn n) F ⊤ K)
    (hg : ∀ m : ℕ, ∀ b : ℝ, 0 < b → ∀ᶠ i in l, ∀ y,
      ‖iteratedFDeriv ℝ m (g i) y‖ ≤ b) : Tendsto g l (𝓝 0) := by
  rw [(isUniformEmbedding_pi_structureMapCLM ℝ).isInducing.tendsto_nhds_iff,
    map_zero, tendsto_pi_nhds]
  intro m
  change Tendsto (fun i => structureMapCLM ℝ ⊤ m (g i)) l (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro b hb
  filter_upwards [hg m (b/2) (half_pos hb)] with i hi
  refine lt_of_eq_of_lt (dist_zero_right (structureMapCLM ℝ ⊤ m (g i))) ?_
  apply lt_of_le_of_lt _ (half_lt_self hb)
  rw [BoundedContinuousFunction.norm_le (half_pos hb).le, structureMapCLM_top_apply]
  exact hi


private theorem distribution_limit {ι : Type} {l : Filter ι} {K : Compacts (Cn n)}
    (T : ScalarDistribution U F) (hu : (K : Set (Cn n)) ⊆ U) (g : ι → SmoothTest U F)
    (hs : ∀ᶠ i in l, tsupport (g i) ⊆ K)
    (hg : ∀ m : ℕ, ∀ b : ℝ, 0 < b → ∀ᶠ i in l, ∀ y,
      ‖iteratedFDeriv ℝ m (g i) y‖ ≤ b) : Tendsto (fun i => T (g i)) l (𝓝 0) := by
  classical
  let a : ι → ContDiffMapSupportedIn (Cn n) F ⊤ K := fun i =>
    if h : tsupport (g i) ⊆ K then
      .of_support_subset (g i).contDiff (subset_closure.trans h) else 0
  have ha : Tendsto a l (𝓝 0) := by
    apply fixed_limit
    intro m b hb
    filter_upwards [hs, hg m b hb] with i hi hi'
    dsimp [a]
    rw [dite_eq_left hi]
    exact hi'
  have ht := ((T.comp (TestFunction.ofSupportedInCLM F hu)).continuous.tendsto 0).comp ha
  rw [map_zero] at ht
  apply ht.congr'
  filter_upwards [hs] with i hi
  simp only [Function.comp_apply, a, dite_eq_left hi]
  rfl

private theorem dir_support (φ : SmoothTest U F) (v : Cn n) :
    tsupport (TestFunction.lineDerivCLM F v φ : SmoothTest U F) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro y hy
  apply tsupport_fderiv_subset ℝ
  apply subset_closure
  intro he
  apply hy
  rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le φ le_top, he]
  rfl

private def directionMap (T : ScalarDistribution U F) (φ : SmoothTest U F) : Cn n →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => -T (TestFunction.lineDerivCLM F v φ)
      map_add' := by intros; rw [TestFunction.lineDerivCLM_add]; simp [add_comm]
      map_smul' := by intros; rw [TestFunction.lineDerivCLM_smul]; simp }


private theorem remainder_bound (φ : SmoothTest U F) (m : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ h in 𝓝 (0 : Cn n), ∀ ψ : SmoothTest U F, (∀ y, ψ y = φ (y-h)) →
      ∀ y, ‖iteratedFDeriv ℝ m
        (‖h‖⁻¹ • (ψ - φ + (TestFunction.lineDerivCLM F h φ : SmoothTest U F)) :
          SmoothTest U F) y‖ ≤ b := by
  have hd : ContDiff ℝ ∞ₛ (iteratedFDeriv ℝ m φ) := φ.contDiff.iteratedFDeriv_right (by simp)
  filter_upwards [uniform_remainder hd (φ.hasCompactSupport.iteratedFDeriv m) hb] with h hh
  intro ψ hψ y
  let D : SmoothTest U F := TestFunction.lineDerivCLM F h φ
  have hD : ⇑D = fun y => fderiv ℝ φ y h := by
    funext x
    unfold D
    rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.fderivCLM_apply_of_le φ le_top]
  have H (a : SmoothTest U F) : ContDiffAt ℝ (m : WithTop ℕ∞) a y :=
    a.contDiff.contDiffAt.of_le (by simp)
  rw [FunLike.coe_smul, iteratedFDeriv_const_smul_apply (H (ψ-φ+D)),
    FunLike.coe_add, iteratedFDeriv_add_apply (H (ψ-φ)) (H D),
    FunLike.coe_sub, iteratedFDeriv_sub_apply (H ψ) (H φ),
    show ⇑ψ = fun y => φ (y-h) from funext hψ, iteratedFDeriv_comp_sub,
    hD, jet_direction φ.contDiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases h0 : h = 0
  · simp [h0, hb.le]
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr h0), mul_comm]
  exact hh y

theorem smoothBy_eq (T : ScalarDistribution U F) (k : GlobalTest n F)
    {z : Cn n} (hz : z ∈ convolutionDomain U k) :
    smoothBy T k z = T (reflectedTest U k z hz) := by
  unfold smoothBy
  rw [dite_eq_left hz]
  rfl

private theorem smoothBy_derivative (T : ScalarDistribution U F) (k : GlobalTest n F)
    {z : Cn n} (hz : z ∈ convolutionDomain U k) :
    HasFDerivAt (smoothBy T k) (directionMap T (reflectedTest U k z hz)) z := by
  classical
  obtain ⟨K, hu, hk⟩ := fixed_support_near k hz
  let φ := reflectedTest U k z hz
  let ψ : Cn n → SmoothTest U F := fun x =>
    if h : x ∈ convolutionDomain U k then reflectedTest U k x h else 0
  have supp (x) (hx : (fun y => x-y) ⁻¹' tsupport k ⊆ K) :
      tsupport (reflectedTest U k x (hx.trans hu)) ⊆ K := by
    change tsupport (k ∘ (Homeomorph.subLeft x)) ⊆ K
    rw [tsupport_comp_eq_preimage]
    exact hx
  have hs : tsupport φ ⊆ K := supp z hk.self_of_nhds
  let g : Cn n → SmoothTest U F := fun x =>
    ‖x-z‖⁻¹ • (ψ x - φ + TestFunction.lineDerivCLM F (x-z) φ)
  have ht : Tendsto (fun x => T (g x)) (𝓝 z) (𝓝 0) := by
    apply distribution_limit T hu
    · filter_upwards [hk] with x hx
      have hψ : tsupport (ψ x) ⊆ K := by
        dsimp [ψ]
        rw [dite_eq_left (show x ∈ convolutionDomain U k from hx.trans hu)]
        exact supp x hx
      apply (tsupport_smul_subset_right (fun _ => ‖x-z‖⁻¹)
        (⇑(ψ x - φ + (TestFunction.lineDerivCLM F (x-z) φ : SmoothTest U F)))).trans
      apply (tsupport_add (⇑(ψ x - φ))
        (⇑(TestFunction.lineDerivCLM F (x-z) φ : SmoothTest U F))).trans
      exact Set.union_subset ((tsupport_sub _ _).trans (Set.union_subset hψ hs))
        ((dir_support φ _).trans hs)
    · intro m b hb
      have hsub : Tendsto (fun x => x-z) (𝓝 z) (𝓝 (0 : Cn n)) := by
        simpa using (continuousAt_id (x := z)).sub_const z
      filter_upwards [hk, hsub.eventually (remainder_bound φ m hb)] with x hx hr
      apply hr (ψ x)
      intro y
      dsimp [ψ]
      rw [dite_eq_left (show x ∈ convolutionDomain U k from hx.trans hu)]
      change k (x-y) = k (z-(y-(x-z)))
      congr 1
      abel
  rw [hasFDerivAt_iff_tendsto]
  have hn := ht.norm
  rw [norm_zero] at hn
  apply hn.congr'
  filter_upwards [hk] with x hx
  rw [smoothBy_eq T k (show x ∈ convolutionDomain U k from hx.trans hu), smoothBy_eq T k hz]
  change ‖T (g x)‖ = ‖x-z‖⁻¹ * ‖_ - _ - -T (TestFunction.lineDerivCLM F (x-z) φ)‖
  simp [g, ψ, show x ∈ convolutionDomain U k from hx.trans hu, φ, -smul_add, norm_smul]

private theorem reflected_direction (k : GlobalTest n F) (v : Cn n) {z : Cn n}
    (hz : z ∈ convolutionDomain U k) :
    ∃ hz' : z ∈ convolutionDomain U (TestFunction.lineDerivCLM F v k : GlobalTest n F),
      reflectedTest U (TestFunction.lineDerivCLM F v k) z hz' =
        -(TestFunction.lineDerivCLM F v (reflectedTest U k z hz) : SmoothTest U F) := by
  refine ⟨(Set.preimage_mono (dir_support k v)).trans hz, ?_⟩
  ext y
  change (TestFunction.lineDerivCLM F v k : GlobalTest n F) (z-y) =
    -(TestFunction.lineDerivCLM F v (reflectedTest U k z hz) : SmoothTest U F) y
  rw [TestFunction.lineDerivCLM_eq_fderivCLM, TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le k le_top,
    TestFunction.fderivCLM_apply_of_le (reflectedTest U k z hz) le_top]
  change _ = -(fderiv ℝ (k ∘ (fun y => z-y)) y v)
  rw [fderiv_comp y (k.contDiff.differentiable (by simp) _) (by fun_prop)]
  rw [fderiv_const_sub (f := fun y : Cn n => y) z]
  simp

theorem mollifyInterior (T : ScalarDistribution U F) (k : GlobalTest n F) :
    IsOpen (convolutionDomain U k) ∧
    ContDiffOn ℝ ∞ₛ (smoothBy T k) (convolutionDomain U k) ∧
    ∀ v z, z ∈ convolutionDomain U k →
      lineDeriv ℝ (smoothBy T k) z v = smoothBy (distDeriv v T) k z ∧
      lineDeriv ℝ (smoothBy T k) z v =
        smoothBy T (TestFunction.lineDerivCLM F v k) z := by
  have ho : IsOpen (convolutionDomain U k) := domain_open k
  refine ⟨ho, ?_, ?_⟩
  · apply contDiffOn_infty.mpr
    intro m
    induction m generalizing T with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun z hz => (smoothBy_derivative T k hz).continuousAt.continuousWithinAt
    | succ m ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_apply ho.uniqueDiffOn]
      refine ⟨fun z hz => (smoothBy_derivative T k hz).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      intro v
      apply (ih (distDeriv v T)).congr
      intro z hz
      rw [fderivWithin_of_isOpen ho hz, (smoothBy_derivative T k hz).fderiv,
        smoothBy_eq _ k hz]
      rfl
  · intro v z hz
    obtain ⟨hz', heq⟩ := reflected_direction k v hz
    rw [((smoothBy_derivative T k hz).hasLineDerivAt v).lineDeriv, smoothBy_eq _ k hz,
      smoothBy_eq T _ hz', heq, map_neg]
    exact ⟨rfl, rfl⟩

open ContDiffMapSupportedIn

private def sample (n j : ℕ) : SimpleFunc (Cn n) (Cn n) :=
  SimpleFunc.approxOn id measurable_id Set.univ 0 (Set.mem_univ _) j

private theorem sum_limit [CompleteSpace E] (μ : Measure (Cn n)) [IsFiniteMeasure μ]
    (g : Cn n → E) (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun j => ∑ x ∈ (sample n j).range,
      μ.real (sample n j ⁻¹' {x}) • g x) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have eq (s : SimpleFunc (Cn n) (Cn n)) :
      ∑ x ∈ s.range, μ.real (s ⁻¹' {x}) • g x = ∫ x, g (s x) ∂μ := by
    let a := fun y => (s ⁻¹' {y}).indicator (fun _ => g y)
    have hi (y) : Integrable (a y) μ :=
      (integrable_const _).indicator (s.measurableSet_fiber y)
    have he (x) : g (s x) = ∑ y ∈ s.range, a y x := by
      rw [Finset.sum_eq_single_of_mem (s x) (s.mem_range_self x)]
      · simp [a]
      · intro y _ hy
        simp [a, Ne.symm hy]
    simp_rw [he]
    rw [integral_finsetSum _ (fun y _ => hi y)]
    exact Finset.sum_congr rfl fun y _ =>
      (integral_indicator_const (g y) (s.measurableSet_fiber y)).symm
  simp_rw [eq]
  obtain ⟨b, hb⟩ := hc.exists_bound_of_continuous hg
  apply tendsto_integral_of_dominated_convergence (fun _ => b)
    (fun j => (hg.stronglyMeasurable.comp_measurable (sample n j).measurable).aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall fun x => hb _)
  exact Eventually.of_forall fun x => (hg.tendsto x).comp
    (SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ (0 : Cn n))
      (subset_closure (Set.mem_univ x)))

variable {K : Compacts (Cn n)}
local notation "DK" => ContDiffMapSupportedIn (Cn n) F ⊤ K

private theorem jet_cont {g : Cn n → DK} (hg : Continuous g) (m : ℕ) (y : Cn n) :
    Continuous (fun x => iteratedFDeriv ℝ m (g x) y) := by
  have h := (BoundedContinuousFunction.evalCLM ℝ y).continuous.comp
    ((structureMapCLM ℝ ⊤ m).continuous.comp hg)
  simpa [Function.comp_def, structureMapCLM_top_apply] using h


set_option maxHeartbeats 400000
private theorem clm_int {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Cn n → DK} (hg : Continuous g) (hc : HasCompactSupport g) (L : DK →L[ℝ] V) :
    Integrable (fun x => L (g x)) volume :=
  (L.continuous.comp hg).integrable_of_hasCompactSupport (hc.comp_left (map_zero L))

private theorem ae_cont {V : Type} [NormedAddCommGroup V] {g : Cn n → V} (hg : Continuous g) :
    AEStronglyMeasurable g volume := hg.aestronglyMeasurable

private theorem integral_equiv_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [CompleteSpace E] (e : E ≃ₗᵢ[ℝ] V) {g : Cn n → E}
    (hg : Integrable g volume) (he : (∫ x, e (g x)) = 0) : (∫ x, g x) = 0 := by
  apply e.injective
  rw [map_zero]
  exact (e.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hg).symm.trans he
-- Differentiate the zero integral. The sup norm of the next derivative dominates
-- the integrand uniformly in the evaluation point.
private theorem jet_zero {g : Cn n → DK} (hg : Continuous g) (hc : HasCompactSupport g)
    (hz : ∀ y, (∫ x, g x y) = 0) (m : ℕ) (y : Cn n) :
    (∫ x, iteratedFDeriv ℝ m (g x) y) = 0 := by
  have hi (j : ℕ) (z : Cn n) : Integrable (fun x => iteratedFDeriv ℝ j (g x) z) volume := by
    apply (jet_cont hg j z).integrable_of_hasCompactSupport
    exact hc.comp_left (g := fun f : DK => iteratedFDeriv ℝ j f z) (by simp)
  induction m generalizing y with
  | zero =>
    ext v
    rw [ContinuousMultilinearMap.integral_apply (hi 0 y)]
    simpa using hz y
  | succ m ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => Cn n) F
    let A := fun z x => iteratedFDeriv ℝ m (g x) z
    let B := fun z x => e (iteratedFDeriv ℝ (m+1) (g x) z)
    let b := fun x => ‖structureMapCLM ℝ ⊤ (m+1) (g x)‖
    have hb : Integrable b volume := by
      let hL := structureMapCLM ℝ ⊤ (m+1) (K := K) (F := F)
      have hL_int := clm_int (V := BoundedContinuousFunction (Cn n) (Cn n [×m+1]→L[ℝ] F)) hg hc hL
      exact hL_int.norm
    have hcB : Continuous (B y) := e.continuous.comp (jet_cont hg _ _)
    have hd : HasFDerivAt (fun z => ∫ x, A z x) (∫ x, B y x) y := by
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F := A) (F' := B)
        (s := Set.univ) (bound := b) Filter.univ_mem
        (Eventually.of_forall fun z => (hi m z).aestronglyMeasurable)
        (hi m y) (ae_cont (V := Cn n →L[ℝ] Cn n [×m]→L[ℝ] F) hcB) _ hb
      · refine Eventually.of_forall fun x z _ => ?_
        have hd := ((g x).contDiff.differentiable_iteratedFDeriv (m := m) (by exact_mod_cast (WithTop.coe_lt_top m : (m : ℕ∞) < ⊤)) z).hasFDerivAt
        simpa [A, B, e, iteratedFDeriv_succ_eq_comp_left] using hd
      · refine Eventually.of_forall fun x z _ => ?_
        unfold B b
        rw [LinearIsometryEquiv.norm_map]
        simpa only [structureMapCLM_top_apply] using
          (structureMapCLM ℝ ⊤ (m+1) (g x)).norm_coe_le_norm z
    have he : (∫ x, B y x) = 0 := by
      have heq : (fun z => ∫ x, A z x) = fun _ => (0 : Cn n [×m]→L[ℝ] F) := funext ih
      rw [heq] at hd
      exact hd.unique (hasFDerivAt_const _ _)
    exact integral_equiv_zero (V := Cn n →L[ℝ] Cn n [×m]→L[ℝ] F) e (hi (m+1) y) he

-- Approximate the parameter by simple functions. The same finite sums work
-- for the distribution and every derivative in the fixed-support topology.
private theorem integral_zero {g : Cn n → DK} (hg : Continuous g) (hc : HasCompactSupport g)
    (hz : ∀ y, (∫ x, g x y) = 0) (T : DK →L[ℝ] F) :
    (∫ x, T (g x)) = 0 := by
  let μ := (volume : Measure (Cn n)).restrict (tsupport g)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hc.isCompact.measure_lt_top⟩
  let a := fun j => ∑ x ∈ (sample n j).range, μ.real (sample n j ⁻¹' {x}) • g x
  have lim {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (L : DK →L[ℝ] V) : Tendsto (fun j => L (a j)) atTop (𝓝 (∫ x, L (g x))) := by
    have h := sum_limit μ (L ∘ g) (L.continuous.comp hg) (hc.comp_left (map_zero L))
    have eq : (∫ x, L (g x) ∂μ) = ∫ x, L (g x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, map_zero]
    rw [← eq]
    simpa only [a, map_sum, map_smul, Function.comp_apply] using h
  have ha : Tendsto a atTop (𝓝 0) := by
    rw [(isUniformEmbedding_pi_structureMapCLM ℝ).isInducing.tendsto_nhds_iff,
      map_zero, tendsto_pi_nhds]
    intro m
    let L := structureMapCLM ℝ ⊤ m (K := K) (F := F)
    have h := lim (V := BoundedContinuousFunction (Cn n) (Cn n [×m]→L[ℝ] F)) L
    have he : (∫ x, L (g x)) = 0 := by
      ext y : 1
      have hi := clm_int (V := BoundedContinuousFunction (Cn n) (Cn n [×m]→L[ℝ] F)) hg hc L
      refine (ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (Fₗ := Cn n [×m]→L[ℝ] F) (BoundedContinuousFunction.evalCLM ℝ y) hi).symm.trans ?_
      simpa [L, structureMapCLM_top_apply] using jet_zero hg hc hz m y
    rw [he] at h
    exact h
  exact tendsto_nhds_unique (lim T) (by simpa only [Function.comp_def, map_zero] using (T.continuous.tendsto 0).comp ha)

private theorem weighted_family (a f : Cn n → F) (ha : Continuous a) (hca : HasCompactSupport a)
    (hf : ContDiff ℝ ∞ₛ f) (hcf : HasCompactSupport f)
    (hs : ∀ x y, a x ≠ 0 → f (y-x) ≠ 0 → y ∈ K) :
    ∃ g : Cn n → DK, Continuous g ∧ HasCompactSupport g ∧
      ∀ x y, g x y = a x * f (y-x) := by
  let g : Cn n → DK := fun x => .of_support_subset
    ((hf.comp (contDiff_id.sub contDiff_const : ContDiff ℝ ∞ₛ (fun y => y-x))).const_smul (a x))
    (by
      intro y hy
      apply hs x y
      · intro e
        exact hy (by simp [e])
      · intro e
        exact hy (by simp [e]))
  refine ⟨g, ?_, ?_, fun _ _ => rfl⟩
  · rw [ContDiffMapSupportedIn.continuous_iff_comp]
    intro m
    let J := iteratedFDeriv ℝ m f
    have hj : Continuous J := hf.continuous_iteratedFDeriv (by simp)
    have hC : HasCompactSupport J := hcf.iteratedFDeriv m
    obtain ⟨C, hC'⟩ := hC.exists_bound_of_continuous hj
    let A := fun x : Cn n => BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y => J (y-x)) (hj.comp (continuous_id.sub continuous_const)) C (fun _ => hC' _)
    have hA : Continuous A := by
      apply Metric.continuous_iff.mpr
      intro x b hb
      obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuous_iff.mp
        (hC.uniformContinuous_of_continuous hj) _ (half_pos hb)
      refine ⟨δ, hd, fun y hy => lt_of_le_of_lt ?_ (half_lt_self hb)⟩
      apply (BoundedContinuousFunction.dist_le (half_pos hb).le).mpr
      intro z
      exact (hu (show dist (z-y) (z-x) < δ by rw [dist_eq_norm, show z-y-(z-x) = x-y by abel, ← dist_eq_norm, dist_comm]; exact hy)).le
    apply (ha.smul hA).congr
    intro x
    ext y : 1
    rw [Function.comp_apply, structureMapCLM_top_apply]
    change a x • J (y-x) = iteratedFDeriv ℝ m (a x • (fun y => f (y-x))) y
    have hd : ContDiff ℝ ∞ₛ (fun y => f (y-x)) := hf.comp (contDiff_id.sub contDiff_const)
    rw [iteratedFDeriv_const_smul_apply (hd.contDiffAt.of_le (by simp)), iteratedFDeriv_comp_sub]
  · apply hca.mono
    intro x hx he
    apply hx
    ext y
    change a x * f (y-x) = 0
    simp [he]

open scoped Filter in
private theorem small_shifts (T : ScalarDistribution U F) (hu : (K : Set (Cn n)) ⊆ U)
    (S : Set (SmoothTest U F)) (hs : ∀ φ ∈ S, tsupport φ ⊆ K)
    (hb : ∀ m : ℕ, ∃ C : ℝ, ∀ φ ∈ S, ∀ x, ‖iteratedFDeriv ℝ m φ x‖ ≤ C)
    {b : ℝ} (hb' : 0 < b) :
    ∀ᶠ x in 𝓝 (0 : Cn n), ∀ φ ∈ S, ∀ ψ : SmoothTest U F, tsupport ψ ⊆ K →
      (∀ y, ψ y = φ (y-x)) → ‖T ψ - T φ‖ < b := by
  let P : Set (Cn n × SmoothTest U F × SmoothTest U F) :=
    {p | p.2.1 ∈ S ∧ tsupport p.2.2 ⊆ K ∧ ∀ y, p.2.2 y = p.2.1 (y-p.1)}
  let l := (𝓝 (0 : Cn n) ×ˢ 𝓟 (Set.univ : Set (SmoothTest U F × SmoothTest U F))) ⊓ 𝓟 P
  let g := fun p : Cn n × SmoothTest U F × SmoothTest U F => p.2.2 - p.2.1
  have h : Tendsto (fun p => T (g p)) l (𝓝 0) := by
    apply distribution_limit T hu
    · rw [eventually_inf_principal]
      exact Eventually.of_forall fun p hp =>
        (tsupport_sub _ _).trans (Set.union_subset hp.2.1 (hs _ hp.1))
    intro m r hr
    obtain ⟨C,hC⟩ := hb (m+1)
    have ht : Tendsto (fun x : Cn n => C * ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa only [Pi.mul_apply, norm_zero, mul_zero] using! (continuous_const.mul continuous_norm : Continuous (fun x : Cn n => C * ‖x‖)).tendsto 0
    rw [eventually_inf_principal, eventually_prod_principal_iff]
    filter_upwards [ht.eventually (gt_mem_nhds hr)] with x hx
    rintro ⟨φ,ψ⟩ _ ⟨hφ,_,he⟩ y
    change ‖iteratedFDeriv ℝ m (ψ - φ : SmoothTest U F) y‖ ≤ r
    rw [FunLike.coe_sub, iteratedFDeriv_sub_apply
      (ψ.contDiff.contDiffAt.of_le (by simp)) (φ.contDiff.contDiffAt.of_le (by simp)),
      show ⇑ψ = fun y => φ (y-x) from funext he, iteratedFDeriv_comp_sub]
    have hd : ContDiff ℝ ∞ₛ (iteratedFDeriv ℝ m φ) :=
      φ.contDiff.iteratedFDeriv_right (by simp)
    have H := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd.differentiable (by simp) z)
      (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hC φ hφ z)
      (Set.mem_univ y) (Set.mem_univ (y-x))
    apply le_trans _ (le_of_lt hx)
    simpa using H
  have hh := h.eventually (ball_mem_nhds _ hb')
  rw [eventually_inf_principal, eventually_prod_principal_iff] at hh
  filter_upwards [hh] with x hx
  intro φ hφ ψ hψ he
  simpa [g, mem_ball] using hx (φ,ψ) (Set.mem_univ _) ⟨hφ,hψ,he⟩

-- The two weighted families have equal pointwise integrals by reflection.
-- Their difference therefore integrates to zero against the distribution.
private theorem pairing_bound (T : ScalarDistribution U F) (φ : SmoothTest U F)
    (k : GlobalTest n F) (a : Cn n → ℝ)
    (ha : ∀ x, k x = (a x : F)) (hn : ∀ x, 0 ≤ a x) (hi : Integrable a volume)
    (hm : (∫ x, a x) = 1)
    (hu : (K : Set (Cn n)) ⊆ U)
    (hs : ∀ x y, φ x ≠ 0 → k (x-y) ≠ 0 → y ∈ K)
    {b : ℝ} (_hb : 0 < b)
    (hh : ∀ x, k (-x) ≠ 0 → ∀ ψ : SmoothTest U F, tsupport ψ ⊆ K →
      (∀ y, ψ y = φ (y-x)) → ‖T ψ - T φ‖ < b) :
    ‖(∫ x, φ x * smoothBy T k x) - T φ‖ ≤ b := by
  let r := fun x => k (-x)
  have hr : ContDiff ℝ ∞ₛ r := k.contDiff.comp contDiff_id.neg
  have hc : HasCompactSupport r := k.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)
  obtain ⟨g,cg,sg,eg⟩ := weighted_family (K := K) φ r φ.continuous φ.hasCompactSupport hr hc
    (fun x y hx hy => hs x y hx (by simpa [r] using hy))
  obtain ⟨q,cq,sq,eq⟩ := weighted_family (K := K) r φ hr.continuous hc φ.contDiff
    φ.hasCompactSupport (fun x y hx hy => hs (y-x) y hy (by simpa [r] using hx))
  let L := T.comp (TestFunction.ofSupportedInCLM F hu)
  have hz (y) : (∫ x, (g - q) x y) = 0 := by
    have int {u : Cn n → DK} (cu : Continuous u) (su : HasCompactSupport u) :
        Integrable (fun x => u x y) volume := by
      apply (show Continuous (fun x => u x y) from ?_).integrable_of_hasCompactSupport
      · exact su.comp_left (g := fun f : DK => f y) rfl
      · have h := jet_cont cu 0 y
        simpa [iteratedFDeriv_zero_eq_comp, Function.comp_def] using (continuousMultilinearCurryFin0 ℝ (Cn n) F).continuous.comp h
    change (∫ x, g x y - q x y) = 0
    rw [integral_sub (int cg sg) (int cq sq), sub_eq_zero]
    rw [← integral_sub_left_eq_self (fun x => q x y) volume y]
    simp_rw [eg, eq, sub_sub_cancel, mul_comm (φ _)]
  have he := integral_zero (cg.sub cq) (sg.sub sq) hz (L.restrictScalars ℝ)
  have ig : Integrable (fun x => L (g x)) volume := clm_int cg sg (L.restrictScalars ℝ)
  have iq : Integrable (fun x => L (q x)) volume := clm_int cq sq (L.restrictScalars ℝ)
  change (∫ x, L (g x - q x)) = 0 at he
  simp_rw [map_sub] at he
  rw [integral_sub ig iq, sub_eq_zero] at he
  have hg (x) : φ x * smoothBy T k x = L (g x) := by
    change _ = T (TestFunction.ofSupportedIn hu (g x))
    by_cases hx : φ x = 0
    · have zero : g x = 0 := by ext y; simp [eg, hx]
      rw [hx, zero_mul, zero]
      exact (map_zero (T.comp (TestFunction.ofSupportedInCLM F hu))).symm
    have hd : x ∈ convolutionDomain U k := by
      intro y hy
      apply hu
      have heq : tsupport (g x) = (fun z => x-z) ⁻¹' tsupport k := by
        rw [show ⇑(g x) = fun z => φ x * k (x-z) by funext z; simp [eg,r]]
        change closure (Function.support _) = _
        rw [show Function.support (fun z => φ x * k (x-z)) =
          Function.support (k ∘ Homeomorph.subLeft x) by ext z; simp [Function.mem_support,hx]]
        exact tsupport_comp_eq_preimage _ _
      exact (g x).tsupport_subset (heq.symm ▸ hy)
    rw [smoothBy_eq T k hd, ← smul_eq_mul, ← map_smul]
    congr 1
    ext y
    change φ x * k (x-y) = g x y
    simp [eg,r]
  simp_rw [hg]
  rw [he]
  have ia : Integrable (fun x => a (-x)) volume := hi.comp_neg
  have ma : (∫ x, a (-x)) = 1 := (integral_neg_eq_self a volume).trans hm
  have ic : Integrable (fun x => a (-x) • T φ) volume := ia.smul_const _
  rw [show (∫ x, L (q x)) - T φ = ∫ x, L (q x) - a (-x) • T φ by
    rw [integral_sub iq ic, integral_smul_const, ma, one_smul]]
  apply le_trans (norm_integral_le_of_norm_le (ia.mul_const b) ?_)
  · rw [integral_mul_const, ma, one_mul]
  apply Eventually.of_forall
  intro x
  let ψ := TestFunction.ofSupportedIn hu (q x)
  change ‖T ψ - a (-x) • T φ‖ ≤ a (-x) * b
  by_cases hx : k (-x) = 0
  · have h0 : a (-x) = 0 := by simpa [ha] using hx
    have hψ : ψ = 0 := by ext y; change q x y = 0; simp [eq,r,hx]
    simp [h0,hψ]
  let χ := (k (-x))⁻¹ • ψ
  have hχ : tsupport χ ⊆ K :=
    (tsupport_smul_subset_right (fun _ => (k (-x))⁻¹) (⇑ψ)).trans (q x).tsupport_subset
  have hχ' (y) : χ y = φ (y-x) := by
    change (k (-x))⁻¹ * q x y = _
    rw [eq, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  have hψ : ψ = a (-x) • χ := by
    rw [RCLike.real_smul_eq_coe_smul (K := F)]
    simp [← ha,χ,hx]
  rw [hψ, show T (a (-x) • χ) = a (-x) • T χ from (T.restrictScalars ℝ).map_smul _ _, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn _)]
  exact mul_le_mul_of_nonneg_left (hh x hx χ hχ hχ').le (hn _)

theorem mollifyTests (T : ScalarDistribution U F) (ρ : GlobalTest n ℝ)
    (hρ : ProbabilityKernel ρ) (A : Set (Cn n)) (hc : IsCompact A) (hu : A ⊆ U) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), A ⊆ convolutionDomain U (scaledKernel F ρ ε)) ∧
    ∀ (S : Set (SmoothTest U F)), (∀ φ ∈ S, tsupport φ ⊆ A) →
      (∀ m : ℕ, ∃ C : ℝ, ∀ φ ∈ S, ∀ x, ‖iteratedFDeriv ℝ m φ x‖ ≤ C) →
      TendstoUniformlyOn (fun ε φ =>
        ∫ x, φ x * smoothBy T (scaledKernel F ρ ε) x ∂lebesgueVolume n)
        (fun φ => T φ) (𝓝[>] (0 : ℝ)) S := by
  refine ⟨eventually_domain F hρ hc hu, ?_⟩
  intro S hs hb
  obtain ⟨δ, hd, hδ⟩ := hc.exists_cthickening_subset_open U.isOpen hu
  let K : Compacts (Cn n) := ⟨cthickening δ A,hc.cthickening⟩
  have hK : A ⊆ K := self_subset_cthickening A
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro b hb'
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.eventually_iff.mp
    (small_shifts (K := K) T hδ S (fun φ hφ => (hs φ hφ).trans hK) hb (half_pos hb'))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (lt_min hd hr))] with ε he hε
  intro φ hφ
  rw [dist_comm, dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hb')
  have ht : ε < min δ r := hε
  apply pairing_bound (K := K) T φ (scaledKernel F ρ ε) (scaledKernel ℝ ρ ε)
    _ (scaled_nonneg hρ he) ((scaledKernel ℝ ρ ε).continuous.integrable_of_hasCompactSupport
      (scaledKernel ℝ ρ ε).hasCompactSupport) (scaled_integral hρ he) hδ _ (half_pos hb')
  · intro x hx
    have hm := scaled_support F hρ he (subset_closure (show -x ∈
      Function.support (scaledKernel F ρ ε) from hx))
    exact h (closedBall_subset_closedBall (lt_min_iff.mp ht).2.le
      (show x ∈ closedBall (0 : Cn n) ε by simpa [mem_closedBall] using hm)) φ hφ
  · intro x
    rw [scaled_apply he, scaled_real he, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]
  · intro x y hx hy
    have hm := scaled_support F hρ he (subset_closure (show x-y ∈
      Function.support (scaledKernel F ρ ε) from hy))
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm] at hm
    exact mem_cthickening_of_dist_le y x δ A (hs φ hφ (subset_closure hx))
      (hm.trans (lt_min_iff.mp ht).1.le)


/-- Distributional convergence on an arbitrary individual test function. -/
theorem mollifyTest (T : ScalarDistribution U F) (ρ : GlobalTest n ℝ)
    (hρ : ProbabilityKernel ρ) (φ : SmoothTest U F) :
    Tendsto (fun ε => ∫ x, φ x * smoothBy T (scaledKernel F ρ ε) x ∂lebesgueVolume n)
      (𝓝[>] (0 : ℝ)) (𝓝 (T φ)) := by
  refine ((mollifyTests T ρ hρ _ φ.hasCompactSupport φ.tsupport_subset).2
    {φ} (by simp) ?_).tendsto_at (Set.mem_singleton φ)
  intro m
  obtain ⟨C,hC⟩ := (φ.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
    (φ.contDiff.continuous_iteratedFDeriv (by simp))
  refine ⟨C, ?_⟩
  simpa using hC

end FourVolumes.AN05.Mollify
