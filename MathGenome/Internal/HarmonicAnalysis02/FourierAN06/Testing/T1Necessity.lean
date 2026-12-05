import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ConstantTests
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.CubeBMO
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.T1Necessity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.MetricSpace.Thickening
import Batteries.Tactic.OpenPrivate

/-! # Necessity in the David–Journé criterion

The off-support identity is proved by approximating within each compact
neighborhood of a compact support and then shrinking those neighborhoods.
For the constant tests we work on balls and use the ball–cube equivalence
to recover the chapter's cube BMO convention.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace FourierAN06.Testing

open Specs.AN06.Fourier (L2)
open Specs.AN06.SingularIntegrals (OffSupport Operator zeroDiagonal)
open Specs.FourierAN06.Testing (testToL2)

noncomputable section

variable {d : ℕ}

/-- A bounded (L^2) operator agrees with the form on all test pairs. -/
abbrev IsL2Realization {d : ℕ} (T : TestForm d) (S : Operator d) : Prop :=
  Specs.FourierAN06.Testing.IsL2Realization T S

private theorem test_memLp (f : Test d) : MemLp (f : Euclidean d → ℂ) 2 volume :=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

private theorem testToL2_ae (f : Test d) : (testToL2 f : Euclidean d → ℂ) =ᵐ[volume] f :=
  (test_memLp f).coeFn_toLp

private theorem inner_testToL2 (g : Test d) (u : L2 d) :
    ⟪testToL2 g, u⟫_ℂ = ∫ x, u x * star (g x) ∂volume := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testToL2_ae g] with x hx
  rw [hx]
  rfl

private theorem volumeReal_ball_scale (x : Euclidean d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ d * volume.real (ball (0 : Euclidean d) 1) := by
  simp only [measureReal_def, Measure.addHaar_ball_of_pos volume x hr,
    show Module.finrank ℝ (Euclidean d) = d from finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

private theorem norm_toLp_le_indicator {f : Euclidean d → ℂ}
    (hf : MemLp f 2 volume) {E : Set (Euclidean d)} (hE : MeasurableSet E)
    (hfin : volume E ≠ ∞) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂volume, ‖f x‖ ≤ E.indicator (fun _ => C) x) :
    ‖hf.toLp f‖ ≤ C * Real.sqrt (volume.real E) := by
  have hm := eLpNorm_mono_ae_real (p := 2) hf.aestronglyMeasurable h
  rw [eLpNorm_indicator_const hE.nullMeasurableSet (by norm_num) (by norm_num)] at hm
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono (by finiteness) hm).trans_eq ?_
  simp [ENNReal.toReal_mul, ENNReal.toReal_rpow, measureReal_def,
    Real.sqrt_eq_rpow, Real.enorm_eq_ofReal hC, hC]

private theorem norm_testToL2_of_normalized {N : ℕ} {x : Euclidean d} {r : ℝ}
    {f : Test d} (hf : NormalizedTest N x r f) :
    ‖testToL2 f‖ ≤ Real.sqrt (volume.real (ball x r)) := by
  change ‖(test_memLp f).toLp f‖ ≤ _
  simpa only [one_mul] using
    norm_toLp_le_indicator (test_memLp f) measurableSet_ball measure_ball_ne_top
      (C := 1) zero_le_one (.of_forall fun y => by
        by_cases hy : y ∈ ball x r
        · have h := hf.2 0 (by simp) y
          simpa [hy, coordinateDerivative_zero] using h
        · have hy' : f y = 0 := by
            by_contra hn
            exact hy (hf.1 (subset_tsupport _ hn))
          simp [hy, hy'])

/-- Boundedness on (L^2) gives the weak boundedness estimate using the
order-zero bound on the normalized tests. -/
theorem weakBoundednessOfL2Realization :
    Specs.FourierAN06.Testing.weakBoundednessOfL2RealizationType := by
  intro d T S hS
  let C := ‖S‖ * volume.real (ball (0 : Euclidean d) 1)
  have hC : 0 ≤ C := by positivity
  refine ⟨1, le_rfl, ⟨C, hC⟩, ?_⟩
  intro x r hr f g hf hg
  rw [hS f g]
  change _ ≤ C * r ^ d
  let V := volume.real (ball x r)
  calc
    _ ≤ ‖testToL2 g‖ * ‖S (testToL2 f)‖ := norm_inner_le_norm _ _
    _ ≤ Real.sqrt V * (‖S‖ * Real.sqrt V) :=
      mul_le_mul (norm_testToL2_of_normalized hg)
        ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (norm_testToL2_of_normalized hf) (norm_nonneg _))) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = ‖S‖ * V := by
      rw [show Real.sqrt V * (‖S‖ * Real.sqrt V) = ‖S‖ * (Real.sqrt V) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]
    _ = C * r ^ d := by rw [show V = _ from volumeReal_ball_scale x hr]; simp [C, mul_comm, mul_left_comm]

private theorem adjoint_realizes {T : TestForm d} {S : Operator d}
    (hS : IsL2Realization T S) : IsL2Realization T.adjoint S.adjoint := by
  intro f g
  rw [TestForm.adjoint_apply, hS, ← inner_conj_symm, starRingEnd_apply, star_star]
  exact (ContinuousLinearMap.adjoint_inner_right S _ _).symm

open private measurable_zeroDiagonal pairing_zeroDiagonal from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ConstantTests

private def kernelIntegral (T : StandardKernelForm d) (f : Euclidean d → ℂ) :
    Euclidean d → ℂ :=
  fun x => ∫ y, zeroDiagonal T.kernel x y * f y ∂volume

private theorem kernelIntegral_locallyIntegrable (T : StandardKernelForm d)
    {E : Set (Euclidean d)} (hE : IsCompact E) {f : Euclidean d → ℂ} (hf : Integrable f volume)
    (hs : ∀ᵐ y ∂volume, y ∉ E → f y = 0) :
    LocallyIntegrableOn (kernelIntegral T f) Eᶜ volume := by
  apply (locallyIntegrableOn_iff hE.isClosed.isOpen_compl.isLocallyClosed).2
  intro H hHE hH
  classical
  let f' := hf.aestronglyMeasurable.mk f
  have hff' : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hF : kernelIntegral T f = kernelIntegral T f' := by
    funext x
    exact integral_congr_ae (hff'.mono fun y hy => congrArg (fun z => zeroDiagonal T.kernel x y * z) hy)
  have hm : StronglyMeasurable (kernelIntegral T f) := by
    rw [hF]
    have hmeas : Measurable (fun z : Euclidean d × Euclidean d =>
        zeroDiagonal T.kernel z.1 z.2 * f' z.2) :=
      (measurable_zeroDiagonal T).mul
        (hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd)
    exact hmeas.stronglyMeasurable.integral_prod_right' 
  have hdis : Disjoint H E := Set.disjoint_left.2 fun x hx hy => hHE hx hy
  obtain ⟨δ, hδ, hsep⟩ := Metric.exists_pos_forall_lt_edist hH hE.isClosed hdis
  let D : ℝ := (T.kernelConstant : ℝ) / (δ : ℝ) ^ d
  have hD : 0 ≤ D := by positivity
  have hc : IntegrableOn (fun _ : Euclidean d => D * ∫ y, ‖f y‖ ∂volume) H volume :=
    integrableOn_const hH.measure_ne_top
  refine hc.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hH.measurableSet] with x hx
  unfold kernelIntegral
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hf.norm.const_mul D)
    (hs.mono fun y hy => ?_)
  by_cases hyE : y ∈ E
  · have hdist : (δ : ℝ) < dist x y := by
      rw [dist_edist]
      exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (edist_ne_top x y)).2 (hsep x hx y hyE)
    have hxy : x ≠ y := by
      intro heq
      subst y
      exact (not_lt_of_ge δ.coe_nonneg) (by simpa only [dist_self] using hdist)
    change ‖zeroDiagonal T.kernel x y * f y‖ ≤ D * ‖f y‖
    rw [show zeroDiagonal T.kernel x y = T.kernel x y from ite_eq_right hxy, norm_mul]
    refine mul_le_mul_of_nonneg_right ((T.size x y hxy).trans ?_) (norm_nonneg _)
    rw [← dist_eq_norm]
    exact div_le_div_of_nonneg_left T.kernelConstant.coe_nonneg
      (pow_pos (NNReal.coe_pos.mpr hδ) _) (pow_le_pow_left₀ δ.coe_nonneg hdist.le _)
  · simp [hy hyE]

private theorem ae_eq_of_test_pairing {U : Set (Euclidean d)} (hU : IsOpen U)
    {F G : Euclidean d → ℂ} (hF : LocallyIntegrableOn F U volume)
    (hG : LocallyIntegrableOn G U volume)
    (h : ∀ g : Test d, tsupport (g : Euclidean d → ℂ) ⊆ U →
      (∫ x, F x * star (g x) ∂volume) = ∫ x, G x * star (g x) ∂volume) :
    ∀ᵐ x ∂volume, x ∈ U → F x = G x := by
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hF.sub hG) ?_
  · exact hz.mono fun x hx hxu => sub_eq_zero.mp (hx hxu)
  intro g hgd hgc hgu
  let v : Euclidean d → ℂ := fun x => (g x : ℂ)
  have hv : Function.support v = Function.support g := by
    ext x
    simp [v, Function.mem_support]
  let u : Test d := ⟨v, Complex.ofRealCLM.contDiff.comp hgd, by
    simpa only [HasCompactSupport, tsupport, hv] using hgc, Set.subset_univ _⟩
  have hu : tsupport (u : Euclidean d → ℂ) ⊆ U := by
    change closure (Function.support v) ⊆ U
    rwa [hv]
  have hi (b : Euclidean d → ℂ) (hb : LocallyIntegrableOn b U volume) :
      Integrable (fun x => b x * star (u x)) volume := by
    have hb' := hb.integrableOn_compact_subset hgu hgc
    obtain ⟨C, hC⟩ := u.continuous.bounded_above_of_compact_support u.hasCompactSupport
    have hm : AEStronglyMeasurable (fun x => b x * star (u x))
        (volume.restrict (tsupport g)) :=
      hb'.aestronglyMeasurable.mul (continuous_star.comp u.continuous).aestronglyMeasurable
    have hi' : IntegrableOn (fun x => b x * star (u x)) (tsupport g) volume := by
      refine (hb'.norm.const_mul C).mono' hm (.of_forall fun x => ?_)
      rw [norm_mul, norm_star, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
    have hs : tsupport (fun x => b x * star (u x)) ⊆ tsupport g := by
      refine closure_minimal ?_ isClosed_closure
      intro x hx
      by_contra hx'
      apply hx
      have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport hx'
      change b x * star ((g x : ℂ)) = 0
      simp [hgx]
    exact (integrableOn_iff_integrable_of_support_subset ((subset_tsupport _).trans hs)).mp hi'
  have hfg := h u hu
  have heq : (fun x => g x • (F - G) x) =
      fun x => F x * star (u x) - G x * star (u x) := by
    funext x
    change g x • (F x - G x) = F x * star ((g x : ℂ)) - G x * star ((g x : ℂ))
    simp only [Complex.real_smul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [heq, integral_sub (hi F hF) (hi G hG), hfg, sub_self]

private theorem offSupport_test (T : StandardKernelForm d) (S : Operator d)
    (hS : IsL2Realization T.toTestForm S) (f : Test d) :
    ∀ᵐ x ∂volume, x ∉ tsupport (f : Euclidean d → ℂ) →
      S (testToL2 f) x = kernelIntegral T f x := by
  let E := tsupport (f : Euclidean d → ℂ)
  have hE : IsCompact E := f.hasCompactSupport
  have hloc := kernelIntegral_locallyIntegrable T hE
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    (.of_forall fun _ => image_eq_zero_of_notMem_tsupport)
  have hSL : LocallyIntegrable (S (testToL2 f) : Euclidean d → ℂ) volume := by
    apply locallyIntegrable_iff.2
    intro K hK
    exact integrableOn_Lp_of_measure_ne_top _ (by norm_num) hK.measure_ne_top
  apply ae_eq_of_test_pairing hE.isClosed.isOpen_compl (hSL.locallyIntegrableOn Eᶜ) hloc
  intro g hg
  have hsep : SeparatedSupports f g := Set.disjoint_left.mpr fun _ hx hx' => hg hx' hx
  rw [← inner_testToL2, ← hS, show T.toTestForm f g = T f g by rfl,
    T.representation _ _ hsep]
  change kernelPairing T.kernel f g = _
  rw [pairing_zeroDiagonal T hsep]
  apply integral_congr_ae
  exact .of_forall fun x => integral_mul_const _ _

private theorem exists_localized_tests {f : Euclidean d → ℂ}
    (hf : MemLp f 2 volume) {E H : Set (Euclidean d)} (hE : IsClosed E) (hH : IsCompact H)
    (hEH : E ⊆ interior H) (hs : ∀ᵐ y ∂volume, y ∉ E → f y = 0) :
    ∃ u : ℕ → Test d, (∀ n, tsupport (u n : Euclidean d → ℂ) ⊆ H) ∧
      Tendsto (fun n => testToL2 (u n)) atTop (𝓝 (hf.toLp f)) := by
  classical
  obtain ⟨η, hηd, hη01, hηs, hη1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hE hEH
  have hη (y : Euclidean d) : 0 ≤ η y ∧ η y ≤ 1 := hη01 (mem_range_self y)
  have hηt : tsupport η ⊆ H := closure_minimal (hηs ▸ interior_subset) hH.isClosed
  let ε : ℕ → ℝ := fun n => 1 / (↑n + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose v hvK hvd hv using fun n => hf.exist_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num) (hε n)
  let w : ℕ → Euclidean d → ℂ := fun n y => (η y : ℂ) * v n y
  have hwH (n : ℕ) : tsupport (w n) ⊆ H := by
    apply (closure_mono ?_).trans hηt
    intro x hx hx'
    exact hx (by simp [w, hx'])
  let u (n : ℕ) : Test d := ⟨w n, (Complex.ofRealCLM.contDiff.comp hηd).mul (hvd n),
    hH.of_isClosed_subset (isClosed_tsupport _) (hwH n), Set.subset_univ _⟩
  refine ⟨u, hwH, ?_⟩
  have hbound (n : ℕ) : edist (hf.toLp f) (testToL2 (u n)) ≤ ENNReal.ofReal (ε n) := by
    change edist (hf.toLp f) ((test_memLp (u n)).toLp (w n)) ≤ _
    rw [Lp.edist_toLp_toLp]
    refine (eLpNorm_mono_ae ((hf.sub (test_memLp (u n))).aestronglyMeasurable) ?_).trans (hv n)
    filter_upwards [hs] with y hy
    have heq : f y = (η y : ℂ) * f y := by
      by_cases he : y ∈ E
      · simp [(hη1 y).mp he]
      · simp [hy he]
    change ‖f y - (η y : ℂ) * v n y‖ ≤ ‖f y - v n y‖
    rw [show f y - (η y : ℂ) * v n y = (η y : ℂ) * (f y - v n y) by
      rw [mul_sub, ← heq], norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη y).2
  apply EMetric.tendsto_nhds.mpr
  intro δ hδ
  have hc : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    change Tendsto (ENNReal.ofReal ∘ ε) atTop (𝓝 (ENNReal.ofReal 0))
    exact (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [hc.eventually (gt_mem_nhds hδ)] with n hn
  exact (edist_comm _ _).trans_lt ((hbound n).trans_lt hn)

private theorem kernel_section_memLp (T : StandardKernelForm d) {H : Set (Euclidean d)}
    (hH : IsCompact H) {x : Euclidean d} (hx : x ∉ H) :
    MemLp (H.indicator (fun y => star (zeroDiagonal T.kernel x y))) 2 volume := by
  classical
  have hdis : Disjoint ({x} : Set (Euclidean d)) H := disjoint_singleton_left.mpr hx
  obtain ⟨δ, hδ, hsep⟩ := Metric.exists_pos_forall_lt_edist isCompact_singleton hH.isClosed hdis
  let Φ := H.indicator (fun y => star (zeroDiagonal T.kernel x y))
  have ht : tsupport Φ ⊆ H :=
    closure_minimal Set.support_indicator_subset hH.isClosed
  have hΦ : HasCompactSupport Φ := hH.of_isClosed_subset (isClosed_tsupport _) ht
  have hv : Measurable (fun y : Euclidean d => star (zeroDiagonal T.kernel x y)) :=
    continuous_star.measurable.comp ((measurable_zeroDiagonal T).comp
      (measurable_const.prodMk measurable_id))
  refine hΦ.memLp_of_bound (hv.indicator hH.measurableSet).aestronglyMeasurable
    ((T.kernelConstant : ℝ) / (δ : ℝ) ^ d) (.of_forall fun y => ?_)
  change ‖H.indicator (fun y => star (zeroDiagonal T.kernel x y)) y‖ ≤ _
  by_cases hy : y ∈ H
  · have hdist : (δ : ℝ) < dist x y := by
      rw [dist_edist]
      exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (edist_ne_top x y)).2 (hsep x rfl y hy)
    have hxy : x ≠ y := fun h => hx (h ▸ hy)
    rw [indicator_of_mem hy, norm_star,
      show zeroDiagonal T.kernel x y = T.kernel x y from ite_eq_right hxy]
    refine (T.size x y hxy).trans ?_
    rw [← dist_eq_norm]
    exact div_le_div_of_nonneg_left T.kernelConstant.coe_nonneg
      (pow_pos (NNReal.coe_pos.mpr hδ) _) (pow_le_pow_left₀ δ.coe_nonneg hdist.le _)
  · rw [indicator_of_notMem hy, norm_zero]
    positivity

private theorem kernelIntegral_eq_inner (T : StandardKernelForm d) {H : Set (Euclidean d)}
    (hH : IsCompact H) {x : Euclidean d} (hx : x ∉ H) {f : Euclidean d → ℂ}
    (hf : MemLp f 2 volume) (hs : ∀ᵐ y ∂volume, y ∉ H → f y = 0) :
    let Φ := H.indicator (fun y => star (zeroDiagonal T.kernel x y))
    kernelIntegral T f x = ⟪(kernel_section_memLp T hH hx).toLp Φ, hf.toLp f⟫_ℂ := by
  intro Φ
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(kernel_section_memLp T hH hx).coeFn_toLp, hf.coeFn_toLp, hs] with y hΦ hfy hsy
  change zeroDiagonal T.kernel x y * f y =
    (hf.toLp f) y * star ((kernel_section_memLp T hH hx).toLp Φ y)
  rw [hfy, hΦ]
  by_cases hy : y ∈ H
  · rw [indicator_of_mem hy, star_star, mul_comm]
  · simp [hsy hy]

private theorem offSupport_on_compact_neighborhood (T : StandardKernelForm d) (S : Operator d)
    (hS : IsL2Realization T.toTestForm S) {f : Euclidean d → ℂ} (hf : MemLp f 2 volume)
    {E H : Set (Euclidean d)} (hE : IsClosed E) (hH : IsCompact H) (hEH : E ⊆ interior H)
    (hs : ∀ᵐ y ∂volume, y ∉ E → f y = 0) :
    ∀ᵐ x ∂volume, x ∉ H → S (hf.toLp f) x = kernelIntegral T f x := by
  obtain ⟨u, hu, hconv⟩ := exists_localized_tests hf hE hH hEH hs
  obtain ⟨j, hj, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (S.continuous.continuousAt.tendsto.comp hconv)).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x ∂volume, ∀ n, x ∉ tsupport (u n : Euclidean d → ℂ) →
      S (testToL2 (u n)) x = kernelIntegral T (u n) x :=
    ae_all_iff.mpr (fun n => offSupport_test T S hS (u n))
  filter_upwards [hae, hrep] with x hxa hxr hx
  have hci := kernelIntegral_eq_inner T hH hx hf (hs.mono fun _ hy hn =>
    hy (fun hyE => hn (interior_subset (hEH hyE))))
  have hcu (n : ℕ) : kernelIntegral T (u n) x =
      ⟪(kernel_section_memLp T hH hx).toLp
        (H.indicator fun y => star (zeroDiagonal T.kernel x y)), testToL2 (u n)⟫_ℂ :=
    kernelIntegral_eq_inner T hH hx (test_memLp (u n))
      (.of_forall fun _ hn => image_eq_zero_of_notMem_tsupport (fun hm => hn (hu n hm)))
  let v : L2 d := (kernel_section_memLp T hH hx).toLp
    (H.indicator fun y => star (zeroDiagonal T.kernel x y))
  have hlim : Tendsto (fun n => ⟪v, testToL2 (u (j n))⟫_ℂ) atTop
      (𝓝 ⟪v, hf.toLp f⟫_ℂ) :=
    Filter.Tendsto.inner (𝕜 := ℂ) tendsto_const_nhds (hconv.comp hj.tendsto_atTop)
  change kernelIntegral T f x = ⟪v, hf.toLp f⟫_ℂ at hci
  rw [← hci] at hlim
  refine tendsto_nhds_unique hxa (hlim.congr fun n => ?_)
  exact (hcu (j n)).symm.trans (hxr (j n) fun hm => hx (hu (j n) hm)).symm

private theorem offSupport_kernelIntegral (T : StandardKernelForm d) (S : Operator d)
    (hS : IsL2Realization T.toTestForm S) :
    OffSupport S (zeroDiagonal T.kernel) := by
  intro f hf E hE hs
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hsub (n : ℕ) : E ⊆ interior (cthickening (ε n) E) :=
    (self_subset_thickening (hε n) E).trans (thickening_subset_interior_cthickening _ _)
  have hall : ∀ᵐ x ∂volume, ∀ n, x ∉ cthickening (ε n) E →
      S (hf.toLp f) x = kernelIntegral T f x :=
    ae_all_iff.mpr fun n =>
      offSupport_on_compact_neighborhood T S hS hf hE.isClosed hE.cthickening (hsub n) hs
  filter_upwards [hall] with x hx hxE
  have hnot : ∃ n, x ∉ cthickening (ε n) E := by
    by_contra! he
    apply hxE
    rw [← hE.isClosed.closure_eq, closure_eq_iInter_cthickening]
    refine mem_iInter₂.mpr fun δ hδ => ?_
    obtain ⟨n, hn⟩ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)).exists
    exact cthickening_mono hn.le E (he n)
  obtain ⟨n, hn⟩ := hnot
  exact hx n hn

/-- The kernel identity extends to all \(L^2\) functions with compact
almost-everywhere support. -/
theorem offSupportOfL2Realization :
    Specs.FourierAN06.Testing.offSupportOfL2RealizationType := by
  intro d T S hS f hf E hE hs
  filter_upwards [offSupport_kernelIntegral T S hS f hf E hE hs] with x hx hxE
  rw [hx hxE]
  apply integral_congr_ae
  filter_upwards [hs] with y hy
  by_cases hxy : x = y
  · subst y
    simp [hy hxE]
  · rw [show zeroDiagonal T.kernel x y = T.kernel x y from ite_eq_right hxy]

open private scaleCutoff_eventually_eq_one scaleCutoff_norm_le decay decay_nonneg
  decay_integrable integral_star from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ConstantTests

private def centeredTail (T : StandardKernelForm d) (c : Euclidean d) (r : ℝ)
    (x y : Euclidean d) : ℂ := by
  classical
  exact if x ∈ closedBall c r ∧ y ∉ closedBall c (2 * r) then
    zeroDiagonal T.kernel x y - zeroDiagonal T.kernel c y else 0

private theorem measurable_centeredTail (T : StandardKernelForm d) (c : Euclidean d) (r : ℝ) :
    Measurable (fun z : Euclidean d × Euclidean d => centeredTail T c r z.1 z.2) := by
  classical
  have hbase : Measurable (fun z : Euclidean d × Euclidean d => zeroDiagonal T.kernel c z.2) :=
    (measurable_zeroDiagonal T).comp (measurable_const.prodMk measurable_snd)
  have hx : MeasurableSet {z : Euclidean d × Euclidean d | z.1 ∈ closedBall c r} :=
    measurableSet_closedBall.preimage measurable_fst
  have hy : MeasurableSet {z : Euclidean d × Euclidean d | z.2 ∉ closedBall c (2 * r)} :=
    measurableSet_closedBall.compl.preimage measurable_snd
  exact ((measurable_zeroDiagonal T).sub hbase).ite (hx.inter hy) measurable_const

private theorem centeredTail_bound (T : StandardKernelForm d) (c : Euclidean d) {r : ℝ}
    (hr : 0 < r) (x y : Euclidean d) :
    ‖centeredTail T c r x y‖ ≤ ((T.kernelConstant : ℝ) * r ^ T.α) * decay d T.α r (y - c) := by
  have hnon : 0 ≤ (T.kernelConstant : ℝ) * r ^ T.α := by positivity
  by_cases h : x ∈ closedBall c r ∧ y ∉ closedBall c (2 * r)
  · have hx : ‖x - c‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using h.1
    have hy : 2 * r < ‖y - c‖ := by
      simpa only [mem_closedBall, dist_eq_norm, not_le] using h.2
    have hy0 : c ≠ y := by
      intro heq
      rw [← heq, sub_self, norm_zero] at hy
      linarith
    have hxy : x ≠ y := by
      intro heq
      rw [heq] at hx
      linarith
    have hδ : 2 * ‖c - x‖ ≤ ‖c - y‖ := by
      rw [norm_sub_rev c x, norm_sub_rev c y]
      linarith
    have hb := T.firstRegularity c y x hy0 hδ
    rw [norm_sub_rev c x, norm_sub_rev c y] at hb
    rw [centeredTail, ite_eq_left h,
      show zeroDiagonal T.kernel x y = T.kernel x y from ite_eq_right hxy,
      show zeroDiagonal T.kernel c y = T.kernel c y from ite_eq_right hy0,
      norm_sub_rev, decay, ite_eq_left hy, Real.rpow_neg (norm_nonneg _), ← div_eq_mul_inv]
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx T.alpha_pos.le)
        T.kernelConstant.coe_nonneg) (by positivity))
  · rw [centeredTail, ite_eq_right h, norm_zero]
    exact mul_nonneg hnon (decay_nonneg _ _ _)

private theorem centered_decay_integrable (T : StandardKernelForm d) (c : Euclidean d) {r : ℝ}
    (hr : 0 < r) : Integrable (fun y => decay d T.α r (y - c)) volume :=
  (decay_integrable T.dimension_pos T.alpha_pos hr).comp_sub_right c

private theorem centered_decay_integral (T : StandardKernelForm d) (c : Euclidean d) {r : ℝ}
    (hr : 0 < r) :
    r ^ T.α * (∫ y, decay d T.α r (y - c) ∂volume) = ∫ y, decay d T.α 1 y ∂volume := by
  rw [integral_sub_right_eq_self]
  have heq (y : Euclidean d) :
      decay d T.α r y = r ^ (-((d : ℝ) + T.α)) * decay d T.α 1 (r⁻¹ • y) := by
    have hnorm : ‖r⁻¹ • y‖ = ‖y‖ / r := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div]
    have hiff : 2 * (1 : ℝ) < ‖r⁻¹ • y‖ ↔ 2 * r < ‖y‖ := by
      rw [hnorm, lt_div_iff₀ hr, mul_one]
    by_cases hy : 2 * r < ‖y‖
    · have hhy := hiff.mpr hy
      rw [decay, ite_eq_left hy, decay, ite_eq_left hhy, hnorm,
        Real.div_rpow (norm_nonneg _) hr.le, ← mul_div_assoc, mul_comm (r ^ _),
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hr _).ne']
    · rw [decay, ite_eq_right hy, decay, ite_eq_right (fun hh => hy (hiff.mp hh)), mul_zero]
  simp_rw [heq, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,
    show Module.finrank ℝ (Euclidean d) = d from finrank_euclideanSpace_fin, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hr, ← Real.rpow_natCast, ← Real.rpow_add hr,
    show T.α + -((d : ℝ) + T.α) + d = 0 by ring, Real.rpow_zero, one_mul]

private def tailOnBall (T : StandardKernelForm d) (c : Euclidean d) (r : ℝ)
    (v : Euclidean d → ℂ) (x : Euclidean d) :=
  ∫ y, centeredTail T c r x y * v y ∂volume

private theorem measurable_tailOnBall (T : StandardKernelForm d) (c : Euclidean d) (r : ℝ)
    {v : Euclidean d → ℂ} (hv : Measurable v) : StronglyMeasurable (tailOnBall T c r v) :=
  ((measurable_centeredTail T c r).mul (hv.comp measurable_snd)).stronglyMeasurable.integral_prod_right'

private def tailBound (T : StandardKernelForm d) : ℝ :=
  (T.kernelConstant : ℝ) * ∫ y, decay d T.α 1 y ∂volume

private theorem tailBound_nonneg (T : StandardKernelForm d) : 0 ≤ tailBound T :=
  mul_nonneg T.kernelConstant.coe_nonneg (integral_nonneg (decay_nonneg _ _))

private theorem tailOnBall_bound (T : StandardKernelForm d) (c : Euclidean d)
    {r : ℝ} (hr : 0 < r) {v : Euclidean d → ℂ} {C : ℝ} (_hC : 0 ≤ C)
    (hv : ∀ y, ‖v y‖ ≤ C) (x : Euclidean d) :
    ‖tailOnBall T c r v x‖ ≤ C * tailBound T := by
  let D := C * ((T.kernelConstant : ℝ) * r ^ T.α)
  have hi := (centered_decay_integrable T c hr).const_mul D
  unfold tailOnBall
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y, D * decay d T.α r (y - c) ∂volume :=
      integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hi (.of_forall fun y => by
        change ‖centeredTail T c r x y * v y‖ ≤ D * decay d T.α r (y - c)
        rw [norm_mul, show D * decay d T.α r (y - c) =
          (((T.kernelConstant : ℝ) * r ^ T.α) * decay d T.α r (y - c)) * C by dsimp [D]; ring]
        exact mul_le_mul (centeredTail_bound T c hr x y) (hv y) (norm_nonneg _)
          (mul_nonneg (by positivity) (decay_nonneg _ _ _)))
    _ = _ := by
      rw [integral_const_mul, show D * (∫ y, decay d T.α r (y - c) ∂volume) =
        C * ((T.kernelConstant : ℝ) *
          (r ^ T.α * ∫ y, decay d T.α r (y - c) ∂volume)) by dsimp [D]; ring,
        centered_decay_integral T c hr, ← tailBound]

private theorem tailOnBall_tendsto (T : StandardKernelForm d) (χ : Cutoff d)
    (c : Euclidean d) {r : ℝ} (hr : 0 < r) (x : Euclidean d) :
    Tendsto (fun R => tailOnBall T c r (scaleCutoff χ R) x) atTop
      (𝓝 (tailOnBall T c r (fun _ => 1) x)) := by
  obtain ⟨C, _, hχ⟩ := scaleCutoff_norm_le χ
  let D := C * ((T.kernelConstant : ℝ) * r ^ T.α)
  let F (R : ℝ) (y : Euclidean d) := centeredTail T c r x y * scaleCutoff χ R y
  let f (y : Euclidean d) := centeredTail T c r x y * 1
  let w (y : Euclidean d) := D * decay d T.α r (y - c)
  have hp : Measurable (fun y : Euclidean d => (x, y)) :=
    measurable_const.prodMk measurable_id
  have hm := (measurable_centeredTail T c r).comp hp
  have hFm (R : ℝ) : AEStronglyMeasurable (F R) volume := by
    change AEStronglyMeasurable
      (fun y : Euclidean d => centeredTail T c r x y * scaleCutoff χ R y) volume
    have hχm : Measurable (scaleCutoff χ R : Euclidean d → ℂ) :=
      (scaleCutoff χ R).continuous.measurable
    exact (hm.mul hχm).aestronglyMeasurable
  have hb (R : ℝ) (y : Euclidean d) : ‖F R y‖ ≤ w y := by
    change ‖centeredTail T c r x y * scaleCutoff χ R y‖ ≤ D * decay d T.α r (y - c)
    rw [norm_mul, show D * decay d T.α r (y - c) =
      (((T.kernelConstant : ℝ) * r ^ T.α) * decay d T.α r (y - c)) * C by dsimp [D]; ring]
    exact mul_le_mul (centeredTail_bound T c hr x y) (hχ R y) (norm_nonneg _)
      (mul_nonneg (by positivity) (decay_nonneg _ _ _))
  have hl (y : Euclidean d) : Tendsto (fun R => F R y) atTop (𝓝 (f y)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [scaleCutoff_eventually_eq_one χ ‖y‖] with R hR
    change centeredTail T c r x y * 1 = centeredTail T c r x y * scaleCutoff χ R y
    rw [hR y le_rfl]
  have hi : Integrable w volume := (centered_decay_integrable T c hr).const_mul D
  change Tendsto (fun R => ∫ y, F R y ∂volume) atTop (𝓝 (∫ y, f y ∂volume))
  exact tendsto_integral_filter_of_dominated_convergence (F := F) (f := f) w
    (.of_forall hFm) (.of_forall fun R => .of_forall (hb R)) hi (.of_forall hl)

private def ballIndicator (c : Euclidean d) (r : ℝ) : Euclidean d → ℂ :=
  (closedBall c (2 * r)).indicator (fun _ => 1)

private theorem ballIndicator_memLp (c : Euclidean d) (r : ℝ) :
    MemLp (ballIndicator c r) 2 volume :=
  memLp_indicator_const _ measurableSet_closedBall.nullMeasurableSet _
    (.inr (isCompact_closedBall c (2 * r)).measure_ne_top)

private def ballOneL2 (c : Euclidean d) (r : ℝ) : L2 d :=
  (ballIndicator_memLp c r).toLp (ballIndicator c r)

/-- The near input is the indicator of the doubled ball. In the outer
integral, subtract the kernel at the center of the inner ball. -/
private def localRepresentative (T : StandardKernelForm d) (S : Operator d)
    (c : Euclidean d) (r : ℝ) (x : Euclidean d) : ℂ :=
  S (ballOneL2 c r) x + tailOnBall T c r (fun _ => 1) x

private theorem kernel_times_integrable (T : StandardKernelForm d) {H : Set (Euclidean d)}
    (hH : IsCompact H) {x : Euclidean d} (hx : x ∉ H) {v : Euclidean d → ℂ}
    (hv : MemLp v 2 volume) (hs : ∀ᵐ y ∂volume, y ∉ H → v y = 0) :
    Integrable (fun y => zeroDiagonal T.kernel x y * v y) volume := by
  have hm := (kernel_section_memLp T hH hx).star
  have hi := hm.integrable_mul hv
  refine hi.congr ?_
  filter_upwards [hs] with y hsy
  change star (H.indicator (fun y => star (zeroDiagonal T.kernel x y)) y) * v y =
    zeroDiagonal T.kernel x y * v y
  by_cases hy : y ∈ H
  · rw [indicator_of_mem hy, star_star]
  · simp [hsy hy]

private theorem localRepresentative_pairing (T : StandardKernelForm d) (S : Operator d)
    (hS : IsL2Realization T.toTestForm S) (c : Euclidean d) {r : ℝ} (hr : 0 < r)
    (g : meanZeroTests d) (hg : tsupport (g.val : Euclidean d → ℂ) ⊆ ball c r) :
    constantTestAction T.toTestForm g =
      ∫ x, localRepresentative T S c r x * star (g.val x) ∂volume := by
  let χ := referenceCutoff d
  let B := closedBall c (2 * r)
  have hcut : ∀ᶠ R : ℝ in atTop, ∀ y ∈ B, scaleCutoff χ R y = 1 := by
    filter_upwards [scaleCutoff_eventually_eq_one χ (‖c‖ + 2 * r)] with R hR
    intro y hy
    apply hR
    have hd : ‖y - c‖ ≤ 2 * r := by
      change y ∈ closedBall c (2 * r) at hy
      simpa only [mem_closedBall, dist_eq_norm] using hy
    calc
      ‖y‖ = ‖(y - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  obtain ⟨C, hC, hχ⟩ := scaleCutoff_norm_le χ
  have htend : Tendsto (fun R : ℝ =>
        ∫ x, tailOnBall T c r (scaleCutoff χ R) x * star (g.val x) ∂volume) atTop
      (𝓝 (∫ x, tailOnBall T c r (fun _ => 1) x * star (g.val x) ∂volume)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (C * tailBound T) * ‖g.val x‖)
    · exact .of_forall fun R =>
        ((measurable_tailOnBall T c r (scaleCutoff χ R).continuous.measurable).mul
          (continuous_star.comp g.val.continuous).stronglyMeasurable).aestronglyMeasurable
    · refine .of_forall fun R => .of_forall fun x => ?_
      change ‖tailOnBall T c r (scaleCutoff χ R) x * star (g.val x)‖ ≤ _
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (tailOnBall_bound T c hr hC (hχ R) x) (norm_nonneg _)
    · exact (g.val.continuous.integrable_of_hasCompactSupport g.val.hasCompactSupport).norm.const_mul _
    · exact .of_forall fun x => (tailOnBall_tendsto T χ c hr x).mul tendsto_const_nhds
  let J := ∫ x, S (ballOneL2 c r) x * star (g.val x) ∂volume
  have hnear : Integrable (fun x => S (ballOneL2 c r) x * star (g.val x)) volume :=
    (Lp.memLp _).integrable_mul (test_memLp g.val).star
  have htail : Integrable (fun x => tailOnBall T c r (fun _ => 1) x * star (g.val x)) volume := by
    have hi := (g.val.continuous.integrable_of_hasCompactSupport (μ := volume)
      g.val.hasCompactSupport).norm.const_mul
      (tailBound T)
    refine hi.mono' (((measurable_tailOnBall T c r measurable_const).mul
      (continuous_star.comp g.val.continuous).stronglyMeasurable).aestronglyMeasurable) ?_
    refine .of_forall fun x => ?_
    change ‖tailOnBall T c r (fun _ => 1) x * star (g.val x)‖ ≤ _
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right
      (by simpa using tailOnBall_bound T c hr zero_le_one (fun _ => norm_one.le) x) (norm_nonneg _)
  have hlim := (tendsto_const_nhds (x := J)).add htend
  have hlim' : HasConstantTestLimit T.toTestForm χ g
      (∫ x, localRepresentative T S c r x * star (g.val x) ∂volume) := by
    change Tendsto (fun R => T.toTestForm (scaleCutoff χ R) g.val) atTop _
    have hsum : (∫ x, localRepresentative T S c r x * star (g.val x) ∂volume) =
        J + ∫ x, tailOnBall T c r (fun _ => 1) x * star (g.val x) ∂volume := by
      simp only [localRepresentative, add_mul]
      exact integral_add hnear htail
    rw [hsum]
    refine hlim.congr' ?_
    filter_upwards [hcut] with R hR
    let u := scaleCutoff χ R
    let v : Euclidean d → ℂ := (u : Euclidean d → ℂ) - ballIndicator c r
    let H := tsupport (u : Euclidean d → ℂ) \ ball c (2 * r)
    have hH : IsCompact H := u.hasCompactSupport.diff isOpen_ball
    have hv := (test_memLp u).sub (ballIndicator_memLp c r)
    have hv0 (y : Euclidean d) (hy : y ∉ H) : v y = 0 := by
      by_cases hyB : y ∈ B
      · change u y - ballIndicator c r y = 0
        rw [hR y hyB, ballIndicator, indicator_of_mem hyB, sub_self]
      · have hyU : y ∉ tsupport (u : Euclidean d → ℂ) :=
          fun hyU => hy ⟨hyU, fun hy' => hyB (ball_subset_closedBall hy')⟩
        change u y - ballIndicator c r y = 0
        rw [image_eq_zero_of_notMem_tsupport hyU, ballIndicator, indicator_of_notMem hyB, sub_self]
    have hsplit : testToL2 u = ballOneL2 c r + hv.toLp v := by
      change (test_memLp u).toLp u = _ + hv.toLp v
      rw [MemLp.toLp_sub (test_memLp u) (ballIndicator_memLp c r)]
      dsimp only [ballOneL2]
      abel
    have hseparate {x : Euclidean d} (hx : x ∈ ball c r) : x ∉ H :=
      fun h => h.2 (ball_subset_ball (by linarith) hx)
    have hc : c ∉ H := hseparate (mem_ball_self hr)
    let k : ℂ := ∫ y, zeroDiagonal T.kernel c y * v y ∂volume
    have hk (x : Euclidean d) (hx : x ∈ ball c r) :
        (∫ y, zeroDiagonal T.kernel x y * v y ∂volume) = tailOnBall T c r u x + k := by
      have hiX := kernel_times_integrable T hH (hseparate hx) hv (.of_forall hv0)
      have hiC := kernel_times_integrable T hH hc hv (.of_forall hv0)
      have heq : (∫ y,
        zeroDiagonal T.kernel x y * v y - zeroDiagonal T.kernel c y * v y ∂volume) =
          tailOnBall T c r u x := by
        unfold tailOnBall
        apply integral_congr_ae
        refine .of_forall fun y => ?_
        have hx' := ball_subset_closedBall hx
        by_cases hy : y ∈ B
        · have hvy : v y = 0 := by
            change u y - ballIndicator c r y = 0
            rw [hR y hy, ballIndicator, indicator_of_mem hy, sub_self]
          change zeroDiagonal T.kernel x y * v y - zeroDiagonal T.kernel c y * v y =
            centeredTail T c r x y * u y
          rw [hvy, centeredTail, ite_eq_right (fun h => h.2 hy)]
          simp
        · change zeroDiagonal T.kernel x y * (u y - ballIndicator c r y) -
            zeroDiagonal T.kernel c y * (u y - ballIndicator c r y) = centeredTail T c r x y * u y
          rw [ballIndicator, indicator_of_notMem hy, sub_zero, centeredTail, ite_eq_left ⟨hx', hy⟩,
            sub_mul]
      rw [integral_sub hiX hiC] at heq
      exact (sub_eq_iff_eq_add.mp heq)
    have hoff := offSupport_kernelIntegral T S hS v hv H hH (.of_forall hv0)
    have hrepr : ⟪testToL2 g.val, S (hv.toLp v)⟫_ℂ =
        ∫ x, (tailOnBall T c r u x + k) * star (g.val x) ∂volume := by
      rw [inner_testToL2]
      apply integral_congr_ae
      filter_upwards [hoff] with x hx
      by_cases hxg : g.val x = 0
      · simp [hxg]
      · have hx' := hg (subset_tsupport _ hxg)
        rw [hx (hseparate hx'), hk x hx']
    have htailR : Integrable (fun x => tailOnBall T c r u x * star (g.val x)) volume := by
      have hi := (g.val.continuous.integrable_of_hasCompactSupport (μ := volume)
      g.val.hasCompactSupport).norm.const_mul
        (C * tailBound T)
      refine hi.mono' (((measurable_tailOnBall T c r u.continuous.measurable).mul
        (continuous_star.comp g.val.continuous).stronglyMeasurable).aestronglyMeasurable) ?_
      exact .of_forall fun x => by
        change ‖tailOnBall T c r u x * star (g.val x)‖ ≤ _
        rw [norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right (tailOnBall_bound T c hr hC (hχ R) x) (norm_nonneg _)
    have hkg : Integrable (fun x => k * star (g.val x)) volume :=
      ((continuous_star.comp g.val.continuous).integrable_of_hasCompactSupport
        (g.val.hasCompactSupport.comp_left (star_zero ℂ))).const_mul _
    simp only [add_mul] at hrepr
    rw [integral_add htailR hkg, integral_const_mul, integral_star, ← testIntegral_apply,
      show testIntegral g.val = 0 from g.property, star_zero, mul_zero, add_zero] at hrepr
    change J + (∫ x, tailOnBall T c r u x * star (g.val x) ∂volume) = T.toTestForm u g.val
    rw [hS, hsplit, map_add, inner_add_right, hrepr, inner_testToL2]
  exact tendsto_nhds_unique (constantTestLimits T χ g).1 hlim'

private theorem localRepresentative_locallyIntegrable (T : StandardKernelForm d) (S : Operator d)
    (c : Euclidean d) {r : ℝ} (hr : 0 < r) :
    LocallyIntegrable (localRepresentative T S c r) volume := by
  apply locallyIntegrable_iff.2
  intro K hK
  have hi : IntegrableOn (S (ballOneL2 c r) : Euclidean d → ℂ) K volume :=
    integrableOn_Lp_of_measure_ne_top _ (by norm_num) hK.measure_ne_top
  have ht : IntegrableOn (tailOnBall T c r (fun _ => 1)) K volume :=
    (integrableOn_const (C := tailBound T) hK.measure_ne_top).mono'
      (measurable_tailOnBall T c r measurable_const).aestronglyMeasurable
      (.of_forall fun x => by
        change ‖tailOnBall T c r (fun _ => 1) x‖ ≤ tailBound T
        simpa only [one_mul] using tailOnBall_bound T c hr zero_le_one (fun _ => norm_one.le) x)
  exact hi.add ht

private theorem integral_norm_L2_on (u : L2 d) {K : Set (Euclidean d)} (hK : volume K ≠ ⊤) :
    (∫ x in K, ‖u x‖ ∂volume) ≤ ‖u‖ * Real.sqrt (volume.real K) := by
  let μ := (volume : Measure (Euclidean d)).restrict K
  have hm : AEStronglyMeasurable (u : Euclidean d → ℂ) μ := (Lp.aestronglyMeasurable u).mono_measure
    Measure.restrict_le_self
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hm
  have hex : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hex, eLpNorm_one_eq_lintegral_enorm hm, Measure.restrict_apply_univ] at h
  have hm2 : eLpNorm (u : Euclidean d → ℂ) 2 μ ≤ ‖u‖ₑ := by
    rw [Lp.enorm_def]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have htop : ‖u‖ₑ * (volume K) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.mul_lt_top (by simp) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hK)).ne
  have hreal := ENNReal.toReal_mono htop (h.trans (mul_le_mul' hm2 le_rfl))
  change (∫ x, ‖u x‖ ∂μ) ≤ _
  rw [integral_norm_eq_lintegral_enorm hm, Real.sqrt_eq_rpow, measureReal_def]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, toReal_enorm] using hreal

private theorem localRepresentative_average_bound (T : StandardKernelForm d) (S : Operator d)
    (c : Euclidean d) {r : ℝ} (hr : 0 < r) :
    (⨍ x in ball c r, ‖localRepresentative T S c r x‖ ∂volume) ≤
      ‖S‖ * Real.sqrt ((2 : ℝ) ^ d) + tailBound T := by
  let B := ball c r
  let V := volume.real B
  let u := S (ballOneL2 c r)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_ne_top
  have hvol : volume.real (closedBall c (2 * r)) = (2 : ℝ) ^ d * V := by
    have hd : 0 < 2 * r := by positivity
    simp only [measureReal_def, Measure.addHaar_closedBall volume c hd.le,
      show Module.finrank ℝ (Euclidean d) = d from finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hd.le _)]
    rw [show V = r ^ d * volume.real (ball (0 : Euclidean d) 1) from volumeReal_ball_scale c hr,
      mul_pow, mul_assoc]
    rfl
  have hu : ‖u‖ ≤ ‖S‖ * Real.sqrt ((2 : ℝ) ^ d * V) := by
    refine (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← hvol]
    exact norm_toLp_le_indicator (ballIndicator_memLp c r) measurableSet_closedBall
      (isCompact_closedBall c (2 * r)).measure_ne_top zero_le_one (.of_forall fun x => by
        by_cases hx : x ∈ closedBall c (2 * r) <;> simp [ballIndicator, hx])
      |>.trans_eq (one_mul _)
  have hin : IntegrableOn (u : Euclidean d → ℂ) B volume :=
    integrableOn_Lp_of_measure_ne_top _ (by norm_num) measure_ball_ne_top
  have htt : IntegrableOn (fun _ : Euclidean d => tailBound T) B volume :=
    integrableOn_const measure_ball_ne_top
  have hloc : IntegrableOn (localRepresentative T S c r) B volume :=
    (locallyIntegrable_iff.mp (localRepresentative_locallyIntegrable T S c hr) _
      (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  change (⨍ x in B, ‖localRepresentative T S c r x‖) ≤ _
  rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul]
  apply (div_le_iff₀ hV).2
  calc
    _ ≤ ∫ x in B, ‖u x‖ + tailBound T := by
      apply integral_mono hloc.norm (hin.norm.add htt)
      intro x
      exact (norm_add_le _ _).trans (add_le_add_right
        (by simpa only [one_mul] using
          tailOnBall_bound T c hr zero_le_one (fun _ => norm_one.le) x) _)
    _ = (∫ x in B, ‖u x‖) + V * tailBound T := by
      rw [integral_add hin.norm htt, integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    _ ≤ (‖S‖ * Real.sqrt ((2 : ℝ) ^ d * V)) * Real.sqrt V + V * tailBound T :=
      add_le_add_left ((integral_norm_L2_on u (K := B) measure_ball_ne_top).trans
        (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _))) _
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), show ‖S‖ * (√((2 : ℝ) ^ d) * √V) * √V =
        ‖S‖ * √((2 : ℝ) ^ d) * (√V) ^ 2 by ring, Real.sq_sqrt hV.le]
      ring

private theorem integralOneTest_in_open {U : Set (Euclidean d)} (hU : IsOpen U) (hUn : U.Nonempty) :
    ∃ η : Test d, tsupport (η : Euclidean d → ℂ) ⊆ U ∧ testIntegral η = 1 := by
  obtain ⟨c, hc⟩ := hUn
  obtain ⟨f, hfU, hfK, hfd, hf01, hfc⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hc)
  let v : Euclidean d → ℂ := fun x => (f x : ℂ)
  have hv : Function.support v = Function.support f := by
    ext x
    simp [v, Function.mem_support]
  let u : Test d := ⟨v, Complex.ofRealCLM.contDiff.comp hfd, by
    simpa only [HasCompactSupport, tsupport, hv] using hfK, Set.subset_univ _⟩
  have hu : tsupport (u : Euclidean d → ℂ) ⊆ U := by
    change closure (Function.support v) ⊆ U
    rwa [hv]
  have hI : 0 < ∫ x, f x ∂volume :=
    hfd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hfK
      (fun x => (hf01 (mem_range_self x)).1) (hfc.trans_ne one_ne_zero)
  have hI' : testIntegral u ≠ 0 := by
    rw [testIntegral_apply]
    change (∫ x, (f x : ℂ) ∂volume) ≠ 0
    rw [integral_complex_ofReal]
    exact_mod_cast hI.ne'
  refine ⟨(testIntegral u)⁻¹ • u, ?_, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hI']⟩
  exact (tsupport_smul_subset_right (fun _ => (testIntegral u)⁻¹) (u : Euclidean d → ℂ)).trans hu

private theorem integrable_test_pair (b : Euclidean d → ℂ)
    (hb : LocallyIntegrable b volume) (g : Test d) :
    Integrable (fun x => b x * star (g x)) volume := by
  have hc : Continuous (fun x => star (g x)) := continuous_star.comp g.continuous
  have hi := (locallyIntegrable_iff.mp hb _ g.hasCompactSupport).mul_continuousOn
    hc.continuousOn g.hasCompactSupport
  apply (integrableOn_iff_integrable_of_support_subset _).mp hi
  intro x hx
  by_contra hn
  exact hx (by
    change b x * star (g x) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, star_zero, mul_zero])

set_option maxHeartbeats 450000 in
private theorem ae_eq_const_of_meanZero_pairing {U : Set (Euclidean d)} (hU : IsOpen U)
    (hUn : U.Nonempty) {b : Euclidean d → ℂ} (hb : LocallyIntegrable b volume)
    (h : ∀ (g : meanZeroTests d), tsupport (g.val : Euclidean d → ℂ) ⊆ U →
      (∫ x, b x * star (g.val x) ∂volume) = 0) :
    ∃ k : ℂ, ∀ᵐ x ∂volume, x ∈ U → b x = k := by
  obtain ⟨η, hηU, hη⟩ := integralOneTest_in_open hU hUn
  let k := ∫ x, b x * star (η x) ∂volume
  refine ⟨k, ?_⟩
  refine ae_eq_of_test_pairing (F := b) (G := fun _ => k) hU (hb.locallyIntegrableOn U)
    ((locallyIntegrable_const (μ := volume) k).locallyIntegrableOn U) ?_
  intro g hg
  let w : meanZeroTests d := ⟨g - testIntegral g • η, by
    change testIntegral (g - testIntegral g • η) = 0
    rw [map_sub, map_smul, smul_eq_mul, hη, mul_one, sub_self]⟩
  have hw : tsupport (w.val : Euclidean d → ℂ) ⊆ U :=
    (tsupport_sub _ _).trans (union_subset hg ((tsupport_smul_subset_right (fun _ => testIntegral g) (η : Euclidean d → ℂ)).trans hηU))
  have hi := h w hw
  have hp : (fun x => b x * star (w.val x)) =
      fun x => b x * star (g x) - star (testIntegral g) * (b x * star (η x)) := by
    funext x
    change b x * star (g x - testIntegral g • η x) = _
    rw [smul_eq_mul, star_sub, star_mul]
    ring
  rw [hp, integral_sub (integrable_test_pair b hb g)
    ((integrable_test_pair b hb η).const_mul _), integral_const_mul, sub_eq_zero] at hi
  change (∫ x, b x * star (g x) ∂volume) = ∫ x, k * star (g x) ∂volume
  rw [integral_const_mul, integral_star, ← testIntegral_apply, mul_comm k]
  exact hi

private theorem localRepresentative_difference (T : StandardKernelForm d) (S : Operator d)
    (hS : IsL2Realization T.toTestForm S) {c c' : Euclidean d} {r r' : ℝ}
    (hr : 0 < r) (hr' : 0 < r') (hsub : ball c r ⊆ ball c' r') :
    ∃ k : ℂ, ∀ᵐ x ∂volume, x ∈ ball c r →
      localRepresentative T S c r x - localRepresentative T S c' r' x = k := by
  apply ae_eq_const_of_meanZero_pairing isOpen_ball ⟨c, mem_ball_self hr⟩
    ((localRepresentative_locallyIntegrable T S c hr).sub
      (localRepresentative_locallyIntegrable T S c' hr'))
  intro g hg
  change (∫ x, (localRepresentative T S c r x - localRepresentative T S c' r' x) *
    star (g.val x) ∂volume) = 0
  simp_rw [sub_mul]
  rw [integral_sub
    (integrable_test_pair _ (localRepresentative_locallyIntegrable T S c hr) g.val)
    (integrable_test_pair _ (localRepresentative_locallyIntegrable T S c' hr') g.val),
    ← localRepresentative_pairing T S hS c hr g hg,
    ← localRepresentative_pairing T S hS c' hr' g (hg.trans hsub), sub_self]

private theorem pairing_eq_of_ae_sub_eq_const {U : Set (Euclidean d)} {b a : Euclidean d → ℂ}
    (hb : LocallyIntegrable b volume) (ha : LocallyIntegrable a volume) (g : meanZeroTests d)
    (hg : tsupport (g.val : Euclidean d → ℂ) ⊆ U) {k : ℂ}
    (hba : ∀ᵐ x ∂volume, x ∈ U → b x - a x = k) :
    (∫ x, b x * star (g.val x) ∂volume) = ∫ x, a x * star (g.val x) ∂volume := by
  have heq :
      (fun x => b x * star (g.val x) - a x * star (g.val x)) =ᵐ[volume]
        fun x => k * star (g.val x) := by
    filter_upwards [hba] with x hx
    by_cases hgx : g.val x = 0
    · simp [hgx]
    · rw [← sub_mul, hx (hg (subset_tsupport _ hgx))]
  apply sub_eq_zero.mp
  rw [← integral_sub (integrable_test_pair b hb g.val) (integrable_test_pair a ha g.val),
    integral_congr_ae heq, integral_const_mul, integral_star, ← testIntegral_apply,
    show testIntegral g.val = 0 from g.property, star_zero, mul_zero]

open private setAverage_norm_sub_le_twice ballMean_eq_setAverage
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.CubeBMO

private theorem exists_constantRepresentative (T : StandardKernelForm d) (S : Operator d)
    (hS : IsL2Realization T.toTestForm S) :
    ∃ b : Euclidean d → ℂ, RepresentsConstantTest T.toTestForm b ∧ cubeBMOENorm b < ∞ := by
  classical
  let R : ℕ → ℝ := fun n => n + 1
  let B (n : ℕ) := ball (0 : Euclidean d) (R n)
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hsub {m n : ℕ} (hmn : m ≤ n) : B m ⊆ B n := by
    apply ball_subset_ball
    dsimp [R]
    exact add_le_add_left (show (m : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hmn) 1
  have hcover {K : Set (Euclidean d)} (hK : Bornology.IsBounded K) : ∃ n, K ⊆ B n := by
    obtain ⟨r, _, hr⟩ := hK.exists_pos_norm_lt
    obtain ⟨n, hn⟩ := exists_nat_gt r
    refine ⟨n, fun x hx => mem_ball_zero_iff.mpr ((hr x hx).trans ?_)⟩
    dsimp [R]
    linarith
  have hpoint (x : Euclidean d) : ∃ n, x ∈ B n := by
    obtain ⟨n, hn⟩ := hcover (K := {x}) isCompact_singleton.isBounded
    exact ⟨n, hn rfl⟩
  -- The means on the same unit ball fix the additive constants on the exhaustion.
  let a (n : ℕ) := localRepresentative T S 0 (R n)
  let A (n : ℕ) : ℂ := ⨍ x in B 0, a n x ∂volume
  let v (n : ℕ) (x : Euclidean d) := a n x - A n
  have ha (n : ℕ) : LocallyIntegrable (a n) volume := localRepresentative_locallyIntegrable T S _ (hR n)
  have hv (n : ℕ) : LocallyIntegrable (v n) volume :=
    (ha n).sub (locallyIntegrable_const _)
  have hvan (m n : ℕ) (hmn : m ≤ n) : ∀ᵐ x ∂volume, x ∈ B m → v m x = v n x := by
    obtain ⟨k, hk⟩ := localRepresentative_difference T S hS (hR m) (hR n) (hsub hmn)
    have hB0 (j : ℕ) : IntegrableOn (a j) (B 0) volume :=
      (locallyIntegrable_iff.mp (ha j) _ (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hA : A m - A n = k := by
      change (⨍ x in B 0, a m x) - (⨍ x in B 0, a n x) = k
      rw [← setAverage_fun_sub (hB0 m) (hB0 n),
        setAverage_congr_fun measurableSet_ball (hk.mono fun _ hx hxB => hx (hsub (Nat.zero_le m) hxB)),
        setAverage_const (measure_ball_pos volume _ (hR 0)).ne' measure_ball_ne_top]
    filter_upwards [hk] with x hx hxB
    change a m x - A m = a n x - A n
    linear_combination hx hxB - hA
  let b (x : Euclidean d) := v (Nat.find (hpoint x)) x
  have hbeq (n : ℕ) : ∀ᵐ x ∂volume, x ∈ B n → b x = v n x := by
    have h_all : ∀ᵐ x ∂volume, ∀ m ≤ n, x ∈ B m → v m x = v n x := by
      apply ae_all_iff.mpr
      intro m
      by_cases hm : m ≤ n
      · exact (hvan m n hm).mono (fun _ hx _ => hx)
      · exact .of_forall fun _ h => (hm h).elim
    filter_upwards [h_all] with x hx hxB
    exact hx _ (Nat.find_min' (hpoint x) hxB) (Nat.find_spec (hpoint x))
  have hb : LocallyIntegrable b volume := by
    apply locallyIntegrable_iff.2
    intro K hK
    obtain ⟨n, hn⟩ := hcover hK.isBounded
    have heq : b =ᵐ[volume.restrict (B n)] v n :=
      (ae_restrict_iff' (show MeasurableSet (B n) from measurableSet_ball)).2 (hbeq n)
    exact (locallyIntegrable_iff.mp (hv n) K hK).congr
      ((ae_mono (Measure.restrict_mono hn le_rfl)) heq.symm)
  have hba (n : ℕ) : ∀ᵐ x ∂volume, x ∈ B n → b x - a n x = -A n := by
    filter_upwards [hbeq n] with x hx hxB
    rw [hx hxB]
    change a n x - A n - a n x = -A n
    ring
  have hrepr : RepresentsConstantTest T.toTestForm b := by
    refine ⟨hb, fun g => ?_⟩
    obtain ⟨n, hn⟩ := hcover g.val.hasCompactSupport.isBounded
    change constantTestAction T.toTestForm g = _
    rw [localRepresentative_pairing T S hS (0 : Euclidean d) (hR n) g hn]
    exact (pairing_eq_of_ae_sub_eq_const hb (ha n) g hn (hba n)).symm
  refine ⟨b, hrepr, (cubeBMOFiniteIff T.dimension_pos b hb).2 ?_⟩
  let C := ‖S‖ * Real.sqrt ((2 : ℝ) ^ d) + tailBound T
  change (⨆ c : Euclidean d, ⨆ r : ℝ, ⨆ (_ : 0 < r),
    AN06.Hardy.meanOscillation b c r) < (⊤ : ℝ≥0∞)
  refine (iSup_le fun c => iSup_le fun r => iSup_le fun hr =>
    show AN06.Hardy.meanOscillation b c r ≤ ENNReal.ofReal (2 * C) from ?_).trans_lt ENNReal.ofReal_lt_top
  let U := ball c r
  obtain ⟨n, hn⟩ := hcover (K := U) isBounded_ball
  obtain ⟨k, hk⟩ := localRepresentative_difference T S hS hr (hR n) hn
  have hrel : ∀ᵐ x ∂volume, x ∈ U → b x - (-A n - k) = localRepresentative T S c r x := by
    filter_upwards [hba n, hk] with x hb' hk' hx
    have hkx : localRepresentative T S c r x - a n x = k := hk' hx
    linear_combination hb' (hn hx) - hkx
  rw [AN06.Hardy.meanOscillation_formula b hb c r hr]
  apply ENNReal.ofReal_le_ofReal
  have hint : IntegrableOn b U volume :=
    (locallyIntegrable_iff.mp hb _ (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hmain := setAverage_norm_sub_le_twice (measure_ball_pos volume c hr).ne'
    (measure_ball_ne_top (x := c) (r := r)) hint (-A n - k)
  rw [ballMean_eq_setAverage]
  calc
    _ = ⨍ x in U, ‖b x - (⨍ y in U, b y)‖ := by
      dsimp only [U]
      simp only [setAverage_eq, smul_eq_mul]
    _ ≤ 2 * (⨍ x in U, ‖b x - (-A n - k)‖) := hmain
    _ = 2 * (⨍ x in U, ‖localRepresentative T S c r x‖) := by
      rw [setAverage_congr_fun measurableSet_ball (hrel.mono fun _ hx hxu =>
        congrArg norm (hx hxu))]
    _ ≤ 2 * C := mul_le_mul_of_nonneg_left (localRepresentative_average_bound T S c hr) (by norm_num)

/-- The cutoff actions of the form and of its conjugate transpose both have
cube BMO representatives. -/
theorem bmoOfL2Realization : Specs.FourierAN06.Testing.bmoOfL2RealizationType := by
  intro d T S hS
  exact ⟨exists_constantRepresentative T S hS,
    exists_constantRepresentative (standardKernelAdjoint T) S.adjoint (adjoint_realizes hS)⟩

end

end FourierAN06.Testing
