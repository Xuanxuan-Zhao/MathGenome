import Mathlib.Analysis.Real.Pi.Bounds
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C01_05
noncomputable section
open P102.U4 P102.Specs.U3 P102.Specs.U3.TemperedFourier
open MeasureTheory TopologicalSpace FourierTransform LineDeriv
namespace JointAnalysis.AN11.LocalStructure
variable {d : ℕ} {U V : Opens (Space d)}

private def weight (x : Space d) : ℝ := 1 + (2 * Real.pi)^2 * ‖x‖^2

private lemma weight_pos (x : Space d) : 0 < weight x := by
  unfold weight
  positivity

private lemma divide_weight (f : Space d → ℂ) (hf : Continuous f)
    (m : ℕ) (C : ℝ) (hc : 0 ≤ C) (h : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖)^m) :
    ∃ k : ℕ, Integrable (fun x => f x / (weight x : ℂ)^k) := by
  let n := Module.finrank ℝ (Space d) + 1
  let k := m + n
  have hn : (Module.finrank ℝ (Space d) : ℝ) < (n : ℝ) := by simp [n]
  have hw : Continuous (weight (d := d)) := by unfold weight; fun_prop
  have hb : Continuous (fun x => f x / (weight x : ℂ)^k) :=
    hf.div ((Complex.continuous_ofReal.comp hw).pow k) fun x => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (weight_pos x).ne')
  refine ⟨k, ((integrable_one_add_norm (μ := volume) hn).const_mul (C * 2^k)).mono'
    hb.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)⟩
  have hx := weight_pos x
  have hπ : 1 ≤ (2 * Real.pi)^2 := by nlinarith [Real.pi_gt_three]
  have hx' : 1 + ‖x‖ ≤ 2 * weight x := by
    unfold weight
    nlinarith [mul_le_mul_of_nonneg_right hπ (sq_nonneg ‖x‖), sq_nonneg (‖x‖ - 1)]
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
    Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ C * (1 + ‖x‖)^m * (1 + ‖x‖)^n := by gcongr; exact h x
    _ = C * (1 + ‖x‖)^k := by rw [mul_assoc, ← pow_add]
    _ ≤ C * (2 * weight x)^k := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

private def embed (V : Opens (Space d)) : TestSpace ℂ V →ₗ[ℂ] Test d :=
  (testToSchwartz d ℂ).comp (zeroExtension ℂ (show V ≤ ⊤ from le_top)).toLinearMap

private lemma embed_coe (φ : TestSpace ℂ V) : ⇑(embed V φ) = φ := by
  change ⇑(zeroExtension ℂ (show V ≤ ⊤ from le_top) φ) = _
  simp [zeroExtension, TestFunction.monoCLM_apply]

private lemma embed_deriv (φ : TestSpace ℂ V) (i : Fin d) :
    embed V (TestFunction.lineDerivCLM ℂ (coordinateVector d i) φ) =
      ∂_{P102.U3.coordinateVector i} (embed V φ) := by
  ext x
  rw [embed_coe]
  rw [TestFunction.lineDerivCLM_eq_fderivCLM,
    TestFunction.fderivCLM_apply_of_le _ (by simp), SchwartzMap.lineDerivOp_apply_eq_fderiv, embed_coe]
  rfl

private lemma transform_second (φ : TestSpace ℂ V) (i : Fin d) (x : Space d) :
    𝓕⁻ (embed V (testPartialWord V [i,i] φ)) x =
      -((2 * (Real.pi : ℂ))^2 * (x i : ℂ)^2 * 𝓕⁻ (embed V φ) x) := by
  simp only [testPartialWord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    embed_deriv, SchwartzMap.fourierInv_lineDerivOp_eq]
  simp only [← P102.U3.coordinateMul_eq_real, smul_apply, smul_eq_mul,
    P102.U3.coordinateMul_apply]
  ring_nf
  simp [Complex.I_sq]

private lemma transform_step (φ : TestSpace ℂ V) (x : Space d) :
    𝓕⁻ (embed V (testOp V φ)) x = weight x * 𝓕⁻ (embed V φ) x := by
  change (fourierInvCLM ℂ (Test d) (embed V (testOp V φ))) x = _
  simp only [testOp, sub_apply, ContinuousLinearMap.id_apply,
    sum_apply, map_sub, map_sum]
  change 𝓕⁻ (embed V φ) x - ∑ i : Fin d, 𝓕⁻ (embed V (testPartialWord V [i,i] φ)) x = _
  simp only [transform_second, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    weight, EuclideanSpace.real_norm_sq_eq, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sum]
  ring

private lemma step_eq (T : DistributionSpace ℂ V) :
    step T = T - ∑ i : Fin d, distributionPartial {i} (distributionPartial {i} T) := by
  ext φ
  simp [step, testOp, distributionPartial, testPartialWord, sum_apply]

private lemma expansion (T : DistributionSpace ℂ V) (k : ℕ) :
    step^[k] T ∈ Submodule.span ℂ (Set.range fun α : MultiIndex d => distributionPartial α T) := by
  let W := Submodule.span ℂ (Set.range fun α : MultiIndex d => distributionPartial α T)
  have stable (i : Fin d) (S : DistributionSpace ℂ V) (h : S ∈ W) :
      distributionPartial {i} S ∈ W := by
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α,rfl⟩ := hx
      rw [← derivative_add d ℂ V]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => exact W.smul_mem _ (show (0 : DistributionSpace ℂ V).comp _ ∈ W by simp)
    | add a b _ _ ha hb =>
      convert W.add_mem ha hb using 1
      ext φ
      simp [distributionPartial]
    | smul c a _ ha =>
      convert W.smul_mem c ha using 1
      ext φ
      simp [distributionPartial, mul_left_comm]
  induction k with
  | zero => exact Submodule.subset_span ⟨0, derivative_zero d ℂ V T⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', step_eq]
    exact W.sub_mem ih (W.sum_mem fun i _ => stable i _ (stable i _ ih))

private lemma power_pairing (b : Space d → ℂ) (hb : Integrable b)
    (k : ℕ) (φ : TestSpace ℂ V) :
    (step^[k] (regularDistribution V (𝓕⁻ b))) φ =
      ∫ x, b x * ((weight x : ℂ)^k * 𝓕⁻ (embed V φ) x) := by
  induction k generalizing φ with
  | zero =>
    have hg := P102.U3.FourierInversion.continuous_check hb
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    rw [regular_pairing d ℂ V _ (hg.locallyIntegrable.locallyIntegrableOn _),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · have h := P102.U3.FourierInversion.integral_check_mul b
        (embed V φ : Space d → ℂ) hb (embed V φ).integrable
      rw [SchwartzMap.fourierInv_coe, embed_coe]
      rw [embed_coe] at h
      exact h
    · intro x hx
      simp [φ.zero_on_compl hx]
  | succ k ih =>
    rw [Function.iterate_succ_apply', step, ContinuousLinearMap.comp_apply, ih]
    apply integral_congr_ae
    filter_upwards with x
    rw [transform_step, pow_succ, mul_assoc]

private lemma localized (u : DistributionSpace ℂ U)
    (hc : IsCompact (closure (V : Set (Space d)))) (h : closure (V : Set (Space d)) ⊆ U) :
    ∃ w : DistributionSpace ℂ (Expected.Ambient d), IsCompact (relativeSupport w) ∧
      ∀ φ : TestSpace ℂ V, w (zeroExtension ℂ (show V ≤ ⊤ from le_top) φ) =
        restrictDistribution (show V ≤ U from Set.Subset.trans subset_closure h) u φ := by
  obtain ⟨χ, _, W, hW, _, hχ⟩ := cutoff d U ⟨_, hc⟩ h
  let a : TestSpace ℂ U := TestFunction.postcompCLM Complex.ofRealCLM χ
  refine ⟨Expected.localizeValue u a, (localize_spec u a).1, fun φ => ?_⟩
  rw [(localize_spec u a).2]
  unfold restrictDistribution
  rw [ContinuousLinearMap.comp_apply]
  apply congrArg u
  ext x
  change zeroExtension ℂ (show V ≤ ⊤ from le_top) φ x * (χ x : ℂ) = _
  rw [(zeroExtensionProperties d ℂ V ⊤ le_top φ).1,
    (zeroExtensionProperties d ℂ V U (Set.Subset.trans subset_closure h) φ).1]
  by_cases hx : x ∈ V
  · simp [hχ x (hW (subset_closure hx))]
  · simp [φ.zero_on_compl hx]

/-- Local structure on each relatively compact open set, AN11-C01-05. -/
theorem local_structure : statement := by
  intro d U V u hc h
  obtain ⟨w, hw, he⟩ := localized u hc h
  obtain ⟨T, ht, _, hf, hs, m, hm⟩ := compactFourierRepresentation w hw
  obtain ⟨C, hC, hbound⟩ := hm []
  let f := Expected.compactFourierValue w hw
  obtain ⟨k, hb⟩ := divide_weight f hs.continuous m C hC hbound
  let b := fun x => f x / (weight x : ℂ)^k
  have hg : Continuous (𝓕⁻ b) := P102.U3.FourierInversion.continuous_check hb
  have eq : restrictDistribution (show V ≤ U from Set.Subset.trans subset_closure h) u =
      step^[k] (regularDistribution V (𝓕⁻ b)) := by
    apply ContinuousLinearMap.ext
    intro φ
    rw [power_pairing b hb, ← he, ← ht]
    change T (embed V φ) = _
    have hF := (hf (𝓕⁻ (embed V φ))).2
    change T (𝓕 (𝓕⁻ (embed V φ))) = _ at hF
    rw [fourier_fourierInv_eq] at hF
    rw [hF]
    apply integral_congr_ae
    filter_upwards with x
    change f x * _ = f x / (weight x : ℂ)^k * _
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _
      (Complex.ofReal_ne_zero.mpr (weight_pos x).ne'))]
  refine ⟨𝓕⁻ b, k, hg, ⟨∫ x, ‖b x‖, fun x => ?_⟩, eq, eq.symm ▸ expansion _ k⟩
  rw [Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm b _

end JointAnalysis.AN11.LocalStructure
