import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Weighted.WeakOperatorTests
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.CalderonZygmund
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Maximal
import MathGenome.Internal.FourierSobolev.P102.U2.CZDecomposition
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology

namespace FourierAN06.Weighted

open AN06.Geometry AN06.Weighted AN06.SingularIntegrals
open ExpandedFA.SingularIntegrals
open ExpandedFA.SingularIntegrals.CZWeak
open private a1_cube_bound ae_cubeEssInf_le
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SubsetsDoublingDuality
open private setLIntegral_weighted
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.MaximalWeakType
open private centeredCube mem_centeredCube norm_ge_of_not_mem_centeredCube farConstant
  farConstant_ne_top shell_coefficient norm_le_sqrt_dim_mul
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SingularSharpControl
open private eLpNorm_rpow_eq_moment
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.Maximal
open private weightMeasure_finiteOnCompacts
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SingularMaximalTruncation

noncomputable section

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The closed cube with the same center and side length as a decomposition cube. -/
private def closedDyadic (q : CZ.DyadicCube d) : Cube d :=
  (cubeCenter q, ⟨CZ.side q, by unfold CZ.side; positivity⟩)

private theorem cube_eq_halfOpen (q : CZ.DyadicCube d) :
    CZ.cube q = halfOpenCubeSet (closedDyadic q) (fun _ => true) := by
  ext x
  apply forall_congr'
  intro i
  change (_ ≤ _ ∧ _ < _) ↔ _ ∈ Ico
    (CZ.side q * ((q.2 i : ℝ) + 1 / 2) - CZ.side q / 2)
    (CZ.side q * ((q.2 i : ℝ) + 1 / 2) + CZ.side q / 2)
  rw [show CZ.side q * ((q.2 i : ℝ) + 1 / 2) - CZ.side q / 2 =
    CZ.side q * q.2 i by ring,
    show CZ.side q * ((q.2 i : ℝ) + 1 / 2) + CZ.side q / 2 =
    CZ.side q * ((q.2 i : ℝ) + 1) by ring]
  rfl

private theorem cube_ae_eq_closed (q : CZ.DyadicCube d) :
    CZ.cube q =ᵐ[(volume : Measure E)] cubeSet (closedDyadic q) := by
  rw [cube_eq_halfOpen]
  exact halfOpenCubeSet_ae_eq _ _

private theorem cube_subset_closed (q : CZ.DyadicCube d) :
    CZ.cube q ⊆ cubeSet (closedDyadic q) := by
  intro x hx i
  have hi := hx i
  change |x i - CZ.side q * ((q.2 i : ℝ) + 1 / 2)| ≤ CZ.side q / 2
  exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩

private theorem dyadic_measurable (q : CZ.DyadicCube d) : MeasurableSet (CZ.cube q) := by
  have hm (i : Fin d) : Measurable (fun x : E => x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable
  have he : CZ.cube q = ⋂ i : Fin d,
      ({x : E | CZ.side q * (q.2 i : ℝ) ≤ x i} ∩
        {x : E | x i < CZ.side q * ((q.2 i : ℝ) + 1)}) := by
    ext x
    simp [CZ.cube]
  rw [he]
  exact MeasurableSet.iInter fun i : Fin d =>
    (measurableSet_le measurable_const (hm i)).inter
      (measurableSet_lt (hm i) measurable_const)

private theorem weight_cube_le {w : E → ℝ} (hw : IsAp 1 w) {Q B : Cube d}
    (hQB : cubeSet Q ⊆ cubeSet B) :
    weightMeasure w (cubeSet B) ≤
      (apCharacteristic 1 w * cubeEssInf w Q) * volume (cubeSet B) := by
  have hInf : cubeEssInf w B ≤ cubeEssInf w Q :=
    le_essInf_of_ae_le _ (ae_restrict_of_ae_restrict_of_subset hQB (ae_cubeEssInf_le B))
  have hB := a1_cube_bound hw B
  rw [weightAverage_eq_measure_div] at hB
  have hv₀ : volume (cubeSet B) ≠ 0 := by
    rw [volume_cubeSet]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr B.2.property).ne'
  have hv₁ : volume (cubeSet B) ≠ ⊤ := by
    rw [volume_cubeSet]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  calc
    weightMeasure w (cubeSet B) =
        (weightMeasure w (cubeSet B) / volume (cubeSet B)) * volume (cubeSet B) :=
      (ENNReal.div_mul_cancel hv₀ hv₁).symm
    _ ≤ _ := mul_le_mul' (hB.trans (mul_le_mul' le_rfl hInf)) le_rfl

/-- Annular summation with the A₁ upper bound on each containing cube. -/
private theorem weighted_kernel_tail {T : Operator d} {K : Kernel d} {α : ℝ} {A : ℝ≥0}
    (hK : StandardKernel T K α A) {w : E → ℝ} (hw : IsAp 1 w)
    (Q : Cube d) {R : ℝ} (hR : 0 < R)
    (hQ : ∀ y ∈ cubeSet Q, 2 * ‖y - Q.1‖ ≤ R) {y : E} (hy : y ∈ cubeSet Q) :
    (∫⁻ x in (cubeSet (centeredCube Q.1 R hR))ᶜ, ‖K x y - K x Q.1‖ₑ ∂weightMeasure w) ≤
      farConstant d α A * (apCharacteristic 1 w * cubeEssInf w Q) := by
  let c := Q.1
  let r (n : ℕ) := R * (2 : ℝ) ^ n
  let shell (n : ℕ) : Set E := {x | r n ≤ ‖x - c‖ ∧ ‖x - c‖ < r (n + 1)}
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₀ (n : ℕ) : R ≤ r n := by
    dsimp [r]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)) hR.le
  have hr_succ (n : ℕ) : r (n + 1) = 2 * r n := by
    simp [r, pow_succ, mul_comm, mul_left_comm]
  have hcover : (cubeSet (centeredCube c R hR))ᶜ ⊆ ⋃ n, shell n := by
    intro x hx
    have hlow : R ≤ ‖x - c‖ := by
      rw [norm_sub_rev]
      exact norm_ge_of_not_mem_centeredCube hx
    have hex : ∃ n, ‖x - c‖ < r n := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖x - c‖ / R)
        (by norm_num : (1 : ℝ) < 2)
      exact ⟨n, by simpa [r, mul_comm] using (div_lt_iff₀ hR).mp hn⟩
    have hn := Nat.find_spec hex
    cases he : Nat.find hex with
    | zero =>
      rw [he, show r 0 = R by simp [r]] at hn
      exact (not_lt_of_ge hlow hn).elim
    | succ n =>
      exact mem_iUnion.mpr ⟨n, le_of_not_gt (Nat.find_min hex (by omega)), he ▸ hn⟩
  let B (n : ℕ) : Cube d := centeredCube c (2 * r n) (by positivity)
  have hball (n : ℕ) {z : E} (hz : ‖z - c‖ ≤ 2 * r n) : z ∈ cubeSet (B n) :=
    mem_centeredCube.mpr fun i => (by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (z - c) i).trans hz)
  let M := apCharacteristic 1 w * cubeEssInf w Q
  let ρ := ENNReal.ofReal ((2 : ℝ) ^ (-α))
  let L := ENNReal.ofReal ((A : ℝ) * (4 : ℝ) ^ d)
  let H (n : ℕ) := ENNReal.ofReal ((A : ℝ) * R ^ α / (r n) ^ ((d : ℝ) + α))
  let F (x : E) := ‖K x y - K x c‖ₑ
  have hshell (n : ℕ) : (∫⁻ x in shell n, F x ∂weightMeasure w) ≤ (L * M) * ρ ^ n := by
    have hm : Measurable (fun x : E => ‖x - c‖) :=
      (continuous_id.sub continuous_const).norm.measurable
    have hs : MeasurableSet (shell n) :=
      (measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)
    have hvol : volume (cubeSet (B n)) = ENNReal.ofReal ((4 * r n) ^ d) := by
      rw [volume_cubeSet, ENNReal.ofReal_pow (show 0 ≤ 4 * r n by positivity)]
      change ENNReal.ofReal (2 * (2 * r n)) ^ d = _
      rw [show 2 * (2 * r n) = 4 * r n by ring]
    calc
      _ ≤ ∫⁻ x in shell n, H n ∂weightMeasure w := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hs] with x hx
        have hx₀ := (hr n).trans_le hx.1
        have hyR : ‖c - y‖ ≤ R := by
          rw [norm_sub_rev]
          linarith [hQ y hy]
        have hsep : 2 * ‖c - y‖ ≤ ‖x - c‖ := by
          rw [norm_sub_rev c y]
          exact (hQ y hy).trans ((hr₀ n).trans hx.1)
        have hreg := hK.secondRegularity x c y (sub_ne_zero.mp (norm_pos_iff.mp hx₀)) hsep
        dsimp only [F, H]
        rw [← ofReal_norm, norm_sub_rev (K x y) (K x c)]
        apply ENNReal.ofReal_le_ofReal
        refine hreg.trans (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
          |>.trans (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (hr n) _) ?_)
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hyR hK.alpha_pos.le) A.coe_nonneg
        · exact Real.rpow_le_rpow (hr n).le hx.1 (add_nonneg (Nat.cast_nonneg _) hK.alpha_pos.le)
      _ = H n * weightMeasure w (shell n) := setLIntegral_const _ _
      _ ≤ H n * (M * volume (cubeSet (B n))) := by
        refine mul_le_mul' le_rfl ((measure_mono ?_).trans (weight_cube_le hw ?_))
        · intro x hx
          exact hball n (le_of_lt (by simpa only [hr_succ n] using hx.2))
        · intro z hz
          exact hball n (by linarith [hQ z hz, hr₀ n, hr n])
      _ = (L * M) * ρ ^ n := by
        rw [hvol, mul_left_comm (H n) M]
        dsimp only [H, L, ρ]
        rw [← ENNReal.ofReal_mul (by positivity), shell_coefficient d n A α hR,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
        ac_rfl
  calc
    _ ≤ ∫⁻ x in ⋃ n, shell n, F x ∂weightMeasure w := lintegral_mono_set hcover
    _ ≤ ∑' n, ∫⁻ x in shell n, F x ∂weightMeasure w := lintegral_iUnion_le _ _
    _ ≤ ∑' n, (L * M) * ρ ^ n := ENNReal.tsum_le_tsum hshell
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      change (L * M) * (1 - ρ)⁻¹ = (L * (1 - ρ)⁻¹) * M
      ac_rfl

/-- Transfer the kernel tail estimate to the initial operator on a mean-zero piece. -/
private theorem weighted_cancellation {T : Operator d} {K : Kernel d} {α : ℝ} {A : ℝ≥0}
    (hK : StandardKernel T K α A) {w : E → ℝ} (hw : IsAp 1 w)
    (Q : Cube d) {R : ℝ} (hR : 0 < R)
    (hQ : ∀ y ∈ cubeSet Q, 2 * ‖y - Q.1‖ ≤ R)
    {b : E → ℂ} (hb : Integrable b) (h₂ : MemLp b 2)
    (hs : ∀ᵐ y ∂volume, y ∉ cubeSet Q → b y = 0) (hz : (∫ y, b y) = 0) :
    eLpNorm (T (h₂.toLp b) : E → ℂ) 1
      ((weightMeasure w).restrict (cubeSet (centeredCube Q.1 R hR))ᶜ) ≤
        (farConstant d α A * apCharacteristic 1 w) *
          (cubeEssInf w Q * eLpNorm b 1 volume) := by
  let : IsFiniteMeasureOnCompacts (weightMeasure w) := weightMeasure_finiteOnCompacts hw.2.1
  let U := (cubeSet (centeredCube Q.1 R hR))ᶜ
  let μ := (weightMeasure w).restrict U
  let L := zeroDiagonal K
  let H : E × E → ℂ := fun p => (L p.1 p.2 - L p.1 Q.1) * b p.2
  let D := farConstant d α A * apCharacteristic 1 w * cubeEssInf w Q
  have hm : Measurable (Function.uncurry L) := (kernelMeasurable_iff K).mp hK.measurable
  have hKL : ∀ x y, x ≠ y → L x y = K x y := fun _ _ hn => ite_eq_right hn
  have hrep := (offSupport_congr T hKL).mpr hK.offSupport
  have hU : MeasurableSet U := (measurableSet_cubeSet _).compl
  have hsep (x : E) (hx : x ∈ U) : x ∉ cubeSet Q := by
    intro hxQ
    have hn := norm_ge_of_not_mem_centeredCube hx
    rw [norm_sub_rev] at hn
    linarith [hQ x hxQ]
  have htail (y : E) (hy : y ∈ cubeSet Q) :
      (∫⁻ x, ‖L x y - L x Q.1‖ₑ ∂μ) ≤ D := by
    calc
      _ = ∫⁻ x, ‖K x y - K x Q.1‖ₑ ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hU] with x hx
        have hxy : x ≠ y := fun e => hsep x hx (e.symm ▸ hy)
        have hxc : x ≠ Q.1 := by
          intro e
          have hn := norm_ge_of_not_mem_centeredCube hx
          rw [e, sub_self, norm_zero] at hn
          exact hR.not_ge hn
        rw [hKL _ _ hxy, hKL _ _ hxc]
      _ ≤ _ := (weighted_kernel_tail hK hw Q hR hQ hy).trans_eq (mul_assoc _ _ _).symm
  have hH : AEStronglyMeasurable H (μ.prod volume) := by
    have hdiff : Measurable (fun p : E × E => L p.1 p.2 - L p.1 Q.1) :=
      hm.sub (hm.comp (measurable_fst.prodMk measurable_const))
    exact hdiff.aestronglyMeasurable.mul
      (hb.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := volume)))
  have htotal : (∫⁻ x, ∫⁻ y, ‖H (x, y)‖ₑ ∂volume ∂μ) ≤ D * eLpNorm b 1 volume := by
    rw [lintegral_lintegral_swap hH.enorm, eLpNorm_one_eq_lintegral_enorm hb.aestronglyMeasurable,
      ← lintegral_const_mul'' _ hb.aestronglyMeasurable.enorm]
    apply lintegral_mono_ae
    filter_upwards [hs] with y hy
    by_cases hyQ : y ∈ cubeSet Q
    · simp only [H, enorm_mul]
      rw [lintegral_mul_const' _ _ (by simp)]
      exact mul_le_mul' (htail y hyQ) le_rfl
    · simp [H, hy hyQ]
  have hiH : Integrable H (μ.prod volume) := by
    refine ⟨hH, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hH.enorm]
    have hD : D < ⊤ := ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (farConstant_ne_top d hK.alpha_pos A).lt_top hw.2.2)
      (cubeEssInf_lt_top w Q)
    exact htotal.trans_lt (ENNReal.mul_lt_top hD
      (memLp_one_iff_integrable.mpr hb).eLpNorm_lt_top)
  have hformula := hrep b h₂ (cubeSet Q) (isCompact_cubeSet Q) hs
  have heq : ∀ᵐ x ∂μ, T (h₂.toLp b) x = ∫ y, H (x, y) := by
    have hformula' : ∀ᵐ x ∂weightMeasure w,
        x ∉ cubeSet Q → T (h₂.toLp b) x = ∫ y, L x y * b y :=
      hw.2.1.ae_weightMeasure_eq ▸ hformula
    filter_upwards [hiH.prod_right_ae, ae_restrict_of_ae hformula', ae_restrict_mem hU]
      with x hx hrepX hxU
    have hc : Integrable (fun y => L x Q.1 * b y) := hb.const_mul _
    rw [hrepX (hsep x hxU)]
    have hsplit : (fun y => L x y * b y) = fun y => H (x, y) + L x Q.1 * b y := by
      funext y
      dsimp [H]
      ring
    rw [hsplit, integral_add hx hc, integral_const_mul, hz, mul_zero, add_zero]
  have ha : AEStronglyMeasurable (T (h₂.toLp b) : E → ℂ) (weightMeasure w) :=
    (Lp.aestronglyMeasurable _).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [eLpNorm_one_eq_lintegral_enorm ha.restrict]
  refine (le_trans (lintegral_mono_ae ?_) htotal).trans_eq (mul_assoc _ _ _)
  filter_upwards [heq] with x hx
  rw [hx]
  exact enorm_integral_le_lintegral_enorm _

private theorem dyadic_average_norm_eq {f : E → ℂ} (hf : Integrable f)
    (q : CZ.DyadicCube d) :
    ENNReal.ofReal ((volume.real (CZ.cube q))⁻¹ * ∫ x in CZ.cube q, ‖f x‖) =
      absAverage f (closedDyadic q) := by
  have hv : volume (cubeSet (closedDyadic q)) ≠ ⊤ := by
    rw [volume_cubeSet]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hv₀ : volume (cubeSet (closedDyadic q)) ≠ 0 := by
    rw [volume_cubeSet]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (closedDyadic q).2.property).ne'
  have hvpos := ENNReal.toReal_pos hv₀ hv
  rw [measureReal_def, measure_congr (cube_ae_eq_closed q),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hvpos,
    ENNReal.ofReal_toReal hv, ofReal_integral_norm_eq_lintegral_enorm hf.integrableOn,
    setLIntegral_congr (cube_ae_eq_closed q), absAverage, ENNReal.div_eq_inv_mul]

private theorem norm_dyadic_average_le {f : E → ℂ} (hf : Integrable f) (q : CZ.DyadicCube d) :
    ‖CZ.cubeAverage f q‖ₑ ≤ absAverage f (closedDyadic q) := by
  have hn : 0 ≤ (volume.real (CZ.cube q))⁻¹ :=
    inv_nonneg.mpr ENNReal.toReal_nonneg
  rw [← dyadic_average_norm_eq hf q, ← ofReal_norm, P102.U2.CZDecomposition.average_formula,
    norm_smul, Real.norm_of_nonneg hn]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (norm_integral_le_integral_norm _) hn)

private theorem dyadic_weight_comparison {w : E → ℝ} (hw : IsAp 1 w) {f : E → ℂ}
    (hf : Integrable f) (q : CZ.DyadicCube d) :
    absAverage f (closedDyadic q) * weightMeasure w (CZ.cube q) ≤
      apCharacteristic 1 w * ∫⁻ x in CZ.cube q, ‖f x‖ₑ ∂weightMeasure w := by
  have hq : CZ.cube q =ᵐ[weightMeasure w] cubeSet (closedDyadic q) :=
    hw.2.1.ae_weightMeasure_eq ▸ cube_ae_eq_closed q
  rw [measure_congr hq, setLIntegral_congr hq]
  simpa only [ENNReal.rpow_one] using hw.absAverage_rpow_mul_weight hf.aestronglyMeasurable
    (closedDyadic q)

private theorem bad_piece_mass {w : E → ℝ} (hw : IsAp 1 w) {f : E → ℂ}
    (hf : Integrable f) (q : CZ.DyadicCube d) :
    cubeEssInf w (closedDyadic q) * eLpNorm (CZ.badPiece f q) 1 volume ≤
      2 * ∫⁻ x in CZ.cube q, ‖f x‖ₑ ∂weightMeasure w := by
  let S := CZ.cube q
  let Q := closedDyadic q
  let a := CZ.cubeAverage f q
  let J := ∫⁻ x in S, ‖f x‖ₑ
  have hv₀ : volume S ≠ 0 := by
    rw [show volume S = _ from measure_congr (cube_ae_eq_closed q), volume_cubeSet]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr Q.2.property).ne'
  have hv₁ : volume S ≠ ⊤ := by
    rw [show volume S = _ from measure_congr (cube_ae_eq_closed q), volume_cubeSet]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have ha : ‖a‖ₑ * volume S ≤ J := by
    refine (mul_le_mul' (norm_dyadic_average_le hf q) le_rfl).trans_eq ?_
    rw [absAverage, ← measure_congr (cube_ae_eq_closed q),
      ← setLIntegral_congr (cube_ae_eq_closed q), ENNReal.div_mul_cancel hv₀ hv₁]
  have hb : eLpNorm (CZ.badPiece f q) 1 volume ≤ 2 * J := by
    have hm : AEStronglyMeasurable (fun x => f x - a) volume :=
      hf.aestronglyMeasurable.sub aestronglyMeasurable_const
    change eLpNorm (S.indicator (fun y => f y - a)) 1 volume ≤ _
    rw [eLpNorm_one_eq_lintegral_enorm (hm.indicator (dyadic_measurable q))]
    calc
      _ ≤ ∫⁻ x, S.indicator (fun y => ‖f y‖ₑ + ‖a‖ₑ) x := by
        apply lintegral_mono
        intro x
        change ‖S.indicator (fun x => f x - a) x‖ₑ ≤ _
        by_cases hx : x ∈ S
        · simp only [indicator_of_mem hx]
          exact enorm_sub_le
        · simp only [indicator_of_notMem hx, enorm_zero, le_refl]
      _ ≤ _ := by
        rw [lintegral_indicator (dyadic_measurable q), lintegral_add_right _ measurable_const,
          setLIntegral_const, two_mul]
        exact add_le_add le_rfl ha
  have hJ : cubeEssInf w Q * J ≤ ∫⁻ x in S, ‖f x‖ₑ ∂weightMeasure w := by
    rw [setLIntegral_weighted hw.2.1 hf.aestronglyMeasurable.enorm (dyadic_measurable q),
      ← lintegral_const_mul'' _ hf.aestronglyMeasurable.enorm.restrict]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (cube_subset_closed q)
      (ae_cubeEssInf_le (w := w) Q)] with x hx
    exact mul_le_mul' hx le_rfl
  exact ((mul_le_mul' le_rfl hb).trans_eq (mul_left_comm _ _ _)).trans (mul_le_mul' le_rfl hJ)

private def enlargedDyadic (q : CZ.DyadicCube d) : Cube d :=
  centeredCube (cubeCenter q) (2 * cubeRadius q) (mul_pos two_pos (cubeRadius_pos q))

private theorem closedDyadic_norm_le (q : CZ.DyadicCube d) {y : E}
    (hy : y ∈ cubeSet (closedDyadic q)) : ‖y - cubeCenter q‖ ≤ cubeRadius q := by
  have hs : 0 < CZ.side q := (closedDyadic q).2.property
  have h := norm_le_sqrt_dim_mul (z := y - cubeCenter q) (half_pos hs).le
    (fun i => by
      have hi : |y i - cubeCenter q i| ≤ CZ.side q / 2 := hy i
      simpa only [PiLp.sub_apply] using hi)
  have hd : Real.sqrt (d : ℝ) ≤ Real.sqrt (d + 1 : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  exact h.trans (by
    unfold cubeRadius
    nlinarith [mul_le_mul_of_nonneg_right hd hs.le,
      mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hs.le])

private theorem enlargedDyadic_weight {w : E → ℝ} (hw : IsAp 1 w) (q : CZ.DyadicCube d) :
    weightMeasure w (cubeSet (enlargedDyadic q)) ≤
      (apCharacteristic 1 w * ENNReal.ofReal (4 * Real.sqrt (d + 1 : ℝ)) ^ d) *
        weightMeasure w (CZ.cube q) := by
  let s := 4 * Real.sqrt (d + 1 : ℝ)
  have hs : 1 ≤ s := by
    have h : Real.sqrt 1 ≤ Real.sqrt (d + 1 : ℝ) :=
      Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) d])
    simp only [Real.sqrt_one] at h
    dsimp [s]
    linarith
  have he : enlargedDyadic q = cubeDilate s (zero_lt_one.trans_le hs) (closedDyadic q) := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change 2 * (2 * cubeRadius q) = s * CZ.side q
    unfold cubeRadius
    dsimp only [s]
    ring
  have hq : CZ.cube q =ᵐ[weightMeasure w] cubeSet (closedDyadic q) :=
    hw.2.1.ae_weightMeasure_eq ▸ cube_ae_eq_closed q
  rw [he, measure_congr hq]
  simpa only [mul_one, ENNReal.rpow_natCast] using hw.doubling (closedDyadic q) hs

private theorem sum_cube_integrals_le {μ : Measure E} {Q : Set (CZ.DyadicCube d)}
    (hdisj : Q.PairwiseDisjoint CZ.cube) (F : E → ℝ≥0∞) :
    (∑' q : Q, ∫⁻ x in CZ.cube q.1, F x ∂μ) ≤ ∫⁻ x, F x ∂μ := by
  rw [← lintegral_iUnion (fun q : Q => dyadic_measurable q.1)
    (fun q r h => hdisj q.2 r.2 (fun e => h (Subtype.ext e)))]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

private theorem good_part_mass {w : E → ℝ} (hw : IsAp 1 w) {f g : E → ℂ}
    (hf : Integrable f) {Q : Set (CZ.DyadicCube d)}
    (hdisj : Q.PairwiseDisjoint CZ.cube)
    (hout : ∀ x, x ∉ CZ.badRegion Q → g x = f x)
    (hin : ∀ q ∈ Q, ∀ x ∈ CZ.cube q, g x = CZ.cubeAverage f q) :
    (∫⁻ x, ‖g x‖ₑ ∂weightMeasure w) ≤
      (1 + apCharacteristic 1 w) * ∫⁻ x, ‖f x‖ₑ ∂weightMeasure w := by
  let μ := weightMeasure w
  have hm : MeasurableSet (CZ.badRegion Q) :=
    MeasurableSet.iUnion (fun q : Q => dyadic_measurable q.1)
  have hi (q : Q) : (∫⁻ x in CZ.cube q.1, ‖g x‖ₑ ∂μ) ≤
      apCharacteristic 1 w * ∫⁻ x in CZ.cube q.1, ‖f x‖ₑ ∂μ := by
    calc
      _ = ‖CZ.cubeAverage f q.1‖ₑ * μ (CZ.cube q.1) := by
        rw [← setLIntegral_const]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (dyadic_measurable q.1)] with x hx
        rw [hin q.1 q.2 x hx]
      _ ≤ _ := (mul_le_mul' (norm_dyadic_average_le hf q.1) le_rfl).trans
        (dyadic_weight_comparison hw hf q.1)
  have hbad : (∫⁻ x in CZ.badRegion Q, ‖g x‖ₑ ∂μ) ≤
      apCharacteristic 1 w * ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [CZ.badRegion, lintegral_iUnion (fun q : Q => dyadic_measurable q.1)
      (fun q r h => hdisj q.2 r.2 (fun e => h (Subtype.ext e)))]
    exact (ENNReal.tsum_le_tsum hi).trans (by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (sum_cube_integrals_le hdisj _))
  have hgood : (∫⁻ x in (CZ.badRegion Q)ᶜ, ‖g x‖ₑ ∂μ) ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := by
    calc
      _ = ∫⁻ x in (CZ.badRegion Q)ᶜ, ‖f x‖ₑ ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hm.compl] with x hx
        rw [hout x hx]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  rw [← lintegral_add_compl (fun x => ‖g x‖ₑ) hm, add_mul, one_mul]
  exact add_le_add hbad hgood |>.trans_eq (add_comm _ _)

private theorem weighted_good_part {w : E → ℝ} (hw : IsAp 1 w) {f g : E → ℂ}
    (hf : Integrable f) (hf₁ : MemLp f 1 (weightMeasure w)) (hg : Integrable g)
    {t : ℝ} {Q : Set (CZ.DyadicCube d)}
    (hdisj : Q.PairwiseDisjoint CZ.cube)
    (hout : ∀ x, x ∉ CZ.badRegion Q → g x = f x)
    (hin : ∀ q ∈ Q, ∀ x ∈ CZ.cube q, g x = CZ.cubeAverage f q)
    (hsup : eLpNorm g ∞ volume ≤ ENNReal.ofReal ((2 : ℝ) ^ d * t)) :
    ∃ hg₂ : MemLp g 2 (weightMeasure w),
      eLpNorm g 2 (weightMeasure w) ^ 2 ≤
        (2 : ℝ≥0∞) ^ d * (1 + apCharacteristic 1 w) *
          (ENNReal.ofReal t * ∫⁻ x, ‖f x‖ₑ ∂weightMeasure w) := by
  let μ := weightMeasure w
  have hgm : AEStronglyMeasurable g μ :=
    hg.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hv : ∀ᵐ x ∂volume, ‖g x‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ d * t) := by
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable] at hsup
    exact ae_le_eLpNormEssSup.mono fun x hx => hx.trans hsup
  have hv' : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ (2 : ℝ≥0∞) ^ d * ENNReal.ofReal t := by
    have hcoe : ENNReal.ofReal ((2 : ℝ) ^ d * t) =
        (2 : ℝ≥0∞) ^ d * ENNReal.ofReal t := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat]
    rw [← hcoe]
    exact hw.2.1.ae_weightMeasure_eq ▸ hv
  let J := ∫⁻ x, ‖f x‖ₑ ∂μ
  let M := (2 : ℝ≥0∞) ^ d * (1 + apCharacteristic 1 w)
  have hJ : J < ⊤ := by
    change (∫⁻ x, ‖f x‖ₑ ∂weightMeasure w) < ⊤
    rw [← eLpNorm_one_eq_lintegral_enorm hf₁.aestronglyMeasurable]
    exact hf₁.eLpNorm_lt_top
  have hE : (∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ) ≤ M * (ENNReal.ofReal t * J) := by
    calc
      _ ≤ ∫⁻ x, ((2 : ℝ≥0∞) ^ d * ENNReal.ofReal t) * ‖g x‖ₑ ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hv'] with x hx
        simpa only [pow_two] using mul_le_mul' hx (le_rfl (a := ‖g x‖ₑ))
      _ = ((2 : ℝ≥0∞) ^ d * ENNReal.ofReal t) * ∫⁻ x, ‖g x‖ₑ ∂μ :=
        lintegral_const_mul'' _ hgm.enorm
      _ ≤ _ := (mul_le_mul' le_rfl (good_part_mass hw hf hdisj hout hin)).trans_eq
        (by dsimp only [M, J]; ac_rfl)
  have hnorm : eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
    simpa only [ENNReal.ofReal_ofNat, ENNReal.rpow_two] using
      eLpNorm_rpow_eq_moment hgm (by norm_num : (0 : ℝ) < 2)
  have hfinite : M * (ENNReal.ofReal t * J) < ⊤ := by
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top) (ENNReal.add_lt_top.mpr
        ⟨ENNReal.one_lt_top, hw.2.2⟩))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ)
  have he := hnorm.trans_le hE
  refine ⟨?_, he⟩
  exact (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num) (by norm_num) hgm).mpr (by
      simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hE.trans_lt hfinite)

/-- Weighted Fatou on an a.e. convergent subsequence of the unweighted L² sums. -/
private theorem weighted_fatou_hasSum {w : E → ℝ} (hw : IsWeight w)
    {ι : Type} [Countable ι] (u : ι → AN06.Fourier.L2 d) (v : AN06.Fourier.L2 d)
    (hu : HasSum u v) (U : Set E) (C : ℝ≥0∞)
    (hC : ∀ s : Finset ι,
      eLpNorm (∑ i ∈ s, (u i : E → ℂ)) 1 ((weightMeasure w).restrict U) ≤ C) :
    eLpNorm (v : E → ℂ) 1 ((weightMeasure w).restrict U) ≤ C := by
  classical
  let μ := (weightMeasure w).restrict U
  let F (s : Finset ι) : AN06.Fourier.L2 d := ∑ i ∈ s, u i
  have hconv : TendstoInMeasure volume (fun s => (F s : E → ℂ)) atTop v :=
    tendstoInMeasure_of_tendsto_Lp hu
  obtain ⟨ns, _, hns⟩ := hconv.exists_seq_tendsto_ae'
  have hns' : ∀ᵐ x ∂μ, Tendsto (fun n => F (ns n) x) atTop (𝓝 (v x)) :=
    ae_restrict_of_ae (hw.ae_weightMeasure_eq ▸ hns)
  have hm (v : AN06.Fourier.L2 d) : AEStronglyMeasurable (v : E → ℂ) μ :=
    ((Lp.aestronglyMeasurable v).mono_ac (withDensity_absolutelyContinuous _ _)).restrict
  have hs (s : Finset ι) : (∫⁻ x, ‖F s x‖ₑ ∂μ) ≤ C := by
    have he : (F s : E → ℂ) =ᵐ[μ] ∑ i ∈ s, (u i : E → ℂ) :=
      ae_restrict_of_ae (hw.ae_weightMeasure_eq ▸ Lp.coeFn_finsetSum s u)
    rw [← eLpNorm_one_eq_lintegral_enorm (hm (F s)), eLpNorm_congr_ae he]
    exact hC s
  rw [eLpNorm_one_eq_lintegral_enorm (hm v)]
  calc
    _ = ∫⁻ x, liminf (fun n => ‖F (ns n) x‖ₑ) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hns'] with x hx using hx.enorm.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, ‖F (ns n) x‖ₑ ∂μ) atTop :=
      lintegral_liminf_le' (fun n => (hm (F (ns n))).enorm)
    _ ≤ C := liminf_le_of_frequently_le' (Frequently.of_forall fun n => hs (ns n))

private theorem weighted_bad_part {T : Operator d} {K : Kernel d} {α : ℝ} {A : ℝ≥0}
    (hK : StandardKernel T K α A) {w : E → ℝ} (hw : IsAp 1 w)
    {f g : E → ℂ} (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    {Q : Set (CZ.DyadicCube d)} (hdisj : Q.PairwiseDisjoint CZ.cube)
    (hb : ∀ q : Q, Integrable (CZ.badPiece f q.1) ∧
      (∫ x, CZ.badPiece f q.1 x) = 0 ∧ Function.support (CZ.badPiece f q.1) ⊆ CZ.cube q.1)
    (hs : CZ.BadSeries f g Q 2) :
    eLpNorm (T (hf₂.toLp f - hg₂.toLp g) : E → ℂ) 1
      ((weightMeasure w).restrict (⋃ q : Q, cubeSet (enlargedDyadic q.1))ᶜ) ≤
        (2 * (farConstant d α A * apCharacteristic 1 w)) *
          ∫⁻ x, ‖f x‖ₑ ∂weightMeasure w := by
  classical
  let μ := weightMeasure w
  let U := (⋃ q : Q, cubeSet (enlargedDyadic q.1))ᶜ
  let D := farConstant d α A * apCharacteristic 1 w
  obtain ⟨_, hb₂, _, hsum⟩ := hs
  let u (q : Q) := T ((hb₂ q).toLp (CZ.badPiece f q.1))
  have hu : HasSum u (T (hf₂.toLp f - hg₂.toLp g)) := by
    simpa only [MemLp.toLp_sub hf₂ hg₂] using T.hasSum hsum
  have hterm (q : Q) : eLpNorm (u q : E → ℂ) 1 (μ.restrict U) ≤
      (2 * D) * ∫⁻ x in CZ.cube q.1, ‖f x‖ₑ ∂μ := by
    have hzero : ∀ᵐ y ∂volume, y ∉ cubeSet (closedDyadic q.1) → CZ.badPiece f q.1 y = 0 :=
      ae_of_all _ fun y hy => not_not.mp fun h => hy (cube_subset_closed q.1 ((hb q).2.2 h))
    have hsub : U ⊆ (cubeSet (enlargedDyadic q.1))ᶜ :=
      fun _ hx hball => hx (mem_iUnion.mpr ⟨q, hball⟩)
    calc
      _ ≤ eLpNorm (u q : E → ℂ) 1 (μ.restrict (cubeSet (enlargedDyadic q.1))ᶜ) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
      _ ≤ D * (cubeEssInf w (closedDyadic q.1) * eLpNorm (CZ.badPiece f q.1) 1 volume) :=
        weighted_cancellation hK hw (closedDyadic q.1) (mul_pos two_pos (cubeRadius_pos q.1))
          (fun y hy => mul_le_mul_of_nonneg_left (closedDyadic_norm_le q.1 hy) two_pos.le)
          (hb q).1 (hb₂ q) hzero (hb q).2.1
      _ ≤ _ := (mul_le_mul' le_rfl (bad_piece_mass hw hf q.1)).trans_eq (by ac_rfl)
  apply weighted_fatou_hasSum hw.2.1 u _ hu U (2 * D * ∫⁻ x, ‖f x‖ₑ ∂μ)
  intro s
  calc
    _ ≤ ∑ q ∈ s, eLpNorm (u q : E → ℂ) 1 (μ.restrict U) := eLpNorm_sum_le le_rfl
    _ ≤ ∑ q ∈ s, (2 * D) * ∫⁻ x in CZ.cube q.1, ‖f x‖ₑ ∂μ :=
      Finset.sum_le_sum fun q _ => hterm q
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul' le_rfl ((ENNReal.sum_le_tsum s).trans (sum_cube_integrals_le hdisj _))

private theorem weighted_level_triangle {w : E → ℝ} (hw : IsWeight w)
    (u v : AN06.Fourier.L2 d) (t : ℝ) :
    weightMeasure w {x | t < ‖(u + v) x‖} ≤
      weightMeasure w {x | t / 2 < ‖u x‖} + weightMeasure w {x | t / 2 < ‖v x‖} := by
  apply (measure_mono_ae (t := {x | t / 2 < ‖u x‖} ∪ {x | t / 2 < ‖v x‖}) ?_).trans
    (measure_union_le _ _)
  have h : (⇑(u + v) : E → ℂ) =ᵐ[weightMeasure w] (⇑u + ⇑v) :=
    hw.ae_weightMeasure_eq ▸ Lp.coeFn_add u v
  filter_upwards [h] with x hx hxt
  change t < ‖(u + v) x‖ at hxt
  rw [hx] at hxt
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hn
  have htri := norm_add_le (u x) (v x)
  change t < ‖u x + v x‖ at hxt
  linarith [hn.1, hn.2]

private theorem measure_level_le_energy (μ : Measure E) (f : E → ℂ) (t : ℝ) (ht : 0 < t) :
    μ {x | t < ‖f x‖} ≤ ((ENNReal.ofReal t)⁻¹) ^ 2 * eLpNorm f 2 μ ^ 2 := by
  have hs : {x | t < ‖f x‖} ⊆ {x | ENNReal.ofReal t ≤ ‖f x‖ₑ} := by
    intro x hx
    change ENNReal.ofReal t ≤ _
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx.le
  apply (measure_mono hs).trans
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    meas_ge_le_mul_pow_eLpNorm_enorm (p := 2) (f := f)
      μ (by norm_num) (by norm_num) (ENNReal.ofReal_ne_zero_iff.mpr ht) (by simp)

/-- Weighted weak type at the endpoint for the initial L² operator on tests. -/
theorem weakOperatorTests : Specs.FourierAN06.Weighted.WeakOperatorTests := by
  classical
  intro d hd T K α A hK w hw
  change IsAp 1 w at hw
  let μ := weightMeasure w
  let : IsFiniteMeasureOnCompacts μ := weightMeasure_finiteOnCompacts hw.2.1
  have hw₂ : IsAp 2 w := IsAp.mono (by norm_num) hw
  let : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨S, hS, _, _⟩ :=
    weightedCalderonZygmund.1 hd T K α A hK 2 w (by norm_num) hw₂
  let N : ℝ≥0∞ := ‖S‖₊
  let a := apCharacteristic 1 w
  let Gc := 4 * N ^ 2 * ((2 : ℝ≥0∞) ^ d * (1 + a))
  let Fc := (a * ENNReal.ofReal (4 * Real.sqrt (d + 1 : ℝ)) ^ d) * a
  let D := farConstant d α A * a
  let C := Gc + Fc + 4 * D
  have ha : a < ⊤ := hw.2.2
  have hC : C < ⊤ := by
    have hG : Gc < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.pow_lt_top ENNReal.coe_lt_top))
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp)) (ENNReal.add_lt_top.mpr ⟨by simp, ha⟩))
    have hF : Fc < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ha (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) ha
    have hD : D < ⊤ := ENNReal.mul_lt_top (farConstant_ne_top d hK.alpha_pos A).lt_top ha
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨hG, hF⟩, ENNReal.mul_lt_top (by simp) hD⟩
  refine ⟨C.toNNReal, ?_⟩
  intro f hf hc hf₂ t ht
  have hf₁ : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hc
  have hfW : MemLp f 1 μ := hf.continuous.memLp_of_hasCompactSupport hc
  obtain ⟨Q, g, _, hdisj, havg, _, hout, hin, _, hgi, hsup, _, hb, _, _, hseries⟩ :=
    P102.U2.CZDecomposition.decomposition d hd f hf₁ t ht
  have hseries₂ := hseries hf₂
  obtain ⟨hg₂, _, _, _⟩ := hseries₂
  obtain ⟨hgW₂, henergy⟩ := weighted_good_part hw hf₁ hfW hgi hdisj hout hin hsup
  have hgW : MemLp g (ENNReal.ofReal (2 : ℝ)) (Specs.AN06.Weighted.weightMeasureValue w) := by
    change MemLp g (ENNReal.ofReal (2 : ℝ)) μ
    rw [ENNReal.ofReal_ofNat]
    exact hgW₂
  let G := T (hg₂.toLp g)
  let B := T (hf₂.toLp f - hg₂.toLp g)
  let F := ⋃ q : Q, cubeSet (enlargedDyadic q.1)
  let J := ∫⁻ x, ‖f x‖ₑ ∂μ
  let U := ENNReal.ofReal t
  let V := ENNReal.ofReal (t / 2)
  have hU₀ : U ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hU₁ : U ≠ ⊤ := ENNReal.ofReal_ne_top
  have hVI : V⁻¹ = 2 * U⁻¹ := by
    dsimp only [V, U]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    rw [div_eq_mul_inv, ENNReal.mul_inv (by simp) (by simp), inv_inv, mul_comm]
  have hGnorm : eLpNorm (G : EuclideanSpace ℝ (Fin d) → ℂ) 2 μ ≤ N * eLpNorm g 2 μ := by
    have hagrees : (S (hgW.toLp g) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] (G : EuclideanSpace ℝ (Fin d) → ℂ) :=
      hw.2.1.ae_weightMeasure_eq ▸ hS g hg₂ hgW
    rw [eLpNorm_congr_ae (p := 2) hagrees.symm]
    have h := S.le_opENorm (hgW.toLp g)
    rw [enorm_eq_nnnorm S, Lp.enorm_def, Lp.enorm_def,
      eLpNorm_congr_ae (p := ENNReal.ofReal (2 : ℝ)) hgW.coeFn_toLp] at h
    have hp (u : EuclideanSpace ℝ (Fin d) → ℂ) :
        eLpNorm u (ENNReal.ofReal (2 : ℝ)) (Specs.AN06.Weighted.weightMeasureValue w) =
          eLpNorm u 2 μ := by
      change eLpNorm u (ENNReal.ofReal (2 : ℝ)) μ = eLpNorm u 2 μ
      rw [ENNReal.ofReal_ofNat]
    simpa only [hp] using h
  have hG : μ {x | t / 2 < ‖G x‖} ≤ Gc * U⁻¹ * J := by
    calc
      _ ≤ V⁻¹ ^ 2 * eLpNorm (G : EuclideanSpace ℝ (Fin d) → ℂ) 2 μ ^ 2 :=
        measure_level_le_energy μ G (t / 2) (half_pos ht)
      _ ≤ V⁻¹ ^ 2 * (N ^ 2 * (((2 : ℝ≥0∞) ^ d * (1 + a)) * (U * J))) := by
        refine mul_le_mul' le_rfl ((pow_le_pow_left' hGnorm 2).trans ?_)
        rw [mul_pow]
        exact mul_le_mul' le_rfl henergy
      _ = Gc * U⁻¹ * J := by
        rw [hVI, mul_pow, pow_two (U⁻¹)]
        have hfour : (2 : ℝ≥0∞) ^ 2 = 4 := by norm_num
        rw [hfour]
        calc
          _ = (Gc * U⁻¹ * J) * (U * U⁻¹) := by dsimp only [Gc]; ac_rfl
          _ = _ := by rw [ENNReal.mul_inv_cancel hU₀ hU₁, mul_one]
  have hcube (q : Q) : μ (CZ.cube q.1) ≤
      (a * U⁻¹) * ∫⁻ x in CZ.cube q.1, ‖f x‖ₑ ∂μ := by
    have hta : U ≤ absAverage f (closedDyadic q.1) := by
      rw [← dyadic_average_norm_eq hf₁ q.1]
      exact ENNReal.ofReal_le_ofReal (havg q.1 q.2).1.le
    calc
      _ = U⁻¹ * (U * μ (CZ.cube q.1)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hU₀ hU₁, one_mul]
      _ ≤ U⁻¹ * (a * ∫⁻ x in CZ.cube q.1, ‖f x‖ₑ ∂μ) :=
        mul_le_mul' le_rfl ((mul_le_mul' hta le_rfl).trans (dyadic_weight_comparison hw hf₁ q.1))
      _ = _ := by ac_rfl
  have hF : μ F ≤ Fc * U⁻¹ * J := by
    let M := a * ENNReal.ofReal (4 * Real.sqrt (d + 1 : ℝ)) ^ d
    calc
      _ ≤ ∑' q : Q, μ (cubeSet (enlargedDyadic q.1)) := measure_iUnion_le _
      _ ≤ ∑' q : Q, M * ((a * U⁻¹) * ∫⁻ x in CZ.cube q.1, ‖f x‖ₑ ∂μ) :=
        ENNReal.tsum_le_tsum fun q =>
          (enlargedDyadic_weight hw q.1).trans (mul_le_mul' le_rfl (hcube q))
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        exact (mul_le_mul' le_rfl (mul_le_mul' le_rfl (sum_cube_integrals_le hdisj _))).trans_eq
          (by dsimp only [M, Fc, J]; ac_rfl)
  have hB : (μ.restrict Fᶜ) {x | t / 2 < ‖B x‖} ≤ (4 * D) * U⁻¹ * J := by
    calc
      _ ≤ V⁻¹ * eLpNorm (B : EuclideanSpace ℝ (Fin d) → ℂ) 1 (μ.restrict Fᶜ) :=
        measure_norm_gt_le_one _ B _ (half_pos ht)
      _ ≤ V⁻¹ * ((2 * D) * J) :=
        mul_le_mul' le_rfl (weighted_bad_part hK hw hf₁ hf₂ hg₂ hdisj hb (hseries hf₂))
      _ = _ := by
        rw [hVI, show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
        ac_rfl
  have he : T (hf₂.toLp f) = G + B := by
    dsimp only [G, B]
    rw [← map_add, add_sub_cancel]
  change μ {x | t < ‖T (hf₂.toLp f) x‖} ≤ (↑C.toNNReal / U) * J
  rw [ENNReal.coe_toNNReal hC.ne, he]
  calc
    _ ≤ μ {x | t / 2 < ‖G x‖} + μ {x | t / 2 < ‖B x‖} :=
      weighted_level_triangle hw.2.1 G B t
    _ ≤ (Gc * U⁻¹ * J) + (Fc * U⁻¹ * J + (4 * D) * U⁻¹ * J) :=
      add_le_add hG ((measure_level_le_region μ B (Lp.stronglyMeasurable B) (t / 2) F).trans
        (add_le_add hF hB))
    _ = _ := by rw [← add_assoc, ← add_mul, ← add_mul, ← add_mul, ← add_mul, div_eq_mul_inv]

end

end FourierAN06.Weighted
