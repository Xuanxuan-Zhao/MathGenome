import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeGeometry
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.StandardWeakBound
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.WeakMoment
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.DyadicSharpMaximal
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.SingularSharpControl
import Mathlib.Analysis.MeanInequalitiesPow

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace AN06.Weighted

open AN06.Geometry AN06.SingularIntegrals
open AN06.Interpolation (weakSize)

noncomputable section

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem cube_volume_ne_zero (Q : Cube d) : volume (cubeSet Q) ≠ 0 := by
  rw [volume_cubeSet]
  exact pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr Q.2.property)

private theorem cube_volume_ne_top (Q : Cube d) : volume (cubeSet Q) ≠ ∞ := by
  rw [volume_cubeSet]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

private theorem norm_coord_le (z : E) (i : Fin d) : |z i| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private theorem norm_le_sqrt_dim_mul {z : E} {r : ℝ}
    (hr : 0 ≤ r) (hz : ∀ i, |z i| ≤ r) : ‖z‖ ≤ Real.sqrt d * r := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    (∑ i : Fin d, z i ^ 2) ≤ ∑ _i : Fin d, r ^ 2 := by
      exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (by simpa [abs_of_nonneg hr] using hz i)
    _ = (d : ℝ) * r ^ 2 := by simp

private theorem dyadicBox_subset_cube (Q : Cube d) : dyadicBox Q ⊆ cubeSet Q := by
  intro x hx i
  have hi := (mem_dyadicBox Q x).mp hx i
  change Q.1 i - (Q.2 : ℝ) / 2 ≤ x i ∧
    x i < Q.1 i - (Q.2 : ℝ) / 2 + (Q.2 : ℝ) at hi
  exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩

private theorem cube_mass_le {f : E → ℂ} {x : E} (Q : Cube d) (hx : x ∈ cubeSet Q) :
    (∫⁻ z in cubeSet Q, ‖f z‖ₑ) ≤ volume (cubeSet Q) * cubeMaximal f x := by
  have h : absAverage f Q ≤ cubeMaximal f x :=
    le_iSup_of_le Q (le_iSup_of_le hx le_rfl)
  have hm : absAverage f Q * volume (cubeSet Q) ≤ cubeMaximal f x * volume (cubeSet Q) := by
    gcongr
  rwa [absAverage, ENNReal.div_mul_cancel (cube_volume_ne_zero Q) (cube_volume_ne_top Q),
    mul_comm (cubeMaximal f x)] at hm

private theorem weakSize_le_of_core {T : Operator d} {C : ℝ≥0}
    (hT : P102.U2.CZWeak.CoreBound T C) {f : E → ℂ}
    (h₁ : MemLp f 1 volume) (h₂ : MemLp f 2 volume) :
    weakSize volume 1 (T (h₂.toLp f) : E → ℂ) ≤ (C : ℝ≥0∞) * eLpNorm f 1 volume := by
  change P102.U2.weakSize volume 1 _ ≤ _
  unfold P102.U2.weakSize
  refine iSup_le fun t => iSup_le fun ht => ?_
  rw [div_one, ENNReal.rpow_one]
  calc
    _ ≤ ENNReal.ofReal t * (ENNReal.ofReal ((C : ℝ) / t) * eLpNorm f 1 volume) :=
      by gcongr; exact hT f h₁ h₂ t ht
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le,
        show t * ((C : ℝ) / t) = (C : ℝ) by field_simp, ENNReal.ofReal_coe_nnreal]

private theorem fractional_modulus_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (a b : ℂ) : |‖a‖ ^ δ - ‖b‖ ^ δ| ≤ ‖a - b‖ ^ δ := by
  have hab (a b : ℂ) : ‖a‖ ^ δ ≤ ‖b‖ ^ δ + ‖a - b‖ ^ δ := by
    calc
      _ ≤ (‖b‖ + ‖a - b‖) ^ δ :=
        Real.rpow_le_rpow (norm_nonneg _) (by simpa [add_comm] using norm_le_norm_add_norm_sub' a b) hδ
      _ ≤ _ := Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hδ hδ₁
  have hba := hab b a
  rw [norm_sub_rev b a] at hba
  exact abs_le.mpr ⟨by linarith, by linarith [hab a b]⟩

private theorem mean_oscillation_le {g : E → ℝ} {Q : Cube d}
    (hg : IntegrableOn g (cubeSet Q)) (b : ℝ) :
    dyadicAbsAverage (fun y => g y - dyadicAverage g Q) Q ≤
      2 * ((∫⁻ y in cubeSet Q, ‖g y - b‖ₑ) / volume (cubeSet Q)) := by
  let μ : Measure E := volume.restrict (cubeSet Q)
  let m := volume (cubeSet Q)
  let a := dyadicAverage g Q
  let J := ∫⁻ y, ‖g y - b‖ₑ ∂μ
  have hm₀ : m ≠ 0 := cube_volume_ne_zero Q
  have hmt : m ≠ ∞ := cube_volume_ne_top Q
  have hmpos : 0 < m.toReal := ENNReal.toReal_pos hm₀ hmt
  have huniv : μ univ = m := by simp [μ, m]
  have hc : Integrable (fun _ : E => b) μ := integrable_const_iff.mpr
    (Or.inr ⟨huniv ▸ hmt.lt_top⟩)
  have hab : a - b = m.toReal⁻¹ * ∫ y, (g y - b) ∂μ := by
    rw [integral_sub hg hc, integral_const, measureReal_def, huniv]
    change a - b = m.toReal⁻¹ * ((∫ y, g y ∂μ) - m.toReal * b)
    rw [show a = m.toReal⁻¹ * ∫ y, g y ∂μ from dyadicAverage_eq_closed g Q]
    field_simp
  have hab' : ‖a - b‖ₑ ≤ J / m := by
    rw [hab, enorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos hmpos, ENNReal.ofReal_toReal hmt, div_eq_mul_inv, mul_comm J m⁻¹]
    gcongr
    exact enorm_integral_le_lintegral_enorm (μ := μ) (fun y => g y - b)
  rw [show dyadicAbsAverage (fun y => g y - a) Q =
      (∫⁻ y, ‖g y - a‖ₑ ∂μ) / m from dyadicNonnegAverage_eq_closed _ Q]
  calc
    _ ≤ (∫⁻ y, (‖g y - b‖ₑ + ‖a - b‖ₑ) ∂μ) / m := by
      apply ENNReal.div_le_div_right (lintegral_mono fun y => ?_)
      simpa only [← sub_add_sub_cancel (g y) b a, enorm_sub_rev b a] using
        (enorm_add_le (g y - b) (b - a))
    _ = (J + ‖a - b‖ₑ * m) / m := by
      rw [lintegral_add_right _ measurable_const, lintegral_const, huniv]
    _ ≤ (J + (J / m) * m) / m := by gcongr
    _ = _ := by rw [ENNReal.div_mul_cancel hm₀ hmt, ← two_mul, mul_div_assoc]

private def centeredCube (c : E) (r : ℝ) (hr : 0 < r) : Cube d :=
  (c, ⟨2 * r, by positivity⟩)

private theorem mem_centeredCube {c z : E} {r : ℝ} {hr : 0 < r} :
    z ∈ cubeSet (centeredCube c r hr) ↔ ∀ i, |(z - c) i| ≤ r := by
  change (∀ i, |z i - c i| ≤ 2 * r / 2) ↔ _
  simp [PiLp.sub_apply]

private theorem norm_ge_of_not_mem_centeredCube {c z : E} {r : ℝ} {hr : 0 < r}
    (hz : z ∉ cubeSet (centeredCube c r hr)) : r ≤ ‖c - z‖ := by
  rw [mem_centeredCube, not_forall] at hz
  obtain ⟨i, hi⟩ := hz
  rw [norm_sub_rev]
  exact (le_of_not_ge hi).trans (norm_coord_le _ i)

private def farConstant (d : ℕ) (α : ℝ) (A : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal ((A : ℝ) * (4 : ℝ) ^ d) *
    (1 - ENNReal.ofReal ((2 : ℝ) ^ (-α)))⁻¹

private theorem farConstant_ne_top (d : ℕ) {α : ℝ} (hα : 0 < α) (A : ℝ≥0) :
    farConstant d α A ≠ ∞ := by
  have hq : ENNReal.ofReal ((2 : ℝ) ^ (-α)) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < 1)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hq)))

private theorem exterior_kernel_integrable {K : Kernel d} {A : ℝ≥0}
    (hm : KernelMeasurable K) (hK : KernelSize K A) {f : E → ℂ}
    (hf : Integrable f) {c y : E} {R : ℝ} (hR : 0 < R) (hy : 2 * ‖c - y‖ ≤ R) :
    IntegrableOn (fun z => K y z * f z) (cubeSet (centeredCube c R hR))ᶜ := by
  let U := (cubeSet (centeredCube c R hR))ᶜ
  have hU : MeasurableSet U := (measurableSet_cubeSet _).compl
  have hsep (z : E) (hz : z ∈ U) : R / 2 ≤ ‖y - z‖ := by
    have h := norm_ge_of_not_mem_centeredCube hz
    have htri : ‖c - z‖ ≤ ‖c - y‖ + ‖y - z‖ :=
      (sub_add_sub_cancel c y z) ▸ norm_add_le (c - y) (y - z)
    linarith
  have hdiff (z : E) (hz : z ∈ U) : y ≠ z := by
    intro he
    have hs := hsep z hz
    rw [he, sub_self, norm_zero] at hs
    linarith
  have hzK : Measurable (zeroDiagonal K y) :=
    ((kernelMeasurable_iff K).mp hm).comp (measurable_const.prodMk measurable_id)
  have hin : Integrable (fun z => ((A : ℝ) / (R / 2) ^ d) * ‖f z‖)
      (volume.restrict U) := (hf.norm.const_mul _).integrableOn
  have ha : (fun z => zeroDiagonal K y z * f z) =ᵐ[volume.restrict U]
      fun z => K y z * f z := by
    filter_upwards [ae_restrict_mem hU] with z hz
    simp [zeroDiagonal, Specs.AN06.SingularIntegrals.zeroDiagonal, hdiff z hz]
  apply (integrable_congr ha).mp
  refine hin.mono' (hzK.aestronglyMeasurable.mul hf.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem hU] with z hz
  rw [show zeroDiagonal K y z = K y z by
    exact ite_eq_right (hdiff z hz), norm_mul]
  refine mul_le_mul_of_nonneg_right ((hK y z (hdiff z hz)).trans ?_) (norm_nonneg _)
  exact div_le_div_of_nonneg_left A.coe_nonneg (by positivity)
    (pow_le_pow_left₀ (by positivity) (hsep z hz) _)

private theorem shell_coefficient (d n : ℕ) (A : ℝ≥0) (α : ℝ) {R : ℝ} (hR : 0 < R) :
    let r := R * (2 : ℝ) ^ n
    ((A : ℝ) * R ^ α / r ^ ((d : ℝ) + α)) * (4 * r) ^ d =
      ((A : ℝ) * (4 : ℝ) ^ d) * ((2 : ℝ) ^ (-α)) ^ n := by
  dsimp only
  have hr : 0 < R * (2 : ℝ) ^ n := by positivity
  rw [Real.rpow_add hr, Real.rpow_natCast, mul_pow, Real.mul_rpow hR.le (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  ring

/-- The first-variable estimate on each exterior shell gains a factor
`2 ^ (-α * n)` after the shell mass is estimated by a cube average. -/
private theorem exterior_kernel_difference_le {K : Kernel d} {α : ℝ} {A : ℝ≥0}
    (hα : 0 < α) (hK : KernelFirstRegularity K α A) {f : E → ℂ}
    {c x y : E} {R : ℝ} (hR : 0 < R) (hx : ‖x - c‖ ≤ R) (hy : 2 * ‖c - y‖ ≤ R) :
    (∫⁻ z in (cubeSet (centeredCube c R hR))ᶜ, ‖(K y z - K c z) * f z‖ₑ) ≤
      farConstant d α A * cubeMaximal f x := by
  let r (n : ℕ) := R * (2 : ℝ) ^ n
  let shell (n : ℕ) : Set E := {z | r n ≤ ‖c - z‖ ∧ ‖c - z‖ < r (n + 1)}
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr₀ (n : ℕ) : R ≤ r n := by
    dsimp [r]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)) hR.le
  have hr_succ (n : ℕ) : r (n + 1) = 2 * r n := by
    simp [r, pow_succ, mul_comm, mul_left_comm]
  have hcover : (cubeSet (centeredCube c R hR))ᶜ ⊆ ⋃ n, shell n := by
    intro z hz
    have hlow := norm_ge_of_not_mem_centeredCube hz
    have hex : ∃ n, ‖c - z‖ < r n := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖c - z‖ / R) (by norm_num : (1 : ℝ) < 2)
      exact ⟨n, by simpa [r, mul_comm] using (div_lt_iff₀ hR).mp hn⟩
    have hn := Nat.find_spec hex
    cases he : Nat.find hex with
    | zero =>
      rw [he, show r 0 = R by simp [r]] at hn
      exact (not_lt_of_ge hlow hn).elim
    | succ n =>
      refine mem_iUnion.mpr ⟨n, ?_⟩
      exact ⟨le_of_not_gt (Nat.find_min hex (by omega : n < Nat.find hex)), he ▸ hn⟩
  let B (n : ℕ) : Cube d := centeredCube c (2 * r n) (by positivity)
  have hB (n : ℕ) : shell n ⊆ cubeSet (B n) := by
    intro z hz
    have hz' := hz.2
    rw [hr_succ] at hz'
    exact mem_centeredCube.mpr fun i => (norm_coord_le _ i).trans
      (by simpa only [norm_sub_rev z c] using hz'.le)
  have hxB (n : ℕ) : x ∈ cubeSet (B n) :=
    mem_centeredCube.mpr fun i => (norm_coord_le _ i).trans
      (hx.trans (by linarith [hr₀ n, hr n]))
  let M := cubeMaximal f x
  let q := ENNReal.ofReal ((2 : ℝ) ^ (-α))
  let L := ENNReal.ofReal ((A : ℝ) * (4 : ℝ) ^ d)
  let H (n : ℕ) := ENNReal.ofReal ((A : ℝ) * R ^ α / (r n) ^ ((d : ℝ) + α))
  let F (z : E) := ‖(K y z - K c z) * f z‖ₑ
  have hshell (n : ℕ) : (∫⁻ z in shell n, F z) ≤ (L * M) * q ^ n := by
    have hmeas : MeasurableSet (shell n) :=
      (measurableSet_le measurable_const ((continuous_const.sub continuous_id).norm.measurable)).inter
        (measurableSet_lt ((continuous_const.sub continuous_id).norm.measurable) measurable_const)
    have hvol : volume (cubeSet (B n)) = ENNReal.ofReal ((4 * r n) ^ d) := by
      rw [volume_cubeSet, ENNReal.ofReal_pow (show 0 ≤ 4 * r n by positivity)]
      change ENNReal.ofReal (2 * (2 * r n)) ^ d = _
      rw [show 2 * (2 * r n) = 4 * r n by ring]
    calc
      _ ≤ ∫⁻ z in shell n, H n * ‖f z‖ₑ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hmeas] with z hz
        have hz₀ := (hr n).trans_le hz.1
        have hyR : ‖c - y‖ ≤ R := by linarith
        have hreg := hK c z y (sub_ne_zero.mp (norm_pos_iff.mp hz₀))
          (hy.trans ((hr₀ n).trans hz.1))
        dsimp only [F, H]
        rw [enorm_mul, ← ofReal_norm, norm_sub_rev (K y z) (K c z)]
        gcongr
        refine hreg.trans (div_le_div_of_nonneg_right ?_ (by positivity))
          |>.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
        · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hyR hα.le) A.coe_nonneg
        · exact Real.rpow_le_rpow (hr n).le hz.1 (by positivity)
      _ = H n * ∫⁻ z in shell n, ‖f z‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ H n * (volume (cubeSet (B n)) * M) := by
        gcongr
        exact (lintegral_mono_set (hB n)).trans (cube_mass_le (B n) (hxB n))
      _ = (L * M) * q ^ n := by
        rw [← mul_assoc, hvol]
        dsimp only [H, L, q]
        rw [← ENNReal.ofReal_mul (by positivity), shell_coefficient d n A α hR,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
        ac_rfl
  calc
    _ ≤ ∫⁻ z in ⋃ n, shell n, F z := lintegral_mono_set hcover
    _ ≤ ∑' n, ∫⁻ z in shell n, F z := lintegral_iUnion_le _ _
    _ ≤ ∑' n, (L * M) * q ^ n := ENNReal.tsum_le_tsum hshell
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      change (L * M) * (1 - q)⁻¹ = (L * (1 - q)⁻¹) * M
      ac_rfl

private theorem exterior_integral_oscillation {K : Kernel d} {α : ℝ} {A : ℝ≥0}
    (hm : KernelMeasurable K) (hsize : KernelSize K A) (hα : 0 < α)
    (hK : KernelFirstRegularity K α A) {f : E → ℂ} (hf : Integrable f)
    {c x y : E} {R : ℝ} (hR : 0 < R) (hx : ‖x - c‖ ≤ R) (hy : 2 * ‖c - y‖ ≤ R) :
    ‖(∫ z in (cubeSet (centeredCube c R hR))ᶜ, K y z * f z) -
      (∫ z in (cubeSet (centeredCube c R hR))ᶜ, K c z * f z)‖ₑ ≤
        farConstant d α A * cubeMaximal f x := by
  rw [← integral_sub (exterior_kernel_integrable hm hsize hf hR hy)
    (exterior_kernel_integrable hm hsize hf hR (by simpa using hR.le))]
  simp_rw [← sub_mul]
  exact (enorm_integral_le_lintegral_enorm _).trans
    (exterior_kernel_difference_le hα hK hR hx hy)

private def enlargement (d : ℕ) : ℝ := 8 * Real.sqrt d

private def nearConstant (d : ℕ) (C : ℝ≥0) (δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (1 - δ)) *
    ((C : ℝ≥0∞) * (ENNReal.ofReal (enlargement d)) ^ d) ^ δ

private theorem nearConstant_ne_top (d : ℕ) (C : ℝ≥0) {δ : ℝ} (hδ : 0 ≤ δ) :
    nearConstant d C δ ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hδ
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))

private theorem near_part_moment {T : Operator d} {C : ℝ≥0}
    (hT : P102.U2.CZWeak.CoreBound T C) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    {f : E → ℂ} {Q P : Cube d} {x : E} (hx : x ∈ cubeSet P)
    (hvol : volume (cubeSet P) = (ENNReal.ofReal (enlargement d)) ^ d * volume (cubeSet Q))
    (h₁ : MemLp ((cubeSet P).indicator f) 1 volume)
    (h₂ : MemLp ((cubeSet P).indicator f) 2 volume) :
    let u : E → ℂ := T (h₂.toLp ((cubeSet P).indicator f))
    (∫⁻ y in cubeSet Q, ‖u y‖ₑ ^ δ) / volume (cubeSet Q) ≤
      nearConstant d C δ * cubeMaximal f x ^ δ := by
  dsimp only
  let u : E → ℂ := T (h₂.toLp ((cubeSet P).indicator f))
  let m := volume (cubeSet Q)
  let M := cubeMaximal f x
  let D := (ENNReal.ofReal (enlargement d)) ^ d
  have hm₀ : m ≠ 0 := cube_volume_ne_zero Q
  have hmt : m ≠ ∞ := cube_volume_ne_top Q
  have hn : AEMeasurable (fun y => ‖u y‖) volume := (Lp.aestronglyMeasurable _).aemeasurable.norm
  have hnorm : eLpNorm ((cubeSet P).indicator f) 1 volume =
      ∫⁻ y in cubeSet P, ‖f y‖ₑ := by
    rw [eLpNorm_one_eq_lintegral_enorm h₁.aestronglyMeasurable]
    simp_rw [enorm_indicator_eq_indicator_enorm]
    rw [lintegral_indicator (measurableSet_cubeSet _)]
  have hV : weakSize volume 1 u / m ≤ ((C : ℝ≥0∞) * D) * M := by
    calc
      _ ≤ ((C : ℝ≥0∞) * eLpNorm ((cubeSet P).indicator f) 1 volume) / m :=
        ENNReal.div_le_div_right (weakSize_le_of_core hT h₁ h₂) _
      _ ≤ ((C : ℝ≥0∞) * (volume (cubeSet P) * M)) / m := by
        rw [hnorm]
        gcongr
        exact cube_mass_le P hx
      _ = _ := by
        rw [hvol]
        change ((C : ℝ≥0∞) * (D * m * M)) / m = _
        rw [show (C : ℝ≥0∞) * (D * m * M) = ((C : ℝ≥0∞) * D * M) * m by ac_rfl,
          ENNReal.mul_div_cancel_right hm₀ hmt]
  calc
    _ ≤ ENNReal.ofReal (1 / (1 - δ)) * (weakSize volume 1 u / m) ^ δ := by
      have he (y : E) : ENNReal.ofReal (‖u y‖ ^ δ) = ‖u y‖ₑ ^ δ := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (u y)) hδ.le, ofReal_norm]
      simpa only [he] using
        localWeakL1Moment volume u hn δ hδ hδ₁ (cubeSet Q) (measurableSet_cubeSet Q)
          (pos_iff_ne_zero.mpr hm₀) hmt.lt_top
    _ ≤ _ := by
      unfold nearConstant
      rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hδ.le]
      gcongr

private theorem fractional_modulus_enorm_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (a b : ℂ) : ‖‖a‖ ^ δ - ‖b‖ ^ δ‖ₑ ≤ ‖a - b‖ₑ ^ δ := by
  calc
    _ ≤ ENNReal.ofReal (‖a - b‖ ^ δ) := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (fractional_modulus_sub_le hδ hδ₁ a b)
    _ = _ := by rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (a - b)) hδ, ofReal_norm]

private def sharpConstant (d : ℕ) (α : ℝ) (A C : ℝ≥0) (δ : ℝ) : ℝ≥0∞ :=
  2 * (nearConstant d C δ + farConstant d α A ^ δ)

private theorem sharpConstant_ne_top (d : ℕ) {α : ℝ} (hα : 0 < α) (A C : ℝ≥0)
    {δ : ℝ} (hδ : 0 ≤ δ) : sharpConstant d α A C δ ≠ ∞ :=
  ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr
    ⟨nearConstant_ne_top d C hδ, ENNReal.rpow_ne_top_of_nonneg hδ (farConstant_ne_top d hα A)⟩)

private theorem sharp_control_on_cube (hd : 0 < d) {T : Operator d} {K : Kernel d}
    {α : ℝ} {A C : ℝ≥0} (hK : StandardKernel T K α A) (hT : P102.U2.CZWeak.CoreBound T C)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    {f : E → ℂ} (hf : Integrable f) (hc : HasCompactSupport f) (h₂ : MemLp f 2 volume)
    {v : E → ℂ} (hv : v =ᵐ[volume] (T (h₂.toLp f) : E → ℂ))
    {Q : Cube d} {x : E} (hx : x ∈ cubeSet Q) :
    let g : E → ℝ := fun y => ‖v y‖ ^ δ
    dyadicAbsAverage (fun y => g y - dyadicAverage g Q) Q ≤
      sharpConstant d α A C δ * cubeMaximal f x ^ δ := by
  dsimp only
  let g : E → ℝ := fun y => ‖v y‖ ^ δ
  let m := volume (cubeSet Q)
  let M := cubeMaximal f x
  have h₁ : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
  have hm₀ : m ≠ 0 := cube_volume_ne_zero Q
  have hmt : m ≠ ∞ := cube_volume_ne_top Q
  have hvmeas : AEMeasurable (fun y => ‖v y‖) volume :=
    ((Lp.aestronglyMeasurable (T (h₂.toLp f))).congr hv.symm).aemeasurable.norm
  have hvweak : weakSize volume 1 v < ∞ :=
    (AN06.Interpolation.weakSize_congr_ae hv 1).trans_le
      (weakSize_le_of_core hT h₁ h₂) |>.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h₁.eLpNorm_lt_top)
  have hg : IntegrableOn g (cubeSet Q) :=
    (localWeakL1Moment_real volume v hvmeas hvweak δ hδ hδ₁ (cubeSet Q)
      (measurableSet_cubeSet Q) (pos_iff_ne_zero.mpr hm₀) hmt.lt_top).1
  let R := 4 * Real.sqrt d * (Q.2 : ℝ)
  have hR : 0 < R := mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (by exact_mod_cast hd)))
    Q.2.property
  have hs : 0 < enlargement d := mul_pos (by norm_num) (Real.sqrt_pos.2 (by exact_mod_cast hd))
  let P := centeredCube Q.1 R hR
  have hP : P = cubeDilate (enlargement d) hs Q := by
    refine Prod.ext (by rfl) ?_
    apply Subtype.ext
    change 2 * (4 * Real.sqrt (d : ℝ) * (Q.2 : ℝ)) = 8 * Real.sqrt (d : ℝ) * (Q.2 : ℝ)
    ring
  have hvol : volume (cubeSet P) = (ENNReal.ofReal (enlargement d)) ^ d * m := by
    rw [hP, volume_cubeDilate]
  have hQnorm (y : E) (hy : y ∈ cubeSet Q) : ‖y - Q.1‖ ≤ R / 8 := by
    have hnonneg : 0 ≤ (Q.2 : ℝ) / 2 := div_nonneg Q.2.property.le (by norm_num)
    have hnorm := norm_le_sqrt_dim_mul (z := y - Q.1) hnonneg hy
    convert hnorm using 1
    dsimp [R]
    ring
  have hQopen (y : E) (hy : y ∈ cubeSet Q) : y ∈ openCubeSet P := by
    intro i
    have hi := (norm_coord_le (y - Q.1) i).trans (hQnorm y hy)
    change |y i - Q.1 i| < 2 * R / 2
    change |y i - Q.1 i| ≤ R / 8 at hi
    linarith
  have hxP : x ∈ cubeSet P := fun i => le_of_lt (hQopen x hx i)
  have hPm : MeasurableSet (cubeSet P) := measurableSet_cubeSet P
  let f₁ := (cubeSet P).indicator f
  let f₂ := (cubeSet P)ᶜ.indicator f
  have h₁₁ : MemLp f₁ 1 volume := h₁.indicator hPm.nullMeasurableSet
  have h₂₁ : MemLp f₁ 2 volume := h₂.indicator hPm.nullMeasurableSet
  have h₂₂ : MemLp f₂ 2 volume := h₂.indicator hPm.compl.nullMeasurableSet
  let u : E → ℂ := T (h₂₁.toLp f₁)
  have hlocal : (∫⁻ y in cubeSet Q, ‖u y‖ₑ ^ δ) / m ≤ nearConstant d C δ * M ^ δ :=
    near_part_moment hT hδ hδ₁ hxP hvol h₁₁ h₂₁
  let S := tsupport f ∩ (openCubeSet P)ᶜ
  have hSc : IsCompact S :=
    hc.inter_right (interior_cubeSet P ▸ isOpen_interior).isClosed_compl
  have hzero : ∀ᵐ y ∂volume, y ∉ S → f₂ y = 0 := by
    refine ae_of_all _ fun y hy => ?_
    by_cases hP' : y ∈ cubeSet P
    · simp [f₂, hP']
    · have ho : y ∉ openCubeSet P := fun h => hP' (fun i => (h i).le)
      have ht : y ∉ tsupport f := fun h => hy ⟨h, ho⟩
      have hz : f y = 0 := by
        by_contra h
        exact ht (subset_closure h)
      simp [f₂, hP', hz]
  let F (y : E) : ℂ := ∫ z in (cubeSet P)ᶜ, K y z * f z
  have hF : (T (h₂₂.toLp f₂) : E → ℂ) =ᵐ[volume.restrict (cubeSet Q)] F := by
    filter_upwards [ae_restrict_of_ae (hK.offSupport f₂ h₂₂ S hSc hzero),
      ae_restrict_mem (measurableSet_cubeSet Q)] with y hy hyQ
    rw [hy (fun h => h.2 (hQopen y hyQ))]
    dsimp only [F]
    rw [← integral_indicator hPm.compl]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by by_cases hz : z ∈ cubeSet P <;> simp [f₂, hz]
  have hsplit : h₂.toLp f = h₂₁.toLp f₁ + h₂₂.toLp f₂ := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact ae_of_all _ fun y => by
      by_cases hy : y ∈ cubeSet P <;> simp [Pi.add_apply, f₁, f₂, hy]
  have hvsplit : v =ᵐ[volume.restrict (cubeSet Q)] fun y => u y + F y := by
    have hv' := hv
    rw [hsplit, map_add] at hv'
    filter_upwards [ae_restrict_of_ae (hv'.trans (Lp.coeFn_add _ _)), hF] with y hy hFy
    simpa only [Pi.add_apply, hFy] using hy
  let B := (farConstant d α A * M) ^ δ
  let b := ‖F Q.1‖ ^ δ
  have hpoint : ∀ᵐ y ∂volume.restrict (cubeSet Q), ‖g y - b‖ₑ ≤ ‖u y‖ₑ ^ δ + B := by
    filter_upwards [hvsplit, ae_restrict_mem (measurableSet_cubeSet Q)] with y hy hyQ
    have hyR : 2 * ‖Q.1 - y‖ ≤ R := by linarith [hQnorm y hyQ, norm_sub_rev Q.1 y]
    have hxR : ‖x - Q.1‖ ≤ R := by linarith [hQnorm x hx]
    have hfar := exterior_integral_oscillation hK.measurable hK.size hK.alpha_pos
      hK.firstRegularity hf hR hxR hyR
    have hsum : ‖v y - F Q.1‖ₑ ≤ ‖u y‖ₑ + ‖F y - F Q.1‖ₑ := by
      rw [hy, add_sub_assoc]
      exact enorm_add_le _ _
    calc
      _ ≤ ‖v y - F Q.1‖ₑ ^ δ := fractional_modulus_enorm_sub_le hδ.le hδ₁.le _ _
      _ ≤ (‖u y‖ₑ + ‖F y - F Q.1‖ₑ) ^ δ := ENNReal.rpow_le_rpow hsum hδ.le
      _ ≤ ‖u y‖ₑ ^ δ + ‖F y - F Q.1‖ₑ ^ δ :=
        ENNReal.rpow_add_le_add_rpow _ _ hδ.le hδ₁.le
      _ ≤ _ := by
        dsimp [B]
        gcongr
  have hcmp : (∫⁻ y in cubeSet Q, ‖g y - b‖ₑ) / m ≤
      (nearConstant d C δ + farConstant d α A ^ δ) * M ^ δ := by
    calc
      _ ≤ (∫⁻ y in cubeSet Q, (‖u y‖ₑ ^ δ + B)) / m :=
        ENNReal.div_le_div_right (lintegral_mono_ae hpoint) _
      _ = ((∫⁻ y in cubeSet Q, ‖u y‖ₑ ^ δ) + B * m) / m := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ nearConstant d C δ * M ^ δ + B := by
        rw [ENNReal.add_div, ENNReal.mul_div_cancel_right hm₀ hmt]
        gcongr
      _ = _ := by rw [add_mul, show B = _ from ENNReal.mul_rpow_of_nonneg _ _ hδ.le]
  exact (mean_oscillation_le hg b).trans (by
    rw [sharpConstant, mul_assoc]
    gcongr)

/-- The dyadic mean oscillation of the fractional modulus of a standard
Calderón–Zygmund action is controlled by the uncentered cube maximal function. -/
theorem singular_sharp_control : Specs.AN06.Weighted.singularSharpControlType := by
  obtain ⟨W, hW⟩ := standard_weak_extension
  refine ⟨fun d α A N δ => (sharpConstant d α A (W d α A N) δ).toNNReal, ?_⟩
  intro d hd T K α A hK δ hδ hδ₁ G _ f hsm hc
  dsimp only
  intro v hv x
  have hcore := (hW d hd T K α A hK.alpha_pos hK.alpha_le_one hK.measurable hK.offSupport
    hK.size hK.secondRegularity).1
  rw [ENNReal.coe_toNNReal (sharpConstant_ne_top d hK.alpha_pos A _ hδ.le)]
  change dyadicSharpMaximal G (fun y => ‖v y‖ ^ δ) x ≤
    sharpConstant d α A (W d α A ‖T‖₊) δ * cubeMaximal f x ^ δ
  unfold dyadicSharpMaximal
  refine iSup_le fun q => iSup_le fun hq => ?_
  exact sharp_control_on_cube hd hK hcore hδ hδ₁
    (hsm.continuous.integrable_of_hasCompactSupport hc) hc _ hv (dyadicBox_subset_cube _ hq)

end

end AN06.Weighted
