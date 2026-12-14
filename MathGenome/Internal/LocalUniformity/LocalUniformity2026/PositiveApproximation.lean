import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PositiveApproximation
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.FejerRecovery
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.TorusBasis
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.CircleKernelDomination
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace LocalUniformity.PositiveApproximation

universe u

open PositiveApproximationSpec AN06.Fourier.TorusSpec AN06.Fourier.FejerKernelSpec

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem mem_frequencies (n : ℕ) (m : ℤ) :
    m ∈ P102.Periodic.frequencies n ↔ m.natAbs ≤ n := by
  rw [P102.Periodic.frequencies, Finset.mem_Icc, ← abs_le]
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Iff.rfl

private theorem weight_of_mem {n : ℕ} {m : ℤ} (hm : m ∈ P102.Periodic.frequencies n) :
    weight n m = 1 - (m.natAbs : ℝ) / (n + 1 : ℝ) := by
  have h : (m.natAbs : ℝ) ≤ (n : ℝ) := by exact_mod_cast (mem_frequencies n m).mp hm
  unfold weight
  rw [max_eq_right]
  rw [sub_nonneg, div_le_iff₀ (by positivity)]
  linarith

private theorem weight_of_not_mem {n : ℕ} {m : ℤ} (hm : m ∉ P102.Periodic.frequencies n) :
    weight n m = 0 := by
  have h : (n + 1 : ℝ) ≤ (m.natAbs : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge fun h => hm ((mem_frequencies n m).mpr h))
  unfold weight
  apply max_eq_left
  rw [sub_nonpos, le_div_iff₀ (by positivity), one_mul]
  exact h

theorem circleKernel_conditional : circleKernelStatement := by
  intro n
  refine ⟨AN06.Fourier.fejerKernel_nonnegative n, AN06.Fourier.fejerKernel_mass n, ?_⟩
  intro m
  classical
  have hex (x : PositiveApproximationSpec.Circle) :
      fejerKernel n x = ∑ k ∈ P102.Periodic.frequencies n, (weight n k : ℂ) * fourier k x := by
    rw [show fejerKernel n x = P102.Periodic.fejerKernel 1 n x from rfl,
      P102.Periodic.fejerKernel_expansion]
    exact Finset.sum_congr rfl fun k hk => by rw [weight_of_mem hk]
  simp_rw [hex, Finset.sum_mul, mul_assoc, ← fourier_add]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    change (∑ k ∈ P102.Periodic.frequencies n,
      (weight n k : ℂ) * (∫ x, P102.Periodic.mode 1 (k + -m) x ∂circleHaar)) = _
    simp_rw [P102.Periodic.integral_mode, add_neg_eq_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [weight_of_not_mem hm, Complex.ofReal_zero]
  · intro k _
    exact ((fourier (k + -m) : C(PositiveApproximationSpec.Circle, ℂ)).continuous.const_mul
      _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem productKernel_conditional : productKernelStatement := by
  intro d n
  refine ⟨AN06.Fourier.fejerProduct_nonnegative d n, AN06.Fourier.fejerProduct_mass d n, ?_⟩
  intro k
  unfold coefficient
  change (∫ x : UnitTorus d, (∏ j, fejerKernel n (x j)) *
    (∏ j, fourier (-(k j)) (x j)) ∂haar 1 d) = _
  simp_rw [← Finset.prod_mul_distrib]
  exact (integral_fintype_prod_eq_prod (μ := fun _ : Fin d => circleHaar)
    (fun j t => fejerKernel n t * fourier (-(k j)) t)).trans
    (Finset.prod_congr rfl fun j _ => (circleKernel_conditional n).2.2 (k j))

open private AN06.Fourier.fejerProduct_expansion AN06.Fourier.mode_sub
  AN06.Fourier.mode_norm from MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.FejerKernel

theorem polynomial_conditional : polynomialStatement := by
  intro d n f hf x
  let : (haar 1 d).IsNegInvariant :=
    Measure.pi.isNegInvariant (fun _ : Fin d => circleHaar)
  let w (k : Frequency d) : ℂ := ∏ j, (weight n (k j) : ℂ)
  have hex (y : UnitTorus d) :
      fejerProduct d n y = ∑ k ∈ frequencyBox d n, w k * mode 1 d k y := by
    change AN06.Fourier.fejerProduct d n y = _
    rw [AN06.Fourier.fejerProduct_expansion]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    exact Finset.prod_congr rfl fun j _ => by
      have hj := Fintype.mem_piFinset.mp hk j
      rw [weight_of_mem hj]
  have hint (k : Frequency d) :
      Integrable (fun y => f (x - y) * (w k * mode 1 d k y)) (haar 1 d) := by
    apply (hf.comp_sub_left x).mul_bdd (c := ‖w k‖)
      ((mode 1 d k).continuous.const_mul _).aestronglyMeasurable
    exact ae_of_all _ fun y => by
      change ‖w k * AN06.Fourier.mode 1 d k y‖ ≤ ‖w k‖
      rw [norm_mul, AN06.Fourier.mode_norm, mul_one]
  unfold mean convolution
  simp_rw [hex, Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ => hint k]
  apply Finset.sum_congr rfl
  intro k _
  rw [← integral_sub_left_eq_self (fun y => f (x - y) * (w k * mode 1 d k y)) (haar 1 d) x]
  simp only [sub_sub_cancel]
  change (∫ y, f y * (w k * AN06.Fourier.mode 1 d k (x - y)) ∂haar 1 d) = _
  simp_rw [AN06.Fourier.mode_sub]
  unfold AN06.Fourier.mode
  have heq (y : UnitTorus d) :
      f y * (w k * (mode 1 d k x * mode 1 d (-k) y)) =
        (w k * mode 1 d k x) * (f y * mode 1 d (-k) y) := by ring
  simp_rw [heq, integral_const_mul]
  change w k * mode 1 d k x * coefficient 1 d f k = w k * coefficient 1 d f k * mode 1 d k x
  ring

private theorem product_norm (d n : ℕ) (y : UnitTorus d) :
    ‖fejerProduct d n y‖ = (fejerProduct d n y).re := by
  obtain ⟨hi, hn⟩ := AN06.Fourier.fejerProduct_nonnegative d n y
  conv_lhs => rw [← Complex.re_add_im (fejerProduct d n y), hi, Complex.ofReal_zero,
    zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]

private theorem continuous_integrable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem supBound_conditional : supBoundStatement := by
  intro d n f B hB x
  unfold mean convolution
  calc
    ‖∫ y, f (x - y) * fejerProduct d n y ∂haar 1 d‖
        ≤ ∫ y, ‖f (x - y) * fejerProduct d n y‖ ∂haar 1 d := norm_integral_le_integral_norm _
    _ ≤ ∫ y, B * (fejerProduct d n y).re ∂haar 1 d := by
      apply integral_mono
      · exact continuous_integrable ((f.continuous.comp (continuous_const.sub continuous_id)).mul
          (AN06.Fourier.fejerProduct_continuous d n)).norm
      · exact continuous_integrable ((Complex.continuous_re.comp
          (AN06.Fourier.fejerProduct_continuous d n)).const_mul B)
      · intro y
        dsimp only
        rw [norm_mul, product_norm]
        exact mul_le_mul_of_nonneg_right (hB _) (AN06.Fourier.fejerProduct_nonnegative d n y).2
    _ = B := by rw [integral_const_mul, AN06.Fourier.fejerProduct_re_mass, mul_one]

theorem uniform_conditional : uniformStatement := AN06.Fourier.fejer_uniform

theorem unique_conditional : uniqueStatement := by
  intro d f g h
  exact AN06.Fourier.torusFourier_continuous_unique 1 d f g h

theorem hilbert_conditional : hilbertStatement := by
  intro d
  obtain ⟨b, hb, hrepr⟩ := AN06.Fourier.torusFourierBasis_exists 1 d
  refine ⟨b, hb, fun f => ⟨hrepr f, ?_, AN06.Fourier.hasSum_sq_torusFourierCoefficient 1 d f⟩⟩
  simpa only [hb, AN06.Fourier.coefficient] using AN06.Fourier.hasSum_torusFourierSeries 1 d f


private theorem integral_centered_inv (s : ℝ) (hs : 0 < s) :
    (∫ x in -(1 / 2 : ℝ)..1 / 2, (s + |x|)⁻¹) =
      2 * Real.log ((1 / 2 + s) / s) := by
  let g (x : ℝ) := (s + |x|)⁻¹
  have hg : Continuous g := (continuous_const.add continuous_abs).inv₀
    (fun x => (add_pos_of_pos_of_nonneg hs (abs_nonneg x)).ne')
  change (∫ x in -(1 / 2 : ℝ)..1 / 2, g x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hsym : (∫ x in -(1 / 2 : ℝ)..0, g x) = ∫ x in (0 : ℝ)..1 / 2, g x := by
    simpa only [g, abs_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := 1 / 2)).symm
  rw [hsym]
  have hhalf : (∫ x in (0 : ℝ)..1 / 2, g x) =
      ∫ x in (0 : ℝ)..1 / 2, (x + s)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    simp [g, abs_of_nonneg hx.1, add_comm]
  rw [hhalf, intervalIntegral.integral_comp_add_right (f := fun x : ℝ => x⁻¹),
    zero_add, integral_inv_of_pos hs (by positivity)]
  ring

theorem firstMoment_conditional : firstMomentStatement := by
  obtain ⟨C, hC, hK⟩ := AN06.Fourier.fejerKernel_envelope
  refine ⟨2 * C, by positivity, fun n => ?_⟩
  let N : ℝ := (n : ℝ) + 1
  let s : ℝ := N⁻¹
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hNp : 0 < N := by linarith
  have hs : 0 < s := inv_pos.mpr hNp
  let g (t : PositiveApproximationSpec.Circle) := ‖t‖ * (fejerKernel n t).re
  have hg : Continuous g := continuous_norm.mul
    (Complex.continuous_re.comp (P102.Periodic.fejerKernel_continuous 1 n))
  have hmaj (t : PositiveApproximationSpec.Circle) : g t ≤ (C * s) * (s + ‖t‖)⁻¹ := by
    have hb := (hK n t).2
    change (fejerKernel n t).re ≤ C * s / (s + dist t 0) ^ 2 at hb
    rw [dist_zero_right] at hb
    refine (mul_le_mul_of_nonneg_left hb (norm_nonneg t)).trans ?_
    have hden : 0 < s + ‖t‖ := add_pos_of_pos_of_nonneg hs (norm_nonneg _)
    change ‖t‖ * (C * s / (s + ‖t‖) ^ 2) ≤ (C * s) / (s + ‖t‖)
    rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hden) hden, pow_two]
    have hprod := mul_nonneg (mul_nonneg hC.le hs.le) hs.le
    nlinarith [mul_nonneg hprod (norm_nonneg t), mul_nonneg hprod hs.le]
  have hhaar : (∫ t, g t ∂circleHaar) = ∫ x in -(1 / 2 : ℝ)..1 / 2, g x := by
    have h := UnitAddCircle.intervalIntegral_preimage (-(1 / 2 : ℝ)) g
    rw [AddCircle.volume_eq_smul_haarAddCircle,
      show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num] at h
    norm_num at h
    exact h.symm
  have hmajContinuous : Continuous (fun x : ℝ => (C * s) * (s + |x|)⁻¹) :=
    ((continuous_const.add continuous_abs).inv₀
      (fun x => (add_pos_of_pos_of_nonneg hs (abs_nonneg x)).ne')).const_mul _
  change (∫ t, g t ∂circleHaar) ≤ _
  rw [hhaar]
  calc
    _ ≤ ∫ x in -(1 / 2 : ℝ)..1 / 2, (C * s) * (s + |x|)⁻¹ := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((hg.comp (AddCircle.continuous_mk' 1)).intervalIntegrable _ _)
        (hmajContinuous.intervalIntegrable _ _)
      intro x hx
      have hxabs : |x| ≤ (1 : ℝ) / 2 := abs_le.mpr ⟨hx.1, hx.2⟩
      have hnorm := (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
        (by simpa only [abs_one] using hxabs)
      change g (x : PositiveApproximationSpec.Circle) ≤ _
      simpa only [hnorm] using hmaj (x : PositiveApproximationSpec.Circle)
    _ = (2 * C) * (Real.log ((1 / 2 + s) / s) / N) := by
      rw [intervalIntegral.integral_const_mul, integral_centered_inv _ hs]
      dsimp [s]
      ring
    _ ≤ (2 * C) * rate n := by
      unfold rate
      change _ ≤ (2 * C) * (Real.log (2 * N) / N)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ hNp.le
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hs]
      have he : N * s = 1 := mul_inv_cancel₀ hNp.ne'
      have hsle : s ≤ 1 := inv_le_one_of_one_le₀ hN
      linarith only [he, hsle]


private theorem product_re (d n : ℕ) (y : UnitTorus d) :
    (fejerProduct d n y).re = ∏ j, (fejerKernel n (y j)).re := by
  have hc (t : PositiveApproximationSpec.Circle) :
      fejerKernel n t = ((fejerKernel n t).re : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (fejerKernel n t),
      (AN06.Fourier.fejerKernel_nonnegative n t).1, Complex.ofReal_zero, zero_mul, add_zero]
  change (∏ j, fejerKernel n (y j)).re = _
  rw [← Complex.ofReal_re (∏ j, (fejerKernel n (y j)).re), Complex.ofReal_prod]
  congr 1

private theorem coordinate_moment (d n : ℕ) (i : Fin d) :
    (∫ y : UnitTorus d, ‖y i‖ * (fejerProduct d n y).re ∂haar 1 d) = firstMoment n := by
  classical
  let g (j : Fin d) (t : PositiveApproximationSpec.Circle) : ℝ :=
    if j = i then ‖t‖ * (fejerKernel n t).re else (fejerKernel n t).re
  have hprod (y : UnitTorus d) :
      ‖y i‖ * (fejerProduct d n y).re = ∏ j, g j (y j) := by
    rw [product_re, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => g j (y j)) (Finset.mem_univ i), ← mul_assoc]
    congr 1
    · simp [g]
    · exact Finset.prod_congr rfl fun j hj => by simp [g, Finset.ne_of_mem_erase hj]
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin d => circleHaar) g,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hmass (j : Fin d) (hj : j ∈ Finset.univ.erase i) : (∫ t, g j t ∂circleHaar) = 1 := by
    simp only [g, ite_eq_right (Finset.ne_of_mem_erase hj)]
    exact P102.Periodic.fejerKernel_re_mass 1 n
  rw [Finset.prod_eq_one hmass, mul_one]
  simp [g, firstMoment]

private theorem norm_le_sum (d : ℕ) (y : UnitTorus d) :
    ‖y‖ ≤ ∑ j, ‖y j‖ :=
  (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (y j))).mpr
    (fun j => Finset.single_le_sum (fun i _ => norm_nonneg (y i)) (Finset.mem_univ j))

theorem approximation_conditional : approximationStatement := by
  obtain ⟨C, hC, hm⟩ := firstMoment_conditional
  refine ⟨C, hC, fun d n f L hf x => ?_⟩
  let μ := haar 1 d
  let K := fejerProduct d n
  have hk : Continuous K := AN06.Fourier.fejerProduct_continuous d n
  have H (y : UnitTorus d) : ‖f (x - y) - f x‖ ≤ (L : ℝ) * ‖y‖ := by
    simpa [dist_eq_norm] using hf.dist_le_mul (x - y) x
  have he : mean d n f x - f x = ∫ y, (f (x - y) - f x) * K y ∂μ := by
    simp_rw [sub_mul]
    rw [integral_sub, integral_const_mul, AN06.Fourier.fejerProduct_mass, mul_one]
    · rfl
    · exact continuous_integrable ((hf.continuous.comp (continuous_const.sub continuous_id)).mul hk)
    · exact continuous_integrable (hk.const_mul _)
  have hcoord (j : Fin d) :
      Integrable (fun y : UnitTorus d => ‖y j‖ * (K y).re) μ :=
    continuous_integrable ((continuous_apply j).norm.mul (Complex.continuous_re.comp hk))
  rw [he]
  calc
    _ ≤ ∫ y, ‖(f (x - y) - f x) * K y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (L : ℝ) * ∑ j : Fin d, ‖y j‖ * (K y).re ∂μ := by
      apply integral_mono
      · exact continuous_integrable
          (((hf.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).mul hk).norm
      · exact (integrable_finsetSum _ fun j _ => hcoord j).const_mul _
      · intro y
        change ‖(f (x - y) - f x) * K y‖ ≤ (L : ℝ) * ∑ j : Fin d, ‖y j‖ * (K y).re
        rw [norm_mul, show ‖K y‖ = (K y).re from product_norm d n y, ← Finset.sum_mul,
          ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (AN06.Fourier.fejerProduct_nonnegative d n y).2
        exact (H y).trans (mul_le_mul_of_nonneg_left (norm_le_sum d y) L.coe_nonneg)
    _ = (L : ℝ) * ((d : ℝ) * firstMoment n) := by
      rw [integral_const_mul, integral_finsetSum _ fun j _ => hcoord j]
      congr 1
      simp [μ, K, coordinate_moment]
    _ ≤ C * (d : ℝ) * (L : ℝ) * rate n := by
      calc
        _ ≤ (L : ℝ) * ((d : ℝ) * (C * rate n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm n) (Nat.cast_nonneg _))
            L.coe_nonneg
        _ = _ := by ring

theorem fullLatticeBasis_conditional : fullLatticeBasisStatement.{u} := by
  intro E _ _ _ Γ _ _
  let b := Module.finBasisOfFinrankEq ℤ Γ (ZLattice.rank ℝ Γ)
  exact ⟨b.ofZLatticeBasis ℝ Γ, b.ofZLatticeBasis_span ℝ⟩

theorem latticeCoordinates_conditional : latticeCoordinatesStatement.{u} := by
  intro E _ _ d b
  let S : AddSubgroup E := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  let φ : E →+ UnitTorus d := AddMonoidHom.pi fun j =>
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      ((LinearMap.proj j).comp b.equivFun.toLinearMap).toAddMonoidHom
  have hφ (x : E) (j : Fin d) : φ x j = (b.equivFun x j : PositiveApproximationSpec.Circle) := rfl
  have hker : S = φ.ker := by
    ext x
    change x ∈ Submodule.span ℤ (Set.range b) ↔ φ x = 0
    rw [b.mem_span_iff_repr_mem ℤ]
    constructor
    · intro hx
      funext j
      rw [hφ, Pi.zero_apply, AddCircle.coe_eq_zero_iff]
      rcases hx j with ⟨z, hz⟩
      exact ⟨z, by simpa using hz⟩
    · intro hx j
      have hj := congrFun hx j
      rw [hφ, Pi.zero_apply, AddCircle.coe_eq_zero_iff] at hj
      obtain ⟨z, hz⟩ := hj
      exact ⟨z, by simpa using hz⟩
  have hpi : IsOpenQuotientMap (fun x : Fin d → ℝ => fun j => (x j : PositiveApproximationSpec.Circle)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  have hsurj : Function.Surjective φ := hpi.surjective.comp b.equivFun.surjective
  let e := QuotientAddGroup.liftEquiv S hsurj hker
  have he : (e : LatticeTorus b → UnitTorus d) ∘ (QuotientAddGroup.mk : E → LatticeTorus b) = φ := rfl
  have hq : IsOpenQuotientMap (QuotientAddGroup.mk : E → LatticeTorus b) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have hcont : Continuous e := hq.continuous_comp_iff.mp
    (he ▸ hpi.continuous.comp (continuous_equivFun_basis b))
  have hrev : Continuous e.symm := by
    apply hpi.continuous_comp_iff.mp
    have heq : (e.symm : UnitTorus d → LatticeTorus b) ∘
        (fun x : Fin d → ℝ => fun j => (x j : PositiveApproximationSpec.Circle)) =
        (QuotientAddGroup.mk : E → LatticeTorus b) ∘ b.equivFun.symm := by
      funext x
      apply e.injective
      simp only [Function.comp_apply, AddEquiv.apply_symm_apply]
      change _ = φ (b.equivFun.symm x)
      funext j
      rw [hφ, b.equivFun.apply_symm_apply]
    rw [heq]
    exact hq.continuous.comp (b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional)
  exact ⟨e, hcont, hrev, hφ⟩


private def lpTransport {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y)
    (he : MeasurePreserving e μ ν) (hs : MeasurePreserving e.symm ν μ) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  .ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he) (by
    intro f
    refine ⟨Lp.compMeasurePreserving e.symm hs f, ?_⟩
    change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving e.symm hs f) = f
    rw [← Lp.compMeasurePreserving_comp_apply f hs he]
    have h : (e.symm : Y → X) ∘ (e : X → Y) = id := funext e.symm_apply_apply
    simp [h])

theorem latticeFourier_conditional : latticeFourierStatement.{u} := by
  obtain ⟨C, hC, happrox⟩ := approximation_conditional
  refine ⟨C, hC, ?_⟩
  intro E _ _ d b
  dsimp only
  let : MeasurableSpace (LatticeTorus b) := borel _
  let : BorelSpace (LatticeTorus b) := ⟨rfl⟩
  intro e he hs
  let X := LatticeTorus b
  let ν := haar 1 d
  let μ := latticeHaar e.toEquiv
  let η : X ≃ᵐ UnitTorus d := (Homeomorph.mk e.toEquiv he hs).toMeasurableEquiv
  have hm : MeasurePreserving η.symm ν μ := ⟨hs.measurable, rfl⟩
  have hme : MeasurePreserving η μ ν := by
    refine ⟨he.measurable, ?_⟩
    change (ν.map η.symm).map η = ν
    rw [Measure.map_map η.measurable η.symm.measurable]
    have h : (η : X → UnitTorus d) ∘ (η.symm : UnitTorus d → X) = id :=
      funext η.apply_symm_apply
    rw [h, Measure.map_id]
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have hhaar : μ.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map ν hs he
  have hchange (g : X → ℂ) : (∫ x, g x ∂μ) = ∫ y, g (e.symm y) ∂ν :=
    integral_map_equiv η.symm g
  have hcoeff (g : X → ℂ) (k : Frequency d) :
      latticeCoefficient e.toEquiv g k = coefficient 1 d (g ∘ e.symm) k := by
    unfold latticeCoefficient coefficient
    rw [hchange]
    simp [ν]
  have hmean (n : ℕ) (g : X → ℂ) (x : X) :
      latticeMean e.toEquiv n g x = mean d n (g ∘ e.symm) (e x) := by
    unfold latticeMean mean convolution
    rw [hchange]
    congr 1
    funext y
    simp [map_sub]
  let pull (f : C(X, ℂ)) : C(UnitTorus d, ℂ) := ⟨f ∘ e.symm, f.continuous.comp hs⟩
  refine ⟨hprob, hhaar, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨hnonneg, hmass, hk⟩ := productKernel_conditional d n
    refine ⟨fun y => hnonneg (e y), ?_, ?_⟩
    · rw [hchange]
      simpa using hmass
    · intro k
      rw [hcoeff]
      simpa [Function.comp_def] using hk k
  · intro n j
    have h := integral_map_equiv (μ := ν) η.symm
      (fun y : X => ‖e y j‖ * (fejerProduct d n (e y)).re)
    change (∫ y : X, ‖e y j‖ * (fejerProduct d n (e y)).re ∂μ) =
      (∫ y : UnitTorus d, ‖e (e.symm y) j‖ * (fejerProduct d n (e (e.symm y))).re ∂ν) at h
    simp only [e.apply_symm_apply] at h
    exact h.trans (coordinate_moment d n j)
  · intro f n x
    rw [hmean]
    have hp := polynomial_conditional d n (pull f) (continuous_integrable (pull f).continuous) (e x)
    simpa only [hcoeff, pull, ContinuousMap.coe_mk] using hp
  · intro f n x B hB
    rw [hmean]
    exact supBound_conditional d n (pull f) B (fun y => hB (e.symm y)) (e x)
  · intro f n x L hL
    rw [hmean]
    simpa only [Function.comp_apply, e.symm_apply_apply] using happrox d n (f ∘ e.symm) L hL (e x)
  · intro f
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp (uniform_conditional d (pull f)) ε hε] with n hn x
    rw [hmean]
    simpa [pull, mean] using hn (e x)
  · intro f g h
    have hfg : pull f = pull g := unique_conditional d (pull f) (pull g)
      (fun k => (hcoeff f k).symm.trans ((h k).trans (hcoeff g k)))
    ext x
    simpa [pull] using ContinuousMap.congr_fun hfg (e x)
  · obtain ⟨base, hb, hbase⟩ := hilbert_conditional d
    let A := lpTransport η.symm hm hme
    let basis : HilbertBasis (Frequency d) ℂ (Lp ℂ 2 μ) := .ofRepr (A.trans base.repr)
    have hA (f : Lp ℂ 2 μ) : A f =ᵐ[ν] f ∘ η.symm :=
      Lp.coeFn_compMeasurePreserving f hm
    have hAs (g : Lp ℂ 2 ν) : A.symm g =ᵐ[μ] g ∘ η := by
      have h := hme.quasiMeasurePreserving.ae_eq_comp (hA (A.symm g))
      simpa [Function.comp_def] using h.symm
    have hmode (k : Frequency d) : basis k = A.symm (base k) := by
      classical
      rw [← basis.repr_symm_single, ← base.repr_symm_single]
      rfl
    have hr (f : Lp ℂ 2 μ) (k : Frequency d) :
        basis.repr f k = latticeCoefficient e.toEquiv f k := by
      change base.repr (A f) k = _
      rw [(hbase (A f)).1 k, hcoeff]
      exact AN06.Fourier.coefficient_congr_ae 1 d (hA f) k
    refine ⟨basis, ?_, fun f => ⟨hr f, ?_, ?_⟩⟩
    · intro k
      rw [hmode, hb]
      refine (hAs _).trans (hme.quasiMeasurePreserving.ae_eq_comp ?_)
      exact ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) ν (mode 1 d k)
    · simpa only [hr] using basis.hasSum_repr f
    · have h := (hbase (A f)).2.2
      have hk (k : Frequency d) : coefficient 1 d (A f) k = latticeCoefficient e.toEquiv f k :=
        ((hbase (A f)).1 k).symm.trans (hr f k)
      simpa only [hk, LinearIsometryEquiv.norm_map] using h

end LocalUniformity.PositiveApproximation

universe v8_closure_a5418dceb5dd851a_u0
theorem _root_.«LocalUniformity».«PositiveApproximation».«approximation» : _root_.«LocalUniformity».«PositiveApproximationSpec».«approximationStatement» :=
  @_root_.«LocalUniformity».«PositiveApproximation».«approximation_conditional»
theorem _root_.«LocalUniformity».«PositiveApproximation».«circleKernel» : _root_.«LocalUniformity».«PositiveApproximationSpec».«circleKernelStatement» :=
  @_root_.«LocalUniformity».«PositiveApproximation».«circleKernel_conditional»
theorem _root_.«LocalUniformity».«PositiveApproximation».«firstMoment» : _root_.«LocalUniformity».«PositiveApproximationSpec».«firstMomentStatement» :=
  @_root_.«LocalUniformity».«PositiveApproximation».«firstMoment_conditional»
theorem _root_.«LocalUniformity».«PositiveApproximation».«fullLatticeBasis» : _root_.«LocalUniformity».«PositiveApproximationSpec».«fullLatticeBasisStatement».{v8_closure_a5418dceb5dd851a_u0} :=
  @_root_.«LocalUniformity».«PositiveApproximation».«fullLatticeBasis_conditional».{v8_closure_a5418dceb5dd851a_u0}
theorem _root_.«LocalUniformity».«PositiveApproximation».«hilbert» : _root_.«LocalUniformity».«PositiveApproximationSpec».«hilbertStatement» :=
  @_root_.«LocalUniformity».«PositiveApproximation».«hilbert_conditional»
theorem _root_.«LocalUniformity».«PositiveApproximation».«latticeCoordinates» : _root_.«LocalUniformity».«PositiveApproximationSpec».«latticeCoordinatesStatement».{v8_closure_a5418dceb5dd851a_u0} :=
  @_root_.«LocalUniformity».«PositiveApproximation».«latticeCoordinates_conditional».{v8_closure_a5418dceb5dd851a_u0}
theorem _root_.«LocalUniformity».«PositiveApproximation».«latticeFourier» : _root_.«LocalUniformity».«PositiveApproximationSpec».«latticeFourierStatement».{v8_closure_a5418dceb5dd851a_u0} :=
  @_root_.«LocalUniformity».«PositiveApproximation».«latticeFourier_conditional».{v8_closure_a5418dceb5dd851a_u0}
theorem _root_.«LocalUniformity».«PositiveApproximation».«polynomial» : _root_.«LocalUniformity».«PositiveApproximationSpec».«polynomialStatement» :=
  @_root_.«LocalUniformity».«PositiveApproximation».«polynomial_conditional»
theorem _root_.«LocalUniformity».«PositiveApproximation».«productKernel» : _root_.«LocalUniformity».«PositiveApproximationSpec».«productKernelStatement» :=
  @_root_.«LocalUniformity».«PositiveApproximation».«productKernel_conditional»
theorem _root_.«LocalUniformity».«PositiveApproximation».«supBound» : _root_.«LocalUniformity».«PositiveApproximationSpec».«supBoundStatement» :=
  @_root_.«LocalUniformity».«PositiveApproximation».«supBound_conditional»
theorem _root_.«LocalUniformity».«PositiveApproximation».«uniform» : _root_.«LocalUniformity».«PositiveApproximationSpec».«uniformStatement» :=
  @_root_.«LocalUniformity».«PositiveApproximation».«uniform_conditional»
theorem _root_.«LocalUniformity».«PositiveApproximation».«unique» : _root_.«LocalUniformity».«PositiveApproximationSpec».«uniqueStatement» :=
  @_root_.«LocalUniformity».«PositiveApproximation».«unique_conditional»
