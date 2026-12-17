import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DiffuseOrthogonality
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DiffuseBase
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DiffuseAverages
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace

namespace ArithmeticShiftLaws

open private bounded_memLp from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DiffuseBase
open private integral_iterate from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DiffuseAverages

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → Ω}

/-- Pairing with the constant one on the probability space computes the integral. -/
private def oneL2 (μ : Measure Ω) [IsProbabilityMeasure μ] : Lp ℂ 2 μ :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) 1

private theorem oneL2_inner (u : Lp ℂ 2 μ) :
    ⟪oneL2 μ, u⟫_ℂ = ∫ x, u x ∂μ := by
  simpa [oneL2] using
    L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ _) u

omit [IsProbabilityMeasure μ] in
private theorem integral_birkhoffAverage_eq (hS : MeasurePreserving S μ μ)
    {Y : Ω → ℂ} (hY : Integrable Y μ) {H : ℕ} (hH : 0 < H) :
    (∫ x, birkhoffAverage ℂ S Y H x ∂μ) = ∫ x, Y x ∂μ := by
  have hint (i : ℕ) : Integrable (fun x => Y (S^[i] x)) μ :=
    (hS.iterate i).integrable_comp_of_integrable hY
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint i)]
  simp only [integral_iterate hS _ hY.aestronglyMeasurable, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (by exact_mod_cast hH.ne'), one_mul]

/-- The integral of a stationary observable is zero if its averages converge to zero in L². -/
private theorem integral_zero_of_average (hS : MeasurePreserving S μ μ)
    {Y : Ω → ℂ} (hY : Integrable Y μ)
    {hH : ∀ H, MemLp (birkhoffAverage ℂ S Y H) 2 μ}
    (hlim : Tendsto (fun H => (hH H).toLp (birkhoffAverage ℂ S Y H)) atTop (𝓝 0)) :
    (∫ x, Y x ∂μ) = 0 := by
  have hp := (tendsto_const_nhds (x := oneL2 μ)).inner (𝕜 := ℂ) hlim
  simp only [inner_zero_right] at hp
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hp
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hpos
  rw [oneL2_inner, integral_congr_ae (hH H).coeFn_toLp,
    integral_birkhoffAverage_eq hS hY hpos]

/-- With vanishing positive-lag correlations the L² translates are pairwise orthogonal. -/
private theorem integral_zero_of_lags (hS : MeasurePreserving S μ μ)
    {Y : Ω → ℂ} (hY : Measurable Y) (hLp : MemLp Y 2 μ)
    (hzero : ∀ l : ℕ, 0 < l → (∫ x, Y (S^[l] x) * conj (Y x) ∂μ) = 0) :
    (∫ x, Y x ∂μ) = 0 := by
  classical
  let h (i : ℕ) : MemLp (fun x => Y (S^[i] x)) 2 μ :=
    hLp.comp_measurePreserving (hS.iterate i)
  let u (i : ℕ) : Lp ℂ 2 μ := (h i).toLp _
  have hu (i j : ℕ) : ⟪u j, u i⟫_ℂ =
      ∫ x, Y (S^[i] x) * conj (Y (S^[j] x)) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(h i).coeFn_toLp, (h j).coeFn_toLp] with x hi hj
    rw [RCLike.inner_apply, show u i x = _ from hi, show u j x = _ from hj]
  have hu' (i j : ℕ) (hij : j ≤ i) : ⟪u j, u i⟫_ℂ =
      ∫ x, Y (S^[i - j] x) * conj (Y x) ∂μ := by
    let g := fun x => Y (S^[i - j] x) * conj (Y x)
    have hg : Measurable g := (hY.comp (hS.measurable.iterate _)).mul
      (Complex.continuous_conj.measurable.comp hY)
    rw [hu, ← integral_iterate hS j hg.aestronglyMeasurable]
    simp only [g, ← iterate_add_apply, Nat.sub_add_cancel hij]
  have hp (i j : ℕ) : ⟪u j, u i⟫_ℂ = if i = j then ⟪u 0, u 0⟫_ℂ else 0 := by
    rcases lt_trichotomy j i with hij | rfl | hij
    · rw [ite_eq_right hij.ne', hu' i j hij.le, hzero _ (Nat.sub_pos_of_lt hij)]
    · rw [ite_eq_left rfl, hu' j j le_rfl, hu' 0 0 le_rfl, Nat.sub_self]
    · rw [ite_eq_right hij.ne, ← inner_conj_symm, hu' j i hij.le,
        hzero _ (Nat.sub_pos_of_lt hij), map_zero]
  let M (H : ℕ) : Lp ℂ 2 μ := (H : ℂ)⁻¹ • ∑ i ∈ Finset.range H, u i
  have hnorm (H : ℕ) (hH : 0 < H) : ‖M H‖ ^ 2 = (H : ℝ)⁻¹ * ‖u 0‖ ^ 2 := by
    have hsq : ‖∑ i ∈ Finset.range H, u i‖ ^ 2 = (H : ℝ) * ‖u 0‖ ^ 2 := by
      apply Complex.ofReal_injective
      have hinner (i : ℕ) (hi : i ∈ Finset.range H) :
          (∑ j ∈ Finset.range H, ⟪u i, u j⟫_ℂ) = ⟪u 0, u 0⟫_ℂ := by
        calc
          _ = ∑ j ∈ Finset.range H, if j = i then ⟪u 0, u 0⟫_ℂ else 0 :=
            Finset.sum_congr rfl fun j _ => hp j i
          _ = _ := by simp [hi]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
      simp only [← RCLike.ofReal_eq_complex_ofReal]
      rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i ∈ Finset.range H, u i),
        ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u 0), sum_inner]
      simp only [inner_sum]
      rw [Finset.sum_congr rfl hinner]
      simp
    rw [show M H = _ from rfl, norm_smul, norm_inv, Complex.norm_natCast, mul_pow, hsq]
    field_simp [show (H : ℝ) ≠ 0 by exact_mod_cast hH.ne']
  have hlimSq : Tendsto (fun H => ‖M H‖ ^ 2) atTop (𝓝 0) := by
    have ht := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖u 0‖ ^ 2)
    rw [zero_mul] at ht
    exact ht.congr' ((eventually_gt_atTop 0).mono fun H hH => (hnorm H hH).symm)
  have hlim : Tendsto M atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlimSq.sqrt
  have ht := (tendsto_const_nhds (x := oneL2 μ)).inner (𝕜 := ℂ) hlim
  simp only [inner_zero_right] at ht
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
  have hint (i : ℕ) : ⟪oneL2 μ, u i⟫_ℂ = ∫ x, Y x ∂μ := by
    rw [oneL2_inner, integral_congr_ae (h i).coeFn_toLp,
      integral_iterate hS i hY.aestronglyMeasurable]
  simp only [M, inner_smul_right, inner_sum, hint, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← mul_assoc]
  rw [inv_mul_cancel₀ (by exact_mod_cast hH.ne'), one_mul]

private theorem measurable_bounded_pairing {P : Type*} [MeasurableSpace P]
    {X : Ω → P} {V : Ω → Circle} {f : P → ℂ} {b : ℝ}
    (hX : Measurable X) (hV : Measurable V) (hf : Measurable f)
    (hb : ∀ y, ‖f y‖ ≤ b) :
    Measurable (fun x => f (X x) * conj (V x : ℂ)) ∧
      ∀ x, ‖f (X x) * conj (V x : ℂ)‖ ≤ b := by
  refine ⟨(hf.comp hX).mul (Complex.continuous_conj.measurable.comp
    ((show Measurable (fun z : Circle => (z : ℂ)) by fun_prop).comp hV)), fun x => ?_⟩
  simpa [norm_mul, RCLike.norm_conj] using hb (X x)

theorem diffuseOrthogonality : DiffuseOrthogonalitySpec.diffuseOrthogonality := by
  intro Ω E _ _ μ _ ν _ S X hS hX hXT hErg V d hV hd htop f hf hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  induction k generalizing V f with
  | zero =>
    obtain ⟨hA, hdiffuse⟩ := htop
    obtain ⟨hH, hlim⟩ := DiffuseBase.averageZero hS hX hXT hErg V hV hA hdiffuse f hf hb
    obtain ⟨b, hb⟩ := hb
    let Y := fun x => f (X x) * conj (V x : ℂ)
    obtain ⟨hY, hbY⟩ := measurable_bounded_pairing hX.measurable hV hf hb
    exact integral_zero_of_average hS
      (memLp_one_iff_integrable.mp (bounded_memLp hY hbY 1)) (hH := hH) hlim
  | succ k ih =>
    obtain ⟨b, hb⟩ := hb
    let Y := fun x => f (X x) * conj (V x : ℂ)
    obtain ⟨hY, hbY⟩ := measurable_bounded_pairing hX.measurable hV hf hb
    apply integral_zero_of_lags hS hY (bounded_memLp hY hbY 2)
    intro l hl
    let T : ShiftLawSpec.Path E → ShiftLawSpec.Path E := ShiftLimits.ProcessSpec.shift
    let g := fun y => f (T^[l] y) * conj (f y)
    let W := InvariantDataSpec.lagDifference S l V
    have hT : Measurable T := hErg.toMeasurePreserving.measurable
    have hg : Measurable g := (hf.comp (hT.iterate l)).mul
      (Complex.continuous_conj.measurable.comp hf)
    have hbg (y : ShiftLawSpec.Path E) : ‖g y‖ ≤ b ^ 2 := by
      rw [show g y = f (T^[l] y) * conj (f y) from rfl, norm_mul, RCLike.norm_conj, pow_two]
      exact mul_le_mul (hb _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (hb y))
    have hW : Measurable W := (hV.comp (hS.measurable.iterate l)).mul hV.inv
    have hWdiff := (diffuseLag S V k l hl hS hV.aemeasurable htop).2
    calc
      _ = ∫ x, g (X x) * conj (W x : ℂ) ∂μ := by
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        simp only [g, W, InvariantDataSpec.lagDifference, Circle.coe_mul,
          Circle.coe_inv_eq_conj, map_mul, starRingEnd_self_apply, hXT.iterate_right l x]
        ring
      _ = 0 := ih W hW g hg ⟨b ^ 2, hbg⟩ (Nat.succ_pos k) hWdiff

end

end ArithmeticShiftLaws
