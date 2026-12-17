import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DiffuseBase
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MeanProjection
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Function MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace

namespace ArithmeticShiftLaws.DiffuseBase

private theorem bounded_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℂ} {b : ℝ} (hg : Measurable g)
    (hb : ∀ x, ‖g x‖ ≤ b) (p : ENNReal) : MemLp g p μ :=
  (memLp_const b).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => hb x)

private theorem invariant_measurable {Ω B : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace B] {μ : Measure Ω} {S : Ω → Ω} {g : Ω → B}
    (hg : Measurable g) (hi : g ∘ S =ᵐ[μ] g) :
    @Measurable Ω B (InvariantDataSpec.invariantField μ S) _ g := by
  intro s hs
  refine ⟨hg hs, ?_⟩
  filter_upwards [hi] with x hx
  change (g (S x) ∈ s) = (g x ∈ s)
  exact congrArg (· ∈ s) hx

private theorem phase_iterate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Ω → Ω} (hS : MeasurePreserving S μ μ) (V : Ω → Circle)
    (hi : InvariantDataSpec.multiplicativeDifference S V ∘ S =ᵐ[μ]
      InvariantDataSpec.multiplicativeDifference S V) (l : ℕ) :
    let A := InvariantDataSpec.multiplicativeDifference S V
    (fun x => V (S^[l] x)) =ᵐ[μ] fun x => A x ^ l * V x := by
  let A := InvariantDataSpec.multiplicativeDifference S V
  change (fun x => V (S^[l] x)) =ᵐ[μ] fun x => A x ^ l * V x
  induction l with
  | zero => simp
  | succ l ih =>
    filter_upwards [hS.quasiMeasurePreserving.ae_eq_comp ih, hi] with x hx ha
    change V (S^[l] (S x)) = A (S x) ^ l * V (S x) at hx
    change A (S x) = A x at ha
    have hv : V (S x) = A x * V x := by simp [A, InvariantDataSpec.multiplicativeDifference, mul_assoc]
    rw [iterate_succ_apply, hx, ha, hv, pow_succ, mul_assoc]

theorem lagIdentity : Specs.LagIdentity := by
  intro Ω E mΩ mE μ _ ν _ S X hS hX hXT hErg V hV A hA f hf hb Y l
  obtain ⟨b, hb⟩ := hb
  let T : ShiftLawSpec.Path E → ShiftLawSpec.Path E := ShiftLimits.ProcessSpec.shift
  let g : ShiftLawSpec.Path E → ℂ := fun y => f (T^[l] y) * conj (f y)
  let k : Ω → ℂ := fun x => conj (A x : ℂ) ^ l
  let m := InvariantDataSpec.invariantField μ S
  let : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ := fun _ hs => hs.1
  have hmA : Measurable A := by
    change Measurable (fun x => V (S x) * (V x)⁻¹)
    exact (hV.comp hS.measurable).mul hV.inv
  have hcoe : Measurable (fun z : Circle => (z : ℂ)) := by fun_prop
  have hk : @Measurable Ω ℂ m _ k :=
    (Complex.continuous_conj.measurable.comp
      (hcoe.comp (invariant_measurable hmA hA))).pow_const l
  have hkμ : Measurable k := hk.mono hm le_rfl
  have hkNorm (x : Ω) : ‖k x‖ = 1 := by simp [k, norm_pow]
  have hg : Measurable g := by
    have hT : Measurable T := Measurable.of_eval (fun i => measurable_pi_apply (i + 1))
    exact (hf.comp (hT.iterate l)).mul (Complex.continuous_conj.measurable.comp hf)
  have hgNorm (x : ShiftLawSpec.Path E) : ‖g x‖ ≤ b ^ 2 := by
    rw [show g x = f (T^[l] x) * conj (f x) from rfl, norm_mul, RCLike.norm_conj, pow_two]
    exact mul_le_mul (hb _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (hb x))
  have hc : μ[g ∘ X | m] =ᵐ[μ] Function.const Ω (∫ y, g y ∂ν) :=
    MeanProjection.ergodicFactorConditionalExpectation hS hX hXT hErg g
      (bounded_memLp hg hgNorm 2)
  have hi₁ : Integrable (g ∘ X) μ :=
    memLp_one_iff_integrable.mp (bounded_memLp (hg.comp hX.measurable) (fun x => hgNorm (X x)) 1)
  have hi₂ : Integrable (fun x => g (X x) * k x) μ :=
    memLp_one_iff_integrable.mp (bounded_memLp ((hg.comp hX.measurable).mul hkμ)
      (fun x => by
        change ‖g (X x) * k x‖ ≤ b ^ 2
        rw [norm_mul, hkNorm, mul_one]
        exact hgNorm (X x)) 1)
  have hprod := condExp_bilin_of_stronglyMeasurable_right
    (m := m) (ContinuousLinearMap.mul ℝ ℂ) hk.stronglyMeasurable hi₂ hi₁
  have hlag : (fun x => Y (S^[l] x) * conj (Y x)) =ᵐ[μ] fun x => g (X x) * k x := by
    filter_upwards [phase_iterate hS V hA l] with x hx
    have hxt : X (S^[l] x) = T^[l] (X x) := hXT.iterate_right l x
    have hv : (V x : ℂ) * conj (V x : ℂ) = 1 := by simp [Complex.mul_conj']
    have hv' : (V (S^[l] x) : ℂ) = (A x : ℂ) ^ l * (V x : ℂ) := by
      rw [show V (S^[l] x) = A x ^ l * V x from hx]
      simp
    change (f (X (S^[l] x)) * conj (V (S^[l] x) : ℂ)) *
      conj (f (X x) * conj (V x : ℂ)) = g (X x) * k x
    rw [hxt, hv']
    simp only [g, k, map_mul, map_pow, starRingEnd_self_apply]
    calc
      _ = (f (T^[l] (X x)) * conj (f (X x))) *
          (conj (A x : ℂ) ^ l * ((V x : ℂ) * conj (V x : ℂ))) := by ring
      _ = _ := by rw [hv, mul_one]
  calc
    _ = ∫ x, g (X x) * k x ∂μ := integral_congr_ae hlag
    _ = ∫ x, μ[(fun x => g (X x) * k x) | m] x ∂μ := (integral_condExp hm).symm
    _ = ∫ x, (∫ y, g y ∂ν) * k x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hprod, hc] with x hp hx
      change μ[(fun x => g (X x) * k x) | m] x = μ[g ∘ X | m] x * k x at hp
      rw [hp, hx]
      rfl
    _ = _ := integral_const_mul _ _

private theorem geometric_average_zero (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * ∑ l ∈ Finset.range n, z ^ (l + 1)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hb (n : ℕ) : ‖∑ l ∈ Finset.range n, z ^ (l + 1)‖ ≤ 2 / ‖z - 1‖ := by
    simp_rw [pow_succ, ← Finset.sum_mul, norm_mul, hz, mul_one]
    apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).2
    rw [← norm_mul, geom_sum_mul]
    simpa [norm_pow, hz, one_add_one_eq_two] using norm_sub_le (z ^ n) (1 : ℂ)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (2 / ‖z - 1‖)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (2 / ‖z - 1‖)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hb n) (by positivity)

theorem fourierDecay : Specs.FourierDecay := by
  intro ρ _ _ c
  let z : Circle × Circle → ℂ := fun p => (p.1 : ℂ) * conj (p.2 : ℂ)
  have hz : Measurable z := by fun_prop
  have hzNorm (p : Circle × Circle) : ‖z p‖ = 1 := by simp [z]
  -- The two projections are independent copies with common law ρ.
  have hdiag : ∀ᵐ p ∂ρ.prod ρ, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).2
    exact Eventually.of_forall fun x => by
      simp [ae_iff]
  let K := fun n : ℕ => fun p => (n : ℂ)⁻¹ * ∑ l ∈ Finset.range n, z p ^ (l + 1)
  have hK (n : ℕ) : Measurable (K n) :=
    measurable_const.mul (Finset.measurable_sum _ fun l _ => hz.pow_const (l + 1))
  have hKn (n : ℕ) (p : Circle × Circle) : ‖K n p‖ ≤ 1 := by
    have h := norm_sum_le (Finset.range n) (fun l => z p ^ (l + 1))
    simp only [norm_pow, hzNorm, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at h
    rw [show K n p = (n : ℂ)⁻¹ * ∑ l ∈ Finset.range n, z p ^ (l + 1) from rfl,
      norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans inv_mul_le_one
  have hpt : ∀ᵐ p ∂ρ.prod ρ, Tendsto (fun n => K n p) atTop (𝓝 (0 : ℂ)) := by
    filter_upwards [hdiag] with p hp
    apply geometric_average_zero (z p) (hzNorm p)
    intro he
    apply hp
    apply Subtype.ext
    have hh := congrArg (· * (p.2 : ℂ)) he
    simpa [z, mul_assoc, mul_comm (conj (p.2 : ℂ)) (p.2 : ℂ), Complex.mul_conj'] using hh
  have hlim : Tendsto (fun n => ∫ p, K n p ∂ρ.prod ρ) atTop (𝓝 0) := by
    simpa using (tendsto_integral_of_dominated_convergence
      (μ := ρ.prod ρ) (F := K) (f := fun _ => (0 : ℂ)) (fun _ => 1)
      (fun n => (hK n).aestronglyMeasurable) (integrable_const 1)
      (fun n => Eventually.of_forall (hKn n)) hpt)
  have hmoment (l : ℕ) :
      (∫ p, z p ^ l ∂ρ.prod ρ) = (‖c l‖ ^ 2 : ℝ) := by
    simp only [z, mul_pow, ← map_pow]
    calc
      _ = (∫ p : Circle, (p : ℂ) ^ l ∂ρ) *
          (∫ p : Circle, conj ((p : ℂ) ^ l) ∂ρ) :=
        integral_prod_mul (fun p : Circle => (p : ℂ) ^ l) (fun p : Circle => conj ((p : ℂ) ^ l))
      _ = _ := by rw [integral_conj, Complex.mul_conj', Complex.ofReal_pow]
  have havg (n : ℕ) : (∫ p, K n p ∂ρ.prod ρ) =
      ((n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, ‖c (l + 1)‖ ^ 2 : ℝ) := by
    dsimp only [K]
    rw [integral_const_mul, integral_finsetSum]
    · simp only [hmoment, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_sum]
    · intro l hl
      apply memLp_one_iff_integrable.mp
      exact bounded_memLp (hz.pow_const _) (b := 1) (fun p => by simp [norm_pow, hzNorm]) 1
  have hs : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ l ∈ Finset.range n, ‖c (l + 1)‖ ^ 2) atTop (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto 0).comp hlim
    change Tendsto (fun n => (∫ p, K n p ∂ρ.prod ρ).re) atTop (𝓝 (0 : ℂ).re) at h
    simpa only [havg, Complex.ofReal_re, Complex.zero_re] using h
  refine ⟨hs, ?_⟩
  have habs (n : ℕ) : (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, ‖c (l + 1)‖ ≤
      Real.sqrt ((n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, ‖c (l + 1)‖ ^ 2) := by
    rcases n with _ | n
    · simp
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h := Finset.sq_sum_div_le_sum_sq_div (Finset.range (n + 1))
      (fun l => ‖c (l + 1)‖) (g := fun _ => (1 : ℝ)) (fun _ _ => zero_lt_one)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, div_one] at h
    rw [mul_pow, ← div_eq_inv_mul]
    apply (le_div_iff₀ hn).2
    calc
      _ = (∑ l ∈ Finset.range (n + 1), ‖c (l + 1)‖) ^ 2 / ((n + 1 : ℕ) : ℝ) := by
        field_simp
      _ ≤ _ := h
  exact squeeze_zero (fun _ => by positivity) habs (by simpa using hs.sqrt)

open private coe_koopman_iterate coe_koopman_average from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MeanProjection
open ComplexShiftLimits.MeanProjection (koopman)

theorem averageZero : Specs.AverageZero := by
  intro Ω E mΩ mE μ _ ν _ S X hS hX hXT hErg V hV A hA hd f hf hb Y
  obtain ⟨b, hb⟩ := hb
  let ρ := μ.map A
  have hAm : Measurable A := (hV.comp hS.measurable).mul hV.inv
  let : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map_iff hAm.aemeasurable |>.2 inferInstance
  let : NullSingletonClass ρ := hd
  let d := fun l : ℕ => ‖∫ z : Circle, (z : ℂ) ^ l ∂ρ‖
  have hdpos : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ l ∈ Finset.range n, d (l + 1)) atTop (𝓝 0) := (fourierDecay ρ).2
  have hdall : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ l ∈ Finset.range n, d l) atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hlim := hdpos.add (hinv.mul_const (d 0))
    apply squeeze_zero (fun _ => by positivity) (fun n => ?_)
      (show Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (∑ l ∈ Finset.range n, d (l + 1)) +
        (n : ℝ)⁻¹ * d 0) atTop (𝓝 0) by simpa only [Function.comp_def, zero_mul, add_zero] using hlim)
    rw [← mul_add, ← Finset.sum_range_succ']
    exact mul_le_mul_of_nonneg_left (by
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (norm_nonneg _)) (by positivity)
  have hdconj (l : ℕ) : ‖∫ x, conj (A x : ℂ) ^ l ∂μ‖ = d l := by
    simp_rw [← map_pow (starRingEnd ℂ), integral_conj, RCLike.norm_conj]
    have h : Measurable (fun z : Circle => (z : ℂ) ^ l) := by fun_prop
    change _ = ‖∫ z : Circle, (z : ℂ) ^ l ∂μ.map A‖
    rw [integral_map hAm.aemeasurable h.aestronglyMeasurable]
  have hY : Measurable Y :=
    (hf.comp hX.measurable).mul
      (Complex.continuous_conj.measurable.comp ((show Measurable fun z : Circle => (z : ℂ) by
        fun_prop).comp hV))
  have hbY (x : Ω) : ‖Y x‖ ≤ b := by
    simpa [Y, norm_mul, RCLike.norm_conj] using hb (X x)
  have hy := bounded_memLp hY hbY 2 (μ := μ)
  let F := hy.toLp Y
  let U := koopman hS
  let B := fun n => birkhoffAverage ℂ U id n F
  have hcorr (l : ℕ) : ‖⟪F, U^[l] F⟫_ℂ‖ ≤ b ^ 2 * d l := by
    have hlp := (coe_koopman_iterate hS F l).trans
      ((hS.iterate l).quasiMeasurePreserving.ae_eq_comp hy.coeFn_toLp)
    rw [MeasureTheory.L2.inner_def]
    have heq : (∫ x, ⟪F x, (U^[l] F) x⟫_ℂ ∂μ) =
        ∫ x, Y (S^[l] x) * conj (Y x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hlp, hy.coeFn_toLp] with x hx hfx
      rw [RCLike.inner_apply, show F x = Y x from hfx,
        show (U^[l] F) x = Y (S^[l] x) from hx]
    rw [heq, lagIdentity hS hX hXT hErg V hV hA f hf ⟨b, hb⟩ l, norm_mul, hdconj]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hg : ∀ᵐ x ∂ν, ‖f (ShiftLimits.ProcessSpec.shift^[l] x) * conj (f x)‖ ≤ b ^ 2 :=
      Eventually.of_forall fun x => by
        rw [norm_mul, RCLike.norm_conj, pow_two]
        exact mul_le_mul (hb _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (hb x))
    simpa using norm_integral_le_of_norm_le_const hg
  have hinner : Tendsto (fun n => ⟪F, B n⟫_ℂ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ l ∈ Finset.range n, b ^ 2 * d l) (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · simp only [B, birkhoffAverage, birkhoffSum, id_eq, inner_smul_right, inner_sum,
        norm_mul, norm_inv, Complex.norm_natCast]
      calc
        _ ≤ (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, ‖⟪F, U^[l] F⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (n : ℝ)⁻¹ * ∑ l ∈ Finset.range n, b ^ 2 * d l :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => hcorr l) (by positivity)
    · simpa only [← Finset.mul_sum, mul_left_comm, mul_zero] using hdall.const_mul (b ^ 2)
  -- Pairing the limit with F gives the squared norm of its invariant projection.
  obtain ⟨hm, hlim⟩ := MeanProjection.koopmanMeanProjection hS F
  let : Fact (InvariantDataSpec.invariantField μ S ≤ mΩ) := ⟨hm⟩
  let K := lpMeas ℂ ℂ (InvariantDataSpec.invariantField μ S) 2 μ
  let P := K.starProjection F
  have hlim' : Tendsto B atTop (𝓝 P) := hlim
  have hin : ⟪F, P⟫_ℂ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.inner hlim') hinner
  have hp : P = 0 := by
    have h := K.re_inner_starProjection_eq_normSq F
    rw [K.inner_starProjection_left_eq_right, hin] at h
    have h' : (0 : ℝ) = ‖P‖ ^ 2 := by
      dsimp only [P]
      rw [K.starProjection_apply, K.norm_coe]
      simpa only [map_zero] using h
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero h'.symm)
  have hrep (n : ℕ) : (B n : Ω → ℂ) =ᵐ[μ] birkhoffAverage ℂ S Y n :=
    (coe_koopman_average hS F n).trans
      (hS.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℂ hy.coeFn_toLp n)
  have hmem (n : ℕ) : MemLp (birkhoffAverage ℂ S Y n) 2 μ :=
    (Lp.memLp (B n)).ae_eq (hrep n)
  refine ⟨hmem, ?_⟩
  have heq (n : ℕ) : (hmem n).toLp (birkhoffAverage ℂ S Y n) = B n :=
    Lp.ext ((hmem n).coeFn_toLp.trans (hrep n).symm)
  simpa only [heq, hp] using hlim'

end ArithmeticShiftLaws.DiffuseBase
