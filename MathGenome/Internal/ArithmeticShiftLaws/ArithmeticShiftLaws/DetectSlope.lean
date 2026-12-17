import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BandDetection
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BandIntegral
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DetectSlope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace ArithmeticShiftLaws.DetectSlope

open BandDetectionSpec FrequencySetSpec CoreSpec
open Classical

noncomputable section

abbrev primeDistanceSq := DetectSlopeSpec.primeDistanceSq

private def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

private theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

private theorem phase_nsmul (n : ℕ) (x : ℝ) : phase ((n : ℝ) * x) = phase x ^ n := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

private theorem phase_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ S, f i) = ∏ i ∈ S, phase (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [phase]
  | insert i S hi ih => simp [hi, phase_add, ih]

private def CoordinateProduct (ι : Type) [Fintype ι] : Prop :=
  ∀ f : ι → ℕ → ℂ, (∀ i, Summable (fun j => ‖f i j‖)) →
    Summable (fun e : ι → ℕ => ‖∏ i, f i (e i)‖) ∧
    (∑' e : ι → ℕ, ∏ i, f i (e i)) = ∏ i, ∑' j, f i j

private theorem coordinateProduct_equiv (α β : Type) [Fintype β] (e : α ≃ β)
    (ih : @CoordinateProduct α (Fintype.ofEquiv β e.symm)) : CoordinateProduct β := by
  intro f hf
  let inst : Fintype α := Fintype.ofEquiv β e.symm
  let ee : (α → ℕ) ≃ (β → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  have he (n : α → ℕ) : (∏ i : β, f i (ee n i)) = ∏ i : α, f (e i) (n i) :=
    (Fintype.prod_equiv e (fun i => f (e i) (n i)) (fun i => f i (ee n i))
      (fun i => by simp [ee])).symm
  obtain ⟨hs, ht⟩ := ih (f ∘ e) (fun i => hf (e i))
  refine ⟨ee.summable_iff.mp ?_, ?_⟩
  · change Summable (fun n : α → ℕ => ‖∏ i : β, f i (ee n i)‖)
    simp_rw [he]
    exact hs
  · calc
      (∑' n : β → ℕ, ∏ i : β, f i (n i)) = ∑' n : α → ℕ, ∏ i : β, f i (ee n i) :=
        (ee.tsum_eq (fun n => ∏ i : β, f i (n i))).symm
      _ = ∑' n : α → ℕ, ∏ i : α, f (e i) (n i) := tsum_congr he
      _ = ∏ i : α, ∑' j, f (e i) j := ht
      _ = ∏ i : β, ∑' j, f i j :=
        Fintype.prod_equiv e (fun i => ∑' j, f (e i) j) (fun i => ∑' j, f i j) (fun _ => rfl)

private theorem coordinateProduct_empty : CoordinateProduct (PEmpty : Type) := by
  intro f _hf
  let : Unique (PEmpty.{1} → ℕ) := ⟨⟨fun p => p.elim⟩, fun _ => funext fun p => p.elim⟩
  exact ⟨Summable.of_finite, by rw [tsum_fintype, Fintype.sum_unique]; simp⟩

private theorem coordinateProduct_option (α : Type) [Fintype α] (ih : CoordinateProduct α) :
    CoordinateProduct (Option α) := by
  intro f hf
  let g (n : α → ℕ) := ∏ i : α, f (some i) (n i)
  obtain ⟨hs, ht⟩ := ih (fun i => f (some i)) (fun i => hf (some i))
  have hs' : Summable (fun n => ‖g n‖) := hs
  let e : (ℕ × (α → ℕ)) ≃ (Option α → ℕ) :=
    (Equiv.piOptionEquivProd (β := fun _ : Option α => ℕ)).symm
  have he (n : ℕ × (α → ℕ)) :
      (∏ i : Option α, f i (e n i)) = f none n.1 * g n.2 := by
    rw [Fintype.prod_option]
    rfl
  refine ⟨e.summable_iff.mp ?_, ?_⟩
  · change Summable (fun n : ℕ × (α → ℕ) => ‖∏ i : Option α, f i (e n i)‖)
    simp_rw [he]
    exact (hf none).mul_norm hs'
  · calc
      (∑' n : Option α → ℕ, ∏ i : Option α, f i (n i)) =
          ∑' n : ℕ × (α → ℕ), ∏ i : Option α, f i (e n i) :=
        (e.tsum_eq (fun n => ∏ i : Option α, f i (n i))).symm
      _ = ∑' n : ℕ × (α → ℕ), f none n.1 * g n.2 := tsum_congr he
      _ = (∑' j, f none j) * (∑' n, g n) := (tsum_mul_tsum_of_summable_norm (hf none) hs').symm
      _ = ∏ i : Option α, ∑' j, f i j := by rw [show (∑' n, g n) = _ from ht, Fintype.prod_option]

private theorem tsum_product_coordinates (ι : Type) [Fintype ι] : CoordinateProduct ι :=
  Fintype.induction_empty_option (P := @CoordinateProduct)
    coordinateProduct_equiv coordinateProduct_empty coordinateProduct_option ι

open private supportedIntegers exponentEquiv colourMass_product from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BinExperiment

private theorem geometric_factor {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (x : ℝ) :
    Summable (fun j : ℕ => ‖((1 - r : ℝ) : ℂ) * ((r : ℂ) * phase x) ^ j‖) ∧
      (∑' j : ℕ, ((1 - r : ℝ) : ℂ) * ((r : ℂ) * phase x) ^ j) =
        ((1 - r : ℝ) : ℂ) / (1 - (r : ℂ) * phase x) := by
  have hz : ‖(r : ℂ) * phase x‖ = r := by simp [phase_norm, abs_of_nonneg hr]
  have hs : ‖(r : ℂ) * phase x‖ < 1 := by simpa only [hz] using hr₁
  constructor
  · simp_rw [norm_mul, norm_pow, hz]
    exact (summable_geometric_of_lt_one hr hr₁).mul_left _
  · rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hs, div_eq_mul_inv]

private theorem characteristic_product {P Q : Finset ℕ} (hQ : IsPrimeSet Q) (hQP : Q ⊆ P)
    {d : ℕ} (labels : ℕ → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (η t v : ℝ) :
    let x (p : ℕ) := t * (⟪u, labels p⟫_ℝ / η) - v * Real.log p
    jointCharacteristic Q (scaledContribution P labels u η) t v =
      ∏ p ∈ Q, ((1 - (p : ℝ)⁻¹ : ℝ) : ℂ) / (1 - ((p : ℝ)⁻¹ : ℝ) * phase (x p) : ℂ) := by
  intro x
  let g (m : ℕ) := (BinExperimentSpec.colourMass Q m).toReal •
    phase (t * scaledContribution P labels u η m - v * Real.log m)
  have hsupport : (∑' m : supportedIntegers Q, g m.val) = ∑' m, g m := by
    rw [tsum_subtype]
    apply tsum_congr
    intro m
    by_cases hm : m ∈ {m | 0 < m ∧ SupportedOnPrimes m Q}
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      have hm' : ¬ (0 < m ∧ CoreSpec.SupportedOnPrimes m Q) := hm
      simp [g, BinExperimentSpec.colourMass, hm']
  change (∑' m, g m) = _
  rw [← hsupport, ← (exponentEquiv Q hQ).tsum_eq]
  let r (p : Q) : ℝ := (p.val : ℝ)⁻¹
  have hr (p : Q) : 0 ≤ r p := by dsimp [r]; positivity
  have hr₁ (p : Q) : r p < 1 := by
    dsimp [r]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (hQ p p.property).one_lt)
  let F (p : Q) (j : ℕ) := ((1 - r p : ℝ) : ℂ) * ((r p : ℂ) * phase (x p)) ^ j
  have hpoint (e : Q → ℕ) : g (exponentEquiv Q hQ e).val = ∏ p, F p (e p) := by
    let m := exponentEquiv Q hQ e
    have he (p : Q) : primeExponent p m.val = e p :=
      congrFun ((exponentEquiv Q hQ).left_inv e) p
    have hzero (p : ℕ) (hp : p ∉ Q) : primeExponent p m.val = 0 := by
      by_contra hn
      have hs : p ∈ m.val.factorization.support := Finsupp.mem_support_iff.mpr hn
      rw [Nat.support_factorization] at hs
      exact hp (m.property.2 p (Nat.prime_of_mem_primeFactors hs) (Nat.dvd_of_mem_primeFactors hs))
    have hlog : Real.log m.val = ∑ p ∈ Q, (primeExponent p m.val : ℝ) * Real.log p := by
      rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
      refine Finset.sum_subset ?_ ?_
      · intro p hp
        rw [Nat.support_factorization] at hp
        exact m.property.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      · intro p _ hp
        simp [Finsupp.notMem_support_iff.mp hp]
    have hscaled : scaledContribution P labels u η m.val =
        ∑ p ∈ Q, (primeExponent p m.val : ℝ) * (⟪u, labels p⟫_ℝ / η) := by
      unfold scaledContribution BinExperimentSpec.primeContribution
      rw [← Finset.sum_subset hQP (fun p _ hp => by change primeExponent p m.val • labels p = 0; rw [hzero p hp, zero_smul]),
        inner_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right, mul_div_assoc]
    have hphase : t * scaledContribution P labels u η m.val - v * Real.log m.val =
        ∑ p ∈ Q, (primeExponent p m.val : ℝ) * x p := by
      rw [hscaled, hlog, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun p _ => by dsimp [x]; ring)
    change (BinExperimentSpec.colourMass Q m.val).toReal • phase _ = _
    rw [hphase, phase_sum, ← Q.prod_coe_sort, Complex.real_smul]
    have hm : BinExperimentSpec.colourMass Q m.val = _ := colourMass_product hQ e
    rw [hm, ENNReal.toReal_prod]
    push_cast
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpinv : ((p.val : ℝ≥0∞)⁻¹) ≤ 1 := by
      apply le_of_lt
      rw [ENNReal.inv_lt_one]
      exact_mod_cast (hQ p p.property).one_lt
    rw [he p, phase_nsmul, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hpinv ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp only [F, r, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, mul_assoc]
  simp_rw [hpoint]
  rw [(tsum_product_coordinates Q F (fun p => (geometric_factor (hr p) (hr₁ p) (x p)).1)).2]
  rw [← Q.prod_coe_sort]
  exact Finset.prod_congr rfl fun p _ => (geometric_factor (hr p) (hr₁ p) (x p)).2


private theorem geometric_distance {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) {z : ℂ}
    (hz : ‖z‖ = 1) :
    let A := ((1 - r : ℝ) : ℂ) / (1 - (r : ℂ) * z)
    0 < ‖A‖ ∧ r * ‖z - 1‖ ^ 2 ≤ -2 * Real.log ‖A‖ := by
  intro A
  have hden : 1 - (r : ℂ) * z ≠ 0 := by
    intro he
    have hn := congrArg norm (sub_eq_zero.mp he)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, hz, mul_one] at hn
    linarith
  have hA : 0 < ‖A‖ := norm_pos_iff.mpr (div_ne_zero (by exact_mod_cast sub_ne_zero.mpr hr₁.ne') hden)
  refine ⟨hA, ?_⟩
  let s := ‖z - 1‖ ^ 2 / 4
  let U := (1 + r) / (1 - r)
  have hs₀ : 0 ≤ s := by dsimp [s]; positivity
  have hs₁ : s ≤ 1 := by
    have h := norm_sub_le z (1 : ℂ)
    rw [hz, norm_one] at h
    dsimp [s]
    nlinarith [sq_nonneg (‖z - 1‖), mul_nonneg (norm_nonneg (z - 1)) (show 0 ≤ 2 - ‖z - 1‖ by linarith)]
  have hU : 0 < U := by dsimp [U]; positivity
  have hnorm : ‖1 - (r : ℂ) * z‖ ^ 2 = (1 - r) ^ 2 + r * ‖z - 1‖ ^ 2 := by
    have hz' : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linear_combination (r ^ 2 - r) * hz'
  have hchord : ‖A‖⁻¹ ^ 2 = (1 - s) * 1 + s * U ^ 2 := by
    dsimp [A, U, s]
    rw [norm_div, inv_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr₁),
      div_pow, hnorm]
    field_simp
    ring
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show U ^ 2 ∈ Set.Ioi 0 by exact pow_pos hU _)
    (sub_nonneg.mpr hs₁) hs₀ (show 1 - s + s = 1 by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hlog
  rw [← hchord, Real.log_pow ‖A‖⁻¹ 2, Real.log_inv, Real.log_pow U 2] at hlog
  norm_num at hlog
  have hUlog : 2 * r ≤ Real.log U := by
    have h := Real.sum_range_le_log_div hr hr₁ 1
    norm_num at h
    dsimp [U]
    linarith
  have hh := mul_le_mul_of_nonneg_left hUlog (show 0 ≤ 2 * s by positivity)
  dsimp [s] at hh hlog
  nlinarith only [hlog, hh]

private theorem characteristic_distance {P Q : Finset ℕ} (hQ : IsPrimeSet Q) (hQP : Q ⊆ P)
    {d : ℕ} (labels : ℕ → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d))
    (η t v : ℝ) :
    primeDistanceSq Q (fun p => ⟪u, labels p⟫_ℝ / η) t v ≤
      -2 * Real.log ‖jointCharacteristic Q (scaledContribution P labels u η) t v‖ := by
  rw [characteristic_product hQ hQP labels u η t v, norm_prod]
  let x (p : ℕ) := t * (⟪u, labels p⟫_ℝ / η) - v * Real.log p
  have hfactor (p : ℕ) (hp : p ∈ Q) :=
    geometric_distance (r := (p : ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hQ p hp).one_lt)) (phase_norm (x p))
  rw [Real.log_prod (fun p hp => (hfactor p hp).1.ne'), Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp => by
    simpa [primeDistanceSq, DetectSlopeSpec.primeDistanceSq, x, phase, div_eq_mul_inv, mul_comm]
      using (hfactor p hp).2


private def fourierSquare (F : ℝ → ℂ) (v : ℝ) : ℝ := (1 + v ^ 2) * ‖F v‖ ^ 2

private def bandSquare (P : ℝ → ℂ) (v : ℝ) : ℝ := ‖P v‖ ^ 2 / (1 + v ^ 2)

private theorem weighted_product_le {s w : ℝ} (hs : 0 < s) (hw : 0 < w) (a b : ℝ) :
    a * b ≤ (s * (w * a ^ 2) + s⁻¹ * (b ^ 2 / w)) / 2 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  apply le_of_mul_le_mul_right (a := s * w) _ (by positivity)
  field_simp
  nlinarith [sq_nonneg (s * w * a - b)]

private theorem weighted_integral_bound {μ : Measure ℝ} {F P D : ℝ → ℂ}
    (hF : Integrable (fourierSquare F) μ) (hP : Integrable (bandSquare P) μ)
    (hm : AEStronglyMeasurable (fun v => F v * P v * D v) μ)
    {s ρ : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ) (hD : ∀ᵐ v ∂μ, ‖D v‖ ≤ ρ) :
    Integrable (fun v => F v * P v * D v) μ ∧
    ‖∫ v, F v * P v * D v ∂μ‖ ≤
      ρ * ((s * (∫ v, fourierSquare F v ∂μ) +
        s⁻¹ * (∫ v, bandSquare P v ∂μ)) / 2) := by
  let G (v : ℝ) := ρ * ((s * fourierSquare F v + s⁻¹ * bandSquare P v) / 2)
  have hG : Integrable G μ := (((hF.const_mul s).add (hP.const_mul s⁻¹)).div_const 2).const_mul ρ
  have hb : ∀ᵐ v ∂μ, ‖F v * P v * D v‖ ≤ G v := by
    filter_upwards [hD] with v hv
    simp only [norm_mul]
    calc
      _ ≤ ρ * (‖F v‖ * ‖P v‖) := by
        rw [mul_comm ρ]
        exact mul_le_mul_of_nonneg_left hv (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (weighted_product_le hs (by positivity) (‖F v‖) (‖P v‖)) hρ
  have hi := hG.mono' hm hb
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ((integral_mono_ae hi.norm hG hb).trans_eq ?_)⟩
  simp only [G, integral_const_mul, integral_div,
    integral_add (hF.const_mul s) (hP.const_mul s⁻¹)]

private theorem bandPolynomial_eq (B : Finset ℕ) (y : ℕ → ℝ) (t v : ℝ) :
    bandPolynomial B y t v = BandIntegral.bandSum B (fun p => phase (t * y p)) v := by
  apply Finset.sum_congr rfl
  intro p hp
  change ((1 : ℝ) / p) • phase (t * y p - v * Real.log p) = _
  rw [sub_eq_add_neg, phase_add, Complex.real_smul]
  unfold phase
  push_cast only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_natCast]
  rw [show (-( (v : ℂ) * (Real.log (p : ℝ) : ℂ))) * Complex.I =
    -(Complex.I * v * (Real.log (p : ℝ) : ℂ)) by ring]
  ring

open private weighted_tsum_norm_le from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FrequencySet

private theorem characteristic_norm_le_one {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    (Y : ℕ → ℝ) (t v : ℝ) : ‖jointCharacteristic Q Y t v‖ ≤ 1 :=
  weighted_tsum_norm_le (colourMass_tsum Q hQ) (fun _ => (phase_norm _).le)

private theorem characteristic_aemeasurable (Q : Finset ℕ) (Y : ℕ → ℝ) (t : ℝ) :
    AEMeasurable (jointCharacteristic Q Y t) volume := by
  apply AEMeasurable.tsum
  intro m
  apply Continuous.aemeasurable
  fun_prop

private theorem weighted_transform_bound {f : ℝ → ℂ} {K L : ℝ}
    (hL : 0 ≤ L) (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (hs : HasCompactSupport f)
    (hsize : l2Norm f + l2Norm (deriv f) ≤ K * Real.sqrt L) :
    Integrable (fourierSquare (RealFourier.transform f)) ∧
      (∫ v, fourierSquare (RealFourier.transform f) v) ≤ (2 * Real.pi * K ^ 2) * L := by
  obtain ⟨hi, he⟩ := RealFourier.weightedPlancherel f hs hf
  refine ⟨hi, ?_⟩
  change (∫ v, (1 + v ^ 2) * ‖RealFourier.transform f v‖ ^ 2) ≤ _
  rw [he]
  have hf₀ : 0 ≤ ∫ v, ‖f v‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have hd₀ : 0 ≤ ∫ v, ‖deriv f v‖ ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have h1 : l2Norm f ^ 2 = ∫ v, ‖f v‖ ^ 2 := Real.sq_sqrt hf₀
  have h2 : l2Norm (deriv f) ^ 2 = ∫ v, ‖deriv f v‖ ^ 2 := Real.sq_sqrt hd₀
  have h3 : (l2Norm f + l2Norm (deriv f)) ^ 2 ≤ (K * Real.sqrt L) ^ 2 :=
    pow_le_pow_left₀ (by unfold l2Norm; positivity) hsize 2
  rw [mul_pow, Real.sq_sqrt hL] at h3
  have h4 : 0 ≤ l2Norm f * l2Norm (deriv f) := by unfold l2Norm; positivity
  rw [mul_assoc (2 * Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [h1, h2, h3, h4]

private theorem global_band_bound {P : ℝ → ℂ} {b : ℝ}
    (h : IntegrableOn (bandSquare P) {v : ℝ | 0 < |v|} ∧
      (∫ v in {v : ℝ | 0 < |v|}, bandSquare P v) ≤ b) :
    Integrable (bandSquare P) ∧ (∫ v, bandSquare P v) ≤ b := by
  have he : {v : ℝ | 0 < |v|} = ({0} : Set ℝ)ᶜ := by
    ext v
    simp [abs_pos]
  have hm : volume.restrict {v : ℝ | 0 < |v|} = volume := by
    rw [he]
    simp
  unfold IntegrableOn at h
  rw [hm] at h
  exact h


/-- A weighted Fourier tail and an integral lower bound force a bounded frequency. -/
private theorem bounded_frequency {A B H : ℝ} (hA : 0 < A) (hB : 0 < B) (hH : 0 < H) :
    ∃ T ρ : ℝ, 0 < T ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (L : ℝ), 0 < L → ∀ (F P D : ℝ → ℂ),
        AEMeasurable (fun v => F v * P v * D v) volume →
        (∀ v, ‖D v‖ ≤ 1) →
        Integrable (fourierSquare F) →
        (∫ v, fourierSquare F v) ≤ A * L →
        Integrable (bandSquare P) →
        (∫ v, bandSquare P v) ≤ B / L →
        (∫ v in {v : ℝ | T < |v|}, bandSquare P v) ≤ B / ((1 + T) * L) →
        H ≤ ‖∫ v, F v * P v * D v‖ →
        ∃ v : ℝ, |v| ≤ T ∧ ρ < ‖D v‖ := by
  let slopeScale := H / (2 * A)
  have hslopeScale : 0 < slopeScale := by dsimp [slopeScale]; positivity
  let T := 1 + 2 * B / (slopeScale * H)
  let ρ := min (1 / 2) (H / (2 * (A + B)))
  have hT : 0 < T := by dsimp [T]; positivity
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  refine ⟨T, ρ, hT, hρ, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro L hL F P D hm hD hFi hF hPi hP ht hlarge
  by_contra! hn
  let S := {v : ℝ | T < |v|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hcore (v : ℝ) (hv : v ∈ Sᶜ) : ‖D v‖ ≤ ρ := hn v (le_of_not_gt hv)
  have hFcore : (∫ v in Sᶜ, fourierSquare F v) ≤ A * L :=
    (setIntegral_le_integral hFi (ae_of_all _ fun v => by unfold fourierSquare; positivity)).trans hF
  have hFtail : (∫ v in S, fourierSquare F v) ≤ A * L :=
    (setIntegral_le_integral hFi (ae_of_all _ fun v => by unfold fourierSquare; positivity)).trans hF
  have hPcore : (∫ v in Sᶜ, bandSquare P v) ≤ B / L :=
    (setIntegral_le_integral hPi (ae_of_all _ fun v => by unfold bandSquare; positivity)).trans hP
  obtain ⟨hi, _⟩ := weighted_integral_bound hFi hPi hm.aestronglyMeasurable
    (s := L⁻¹) (by positivity) zero_le_one (ae_of_all _ hD)
  have hIcore := (weighted_integral_bound hFi.integrableOn hPi.integrableOn
    hm.restrict.aestronglyMeasurable (s := L⁻¹) (by positivity) hρ.le
    ((ae_restrict_iff' hS.compl).mpr (ae_of_all _ hcore))).2
  have hItail := (weighted_integral_bound hFi.integrableOn hPi.integrableOn
    hm.restrict.aestronglyMeasurable (s := slopeScale / L) (by positivity) zero_le_one
    (ae_of_all (volume.restrict S) hD)).2
  have hcoreBound : ‖∫ v in Sᶜ, F v * P v * D v‖ ≤ H / 4 := by
    refine hIcore.trans ?_
    calc
      _ ≤ ρ * ((L⁻¹ * (A * L) + (L⁻¹)⁻¹ * (B / L)) / 2) := by gcongr
      _ = ρ * ((A + B) / 2) := by field_simp
      _ ≤ (H / (2 * (A + B))) * ((A + B) / 2) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = H / 4 := by field_simp; norm_num
  have htBound : ‖∫ v in S, F v * P v * D v‖ ≤ H / 2 := by
    refine hItail.trans ?_
    calc
      _ ≤ 1 * ((slopeScale / L * (A * L) + (slopeScale / L)⁻¹ * (B / ((1 + T) * L))) / 2) := by gcongr
      _ = (slopeScale * A + B / (slopeScale * (1 + T))) / 2 := by field_simp
      _ ≤ H / 2 := by
        have hh : 2 * B / (slopeScale * H) ≤ 1 + T := by dsimp [T]; linarith
        have hslopeScaleA : slopeScale * A = H / 2 := by dsimp [slopeScale]; field_simp
        have hB' : B / (slopeScale * (1 + T)) ≤ H / 2 := by
          apply (div_le_iff₀ (by positivity)).2
          have h := (div_le_iff₀ (mul_pos hslopeScale hH)).mp hh
          nlinarith only [h]
        linarith
  rw [← integral_add_compl hS hi] at hlarge
  linarith [norm_add_le (∫ v in S, F v * P v * D v) (∫ v in Sᶜ, F v * P v * D v)]

open BalancedColour.Specs BinExperimentSpec

/-- The positive-measure set of detected frequencies has uniformly bounded slopes and distances. -/
theorem detectSlope : DetectSlopeSpec.detectSlopeStatement := by
  obtain ⟨c, hc, hdetect⟩ := BandDetection.detectOnBalancedColour
  refine ⟨c, hc, ?_⟩
  intro w hw δ hδ k hk α R C hα hαupper hC
  obtain ⟨K, a, hK, ha, haα, N₁, hN₁, hdetect⟩ :=
    hdetect w hw δ hδ k hk α R C hα hαupper hC
  obtain ⟨B₀, M, hB₀, hM, htail⟩ := BandIntegral.tailEstimate a α ha haα
  let ε := c * δ
  have hε : 0 < ε := mul_pos hc hδ
  let H := (2 * Real.pi) * ((ε / 2) * (2 / ε) ^ 2)
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨T, ρ, hT, hρ, hρ₁, hfreq⟩ := bounded_frequency
    (A := 2 * Real.pi * K ^ 2) (by positivity) hB₀ hH
  obtain ⟨N₂ : ℕ, hN₂⟩ := exists_nat_ge M
  refine ⟨T, -2 * Real.log ρ, hT, by linarith [Real.log_neg hρ hρ₁],
    max N₁ N₂, hN₁.trans (le_max_left _ _), ?_⟩
  intro N hN D hD hR colour hbal i d labels u η hη P Q Y y hsmall
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hNN₂ : M ≤ N := hN₂.trans (by exact_mod_cast (le_max_right N₁ N₂).trans hN)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (hM.trans_le hNN₂)
  obtain ⟨hmass, E, hE, hEt, hvol, htests⟩ :=
    hdetect N hNN₁ D hD hR colour hbal i d labels u η hη hsmall
  let B := primeBand Q N a α
  have hQP : Q ⊆ P := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
    exact q.property
  have hQ : IsPrimeSet Q := fun p hp => (BalancedColour.mem_primePool.mp (hQP hp)).1
  have hband : Specs.ArithmeticShiftLaws.BandIntegral.InBand a α N B := by
    intro p hp
    obtain ⟨hpQ, hpLo, hpHi⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_sdiff.mpr ⟨(LocalUniformity.mem_primesUpTo _ _).mpr ⟨hQ p hpQ, hpHi⟩, ?_⟩
    exact fun h => (not_le_of_gt hpLo) ((LocalUniformity.mem_primesUpTo _ _).mp h).2
  refine ⟨E, hE, hEt, hvol, ?_⟩
  intro t ht
  obtain ⟨henergy, f, hf, hs, _, _, hsize, hlarge⟩ := htests t ht
  let F := RealFourier.transform f
  let Pₜ := bandPolynomial B y t
  let Dₜ := jointCharacteristic Q Y t
  have hPₜ : Pₜ = BandIntegral.bandSum B (fun p => phase (t * y p)) :=
    funext (bandPolynomial_eq B y t)
  have htail' (T' : ℝ) (hT' : 0 ≤ T') :
      IntegrableOn (bandSquare Pₜ) {v : ℝ | T' < |v|} ∧
      (∫ v in {v : ℝ | T' < |v|}, bandSquare Pₜ v) ≤ B₀ / ((1 + T') * Real.log N) := by
    rw [hPₜ]
    exact htail N hNN₂ B _ hband (fun p _ => phase_norm _) T' hT'
  have h0 := htail' 0 le_rfl
  rw [add_zero, one_mul] at h0
  obtain ⟨hPi, hP⟩ := global_band_bound h0
  obtain ⟨hFi, hF⟩ := weighted_transform_bound hlog.le hf hs hsize
  have hm : AEMeasurable (fun v => F v * Pₜ v * Dₜ v) volume := by
    have hFm := (RealFourier.integrable_transform f hs (hf.of_le (by norm_num))).aemeasurable
    have hPm : Continuous Pₜ := by unfold Pₜ bandPolynomial; fun_prop
    exact (hFm.mul hPm.aemeasurable).mul (characteristic_aemeasurable Q Y t)
  have hH' : H ≤ ‖∫ v, F v * Pₜ v * Dₜ v‖ := by
    change ε / 2 * bandMass B ≤ ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ v, F v * Pₜ v * Dₜ v)‖ at hlarge
    rw [norm_mul, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hlarge
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at hlarge
    dsimp [H]
    rw [mul_comm (2 * Real.pi)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (by positivity))
      (by positivity : 0 ≤ 2 * Real.pi)).trans hlarge
  obtain ⟨v, hv, hvρ⟩ := hfreq (Real.log N) hlog F Pₜ Dₜ hm
    (characteristic_norm_le_one hQ Y t) hFi hF hPi hP (htail' T hT.le).2 hH'
  refine ⟨henergy, v, hv, hρ.trans hvρ, characteristic_distance hQ hQP labels u η t v, ?_⟩
  linarith [Real.log_le_log hρ hvρ.le]

end
end ArithmeticShiftLaws.DetectSlope
