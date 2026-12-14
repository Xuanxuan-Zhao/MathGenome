import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Empirical
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Responses
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Net
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bern
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace LocalUniformity.Empirical

open ResponsesSpec EmpiricalSpec

noncomputable section

open private card_grid_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Responses

variable {primes : Finset ℕ} {N : ℕ} {ν : ℕ → ℝ}
  {rs : Residues primes} {Wc : ℕ → ℝ} {a : Rows primes}
  {q : Label primes} {r : Fin q.val} {B : IntegerSequence}

private abbrev ones : IntegerSequence := fun _ => 1
private abbrev unitRows : Rows primes := fun _ => ones

private theorem card_inter_grids (p : Label primes) (hp : p.val.Coprime q.val) :
    ((grid N q.val r ∩ grid N p.val (rs p)).card : ℝ) ≤ N / (p.val * q.val : ℝ) + 1 := by
  classical
  let U := grid N q.val r ∩ grid N p.val (rs p)
  by_cases hU : U.Nonempty
  · obtain ⟨i, hi⟩ := hU
    have hm : 0 < p.val * q.val := Nat.mul_pos
      (Nat.zero_lt_of_lt (rs p).isLt) (Nat.zero_lt_of_lt r.isLt)
    let R : Fin (p.val * q.val) := ⟨(i - 1) % (p.val * q.val), Nat.mod_lt _ hm⟩
    have hsubset : U ⊆ grid N (p.val * q.val) R := by
      intro j hj
      have hqj := Finset.mem_filter.mp (Finset.mem_inter.mp hj).1
      have hpj := Finset.mem_filter.mp (Finset.mem_inter.mp hj).2
      have hqi := Finset.mem_filter.mp (Finset.mem_inter.mp hi).1
      have hpi := Finset.mem_filter.mp (Finset.mem_inter.mp hi).2
      exact Finset.mem_filter.mpr ⟨hqj.1, (Nat.modEq_and_modEq_iff_modEq_mul hp).mp
        ⟨hpj.2.trans hpi.2.symm, hqj.2.trans hqi.2.symm⟩⟩
    have hc := (Finset.card_le_card hsubset).trans (card_grid_le N (p.val * q.val) R)
    have hc' : (U.card : ℝ) ≤ ((N / (p.val * q.val) : ℕ) : ℝ) + 1 := by exact_mod_cast hc
    have hdiv : ((N / (p.val * q.val) : ℕ) : ℝ) ≤ (N : ℝ) / (p.val * q.val : ℝ) := by
      simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := N) (n := p.val * q.val))
    exact hc'.trans (add_le_add_left hdiv 1)
  · change (U.card : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hU]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

private theorem draw_bound {D₀ : ℝ} (hD₀ : 0 ≤ D₀) (hN : 0 < N)
    (hp : ∀ p ∈ primes, Nat.Prime p) (hW : ClippedWeight N D₀ Wc)
    (ha : ∀ p, OneBoundedOnIntegers (a p)) (hB : OneBoundedOnIntegers B)
    (p : Label primes) :
    ‖draw N rs Wc a q r B p‖ ≤ D₀ * (1 + (p.val : ℝ) * q.val / N) := by
  classical
  by_cases he : p = q
  · simp [draw, he]; positivity
  have hc : p.val.Coprime q.val := (hp p.val p.property).coprime_iff_not_dvd.mpr
    (fun hd => he (Subtype.ext (((Nat.dvd_prime (hp q.val q.property)).mp hd).resolve_left
      (hp p.val p.property).ne_one)))
  have hcard := card_inter_grids (N := N) (r := r) (rs := rs) p hc
  have hq : (0 : ℝ) < q.val := by exact_mod_cast (hp q.val q.property).pos
  have hp' : (0 : ℝ) < p.val := by exact_mod_cast (hp p.val p.property).pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [draw, if_neg he, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ ((p.val : ℝ) * q.val / N) * ∑ _ ∈ grid N q.val r ∩ grid N p.val (rs p), D₀ := by
      gcongr
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
      have hiN := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1
      rw [norm_mul, norm_mul, Complex.norm_real, conjugate, norm_star,
        Real.norm_of_nonneg (hW i hiN).1]
      calc
        _ ≤ D₀ * 1 * 1 := by gcongr <;> first | exact (hW i hiN).2 | exact hB _ | exact ha p _
        _ = _ := by ring
    _ ≤ ((p.val : ℝ) * q.val / N) * ((N / (p.val * q.val : ℝ) + 1) * D₀) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
    _ = _ := by field_simp

private theorem response_eq_draw_sum :
    response N ν rs Wc a q r B = ∑ p, ν p.val • draw N rs Wc a q r B p := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q)]
  simp only [draw, if_pos, smul_zero, add_zero]
  unfold response
  simp_rw [Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  have hne := (Finset.mem_erase.mp hp).1
  simp only [if_neg hne, Finset.smul_sum]
  have hgrid : grid N q.val r ∩ grid N p.val (rs p) =
      (grid N q.val r).filter (fun i => (i - 1) % p.val = (rs p).val) := by
    ext i
    simp only [grid, Finset.mem_filter, Finset.mem_inter]
    tauto
  rw [hgrid, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hg : (i - 1) % p.val = (rs p).val
  · simp only [hg, if_true, gridIndicator, mul_one, smul_smul]
    rw [mul_smul_comm, smul_smul, mul_assoc]
    congr 1 <;> ring
  · simp [gridIndicator, hg]

private theorem norm_draw_le_mass_draw (hW : ClippedWeight N D₀ Wc)
    (ha : ∀ p, OneBoundedOnIntegers (a p)) (hB : OneBoundedOnIntegers B)
    (p : Label primes) :
    ‖draw N rs Wc a q r B p‖ ≤ (draw N rs Wc unitRows q r ones p).re := by
  classical
  by_cases he : p = q
  · simp [draw, he]
  rw [draw, if_neg he, norm_smul, Real.norm_of_nonneg (by positivity), draw, if_neg he]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i hi => ?_)
  have hiN := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1
  rw [norm_mul, norm_mul, conjugate, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (hW i hiN).1]
  calc
    _ ≤ Wc i * 1 * 1 := by have hw := (hW i hiN).1; gcongr <;> first | positivity | exact hB _ | exact ha p _
    _ = _ := by simp [conjugate, ones]

private theorem mass_eq_re_response (hν : ∀ p ∈ primes, 0 ≤ ν p)
    (hW : ClippedWeight N D₀ Wc) :
    absoluteMass N ν rs Wc unitRows q r ones = (response N ν rs Wc unitRows q r ones).re := by
  classical
  unfold absoluteMass response
  simp only [Complex.real_smul, conjugate, ones, star_one, mul_one, norm_one]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Real.norm_of_nonneg (hW i (Finset.mem_filter.mp hi).1).1]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hg : 0 ≤ gridIndicator p.val (rs p) i := by unfold gridIndicator; split <;> norm_num
  rw [Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (hν p.val p.property) (Nat.cast_nonneg _)) hg)]

private theorem first_moment {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hqN : q.val ≤ N) (hν : ∀ p ∈ primes, 0 ≤ ν p)
    (hW : ClippedWeight N D₀ Wc) (hcount : Count N ν rs D₁)
    (ha : ∀ p, OneBoundedOnIntegers (a p)) (hB : OneBoundedOnIntegers B) :
    (∑ p, ν p.val * ‖draw N rs Wc a q r B p‖) ≤ massConstant * D₀ * D₁ := by
  calc
    _ ≤ ∑ p, ν p.val * (draw N rs Wc unitRows q r ones p).re :=
      Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (norm_draw_le_mass_draw hW ha hB p) (hν p.val p.property)
    _ = (response N ν rs Wc unitRows q r ones).re := by
      rw [response_eq_draw_sum, Complex.re_sum]
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    _ ≤ _ := by
      rw [← mass_eq_re_response hν hW]
      exact Responses.absoluteMass_le primes N ν rs Wc unitRows q r ones D₀ D₁ hqN hD₀ hD₁
        hν hW hcount (by simp [OneBoundedOnIntegers]) (by simp [OneBoundedOnIntegers])

private theorem avoid_probability (hν : IsProbabilityWeight primes ν) (hq : ν q.val < 1) :
    IsProbabilityWeight (Finset.univ : Finset (Label primes)) (avoidLaw ν q) := by
  classical
  have hsum : ∑ p : Label primes, ν p.val = 1 := (Finset.sum_coe_sort primes ν).trans hν.2
  refine ⟨fun p _ => ?_, ?_⟩
  · unfold avoidLaw
    split
    · exact le_rfl
    · exact div_nonneg (hν.1 p.val p.property) (by linarith)
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q)] at hsum ⊢
    simp only [avoidLaw, if_pos, add_zero]
    rw [Finset.sum_congr rfl (fun p hp => if_neg (Finset.mem_erase.mp hp).1), ← Finset.sum_div]
    apply (div_eq_iff (show 1 - ν q.val ≠ 0 by linarith)).mpr
    linarith

private theorem avoid_draw_mean (hq : ν q.val < 1) :
    (∑ p, avoidLaw ν q p • draw N rs Wc a q r B p) =
      (1 - ν q.val)⁻¹ • response N ν rs Wc a q r B := by
  classical
  rw [response_eq_draw_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases he : p = q
  · simp [he, avoidLaw, draw]
  · simp [avoidLaw, he, div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc]

private theorem scaled_draw_bound {P h c D₀ : ℝ} (hP : 0 < P) (hh : 0 < h) (hc : 0 < c)
    (hlen : c * (h * P) ≤ N) (hD₀ : 0 ≤ D₀) (hband : QuantSpec.PrimeBandLaw P primes ν)
    (hW : ClippedWeight N D₀ Wc) (ha : ∀ p, OneBoundedOnIntegers (a p))
    (hB : OneBoundedOnIntegers B) (p : Label primes) :
    ‖draw N rs Wc a q r B p‖ ≤ D₀ * (1 + 4 / c * (P / h)) := by
  have hNr : (0 : ℝ) < N := (by positivity : 0 < c * (h * P)).trans_le hlen
  refine (draw_bound hD₀ (Nat.cast_pos.mp hNr) (fun p hp => (hband.2 p hp).1) hW ha hB p).trans ?_
  gcongr
  calc
    (p.val : ℝ) * q.val / N ≤ (2 * P) * (2 * P) / (c * (h * P)) := by
      gcongr
      · exact (hband.2 p.val p.property).2.2.1
      · exact (hband.2 q.val q.property).2.2.1
    _ = _ := by field_simp; ring

theorem draw_estimates : drawEstimatesStatement := by
  classical
  intro primes P h c D₀ D₁ N ν rs Wc a q r B hP hh hc hlen hband hqN hq hD₀ hD₁ hW hcount ha hB
  dsimp only
  have hq1 : ν q.val < 1 := by linarith
  have Kpos : 0 ≤ D₀ * (1 + 4 / c * (P / h)) := by positivity
  have hWν := hband.1.1
  have hνq := hWν q.val q.property
  have hm := first_moment (r := r) (le_trans zero_le_one hD₀) (le_trans zero_le_one hD₁)
    hqN hWν hW hcount ha hB
  have hk := scaled_draw_bound (rs := rs) (r := r) hP hh hc hlen (le_trans zero_le_one hD₀) hband hW ha hB
  have hd : 0 < 1 - ν q.val := by linarith
  have hi : (1 - ν q.val)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hd]
    linarith
  have hFirst : (∑ p, avoidLaw ν q p * ‖draw N rs Wc a q r B p‖) ≤
      2 * massConstant * D₀ * D₁ := by
    calc
      _ ≤ ∑ p, (2 * ν p.val) * ‖draw N rs Wc a q r B p‖ := by
        apply Finset.sum_le_sum
        intro p _
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        unfold avoidLaw
        split
        · exact mul_nonneg (by norm_num) (hWν p.val p.property)
        · rw [div_eq_mul_inv, mul_comm 2]
          exact mul_le_mul_of_nonneg_left hi (hWν p.val p.property)
      _ = 2 * ∑ p, ν p.val * ‖draw N rs Wc a q r B p‖ := by simp [Finset.mul_sum, mul_assoc]
      _ ≤ _ := by linarith
  have havoid := avoid_probability (q := q) hband.1 hq1
  refine ⟨havoid, ?_, hk, hFirst, ?_⟩
  · rw [avoid_draw_mean hq1]
    have hsub (z : ℂ) : (1 - ν q.val)⁻¹ • z - z = ((1 - ν q.val)⁻¹ - 1) • z := by
      rw [sub_smul, one_smul]
    rw [hsub]
    have heq : (1 - ν q.val)⁻¹ - 1 = ν q.val * (1 - ν q.val)⁻¹ := by field_simp; ring
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hR := (Responses.norm_response_le_absoluteMass primes N ν rs Wc a q r B).trans
      (Responses.absoluteMass_le primes N ν rs Wc a q r B D₀ D₁ hqN
        (by positivity) (by positivity) hWν hW hcount ha hB)
    have hqM := (hband.2 q.val q.property).2.2.2.2
    calc
      _ ≤ (2 / (primes.card : ℝ)) * 2 * (massConstant * D₀ * D₁) := by
        unfold massConstant at *
        gcongr
      _ = _ := by ring
  · calc
      _ ≤ ∑ p, (avoidLaw ν q p * ‖draw N rs Wc a q r B p‖) *
          (D₀ * (1 + 4 / c * (P / h))) := by
        apply Finset.sum_le_sum
        intro p _
        rw [pow_two, ← mul_assoc]
        apply mul_le_mul_of_nonneg_left (hk p)
        exact mul_nonneg (havoid.1 p (Finset.mem_univ _)) (norm_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hFirst Kpos

private theorem weighted_mean_norm {α : Type*} [Fintype α] (w : α → ℝ) (Z : α → ℂ)
    (hw : ∀ p, 0 ≤ w p) :
    ‖∑ p, w p • Z p‖ ≤ ∑ p, w p * ‖Z p‖ := by
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw p)]

private def finiteLaw {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hs : ∑ p, w p = 1) : PMF α :=
  ⟨fun p => ENNReal.ofReal (w p), by
    have hsum : (∑ p, ENNReal.ofReal (w p)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hw p), hs, ENNReal.ofReal_one]
    simpa only [hsum] using hasSum_fintype (fun p => ENNReal.ofReal (w p))⟩

/-- A simultaneous bound for finitely many functions of the same ordered draws. -/
private theorem finite_sample {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (hw : ∀ p, 0 ≤ w p) (hs : ∑ p, w p = 1)
    (Z : β → α → ℂ) (m : ℕ) (hm : 0 < m) (K L ε u : ℝ)
    (hK : 0 < K) (hL : 0 < L) (hε : 0 < ε)
    (hbound : ∀ b p, ‖Z b p‖ ≤ K) (hfirst : ∀ b, ∑ p, w p * ‖Z b p‖ ≤ L)
    (hexp : u ≤ min ((m : ℝ) * ε ^ 2 / (4 * K * L)) ((m : ℝ) * ε / (2 * K)))
    (hunion : (Fintype.card β : ℝ) * (4 * Real.exp (-(1 / 32) * u)) < 1) :
    ∃ s : Fin m → α, ∀ b,
      ‖(m : ℝ)⁻¹ • (∑ j, Z b (s j)) - ∑ p, w p • Z b p‖ ≤ ε := by
  classical
  letI : MeasurableSpace α := ⊤
  letI : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let μ := (finiteLaw w hw hs).toMeasure
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (finiteLaw w hw hs).toMeasure)
  let μs : Measure (Fin m → α) := Measure.pi (fun _ => μ)
  letI : IsProbabilityMeasure μs := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin m => μ)))
  let M (b : β) : ℂ := ∑ p, w p • Z b p
  let U (b : β) (p : α) := Z b p - M b
  have hK' (b : β) : ‖M b‖ ≤ K := (weighted_mean_norm w (Z b) hw).trans (calc
    _ ≤ ∑ p, w p * K := Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hbound b p) (hw p)
    _ = K := by rw [← Finset.sum_mul, hs, one_mul])
  have hL' (b : β) : ‖M b‖ ≤ L := (weighted_mean_norm w (Z b) hw).trans (hfirst b)
  have hUb (b : β) (p : α) : ‖U b p‖ ≤ 2 * K := by
    have := norm_sub_le (Z b p) (M b)
    dsimp [U]
    linarith [hbound b p, hK' b]
  have hint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F : α → E) : ∫ p, F p ∂μ = ∑ p, w p • F p := by
    rw [PMF.integral_eq_sum]
    apply Finset.sum_congr rfl
    intro p _
    change (ENNReal.ofReal (w p)).toReal • F p = _
    rw [ENNReal.toReal_ofReal (hw p)]
  have hUi (b : β) : ∫ p, U b p ∂μ = 0 := by
    rw [hint (U b)]
    simp only [U, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hs, one_smul, M, sub_self]
  have hU2 (b : β) : ∫ p, ‖U b p‖ ^ 2 ∂μ ≤ 4 * K * L := by
    have he (p : α) : ‖U b p‖ ^ 2 ≤ (2 * K) * (‖Z b p‖ + ‖M b‖) := by
      rw [pow_two]
      exact mul_le_mul (hUb b p) (norm_sub_le ..) (norm_nonneg _) (by positivity)
    rw [hint (fun p => ‖U b p‖ ^ 2)]
    simp only [smul_eq_mul]
    calc
      _ ≤ ∑ p, w p * ((2 * K) * (‖Z b p‖ + ‖M b‖)) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (he p) (hw p)
      _ = (2 * K) * ((∑ p, w p * ‖Z b p‖) + ‖M b‖) := by
        simp_rw [show ∀ p, w p * ((2 * K) * (‖Z b p‖ + ‖M b‖)) =
          (2 * K) * (w p * ‖Z b p‖ + w p * ‖M b‖) from fun _ => by ring]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
      _ ≤ _ := by nlinarith [hfirst b, hL' b]
  let bad (b : β) : Set (Fin m → α) := {s | (m : ℝ) * ε < ‖∑ j, U b (s j)‖}
  have htail (b : β) : μs.real (bad b) ≤ 4 * Real.exp (-(1 / 32) * u) := by
    have hmeas : Measurable (U b) := Measurable.of_discrete
    have hb := Bern.complex μs (fun (j : Fin m) (s : Fin m → α) => U b (s j))
      (iIndepFun_pi fun _ => hmeas.aemeasurable)
      (fun j => hmeas.comp (measurable_pi_apply j))
      (fun j => (integral_comp_eval (i := j) hmeas.aestronglyMeasurable).trans (hUi b))
      (2 * K) ((m : ℝ) * (4 * K * L)) ((m : ℝ) * ε)
      (by positivity) (by positivity) (by positivity)
      ⟨fun j => ae_of_all _ fun s => hUb b (s j), by
        calc
          (∑ j : Fin m, ∫ s : Fin m → α, ‖U b (s j)‖ ^ 2 ∂μs) ≤
              ∑ j : Fin m, 4 * K * L := by
            apply Finset.sum_le_sum
            intro j _
            rw [integral_comp_eval (μ := fun _ : Fin m => μ) (i := j)
              (f := fun p => ‖U b p‖ ^ 2) (hmeas.norm.pow_const 2).aestronglyMeasurable]
            exact hU2 b
          _ = _ := by simp⟩
    refine hb.trans ?_
    rw [BernSpec.tailBound, if_neg (by push_neg; constructor <;> positivity)]
    have heq : ((m : ℝ) * ε) ^ 2 / ((m : ℝ) * (4 * K * L)) =
        (m : ℝ) * ε ^ 2 / (4 * K * L) := by field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hexp (by norm_num))) (by norm_num)
  have hbad : μs.real (⋃ b, bad b) < 1 := calc
    _ ≤ ∑ b, μs.real (bad b) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : β, 4 * Real.exp (-(1 / 32) * u) := Finset.sum_le_sum fun b _ => htail b
    _ < _ := by simpa using hunion
  obtain ⟨s, hgood⟩ : ∃ s, s ∉ ⋃ b, bad b := by
    by_contra! hn
    have heq : (⋃ b, bad b) = Set.univ := Set.eq_univ_of_forall hn
    simpa [heq] using hbad
  refine ⟨s, fun b => ?_⟩
  have hb : ‖∑ j, U b (s j)‖ ≤ (m : ℝ) * ε :=
    le_of_not_gt (fun h => hgood (Set.mem_iUnion.mpr ⟨b, h⟩))
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have heq : (m : ℝ)⁻¹ • (∑ j, U b (s j)) =
      (m : ℝ)⁻¹ • (∑ j, Z b (s j)) - M b := by
    simp only [U, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hmR.ne', one_smul]
  rw [← heq, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ hmR).2 hb

private theorem empirical_eq_draw_mean {m : ℕ} (s : Sample primes m) :
    empiricalResponse N s rs Wc a q r B =
      (m : ℝ)⁻¹ • ∑ j : Fin m, draw N rs Wc a q r B (s j) := by
  classical
  unfold empiricalResponse
  rw [response_eq_draw_sum, ← Finset.sum_fiberwise Finset.univ s
    (fun j => draw N rs Wc a q r B (s j)), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_congr rfl (fun j hj => congrArg (draw N rs Wc a q r B) (Finset.mem_filter.mp hj).2)]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, empiricalLaw, div_eq_mul_inv,
    mul_comm]
  simp only [Subtype.ext_iff]

private theorem response_stability {b : Rows primes} {C : IntegerSequence} {D₀ δ : ℝ}
    (hδ : 0 ≤ δ) (hν : ∀ p ∈ primes, 0 ≤ ν p) (hW : ClippedWeight N D₀ Wc)
    (hprod : ∀ i ∈ grid N q.val r, ∀ p : Label primes, i ∈ grid N p.val (rs p) →
      ‖conjugate (B (progressionIndex q.val i)) * a p (progressionIndex p.val i) -
        conjugate (C (progressionIndex q.val i)) * b p (progressionIndex p.val i)‖ ≤ δ) :
    ‖response N ν rs Wc a q r B - response N ν rs Wc b q r C‖ ≤
      δ * absoluteMass N ν rs Wc unitRows q r ones := by
  classical
  unfold response absoluteMass
  simp only [ones, norm_one, mul_one]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le ..).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  apply Finset.sum_le_sum
  intro p hp
  simp only [mul_smul_comm, ← smul_sub, norm_smul]
  have he : (Wc i : ℂ) * conjugate (B (progressionIndex q.val i)) * a p (progressionIndex p.val i) -
      (Wc i : ℂ) * conjugate (C (progressionIndex q.val i)) * b p (progressionIndex p.val i) =
      (Wc i : ℂ) * (conjugate (B (progressionIndex q.val i)) * a p (progressionIndex p.val i) -
        conjugate (C (progressionIndex q.val i)) * b p (progressionIndex p.val i)) := by ring
  simp only [he, norm_mul, Complex.norm_real]
  by_cases hmem : i ∈ grid N p.val (rs p)
  · have ht := mul_le_mul_of_nonneg_left (hprod i hi p hmem) (norm_nonneg (Wc i))
    have hl := mul_le_mul_of_nonneg_left ht
      (show 0 ≤ ‖ν p.val * p.val‖ * ‖gridIndicator p.val (rs p) i‖ by positivity)
    simpa only [norm_mul, mul_assoc, mul_left_comm, mul_comm] using hl
  · have hnot : (i - 1) % p.val ≠ (rs p).val :=
      fun h => hmem (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, h⟩)
    simp [gridIndicator, hnot]

private theorem product_difference {x y z w : ℂ} {δ γ : ℝ}
    (hx : ‖x‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hxy : ‖x - y‖ ≤ δ) (hzw : ‖z - w‖ ≤ γ) :
    ‖conjugate x * z - conjugate y * w‖ ≤ δ + γ := by
  have hδ := (norm_nonneg _).trans hxy
  have hγ := (norm_nonneg _).trans hzw
  have h : conjugate x * z - conjugate y * w =
    (conjugate x - conjugate y) * w + conjugate x * (z - w) := by ring
  rw [h]
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul, conjugate, ← star_sub, norm_star]
  calc
    _ ≤ δ * 1 + 1 * γ := by gcongr
    _ = _ := by ring

private theorem net_on_grid {S : Set IntegerSequence} {n : ℕ} {δ : ℝ}
    {center : Fin n → IntegerSequence} (hn : NetSpec.IsInternalNet S (-1) N δ center)
    {B : IntegerSequence} (hB : B ∈ S) :
    ∃ j, ∀ (p : ℕ) (r : Fin p) (i : ℕ), i ∈ grid N p r →
      ‖B (progressionIndex p i) - center j (progressionIndex p i)‖ ≤ δ := by
  obtain ⟨j, hj⟩ := hn.2 B hB
  refine ⟨j, fun p r i hi => ?_⟩
  have hiN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
  have hidx : (i - 1) / p < N :=
    (Nat.div_le_self _ _).trans_lt (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1; omega)
  simpa [progressionIndex] using hj ⟨(i - 1) / p, hidx⟩

private theorem sample_with_nets {P h c D₀ D₁ ε δ u : ℝ} {m n v : ℕ}
    {S T : Set IntegerSequence} {center : Fin n → IntegerSequence}
    {test : Fin v → IntegerSequence}
    (hP : 0 < P) (hh : 0 < h) (hc : 0 < c) (hlen : c * (h * P) ≤ N)
    (hband : QuantSpec.PrimeBandLaw P primes ν) (hqN : ∀ q : Label primes, q.val ≤ N)
    (hD₀ : 1 ≤ D₀) (hD₁ : 1 ≤ D₁) (hε : 0 < ε) (hεM : ε ≤ massConstant * D₀ * D₁)
    (hδ : δ = ε / (100 * massConstant * D₀ * D₁))
    (hW : ClippedWeight N D₀ Wc) (hcount : Count N ν rs D₁)
    (hS : ∀ B ∈ S, OneBoundedOnIntegers B) (hT : ∀ B ∈ T, OneBoundedOnIntegers B)
    (ha : ∀ p, a p ∈ S) (hm : 0 < m)
    (hcenter : NetSpec.IsInternalNet S (-1) N δ center)
    (htest : NetSpec.IsInternalNet T (-1) N δ test)
    (hexp : let K := D₀ * (1 + 4 / c * (P / h))
      let L := massConstant * D₀ * D₁
      u ≤ min ((m : ℝ) * ε ^ 2 / (4 * K * L)) ((m : ℝ) * ε / (2 * K)))
    (hunion : (Fintype.card ((q : Label primes) × Fin q.val × Option (Fin v)) : ℝ) *
      (4 * Real.exp (-(1 / 32) * u)) < 1) :
    ∃ (s : Sample primes m) (j : Fin m → Fin n) (b : Rows primes),
      (∀ v, b (s v) = center (j v)) ∧
      (∀ v, ∀ i ∈ grid N (s v).val (rs (s v)),
        ‖a (s v) (progressionIndex (s v).val i) -
          center (j v) (progressionIndex (s v).val i)‖ ≤ δ) ∧
      ∀ q, absent s q → ∀ r : Fin q.val,
        absoluteMass N (empiricalLaw s) rs Wc unitRows q r ones ≤
          2 * massConstant * D₀ * D₁ ∧
        ∀ B ∈ T, ‖empiricalResponse N s rs Wc b q r B - response N ν rs Wc a q r B‖ ≤ 5 * ε := by
  classical
  let K := D₀ * (1 + 4 / c * (P / h))
  let L := massConstant * D₀ * D₁
  have hL : 0 < L := by dsimp [L, massConstant]; positivity
  have hδ₀ : 0 ≤ δ := by rw [hδ]; unfold massConstant; positivity
  have hν := hband.1.1
  have h1 : OneBoundedOnIntegers ones := by simp [ones, OneBoundedOnIntegers]
  let Z (l : (q : Label primes) × Fin q.val × Option (Fin v)) (p : Label primes) :=
    match l.2.2 with
    | none => draw N rs Wc unitRows l.1 l.2.1 ones p
    | some j => draw N rs Wc a l.1 l.2.1 (test j) p
  obtain ⟨s, hs⟩ := finite_sample (fun p : Label primes => ν p.val) (fun p => hν _ p.property)
    ((Finset.sum_coe_sort primes ν).trans hband.1.2) Z m hm K L ε u
    (by dsimp [K]; positivity) hL hε
    (fun l p => by
      rcases l with ⟨q, r, j⟩
      cases j
      · exact scaled_draw_bound hP hh hc hlen (by positivity) hband hW (fun _ => h1) h1 p
      · exact scaled_draw_bound hP hh hc hlen (by positivity) hband hW
          (fun p => hS _ (ha p)) (hT _ (htest.1 _)) p)
    (fun l => by
      rcases l with ⟨q, r, j⟩
      cases j
      · exact first_moment (by positivity) (by positivity) (hqN q) hν hW hcount (fun _ => h1) h1
      · exact first_moment (by positivity) (by positivity) (hqN q) hν hW hcount
          (fun p => hS _ (ha p)) (hT _ (htest.1 _)))
    hexp hunion
  choose j hj using fun p => net_on_grid hcenter (ha p)
  let b : Rows primes := fun p => center (j p)
  refine ⟨s, fun i => j (s i), b, fun _ => rfl, fun i => hj (s i) _ _, ?_⟩
  intro q _ r
  have hνs (p : ℕ) (_ : p ∈ primes) : 0 ≤ empiricalLaw s p := by unfold empiricalLaw; positivity
  have htrueMass := Responses.absoluteMass_le primes N ν rs Wc unitRows q r ones D₀ D₁
    (hqN q) (by positivity) (by positivity) hν hW hcount (fun _ => h1) h1
  have hmass : absoluteMass N (empiricalLaw s) rs Wc unitRows q r ones ≤ 2 * L := by
    have he := hs ⟨q, r, none⟩
    change ‖(m : ℝ)⁻¹ • (∑ j, draw N rs Wc unitRows q r ones (s j)) -
      ∑ p, ν p.val • draw N rs Wc unitRows q r ones p‖ ≤ ε at he
    rw [← empirical_eq_draw_mean, ← response_eq_draw_sum] at he
    have her := (Complex.re_le_norm _).trans he
    unfold empiricalResponse at her
    rw [Complex.sub_re, ← mass_eq_re_response hνs hW, ← mass_eq_re_response hν hW] at her
    linarith
  refine ⟨by simpa [L, mul_assoc] using hmass, ?_⟩
  intro B hB
  obtain ⟨i, hi⟩ := net_on_grid htest hB
  have he := hs ⟨q, r, some i⟩
  change ‖(m : ℝ)⁻¹ • (∑ j, draw N rs Wc a q r (test i) (s j)) -
    ∑ p, ν p.val • draw N rs Wc a q r (test i) p‖ ≤ ε at he
  rw [← empirical_eq_draw_mean, ← response_eq_draw_sum] at he
  have h₁ : ‖empiricalResponse N s rs Wc b q r B -
      empiricalResponse N s rs Wc a q r (test i)‖ ≤ (δ + δ) * (2 * L) := by
    refine (response_stability (add_nonneg hδ₀ hδ₀) hνs hW fun x hx p hxp => ?_).trans
      (mul_le_mul_of_nonneg_left hmass (add_nonneg hδ₀ hδ₀))
    apply product_difference (hT B hB _) (hS _ (ha p) _) (hi q.val r x hx)
    simpa only [b, norm_sub_rev] using hj p p.val (rs p) x hxp
  have h₂ : ‖response N ν rs Wc a q r (test i) - response N ν rs Wc a q r B‖ ≤ δ * L := by
    refine (response_stability hδ₀ hν hW fun x hx p hxp => ?_).trans
      (mul_le_mul_of_nonneg_left htrueMass hδ₀)
    simpa only [sub_self, norm_zero, add_zero] using
      (product_difference (hT _ (htest.1 i) _) (hS _ (ha p) _)
        (by simpa only [norm_sub_rev] using hi q.val r x hx) (le_refl (‖a p (progressionIndex p.val x) -
          a p (progressionIndex p.val x)‖)))
  have hd : δ * L = ε / 100 := by rw [hδ]; dsimp [L]; unfold massConstant; field_simp
  calc
    _ ≤ ‖empiricalResponse N s rs Wc b q r B - empiricalResponse N s rs Wc a q r (test i)‖ +
          ‖empiricalResponse N s rs Wc a q r (test i) - response N ν rs Wc a q r (test i)‖ +
          ‖response N ν rs Wc a q r (test i) - response N ν rs Wc a q r B‖ :=
      (norm_sub_le_norm_sub_add_norm_sub ..).trans
        (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub ..) _)
    _ ≤ _ := by nlinarith

open private log_h_ge_rpow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant

private theorem family_has_bounds {k factors : ℕ} {t C : ℝ} {S : Set IntegerSequence}
    (ht : ((max 1 factors : ℕ) : ℝ) + 1 ≤ t) (hC : 0 ≤ C)
    (hS : ControlledFamilyAt k factors t C S) :
    ∀ B ∈ S, ControlledSpec.IsTestAt.{0,0} k t (C + 1) B := by
  have hmax : (1 : ℝ) ≤ (max 1 factors : ℕ) := by exact_mod_cast le_max_left 1 factors
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hp : 1 ≤ t ^ C := Real.one_le_rpow ht1 hC
  have hD : ((max 1 factors : ℕ) : ℝ) * t ^ C ≤ t ^ (C + 1) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd : (factors : ℝ) * t ^ C ≤ t ^ (C + 1) := le_trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 1 factors) (by positivity)) hD
  have he : (max 1 factors : ℕ) * Real.exp (t ^ C) ≤ Real.exp (t ^ (C + 1)) := by
    have hcast : (0 : ℝ) < (max 1 factors : ℕ) := by linarith
    calc
      _ = Real.exp (Real.log (max 1 factors : ℕ) + t ^ C) := by rw [Real.exp_add, Real.exp_log hcast]
      _ ≤ _ := ?_
    rw [Real.exp_le_exp, Real.rpow_add ht0, Real.rpow_one]
    have hlog := Real.log_le_sub_one_of_pos (x := (max 1 factors : ℕ)) (by exact_mod_cast
      (zero_lt_one.trans_le (le_max_left 1 factors)))
    nlinarith [mul_nonneg (show 0 ≤ t - (max 1 factors : ℕ) by linarith)
      (show 0 ≤ t ^ C - 1 by linarith)]
  intro B hB
  rcases hS B hB with h | ⟨f, hf, hprod⟩
  · exact Controlled.test_exponent_increase k t C (C + 1) B ht1 (by linarith) h
  · have hh := Net.test_product k factors (t ^ C) (Real.exp (t ^ C)) (Real.exp (t ^ C)) f
      (by positivity) (Real.one_le_exp (by positivity)) (Real.one_le_exp (by positivity)) hf
    obtain ⟨G, j, hj, X, d, basis, F, hdim, hM, hL, hdata⟩ := hh
    have hexp : Real.exp (t ^ C) ≤ Real.exp (t ^ (C + 1)) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
    refine ⟨G, j, hj, X, d, basis, F, hdim.trans hd, ?_, hL.trans he, ?_⟩
    · intro i i' l
      obtain ⟨q, hq, hhq⟩ := hM i i' l
      exact ⟨q, hq, hhq.trans hexp⟩
    · convert hdata using 1
      exact funext hprod

set_option maxHeartbeats 600000 in
private theorem entropy_bound {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    (hg : QuantSpec.GrowthRegime l t h P) (k factors J : ℕ) {A C E : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hE : 0 < E) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ x in l, ∀ (N : ℕ) (D₀ D₁ : ℝ),
      (N : ℝ) ≤ P x ^ J → CutoffBounds D₀ D₁ (Real.exp (t x ^ E)) →
      ∀ S : Set IntegerSequence, ControlledFamilyAt k factors (t x) C S →
      let δ := (Real.exp (-(t x ^ A)) / 1000) / (100 * massConstant * D₀ * D₁)
      ∃ (v : ℕ) (center : Fin v → IntegerSequence), NetSpec.IsInternalNet S (-1) N δ center ∧
        Real.log (v : ℝ) ≤ Real.exp (t x ^ F) := by
  obtain ⟨b, hb⟩ := Net.internal_net k
  obtain ⟨e, he, hlogP⟩ := Quant.log_powers_qBound l t h P hg 1
  let R := max A (max E (C + 1))
  let F := (R + 1) * b + e + 3
  have hR : 0 < R := hA.trans_le (le_max_left ..)
  refine ⟨F, by dsimp [F]; positivity, ?_⟩
  filter_upwards [hg.2.1, hlogP,
    hg.1.eventually_ge_atTop (max 400010 (max (((max 1 factors : ℕ) : ℝ) + 1) (J + 4)))] with x hx hl ht
  intro N D₀ D₁ hN hD S hS
  have ht0 : (400010 : ℝ) ≤ t x := (le_max_left ..).trans ht
  have ht1 : 1 ≤ t x := by linarith
  have htx : 0 < t x := by linarith
  have hD₀ := hD.1
  have hD₁ := hD.2.2.1
  have htJ : (J : ℝ) + 4 ≤ t x := (le_max_right ..).trans ((le_max_right ..).trans ht)
  have htf : ((max 1 factors : ℕ) : ℝ) + 1 ≤ t x := (le_max_left ..).trans ((le_max_right ..).trans ht)
  let δ := (Real.exp (-(t x ^ A)) / 1000) / (100 * massConstant * D₀ * D₁)
  let D := ⌊t x ^ (C + 1)⌋₊
  let M := Real.exp (t x ^ (C + 1))
  have hδ0 : 0 < δ := by dsimp [δ, massConstant]; positivity
  have hδ1 : δ ≤ 1 := by
    apply (div_le_one (by unfold massConstant; positivity)).mpr
    have he := Real.exp_le_one_iff.mpr (show -(t x ^ A) ≤ 0 from neg_nonpos.mpr (by positivity))
    unfold massConstant
    nlinarith [hD.1, hD.2.2.1, mul_nonneg (sub_nonneg.mpr hD.1) (sub_nonneg.mpr hD.2.2.1)]
  have hM : 2 ≤ M := Real.exp_one_gt_two.le.trans
    (Real.exp_le_exp.mpr (Real.one_le_rpow ht1 (by linarith)))
  obtain ⟨v, center, hv, hvb⟩ := hb D N M δ hM hδ0 hδ1 (-1) S (fun B hB => by
    obtain ⟨G, j, hj, X, d, basis, O, hd, hMH, hLip, hO⟩ :=
      family_has_bounds htf hC.le hS B hB
    exact ⟨G, j, hj, X, d, basis, O, by exact_mod_cast Nat.le_floor hd, hMH, hLip, hO⟩)
  refine ⟨v, center, hv, hvb.trans ?_⟩
  have hpow (a : ℝ) (ha : a ≤ R) : t x ^ a ≤ t x ^ R :=
    Real.rpow_le_rpow_of_exponent_le ht1 ha
  have hRA := hpow A (le_max_left ..)
  have hRE := hpow E ((le_max_left ..).trans (le_max_right ..))
  have hRC := hpow (C + 1) ((le_max_right ..).trans (le_max_right ..))
  have hlogD₀ : Real.log D₀ ≤ t x ^ E := by
    rw [← Real.log_exp (t x ^ E)]
    exact Real.log_le_log (by positivity) hD.2.1
  have hlogD₁ : Real.log D₁ ≤ t x ^ E := by
    rw [← Real.log_exp (t x ^ E)]
    exact Real.log_le_log (by positivity) hD.2.2.2
  have harg : 2 + (D : ℝ) + Real.log (2 * M / δ) ≤ t x ^ (R + 1) := by
    have hidentity : 2 * M / δ = 400000 * Real.exp (t x ^ (C + 1) + t x ^ A) * D₀ * D₁ := by
      dsimp [M, δ, massConstant]
      rw [Real.exp_add, Real.exp_neg]
      field_simp
      <;> ring
    rw [hidentity, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
    rw [show t x ^ (R + 1) = t x ^ R * t x by rw [Real.rpow_add htx, Real.rpow_one]]
    have hh := Real.log_le_sub_one_of_pos (x := 400000) (by norm_num)
    have hDt : (D : ℝ) ≤ t x ^ (C + 1) := Nat.floor_le (by positivity)
    have hR1 : 1 ≤ t x ^ R := Real.one_le_rpow ht1 hR.le
    nlinarith [mul_nonneg (show 0 ≤ t x - 400010 by linarith)
      (show 0 ≤ t x ^ R - 1 by linarith)]
  have harg₀ : 0 ≤ 2 + (D : ℝ) + Real.log (2 * M / δ) := by
    have hh : 1 ≤ 2 * M / δ := (le_div_iff₀ hδ0).mpr (by linarith)
    have := Real.log_nonneg hh
    positivity
  have hpowb : (2 + (D : ℝ) + Real.log (2 * M / δ)) ^ b ≤ t x ^ ((R + 1) * b) := by
    rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    gcongr
  have hlogN : Real.log (1 + (N : ℝ)) ≤ Real.log 2 + (J : ℝ) * Real.log (P x) := by
    have hh : 1 + (N : ℝ) ≤ 2 * (P x ^ J) := by linarith [one_le_pow₀ hx.2.le (n := J)]
    refine (Real.log_le_log (by positivity) hh).trans_eq ?_
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ (zero_lt_one.trans hx.2).ne'), Real.log_pow]
  have hlogP' : Real.log (P x) ≤ Real.exp (t x ^ e) := by
    simpa [Real.rpow_one, abs_of_nonneg (Real.log_nonneg hx.2.le)] using hl
  have hlen : 1 + Real.log (1 + (N : ℝ)) ≤ Real.exp (t x ^ (e + 2)) := by
    have he1 : 1 ≤ Real.exp (t x ^ e) := Real.one_le_exp (by positivity)
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]
    calc
      _ ≤ t x * Real.exp (t x ^ e) := by
        nlinarith [mul_nonneg (show 0 ≤ t x - J - 2 by linarith) (show 0 ≤ Real.exp (t x ^ e) - 1 by linarith)]
      _ = Real.exp (Real.log (t x) + t x ^ e) := by rw [Real.exp_add, Real.exp_log htx]
      _ ≤ Real.exp (t x ^ (e + 2)) := by
        rw [Real.exp_le_exp, Real.rpow_add htx, Real.rpow_two]
        have hlogx := Real.log_le_sub_one_of_pos (x := t x) (by linarith)
        have hep : 1 ≤ t x ^ e := Real.one_le_rpow ht1 he.le
        have ht2 : t x ≤ t x ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ t x - 1 by linarith) htx.le]
        nlinarith [mul_nonneg (show 0 ≤ t x ^ e - 1 by linarith) (show 0 ≤ t x ^ 2 - 1 by linarith)]
  calc
    _ ≤ Real.exp (t x ^ ((R + 1) * b)) * Real.exp (t x ^ (e + 2)) :=
      mul_le_mul (Real.exp_le_exp.mpr hpowb) hlen
        (by have := Real.log_nonneg (x := 1 + (N : ℝ)) (le_add_of_nonneg_right (Nat.cast_nonneg _)); positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      let G := (R + 1) * b + e + 2
      have hG1 : (R + 1) * b ≤ G := by dsimp [G]; linarith
      have hG2 : e + 2 ≤ G := by dsimp [G]; linarith [mul_nonneg (show 0 ≤ R + 1 by linarith) (Nat.cast_nonneg (α := ℝ) b)]
      rw [show F = G + 1 by dsimp [F, G]; ring]
      rw [show t x ^ (G + 1) = t x ^ G * t x by rw [Real.rpow_add htx, Real.rpow_one]]
      have hg1 := Real.rpow_le_rpow_of_exponent_le ht1 hG1
      have hg2 := Real.rpow_le_rpow_of_exponent_le ht1 hG2
      nlinarith [mul_nonneg (show 0 ≤ t x ^ G by positivity) (show 0 ≤ t x - 2 by linarith)]

private theorem union_bound_budget {P Q : ℝ} {v : ℕ}
    (hP : 1 < P) (hQ : 16 ≤ Q) (hlogP : Real.log P ≤ Q)
    (hb : ∀ p ∈ primes, p.Prime ∧ (p : ℝ) ≤ 2 * P) (hv : Real.log (v : ℝ) ≤ Q) :
    (Fintype.card ((q : Label primes) × Fin q.val × Option (Fin v)) : ℝ) *
      (4 * Real.exp (-(1 / 32) * (256 * Q))) < 1 := by
  classical
  have hcardN : primes.card ≤ ⌊2 * P⌋₊ := by
    have hsub : primes ⊆ Finset.Icc 1 ⌊2 * P⌋₊ := fun p hp =>
      Finset.mem_Icc.mpr ⟨(hb p hp).1.one_le, Nat.le_floor (hb p hp).2⟩
    simpa using Finset.card_le_card hsub
  have hcard := (Nat.cast_le (α := ℝ)).mpr hcardN |>.trans (Nat.floor_le (by positivity : 0 ≤ 2 * P))
  have hcard' : (Fintype.card ((q : Label primes) × Fin q.val × Option (Fin v)) : ℝ) ≤
      (2 * P) ^ 2 * ((v : ℝ) + 1) := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ∑ _ : Label primes, (2 * P) * ((v : ℝ) + 1) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hb p.val p.property).2 (by positivity)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
        calc
          _ ≤ (2 * P) * ((2 * P) * ((v : ℝ) + 1)) := by gcongr
          _ = _ := by ring
  have heP : P ≤ Real.exp Q := by
    rwa [← Real.exp_log (zero_lt_one.trans hP), Real.exp_le_exp]
  have hev : (v : ℝ) ≤ Real.exp Q := by
    by_cases hv' : v = 0
    · simp [hv']; positivity
    · rwa [← Real.exp_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv')), Real.exp_le_exp]
  have he1 : 1 ≤ Real.exp Q := Real.one_le_exp (by linarith)
  calc
    _ ≤ (2 * Real.exp Q) ^ 2 * (2 * Real.exp Q) * (4 * Real.exp (-(1 / 32) * (256 * Q))) := by
      refine mul_le_mul_of_nonneg_right (hcard'.trans ?_) (by positivity)
      gcongr
      linarith
    _ = 32 * Real.exp (-(5 * Q)) := by
      calc
        _ = 32 * ((Real.exp Q ^ 2 * Real.exp Q) * Real.exp (-(1 / 32) * (256 * Q))) := by ring
        _ = _ := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
    _ < _ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (5 * Q)]

private theorem concentration_budget {P h c Q D₀ D₁ ε : ℝ}
    (hP : 1 < P) (hh : 1 < h) (hc : 0 < c) (hhP : h ≤ P)
    (hQ : 16 ≤ Q) (hcQ : 1 + 4 / c ≤ Q) (hhQ : Q ^ 12 ≤ h ^ (1 / 2 : ℝ))
    (hD : CutoffBounds D₀ D₁ Q) (hε : 0 < ε) (hε1 : ε ≤ 1) (hεQ : ε⁻¹ ≤ Q) :
    let m := sampleSize P h
    let K := D₀ * (1 + 4 / c * (P / h))
    let L := massConstant * D₀ * D₁
    0 < m ∧ 256 * Q ≤ min ((m : ℝ) * ε ^ 2 / (4 * K * L)) ((m : ℝ) * ε / (2 * K)) := by
  let H := h ^ (1 / 2 : ℝ)
  let S := P / h
  let m := sampleSize P h
  let L := massConstant * D₀ * D₁
  let K := D₀ * (1 + 4 / c * (P / h))
  have hD₀ := hD.1
  have hD₁ := hD.2.2.1
  have hQ0 : 0 < Q := by linarith
  have hH : 0 < H := by dsimp [H]; positivity
  have hS : 1 ≤ S := (one_le_div (zero_lt_one.trans hh)).mpr hhP
  have hH2 : H ^ 2 = h := by
    dsimp [H]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hH4 : 4 ≤ H := by
    calc
      4 ≤ Q := by linarith
      _ ≤ Q ^ 12 := by
        simpa using pow_le_pow_right₀ (show 1 ≤ Q by linarith) (show 1 ≤ (12 : ℕ) by decide)
      _ ≤ H := hhQ
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L, massConstant]; positivity
  have hKQ : K ≤ Q ^ 2 * S := by
    calc
      _ ≤ D₀ * ((1 + 4 / c) * S) := by
        dsimp [K]; change D₀ * (1 + 4 / c * S) ≤ _
        gcongr
        linarith
      _ ≤ Q * (Q * S) := by gcongr <;> exact hD.2.1
      _ = _ := by ring
  have hLQ : L ≤ 2 * Q ^ 2 := by
    unfold L massConstant
    calc
      _ ≤ 2 * Q * Q := by gcongr <;> first | exact hD.2.1 | exact hD.2.2.2
      _ = _ := by ring
  have hmH : H * S / 2 ≤ (m : ℝ) := by
    have he : P * h ^ (-(1 / 2 : ℝ)) = H * S := by
      rw [Real.rpow_neg (by positivity)]
      change P * H⁻¹ = H * (P / h)
      rw [← hH2]
      field_simp
    have hm := Nat.lt_floor_add_one (a := P * h ^ (-(1 / 2 : ℝ)))
    change P * h ^ (-(1 / 2 : ℝ)) < (m : ℝ) + 1 at hm
    rw [he] at hm
    nlinarith [mul_nonneg (show 0 ≤ H - 4 by linarith) (show 0 ≤ S - 1 by linarith)]
  have hm : 0 < m := Nat.cast_pos.mp
    ((div_pos (mul_pos hH (by linarith)) two_pos).trans_le hmH)
  have hεQ' : Q⁻¹ ≤ ε := by rwa [inv_le_comm₀ hQ0 hε]
  have hnum : (Q ^ 10 * S) / 2 ≤ (m : ℝ) * ε ^ 2 := calc
    _ = (Q ^ 12 * S / 2) * (Q⁻¹) ^ 2 := by field_simp
    _ ≤ (H * S / 2) * ε ^ 2 := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right hmH (by positivity)
  have hden : 4 * K * L ≤ 8 * Q ^ 4 * S := calc
    _ ≤ 4 * (Q ^ 2 * S) * (2 * Q ^ 2) := by gcongr
    _ = _ := by ring
  have hexp : 256 * Q ≤ (m : ℝ) * ε ^ 2 / (4 * K * L) := by
    apply (le_div_iff₀ (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_left hden (by positivity)).trans ?_
    refine le_trans ?_ hnum
    have hp : 4096 ≤ Q ^ 5 := by
      exact (by norm_num : (4096 : ℝ) ≤ 16 ^ 5).trans (by gcongr)
    have hp' := mul_le_mul_of_nonneg_right hp (show 0 ≤ Q ^ 5 * S by positivity)
    nlinarith
  refine ⟨hm, le_min hexp (hexp.trans ?_)⟩
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hεL : ε ≤ 2 * L := by
    dsimp [L, massConstant]
    nlinarith [mul_nonneg (sub_nonneg.mpr hD₀) (sub_nonneg.mpr hD₁)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hεL) (show 0 ≤ 2 * K * (m : ℝ) * ε by positivity)]

theorem approximate.{u} : approximationStatement.{u} := by
  classical
  intro ι l t h P X primes ν k factors A C E c J hs hA hC hE hc
  obtain ⟨hg, C₀, hC₀, hband⟩ := hs
  obtain ⟨F, hF, hnet⟩ := entropy_bound hg k factors J hA hC hE
  refine ⟨F, hF, ?_⟩
  obtain ⟨b, hb, hlogP⟩ := Quant.log_powers_qBound l t h P hg 1
  let G := max (A + 1) (max E (max F b))
  have hG1 : 1 ≤ G := by dsimp [G]; have := le_max_left (A + 1) (max E (max F b)); linarith
  have hsmall := (tendsto_order.mp (Quant.comparison_length l t h P hg)).2 1 one_pos
  filter_upwards [hg.2.1, hnet, hband, hlogP, hsmall, log_h_ge_rpow hg (G + 1),
    hg.1.eventually_ge_atTop (max 1001 (max (1 + 4 / c) (2 / c)))] with x hx hn hband hl hsmall hhlog ht
  intro N D₀ D₁ S T hlen hN hD hS hT
  have ht1000 : (1001 : ℝ) ≤ t x := (le_max_left ..).trans ht
  have ht1 : 1 ≤ t x := by linarith
  let Q := Real.exp (t x ^ G)
  let ε := Real.exp (-(t x ^ A)) / 1000
  let δ := ε / (100 * massConstant * D₀ * D₁)
  have hQt : t x ≤ Q := calc
    _ ≤ t x ^ G := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 hG1
    _ ≤ _ := by linarith [Real.add_one_le_exp (t x ^ G)]
  have hQ : 16 ≤ Q := by linarith
  have hcQ : 1 + 4 / c ≤ Q := ((le_max_left ..).trans ((le_max_right ..).trans ht)).trans hQt
  have hhP : h x ≤ P x := by
    exact (div_lt_one (zero_lt_one.trans hx.2)).mp hsmall |>.le
  have hhQ : Q ^ 12 ≤ h x ^ (1 / 2 : ℝ) := by
    rw [show Q ^ 12 = Real.exp (12 * t x ^ G) by simp [Q, ← Real.exp_nat_mul], Real.rpow_def_of_pos (zero_lt_one.trans hx.1),
      Real.exp_le_exp]
    rw [Real.rpow_add (by linarith), Real.rpow_one] at hhlog
    nlinarith [mul_nonneg (show 0 ≤ t x - 24 by linarith) (show 0 ≤ t x ^ G by positivity)]
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    have := Real.exp_le_one_iff.mpr (show -(t x ^ A) ≤ 0 from neg_nonpos.mpr (by positivity))
    linarith
  have hεQ : ε⁻¹ ≤ Q := by
    dsimp [ε, Q]
    rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1000), ← Real.exp_add]
    rw [Real.exp_le_exp]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left ..))
    rw [Real.rpow_add (by linarith), Real.rpow_one]
    have hh := Real.log_le_sub_one_of_pos (x := 1000) (by norm_num)
    have ha1 := Real.one_le_rpow ht1 hA.le
    nlinarith [mul_nonneg (show 0 ≤ t x - 1001 by linarith) (show 0 ≤ t x ^ A - 1 by linarith)]
  have hQexp (e : ℝ) (he : e ≤ G) : Real.exp (t x ^ e) ≤ Q :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht1 he)
  have hD' : CutoffBounds D₀ D₁ Q := ⟨hD.1,
    hD.2.1.trans (hQexp E ((le_max_left ..).trans (le_max_right ..))),
    hD.2.2.1, hD.2.2.2.trans (hQexp E ((le_max_left ..).trans (le_max_right ..)))⟩
  have hqN (q : Label (primes x)) : q.val ≤ N := by
    have hc2 : 2 ≤ c * h x := by
      have hhc : 2 / c ≤ h x := by
        have hr₁ : Q ≤ Q ^ 12 := by
          simpa using pow_le_pow_right₀ (show 1 ≤ Q by linarith) (show 1 ≤ (12 : ℕ) by decide)
        have hr := hr₁.trans hhQ
        exact (((le_max_right ..).trans ((le_max_right ..).trans ht)).trans hQt).trans
          (hr.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx.1.le (show (1 / 2 : ℝ) ≤ 1 by norm_num)))
      simpa only [mul_comm] using (div_le_iff₀ hc).mp hhc
    exact (Nat.cast_le (α := ℝ)).mp <| calc
      _ ≤ 2 * P x := (hband.2.2.1.2 _ q.property).2.2.1
      _ ≤ (c * h x) * P x := mul_le_mul_of_nonneg_right hc2 (by linarith [hx.2])
      _ ≤ _ := by rwa [mul_assoc]
  obtain ⟨n, center, hcnet, hcn⟩ := hn N D₀ D₁ hN hD S hS
  obtain ⟨v, test, htnet, hv⟩ := hn N D₀ D₁ hN hD T hT
  have hvQ : Real.log (v : ℝ) ≤ Q := hv.trans (hQexp F ((le_max_left ..).trans
    ((le_max_right ..).trans (le_max_right ..))))
  have hlQ : Real.log (P x) ≤ Q := (by
    simpa [Real.rpow_one, abs_of_nonneg (Real.log_nonneg hx.2.le)] using hl :
    Real.log (P x) ≤ Real.exp (t x ^ b)).trans
      (hQexp b ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))))
  obtain ⟨hm, hexp⟩ := concentration_budget hx.2 hx.1 hc hhP hQ hcQ hhQ hD' hε hε1 hεQ
  have hunion := union_bound_budget (primes := primes x) hx.2 hQ hlQ
    (fun p hp => ⟨(hband.2.2.1.2 p hp).1, (hband.2.2.1.2 p hp).2.2.1⟩) hvQ
  have hεM : ε ≤ massConstant * D₀ * D₁ := by
    unfold massConstant
    nlinarith [hD.1, hD.2.2.1, mul_nonneg (sub_nonneg.mpr hD.1) (sub_nonneg.mpr hD.2.2.1)]
  refine ⟨n, center, hcnet, hcn, ?_⟩
  intro rs Wc a hW hcount ha
  exact sample_with_nets (δ := δ) (ε := ε)
    (zero_lt_one.trans hx.2) (zero_lt_one.trans hx.1) hc hlen hband.2.2.1 hqN
    hD.1 hD.2.2.1 hε hεM rfl hW hcount
    (Responses.controlledFamily_oneBounded k factors (t x) C S hS)
    (Responses.controlledFamily_oneBounded k factors (t x) C T hT)
    ha hm hcnet htnet hexp hunion

end
end LocalUniformity.Empirical
