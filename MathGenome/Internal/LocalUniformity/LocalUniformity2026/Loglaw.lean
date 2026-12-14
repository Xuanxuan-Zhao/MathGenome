import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Loglaw
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Congruences
import Mathlib.NumberTheory.Harmonic.Bounds

open scoped BigOperators
open Finset

namespace LocalUniformity.Loglaw

noncomputable section

noncomputable abbrev harmonicMass := LoglawSpec.harmonicMass
noncomputable abbrev harmonicExpectation := LoglawSpec.harmonicExpectation

private theorem admissible_bounds {X ω : ℝ} (h : LogAdmissible X ω) :
    0 < ω ∧ 1 ≤ X / ω ∧ X / ω + 1 ≤ X := by
  have hw : 0 < ω := lt_of_lt_of_le (by norm_num) h.1
  have hx : 2 ≤ X := h.1.trans h.2
  refine ⟨hw, (le_div_iff₀ hw).2 (by simpa using h.2), ?_⟩
  have hy : X / ω ≤ X / 2 := by gcongr; exact h.1
  linarith

theorem probability : LoglawSpec.probabilityStatement := by
  intro X ω h
  obtain ⟨_, hlo, hhi⟩ := admissible_bounds h
  have hn : Nat.ceil (X / ω) ∈ logWindow X ω :=
    (mem_logWindow _ _ _).2 ⟨Nat.ceil_pos.2 (by linarith), Nat.le_ceil _,
      (Nat.ceil_lt_add_one (by linarith)).le.trans hhi⟩
  have hp : 0 < harmonicMass X ω := by
    apply Finset.sum_pos'
    · intro n _
      positivity
    · exact ⟨_, hn, inv_pos.mpr (by exact_mod_cast ((mem_logWindow _ _ _).1 hn).1)⟩
  refine ⟨hp, fun n _ => by positivity, ?_⟩
  rw [← Finset.sum_div]
  exact div_self hp.ne'

private def windowSum (X ω : ℝ) (u : ArithmeticSequence) : ℂ :=
  ∑ n ∈ logWindow X ω, u n / (n : ℂ)

private def prefixSum (k : ℕ) (u : ArithmeticSequence) : ℂ :=
  ∑ n ∈ Ico 1 k, u n / (n : ℂ)

private def prefixMass (k : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 k, (n : ℝ)⁻¹

private theorem prefixMass_eq (k : ℕ) : prefixMass k = (harmonic (k - 1) : ℝ) := by
  cases k with
  | zero => simp [prefixMass]
  | succ n =>
    simp only [prefixMass, Nat.succ_sub_one, harmonic_eq_sum_Icc,
      Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Ico_add_one_right_eq_Icc]

private theorem sum_window_eq {A : Type*} [AddCommGroup A] {X ω : ℝ}
    (hω : 1 ≤ ω) (hX : 0 ≤ X) (f : ℕ → A) :
    (∑ n ∈ logWindow X ω, f n) = (∑ n ∈ Ico 1 (Nat.floor X + 1), f n) -
      ∑ n ∈ Ico 1 (Nat.ceil (X / ω)), f n := by
  have hy : X / ω ≤ X := div_le_self hX hω
  have hk : max 1 (Nat.ceil (X / ω)) ≤ Nat.floor X + 1 :=
    max_le (by omega) ((Nat.ceil_mono hy).trans (Nat.ceil_le_floor_add_one X))
  have hs := sum_Ico_consecutive f (le_max_left 1 (Nat.ceil (X / ω))) hk
  rw [Ico_add_one_right_eq_Icc] at hs
  have heq : Ico 1 (max 1 (Nat.ceil (X / ω))) = Ico 1 (Nat.ceil (X / ω)) := by
    ext n
    simp only [mem_Ico, lt_max_iff]
    omega
  rw [heq] at hs
  exact eq_sub_of_add_eq (by simpa only [logWindow, add_comm] using hs)

private theorem windowSum_eq {X ω : ℝ} (hω : 1 ≤ ω) (hX : 0 ≤ X)
    (u : ArithmeticSequence) :
    windowSum X ω u = prefixSum (Nat.floor X + 1) u - prefixSum (Nat.ceil (X / ω)) u :=
  sum_window_eq hω hX _

private theorem floor_mass (x : ℝ) (hx : 0 ≤ x) :
    Real.log (max 1 x) ≤ prefixMass (Nat.floor x + 1) ∧
      prefixMass (Nat.floor x + 1) ≤ Real.log (max 1 x) + 1 := by
  rw [prefixMass_eq, Nat.add_sub_cancel]
  by_cases h : 1 ≤ x
  · rw [max_eq_right h]
    exact ⟨log_le_harmonic_floor x hx, by linarith [harmonic_floor_le_one_add_log x h]⟩
  · have hf : Nat.floor x = 0 := by
      have := (Nat.floor_lt_one hx).2 (lt_of_not_ge h)
      omega
    simp [max_eq_left (le_of_not_ge h), hf]

private theorem ceil_mass (x : ℝ) (hx : 0 ≤ x) :
    Real.log (max 1 x) ≤ prefixMass (Nat.ceil x) ∧
      prefixMass (Nat.ceil x) ≤ Real.log (max 1 x) + 1 := by
  rw [prefixMass_eq]
  by_cases h : 1 ≤ x
  · rw [max_eq_right h]
    have hn : 0 < Nat.ceil x := Nat.ceil_pos.2 (by linarith)
    have hc : Nat.ceil x - 1 ≤ Nat.floor x := by
      have := Nat.ceil_le_floor_add_one x
      omega
    have hl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx
    have hn' : Nat.ceil x - 1 + 1 = Nat.ceil x := by omega
    have hlow := log_add_one_le_harmonic (Nat.ceil x - 1)
    rw [hn'] at hlow
    have hlog : Real.log x ≤ Real.log (Nat.ceil x : ℝ) :=
      Real.log_le_log (by linarith) (Nat.le_ceil x)
    refine ⟨by linarith, (harmonic_le_one_add_log _).trans ?_⟩
    by_cases hz : Nat.ceil x - 1 = 0
    · simpa [hz] using Real.log_nonneg h
    · have hpos : (0 : ℝ) < (↑(Nat.ceil x - 1) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hz
      have hle : ((Nat.ceil x - 1 : ℕ) : ℝ) ≤ x := by
        exact (by exact_mod_cast hc : ((Nat.ceil x - 1 : ℕ) : ℝ) ≤ Nat.floor x).trans hl
      linarith [Real.log_le_log hpos hle]
  · have hf : Nat.ceil x ≤ 1 := Nat.ceil_le.mpr (by simpa using le_of_not_ge h)
    have hz : Nat.ceil x - 1 = 0 := by omega
    simp [max_eq_left (le_of_not_ge h), hz]

private theorem mass_bound {X ω : ℝ} (h : LogAdmissible X ω) :
    |harmonicMass X ω - Real.log ω| ≤ 1 := by
  obtain ⟨hw, hy, _⟩ := admissible_bounds h
  have hX : 1 ≤ X := by linarith [h.1, h.2]
  unfold harmonicMass LoglawSpec.harmonicMass
  rw [sum_window_eq (by linarith [h.1]) (by linarith)]
  change |prefixMass _ - prefixMass _ - Real.log ω| ≤ 1
  obtain ⟨hl, hu⟩ := floor_mass X (by linarith)
  obtain ⟨hl', hu'⟩ := ceil_mass (X / ω) (by linarith)
  rw [max_eq_right hX] at hl hu
  rw [max_eq_right hy, Real.log_div (by linarith : X ≠ 0) hw.ne'] at hl' hu'
  rw [abs_le]
  constructor <;> linarith

theorem massEstimate : LoglawSpec.massEstimateStatement :=
  ⟨1, zero_le_one, fun _ _ h => mass_bound h⟩

private theorem inv_nat_le_one {n : ℕ} (hn : 1 ≤ n) : (n : ℝ)⁻¹ ≤ 1 := by
  exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)

private theorem complex_div_nat_norm (z : ℂ) (n : ℕ) :
    ‖z / (n : ℂ)‖ = ‖z‖ * (n : ℝ)⁻¹ := by
  rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]

private theorem sum_shift_sub {A : Type*} [AddCommGroup A] (v : ℕ → A) {k : ℕ}
    (hk : 1 ≤ k) :
    (∑ n ∈ Ico 1 k, v (n + 1)) - ∑ n ∈ Ico 1 k, v n = v k - v 1 := by
  have ht := Finset.sum_Ico_add' v 1 k (c := 1)
  have hl := sum_Ico_consecutive v (by omega : 1 ≤ 2) (by omega : 2 ≤ k + 1)
  rw [Finset.sum_Ico_succ_top hk] at hl
  rw [← ht, show Ico 1 2 = {1} by decide, sum_singleton] at hl
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm, add_left_comm, add_assoc] using hl)

private theorem prefix_shift_one (k : ℕ) (u : ArithmeticSequence) (hu : OneBounded u) :
    ‖prefixSum k (fun n => u (n + 1)) - prefixSum k u‖ ≤ 3 := by
  by_cases hk : 1 ≤ k
  · let v : ℕ → ℂ := fun n => u n / (n : ℂ)
    have hv := sum_shift_sub v hk
    have hw : (∑ n ∈ Ico 1 k, ((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)) =
        1 - (k : ℝ)⁻¹ := by
      rw [Finset.sum_sub_distrib]
      simpa using congrArg Neg.neg (sum_shift_sub (fun n => (n : ℝ)⁻¹) hk)
    have hb : ‖(∑ n ∈ Ico 1 k, u (n + 1) / (n : ℂ)) -
        ∑ n ∈ Ico 1 k, v (n + 1)‖ ≤ 1 := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun n : ℕ => (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹) ?_).trans ?_)
      · intro n hn
        have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (mem_Ico.1 hn).1
        have hd : 0 ≤ (n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ := by
          rw [sub_nonneg]
          gcongr
          exact_mod_cast Nat.le_succ n
        rw [show u (n + 1) / (n : ℂ) - v (n + 1) =
          u (n + 1) * (((n : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) by
            simp [v, div_eq_mul_inv, mul_sub]]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
        exact mul_le_of_le_one_left hd (hu _ (by omega))
      · rw [hw]
        have : 0 ≤ (k : ℝ)⁻¹ := by positivity
        linarith
    have hv' : ‖v k - v 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have hterm (n : ℕ) (hn : 1 ≤ n) : ‖v n‖ ≤ 1 := by
        rw [show v n = u n / (n : ℂ) from rfl, complex_div_nat_norm]
        exact (mul_le_of_le_one_left (by positivity) (hu n hn)).trans (inv_nat_le_one hn)
      linarith [hterm k hk, hterm 1 le_rfl]
    unfold prefixSum
    calc
      _ ≤ ‖(∑ n ∈ Ico 1 k, u (n + 1) / (n : ℂ)) - ∑ n ∈ Ico 1 k, v (n + 1)‖ +
          ‖(∑ n ∈ Ico 1 k, v (n + 1)) - ∑ n ∈ Ico 1 k, v n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 3 := by rw [hv]; linarith
  · have he : Ico 1 k = ∅ := Ico_eq_empty_of_le (by omega)
    simp [prefixSum, he]

private theorem prefix_shift (k j : ℕ) (u : ArithmeticSequence) (hu : OneBounded u) :
    ‖prefixSum k (fun n => u (n + j)) - prefixSum k u‖ ≤ 3 * (j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs := prefix_shift_one k (fun n => u (n + j)) (fun n hn => hu _ (by omega))
    simp only [Nat.add_right_comm _ 1 j, Nat.add_assoc] at hs
    push_cast
    exact (norm_sub_le_norm_sub_add_norm_sub _ (prefixSum k (fun n => u (n + j))) _).trans
      (by linarith [hs])

private theorem norm_expectation_sub {X ω : ℝ} (h : LogAdmissible X ω)
    (u v : ArithmeticSequence) :
    ‖harmonicExpectation X ω u - harmonicExpectation X ω v‖ =
      ‖windowSum X ω u - windowSum X ω v‖ / harmonicMass X ω := by
  change ‖windowSum X ω u / (harmonicMass X ω : ℂ) -
    windowSum X ω v / (harmonicMass X ω : ℂ)‖ = _
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (probability X ω h).1]

private theorem shift_bound {X ω : ℝ} (h : LogAdmissible X ω)
    (j : ℕ) (u : ArithmeticSequence) (hu : OneBounded u) :
    ‖harmonicExpectation X ω (fun n => u (n + j)) - harmonicExpectation X ω u‖ ≤
      (6 * (j : ℝ)) / harmonicMass X ω := by
  rw [norm_expectation_sub h, windowSum_eq (by linarith [h.1]) (by linarith [h.1, h.2]),
    windowSum_eq (by linarith [h.1]) (by linarith [h.1, h.2])]
  gcongr
  · exact (probability X ω h).1.le
  rw [sub_sub_sub_comm]
  have hupper := prefix_shift (Nat.floor X + 1) j u hu
  have hlower := prefix_shift (Nat.ceil (X / ω)) j u hu
  exact (norm_sub_le _ _).trans (by linarith)

theorem shift : LoglawSpec.shiftStatement := by
  intro j
  exact ⟨6 * j, by positivity, fun _ _ u h hu => shift_bound h j u hu⟩

private theorem prefix_difference {a b : ℕ} (h : a ≤ b)
    (u : ArithmeticSequence) (hu : OneBounded u) :
    ‖prefixSum b u - prefixSum a u‖ ≤ prefixMass b - prefixMass a := by
  let s := Ico 1 a
  let t := Ico 1 b
  have hst : s ⊆ t := fun n hn => mem_Ico.2 ⟨(mem_Ico.1 hn).1, (mem_Ico.1 hn).2.trans_le h⟩
  change ‖(∑ n ∈ t, u n / (n : ℂ)) - ∑ n ∈ s, u n / (n : ℂ)‖ ≤
    (∑ n ∈ t, (n : ℝ)⁻¹) - ∑ n ∈ s, (n : ℝ)⁻¹
  rw [← sum_sdiff hst (f := fun n => u n / (n : ℂ)),
    ← sum_sdiff hst (f := fun n : ℕ => (n : ℝ)⁻¹), add_sub_cancel_right, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [complex_div_nat_norm]
  exact mul_le_of_le_one_left (by positivity) (hu n (mem_Ico.1 (mem_sdiff.1 hn).1).1)

private theorem log_max_div_gap {p x : ℝ} (hp : 1 ≤ p) :
    Real.log (max 1 x) - Real.log (max 1 (x / p)) ≤ Real.log p := by
  have pp : 0 < p := by linarith
  have hm : 0 < max 1 (x / p) := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hle : max 1 x ≤ p * max 1 (x / p) := by
    refine max_le (hp.trans ?_) ?_
    · simpa using mul_le_mul_of_nonneg_left (le_max_left 1 (x / p)) pp.le
    · calc
        x = p * (x / p) := by field_simp
        _ ≤ p * max 1 (x / p) := mul_le_mul_of_nonneg_left (le_max_right ..) pp.le
  have hl := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 x)) hle
  rw [Real.log_mul pp.ne' hm.ne'] at hl
  linarith

private theorem windowSum_dilate {p : ℕ} (hp : 0 < p) (X ω : ℝ) (u : ArithmeticSequence) :
    windowSum X ω (fun n => if p ∣ n then (p : ℂ) * u (n / p) else 0) =
      windowSum (X / p) ω u := by
  have pp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  unfold windowSum
  simp_rw [ite_div, zero_div, ← sum_filter]
  symm
  refine sum_bij' (fun m _ => p * m) (fun n _ => n / p) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rcases (mem_logWindow _ _ _).1 hm with ⟨hmpos, hlo, hhi⟩
    refine mem_filter.2 ⟨(mem_logWindow _ _ _).2 ⟨Nat.mul_pos hp hmpos, ?_, ?_⟩,
      dvd_mul_right p m⟩
    · rw [div_right_comm] at hlo
      simpa [Nat.cast_mul, mul_comm] using (div_le_iff₀ pp).1 hlo
    · simpa [Nat.cast_mul, mul_comm] using (le_div_iff₀ pp).1 hhi
  · intro n hn
    rcases mem_filter.1 hn with ⟨hn, hd⟩
    rcases (mem_logWindow _ _ _).1 hn with ⟨hnpos, hlo, hhi⟩
    have he := Nat.mul_div_cancel' hd
    have hcast : (p : ℝ) * ((n / p : ℕ) : ℝ) = n := by exact_mod_cast he
    refine (mem_logWindow _ _ _).2 ⟨?_, ?_, ?_⟩
    · apply Nat.pos_of_ne_zero
      intro hz
      simp [hz] at he
      omega
    · rw [div_right_comm, div_le_iff₀ pp, mul_comm, hcast]
      exact hlo
    · rwa [le_div_iff₀ pp, mul_comm, hcast]
  · intro m _
    exact Nat.mul_div_cancel_left m hp
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.1 hn).2
  · intro m _
    rw [Nat.mul_div_cancel_left m hp, Nat.cast_mul, mul_div_mul_left _ _ (by exact_mod_cast hp.ne')]

theorem dilation : LoglawSpec.dilationStatement := by
  intro p hp
  have pp : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  refine ⟨2 + 2 * Real.log p, by linarith [Real.log_nonneg pp], ?_⟩
  intro X ω u h hu
  obtain ⟨hw, hy, _⟩ := admissible_bounds h
  have hx : 0 ≤ X := by linarith [h.1, h.2]
  have hω : 1 ≤ ω := by linarith [h.1]
  have hxp : 0 ≤ X / (p : ℝ) := by positivity
  have hle : X / (p : ℝ) ≤ X := div_le_self hx pp
  have hye : X / (p : ℝ) / ω = (X / ω) / (p : ℝ) := div_right_comm ..
  have hfloor := prefix_difference (Nat.add_le_add_right (Nat.floor_mono hle) 1) u hu
  have hceil := prefix_difference (Nat.ceil_mono (div_le_div_of_nonneg_right hle hw.le)) u hu
  obtain ⟨_, hfloorUpper⟩ := floor_mass X hx
  obtain ⟨hfloorLower, _⟩ := floor_mass (X / p) hxp
  obtain ⟨_, hceilUpper⟩ := ceil_mass (X / ω) (by linarith)
  obtain ⟨hceilLower, _⟩ := ceil_mass (X / (p : ℝ) / ω) (by positivity)
  rw [hye] at hceilLower
  have htop := log_max_div_gap (x := X) pp
  have hbottom := log_max_div_gap (x := X / ω) pp
  rw [norm_expectation_sub h, windowSum_dilate hp, norm_sub_rev,
    windowSum_eq hω hx, windowSum_eq hω hxp]
  gcongr
  · exact (probability X ω h).1.le
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by rw [hye] at hceil ⊢; linarith)

private theorem sum_residue_indicators {q : ℕ} [NeZero q] (r : ZMod q) (n : ℕ) :
    (∑ j ∈ range q, (if ((n + j : ℕ) : ZMod q) = r then (1 : ℂ) else 0)) = 1 := by
  let j₀ := (r - (n : ZMod q)).val
  have hj₀ : j₀ ∈ range q := mem_range.2 (ZMod.val_lt _)
  have hr : ((n + j₀ : ℕ) : ZMod q) = r := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    abel
  rw [sum_eq_single_of_mem j₀ hj₀, ite_eq_left hr]
  intro j hj hne
  refine ite_eq_right fun he => hne ?_
  rw [← hr, Nat.cast_add, Nat.cast_add, add_right_inj] at he
  exact (ZMod.val_natCast_of_lt (mem_range.1 hj)).symm.trans
    ((congrArg ZMod.val he).trans (ZMod.val_natCast_of_lt (mem_range.1 hj₀)))

private theorem residue_bound {X ω : ℝ} (h : LogAdmissible X ω)
    (q : ℕ) [NeZero q] (r : ZMod q) :
    ‖harmonicExpectation X ω (fun n => if (n : ZMod q) = r then 1 else 0) -
      (q : ℂ)⁻¹‖ ≤ 6 * (q : ℝ) / harmonicMass X ω := by
  let u : ArithmeticSequence := fun n => if (n : ZMod q) = r then 1 else 0
  let E := harmonicExpectation X ω
  have hu : OneBounded u := by
    intro n _
    unfold u
    split_ifs <;> simp
  have hpos := (probability X ω h).1
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hsum : (∑ j ∈ range q, E (fun n => u (n + j))) = 1 := by
    change (∑ j ∈ range q, (∑ n ∈ logWindow X ω, u (n + j) / (n : ℂ)) /
      (harmonicMass X ω : ℂ)) = 1
    rw [← sum_div, sum_comm]
    simp_rw [← sum_div]
    simp only [u, sum_residue_indicators]
    have hm : (∑ n ∈ logWindow X ω, (1 : ℂ) / (n : ℂ)) = (harmonicMass X ω : ℂ) := by
      simp [one_div, LoglawSpec.harmonicMass]
    rw [hm, div_self (by exact_mod_cast hpos.ne' : (harmonicMass X ω : ℂ) ≠ 0)]
  have heq : (∑ j ∈ range q, (E u - E (fun n => u (n + j)))) =
      (q : ℂ) * (E u - (q : ℂ)⁻¹) := by
    rw [sum_sub_distrib, hsum, sum_const, card_range, nsmul_eq_mul, mul_sub,
      mul_inv_cancel₀ hqc]
  have hb : ‖∑ j ∈ range q, (E u - E (fun n => u (n + j)))‖ ≤
      (q : ℝ) * (6 * (q : ℝ) / harmonicMass X ω) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 6 * (q : ℝ) / harmonicMass X ω) ?_).trans ?_)
    · intro j hj
      rw [norm_sub_rev]
      exact (shift_bound h j u hu).trans (by gcongr; exact_mod_cast (mem_range.1 hj).le)
    · simp [nsmul_eq_mul]
  rw [heq, norm_mul, Complex.norm_natCast] at hb
  exact le_of_mul_le_mul_left hb (by exact_mod_cast hq)

private theorem uniform_of_mass_bound (C : ℝ) (error : ℝ × ℝ → ℝ)
    (herr : ∀ X ω : ℝ, LogAdmissible X ω → |error (X, ω)| ≤ C / harmonicMass X ω) :
    UniformlyVanishesOn (fun x : ℝ × ℝ => LogAdmissible x.1 x.2) Prod.snd error := by
  intro ε hε
  refine ⟨Real.exp (3 + C / ε), ?_⟩
  rintro ⟨X, ω⟩ h hcut
  have hlog := (Real.le_log_iff_exp_le (admissible_bounds h).1).2 hcut
  have hmass : Real.log ω - 1 ≤ harmonicMass X ω := by
    linarith [(abs_le.mp (mass_bound h)).1]
  refine (herr X ω h).trans_lt ((div_lt_iff₀ (probability X ω h).1).2 ?_)
  have ht : C / ε < harmonicMass X ω := by linarith
  exact (div_lt_iff₀ hε).1 ht |>.trans_eq (mul_comm _ _)

theorem residue : LoglawSpec.residueStatement := by
  intro q _ r
  refine uniform_of_mass_bound (6 * (q : ℝ)) _ fun X ω h => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  exact residue_bound h q r

theorem primeResidues : LoglawSpec.primeResiduesStatement := by
  classical
  intro ι _ p hp hinj r
  have hcop : Pairwise (fun i j => Nat.Coprime (p i) (p j)) := by
    intro i j hij
    exact (hp i).coprime_iff_not_dvd.2 fun hd =>
      hij (hinj (((hp j).dvd_iff_eq (hp i).ne_one).1 hd).symm)
  let q := ∏ i, p i
  have hq : 0 < q := Finset.prod_pos fun i _ => (hp i).pos
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨e, _, he, _⟩ := Congruences.chineseRemainder p (fun i => (hp i).pos) hcop
  let a := e.symm r
  have htest (n : ℕ) : (∀ i, (n : ZMod (p i)) = r i) ↔ (n : ZMod q) = a := by
    have hh (i : ι) : e (n : ZMod q) i = (n : ZMod (p i)) := by
      simpa only [Int.cast_natCast] using he (n : ℤ) i
    constructor
    · intro hn
      apply e.injective
      funext i
      simpa [a, hh] using hn i
    · intro hn i
      rw [← hh, hn, e.apply_symm_apply]
  have hmain : (q : ℂ)⁻¹ = ∏ i, (p i : ℂ)⁻¹ := by
    simp [q, Finset.prod_inv_distrib]
  simpa only [htest, hmain] using (residue q a)

end
end LocalUniformity.Loglaw
