import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CMiddle
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Algebra.BigOperators.Intervals

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CProgression
noncomputable section

open Filter Asymptotics
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp
open CShiftData CMiddle CEnergyDef CHeightDef

private theorem comparison_pos {l : Filter ℕ} {p : ShiftParameters} {cs : ℕ → ℂ}
    {Γs : ℕ → Set ℂ} {S : ℕ → ShiftInterval} (h : IsShiftComparisonFamily l p cs Γs S) (n : ℕ) :
    0 < shiftEnergy (cs n) (Γs n) (S n) ∧ 0 < shiftSigma (cs n) (Γs n) (S n) ∧
    0 < shiftTheta p (cs n) (Γs n) (S n) ∧ shiftTheta p (cs n) (Γs n) (S n) ≤ 1 := by
  obtain ⟨hE, _, _, _, _, _, hd, _, _⟩ := h
  obtain ⟨_, _, _, _, hp, hb, hs⟩ := hd n
  have hE' : 0 < p.E₀ := by linarith
  exact ⟨hp, hs, div_pos hp hE', (div_le_one hE').mpr hb⟩

private theorem ceil_scale_bound {x A C₀ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hA : 1 ≤ A) (hC : Real.exp 1 ≤ C₀) :
    ((Nat.ceil (A * x ^ (-3 : ℤ) * Real.log (C₀ / x)) : ℝ) + 3) *
      (Real.sqrt x * x ^ 3) ≤ 2 * A * Real.sqrt C₀ + 4 := by
  have hx0 := hx.le
  have hC0 : 0 < C₀ := (Real.exp_pos _).trans_le hC
  have hL : 0 ≤ Real.log (C₀ / x) := Real.log_nonneg (by
    apply (le_div_iff₀ hx).mpr
    have := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
    linarith)
  have hA0 : 0 ≤ A := by linarith
  have hs : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx1
  have hp : x ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
  have hlog : Real.log (C₀ / x) * Real.sqrt x ≤ 2 * Real.sqrt C₀ := by
    have hh := Real.log_le_self (Real.sqrt_nonneg (C₀ / x))
    rw [Real.log_sqrt (by positivity), Real.sqrt_div hC0.le] at hh
    have := (le_div_iff₀ (Real.sqrt_pos.2 hx)).mp hh
    nlinarith
  have hround := (Nat.ceil_lt_add_one
    (show 0 ≤ A * x ^ (-3 : ℤ) * Real.log (C₀ / x) by positivity)).le
  have hm := mul_le_mul_of_nonneg_right (add_le_add_left hround 3)
    (show 0 ≤ Real.sqrt x * x ^ 3 by positivity)
  calc
    _ ≤ (A * x ^ (-3 : ℤ) * Real.log (C₀ / x) + 1 + 3) *
          (Real.sqrt x * x ^ 3) := hm
    _ = A * (Real.log (C₀ / x) * Real.sqrt x) + 4 * (Real.sqrt x * x ^ 3) := by
      rw [zpow_neg]
      field_simp
      ring
    _ ≤ _ := by
      have hsp : Real.sqrt x * x ^ 3 ≤ 1 := by
        simpa using mul_le_mul hs hp (by positivity) zero_le_one
      linarith [mul_le_mul_of_nonneg_left hlog hA0]

private theorem comparison_scale {l : Filter ℕ} {p : ShiftParameters} {cs : ℕ → ℂ}
    {Γs : ℕ → Set ℂ} {S : ℕ → ShiftInterval} (h : IsShiftComparisonFamily l p cs Γs S) :
    (fun n => ((shiftMax p (cs n) (Γs n) (S n) : ℝ) + 3) *
      Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 8 : ℝ) /
      Real.sqrt (shiftTheta p (cs n) (Γs n) (S n))) =o[l] (fun _ => (1 : ℝ)) := by
  have hA := h.2.2.2.2.2.1
  have hC := h.2.2.2.2.1
  let D := 2 * p.A * Real.sqrt p.C₀ + 4
  have hD : 0 < D := by
    dsimp [D]
    positivity
  apply IsLittleO.of_bound
  intro δ hδ
  filter_upwards [h.2.2.2.2.2.2.2.2.bound (div_pos hδ hD)] with n hn
  obtain ⟨_, hσ, hx, hx1⟩ := comparison_pos h n
  let x := shiftTheta p (cs n) (Γs n) (S n)
  let r := Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 8 : ℝ)
  let k : ℝ := shiftMax p (cs n) (Γs n) (S n)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hbound : r ≤ δ / D * x ^ 4 := by
    change ‖r‖ ≤ δ / D * ‖x ^ 4‖ at hn
    rwa [Real.norm_of_nonneg hr, Real.norm_of_nonneg (pow_nonneg hx.le 4)] at hn
  have hceil : (k + 3) * (Real.sqrt x * x ^ 3) ≤ D :=
    ceil_scale_bound hx hx1 hA hC
  have hs := Real.sqrt_pos.2 hx
  have hEq : x ^ 4 / Real.sqrt x = Real.sqrt x * x ^ 3 := by
    apply (div_eq_iff hs.ne').2
    calc
      x ^ 4 = x * x ^ 3 := by ring
      _ = Real.sqrt x * x ^ 3 * Real.sqrt x := by
        have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
        calc
          x * x ^ 3 = Real.sqrt x ^ 2 * x ^ 3 := by rw [hsx]
          _ = _ := by ring
  change ‖(k + 3) * r / Real.sqrt x‖ ≤ δ * ‖(1 : ℝ)‖
  rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (k + 3) * (δ / D * x ^ 4) / Real.sqrt x :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by positivity)) hs.le
    _ = (δ / D) * ((k + 3) * (x ^ 4 / Real.sqrt x)) := by ring
    _ ≤ δ / D * D := by
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hceil (by positivity)
    _ = δ := div_mul_cancel₀ _ hD.ne'

theorem shift_count_limit_family : shift_count_limit_family_type := by
  intro l p cs Γs S h
  apply (isLittleO_one_iff ℝ).1
  refine IsLittleO.of_bound (fun δ hδ => ?_)
  filter_upwards [(comparison_scale h).bound hδ] with n hn
  obtain ⟨_, hs, hx, _⟩ := comparison_pos h n
  have hr : 0 ≤ Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 8 : ℝ) := Real.rpow_nonneg hs.le _
  rw [Real.norm_of_nonneg (by positivity)] at hn ⊢
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hr)
    (Real.sqrt_nonneg _)).trans hn

private theorem comparison_energy {l : Filter ℕ} {p : ShiftParameters} {cs : ℕ → ℂ}
    {Γs : ℕ → Set ℂ} {S : ℕ → ShiftInterval} (h : IsShiftComparisonFamily l p cs Γs S)
    {C : ℝ} (hC : 0 < C) :
    (fun n => C * (shiftMax p (cs n) (Γs n) (S n) + 3 : ℕ) *
      Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 2 : ℝ)) =o[l]
      (fun n => shiftEnergy (cs n) (Γs n) (S n)) := by
  apply IsLittleO.of_bound
  intro δ hδ
  filter_upwards [(comparison_scale h).bound (div_pos hδ hC),
    h.2.2.2.2.2.2.2.2.bound zero_lt_one] with n hk hn
  obtain ⟨he, hσ, hx, hx1⟩ := comparison_pos h n
  let x := shiftTheta p (cs n) (Γs n) (S n)
  let r := Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 8 : ℝ)
  let k : ℝ := shiftMax p (cs n) (Γs n) (S n)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hk0 : 0 ≤ k := by dsimp [k]; positivity
  have hE := h.1
  let E := shiftEnergy (cs n) (Γs n) (S n)
  have hxE : x ≤ E := div_le_self he.le hE
  have hrx : r ≤ x := by
    have hr4 : r ≤ x ^ 4 := by
      change ‖r‖ ≤ 1 * ‖x ^ 4‖ at hn
      rwa [one_mul, Real.norm_of_nonneg hr, Real.norm_of_nonneg (pow_nonneg hx.le 4)] at hn
    exact hr4.trans (by simpa using
      (pow_le_pow_of_le_one hx.le hx1 (show 1 ≤ (4 : ℕ) by norm_num)))
  have hr3 : r ^ 3 ≤ E := by
    have hh : r ^ 3 ≤ r := by
      simpa using (pow_le_pow_of_le_one hr (hrx.trans hx1) (show 1 ≤ (3 : ℕ) by norm_num))
    exact hh.trans (hrx.trans hxE)
  have hhalf : Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 2 : ℝ) = r ^ 4 := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hσ.le]
    norm_num
  have hs := Real.sqrt_pos.2 hx
  have hs1 : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx1
  have hmul : (k + 3) * r ≤ δ / C := by
    change ‖(k + 3) * r / Real.sqrt x‖ ≤ δ / C * ‖(1 : ℝ)‖ at hk
    rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one] at hk
    exact ((div_le_iff₀ hs).mp hk).trans (by
      simpa using mul_le_mul_of_nonneg_left hs1 (div_nonneg hδ.le hC.le))
  simp only [Nat.cast_add, Nat.cast_ofNat, hhalf]
  change ‖C * (k + 3) * r ^ 4‖ ≤ δ * ‖E‖
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg he.le]
  calc
    C * (k + 3) * r ^ 4 = (C * ((k + 3) * r)) * r ^ 3 := by ring
    _ ≤ (C * (δ / C)) * E :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmul hC.le) hr3 (pow_nonneg hr _) (by positivity)
    _ = δ * E := by field_simp


private theorem progression_block {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} (hg : IsShiftProgression c Γ s g) {D : ℝ}
    (hbound : ∀ a e : ℕ, s.lo ≤ a → a ≤ e → e ≤ s.hi → e + 1 - a ≤ g.T →
        intervalEnergy c Γ s.x s.q s.m a e ≤ D)
    {i m : ℕ} (him : i + m ≤ g.N) (hm : m < shiftBlock g) :
    shiftPrefixEnergy c Γ s g (i + m + 1) - shiftPrefixEnergy c Γ s g i ≤ D := by
  have hd := hg.2.2.1
  have hdiv : shiftBlock g * g.d = g.T := Nat.div_mul_cancel hg.2.2.2.1
  have hlag : StrictMono (shiftLag g) := fun a b hab =>
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hab hd) _
  have ha := (Finset.mem_Icc.mp (hg.2.2.2.2.2.1 i (by omega)).1).1
  have he := (Finset.mem_Icc.mp (hg.2.2.2.2.2.1 (i + m) him).1).2
  have hle := hlag.monotone (show i ≤ i + m by omega)
  change s.lo + 2 * g.T ≤ shiftLag g i at ha
  change shiftLag g (i + m) ≤ s.hi at he
  have hT : shiftLag g (i + m) + 1 - shiftLag g i ≤ g.T := by
    have hh := Nat.mul_lt_mul_of_pos_right hm hd
    rw [hdiv] at hh
    change g.t₀ + (i + m) * g.d + 1 - (g.t₀ + i * g.d) ≤ g.T
    rw [Nat.add_mul]
    omega
  let I := Finset.Ico i (i + m + 1)
  have heq : shiftPrefixEnergy c Γ s g (i + m + 1) - shiftPrefixEnergy c Γ s g i =
      ∑ j ∈ I, shiftHeight c Γ s g j ^ 2 := by
    rw [Finset.sum_Ico_eq_sub _ (by omega : i ≤ i + m + 1)]
    rfl
  rw [heq]
  unfold intervalEnergy at hbound
  refine le_trans ?_ (hbound _ _ (by omega) hle he hT)
  calc
    _ = ∑ t ∈ I.image (shiftLag g), (lagHeight c Γ s.x s.q s.m t).toReal ^ 2 := by
      rw [Finset.sum_image (fun _ _ _ _ heq => hlag.injective heq)]
      rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
        exact Finset.mem_Icc.mpr ⟨hlag.monotone hj₁, hlag.monotone (by omega)⟩
      · intro t _ _
        exact sq_nonneg _

private theorem prefix_block_bound {P : ℕ → ℝ} {b N : ℕ} {D : ℝ}
    (hb : 0 < b)
    (hshort : ∀ i m : ℕ, i + m ≤ N → m < b → P (i + m + 1) - P i ≤ D) :
    ∀ m i : ℕ, i + m ≤ N → P (i + m + 1) - P i ≤ (m / b + 1 : ℕ) * D := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i him
    by_cases hmb : m < b
    · simpa [Nat.div_eq_of_lt hmb] using hshort i m him hmb
    · have hfirst := hshort i (b - 1) (by omega) (by omega)
      have hsecond := ih (m - b) (by omega) (i + b) (by omega)
      have hdiv : m / b = (m - b) / b + 1 := by
        conv_lhs => rw [show m = (m - b) + b by omega]
        rw [Nat.add_div_of_dvd_left (dvd_refl b), Nat.div_self hb]
      rw [hdiv]
      rw [show i + (b - 1) + 1 = i + b by omega] at hfirst
      rw [show i + b + (m - b) + 1 = i + m + 1 by omega] at hsecond
      push_cast at hsecond ⊢
      linarith


private theorem progression_middle {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {D : ℝ} {K : ℕ} (hg : IsShiftProgression c Γ s g)
    (hK : 1 ≤ K) (hD : 0 < D) (hE : 0 < shiftEnergy c Γ s)
    (hbound : ∀ a e : ℕ, s.lo ≤ a → a ≤ e → e ≤ s.hi → e + 1 - a ≤ g.T →
        intervalEnergy c Γ s.x s.q s.m a e ≤ D)
    (hsmall : (K + 1 : ℕ) * D ≤ shiftEnergy c Γ s / 24)
    (hdiscard : shiftEnergy c Γ s - shiftPrefixEnergy c Γ s g (g.N + 1) ≤ D) :
    let E := shiftEnergy c Γ s
    let P := shiftPrefixEnergy c Γ s g
    let b := shiftBlock g
    let I := shiftMiddle c Γ s g
    let a := shiftMiddleFirst c Γ s g
    let e := shiftMiddleLast c Γ s g
    (∀ k i : ℕ, i + k * b ≤ g.N → P (i + k * b + 1) - P i ≤ (k + 1 : ℕ) * D) ∧
    I.Nonempty ∧
    (∀ i ∈ I, K * b ≤ i ∧ i + K * b ≤ g.N) ∧
    (∀ i, a - b ≤ i → E / 4 ≤ P i) ∧
    (∀ i, i ≤ e + b → E / 4 ≤ P (g.N + 1) - P i) ∧
    (∀ i, i ≤ g.N → P i ≤ ((shiftLag g i : ℝ) / g.T + 1) * D) ∧
    |(∑ i ∈ I, shiftHeight c Γ s g i ^ 2) - E / 3| ≤ D := by
  classical
  dsimp only
  let E := shiftEnergy c Γ s
  let P := shiftPrefixEnergy c Γ s g
  let b := shiftBlock g
  let I := shiftMiddle c Γ s g
  have hd := hg.2.2.1
  have hT := hg.1
  have hmul : b * g.d = g.T := Nat.div_mul_cancel hg.2.2.2.1
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hmul; omega)
  have hblock := prefix_block_bound hb (fun _ _ hij hm => progression_block hg hbound hij hm)
  have hblock' (k i : ℕ) (hi : i + k * b ≤ g.N) :
      P (i + k * b + 1) - P i ≤ (k + 1 : ℕ) * D := by
    simpa [Nat.mul_comm k b, Nat.mul_div_cancel_left k hb] using hblock (k * b) i hi
  have h0 : P 0 = 0 := by simp [P, CShiftData.shiftPrefixEnergy]
  have hmono : Monotone P := monotone_nat_of_le_succ fun i => by
    change (∑ j ∈ Finset.range i, _) ≤ ∑ j ∈ Finset.range (i + 1), _
    rw [Finset.sum_range_succ]
    linarith [sq_nonneg (shiftHeight c Γ s g i)]
  have hDsmall : D ≤ E / 24 := by
    have hh : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ K + 1 by omega)
    exact (by simpa using mul_le_mul_of_nonneg_right hh hD.le : D ≤ _).trans hsmall
  have htotal : 2 * E / 3 < P (g.N + 1) := by linarith
  have hwindow (i j : ℕ) (hij : i ≤ j) (hj : j ≤ g.N + 1) (hlen : j - i ≤ K * b + 1) :
      P j - P i ≤ E / 24 := by
    by_cases h : i = j
    · rw [h, sub_self]
      positivity
    · let m := j - i - 1
      have hm : i + m + 1 = j := by dsimp [m]; omega
      have hdiv : m / b ≤ K := by
        have hh : m ≤ K * b := by dsimp [m]; omega
        simpa [Nat.mul_comm K b, Nat.mul_div_cancel_left K hb] using (Nat.div_le_div_right (c := b) hh)
      have hc : (((m / b + 1 : ℕ)) : ℝ) ≤ (K + 1 : ℕ) := by exact_mod_cast (by omega : m / b + 1 ≤ K + 1)
      have ht := hblock m i (by omega)
      rw [hm] at ht
      exact ht.trans ((mul_le_mul_of_nonneg_right hc hD.le).trans hsmall)
  have hmem (i : ℕ) : i ∈ I ↔ i ≤ g.N ∧ E / 3 ≤ P i ∧ P i ≤ 2 * E / 3 := by
    simp [I, CShiftData.shiftMiddle, E, P]
  have hex : ∃ i, E / 3 ≤ P i := ⟨g.N + 1, by linarith⟩
  let a := Nat.find hex
  have ha₀ : E / 3 ≤ P a := Nat.find_spec hex
  have ha_pos : 0 < a := by
    by_contra! h
    have hh : a = 0 := by omega
    rw [hh, h0] at ha₀
    linarith
  have ha_top : a ≤ g.N + 1 := Nat.find_min' hex (by linarith)
  have hap : P (a - 1) < E / 3 := lt_of_not_ge (Nat.find_min hex (by omega : a - 1 < a))
  have hainc := hblock 0 (a - 1) (by omega)
  simp only [Nat.zero_div, Nat.zero_add, Nat.cast_one, one_mul] at hainc
  rw [show a - 1 + 1 = a by omega] at hainc
  have ha_mid : P a ≤ 2 * E / 3 := by linarith
  have haN : a ≤ g.N := by
    by_contra! h
    have hh : a = g.N + 1 := by omega
    rw [hh] at ha_mid
    linarith
  have haI : a ∈ I := (hmem _).2 ⟨haN, ha₀, ha_mid⟩
  have hne : I.Nonempty := ⟨a, haI⟩
  let e := I.max' hne
  have heI : e ∈ I := Finset.max'_mem I hne
  have he := (hmem _).1 heI
  have ha_min (i : ℕ) (hi : i ∈ I) : a ≤ i := Nat.find_min' hex ((hmem _).1 hi).2.1
  have hae : a ≤ e := ha_min _ heI
  have ha_eq : shiftMiddleFirst c Γ s g = a := by
    change (if h : I.Nonempty then I.min' h else 0) = a
    rw [dite_eq_left hne]
    exact le_antisymm (Finset.min'_le I a haI) (ha_min _ (Finset.min'_mem I hne))
  have he_eq : shiftMiddleLast c Γ s g = e := by
    change (if h : I.Nonempty then I.max' h else 0) = e
    rw [dite_eq_left hne]
  have he_next : 2 * E / 3 < P (e + 1) := by
    by_cases h : e + 1 ≤ g.N
    · by_contra! hp
      have hj : e + 1 ∈ I := (hmem _).2
        ⟨h, he.2.1.trans (hmono (by omega)), hp⟩
      have := Finset.le_max' I (e + 1) hj
      change e + 1 ≤ e at this
      omega
    · have hh : e + 1 = g.N + 1 := by omega
      simpa [hh] using htotal
  have hshift (i : ℕ) (hi : i ∈ I) : K * b ≤ i ∧ i + K * b ≤ g.N := by
    obtain ⟨hiN, hi₁, hi₂⟩ := (hmem _).1 hi
    constructor
    · by_contra! hh
      have hw := hwindow 0 i (by omega) (by omega) (by omega)
      rw [h0] at hw
      linarith
    · by_contra! hh
      have hw := hwindow i (g.N + 1) (by omega) (by omega) (by omega)
      linarith
  have hleft := (hshift a haI).1
  have hright := (hshift e heI).2
  have hbK : b ≤ K * b := by simpa using Nat.mul_le_mul_right b hK
  have hbefore (i : ℕ) (hi : a - b ≤ i) : E / 4 ≤ P i := by
    have hw := hwindow (a - b) a (by omega) (by omega) (by omega)
    have hPi := hmono hi
    linarith
  have hafter (i : ℕ) (hi : i ≤ e + b) : E / 4 ≤ P (g.N + 1) - P i := by
    have hw := hwindow e (e + b) (by omega) (by omega) (by omega)
    have hPi := hmono hi
    linarith [he.2.2]
  have hpref (i : ℕ) (hi : i ≤ g.N) : P i ≤ ((shiftLag g i : ℝ) / g.T + 1) * D := by
    have hTd : (0 : ℝ) < g.T := by exact_mod_cast hT
    have ht : (0 : ℝ) ≤ shiftLag g i := by positivity
    cases i with
    | zero => rw [h0]; positivity
    | succ j =>
      have hs := hblock j 0 (by omega)
      rw [Nat.zero_add] at hs
      change P (j + 1) - P 0 ≤ _ at hs
      rw [h0, sub_zero] at hs
      have hlag : ((j / b : ℕ) : ℝ) ≤ (shiftLag g (j + 1) : ℝ) / g.T := by
        apply (le_div_iff₀ hTd).2
        exact_mod_cast (show j / b * g.T ≤ shiftLag g (j + 1) from by
          rw [← hmul, ← Nat.mul_assoc]
          exact (Nat.mul_le_mul_right _ ((Nat.div_mul_le_self j b).trans (by omega))).trans
            (Nat.le_add_left _ _))
      push_cast at hs
      exact hs.trans (mul_le_mul_of_nonneg_right (add_le_add_left hlag 1) hD.le)
  have hI_eq : I = Finset.Ico a (e + 1) := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_Ico.mpr ⟨ha_min i hi, Nat.lt_succ_of_le (Finset.le_max' I i hi)⟩
    · intro hi
      obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
      exact (hmem i).2 ⟨by omega, ha₀.trans (hmono hi₁), (hmono (by omega)).trans he.2.2⟩
  have hsum : (∑ i ∈ I, shiftHeight c Γ s g i ^ 2) = P (e + 1) - P a := by
    rw [hI_eq, Finset.sum_Ico_eq_sub _ (by omega : a ≤ e + 1)]
    rfl
  have heinc := hblock 0 e he.1
  simp only [Nat.zero_div, Nat.zero_add, Nat.cast_one, one_mul] at heinc
  refine ⟨hblock', hne, hshift, ?_, ?_, hpref, ?_⟩
  · rw [ha_eq]
    exact hbefore
  · rw [he_eq]
    exact hafter
  · change |(∑ i ∈ I, shiftHeight c Γ s g i ^ 2) - E / 3| ≤ D
    rw [hsum, abs_le]
    constructor <;> linarith [he.2.2]


private theorem lag_bound {E D P t T : ℝ} (hD : 0 < D)
    (hbefore : E / 4 ≤ P) (hpref : P ≤ (t / T + 1) * D) :
    E / 4 / D - 1 ≤ t / T := by
  have hl := (div_le_iff₀ hD).2 (hbefore.trans hpref)
  linarith

private theorem short_lag_bound {E D P t T K δ : ℝ} (hD : 0 < D)
    (hT : 0 < T) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hbefore : E / 4 ≤ P) (hpref : P ≤ (t / T + 1) * D)
    (hsmall : (K + 1) * D ≤ δ / (4 * (δ + 1)) * E) :
    K * T ≤ δ * t := by
  have hden : 0 < 4 * (δ + 1) := by positivity
  have h₁ : (K + 1) * D * (4 * (δ + 1)) ≤ δ * E := by
    apply (le_div_iff₀ hden).mp
    simpa [div_mul_eq_mul_div] using hsmall
  have hh : (K + δ) * D ≤ δ * ((t / T + 1) * D) := by
    have h₃ := mul_le_mul_of_nonneg_left (hbefore.trans hpref) hδ.le
    nlinarith [mul_nonneg (mul_nonneg hδ.le hK) hD.le]
  have h₄ : K ≤ δ * (t / T) := by
    apply le_of_mul_le_mul_right _ hD
    nlinarith
  apply (le_div_iff₀ hT).mp
  simpa [div_mul_eq_mul_div, mul_comm δ] using h₄

theorem shift_middle_family : CMiddle.shift_middle_family_type := by
  obtain ⟨ε, j₀, hε, hj₀, C, hC, hprogression⟩ := shift_progression_family
  let κ := min (1 / 4 : ℝ) (1 / (4 * C))
  have hκ₁ : κ ≤ 1 / 4 := min_le_left _ _
  have hκ₂ : κ ≤ 1 / (4 * C) := min_le_right _ _
  refine ⟨ε, j₀, C, κ, hε, hj₀, hC, lt_min (by norm_num) (by positivity), ?_⟩
  intro l p cs Γs S hc hj
  obtain ⟨g, hg, _⟩ := hprogression l p cs Γs S hc hj
  let E (n : ℕ) := shiftEnergy (cs n) (Γs n) (S n)
  let B (n : ℕ) := Real.rpow (shiftSigma (cs n) (Γs n) (S n)) (1 / 2 : ℝ)
  let D (n : ℕ) := C * B n
  let K (n : ℕ) := shiftMax p (cs n) (Γs n) (S n) + 2
  let P (n : ℕ) := shiftPrefixEnergy (cs n) (Γs n) (S n) (g n)
  let b (n : ℕ) := shiftBlock (g n)
  let a (n : ℕ) := shiftMiddleFirst (cs n) (Γs n) (S n) (g n)
  let e (n : ℕ) := shiftMiddleLast (cs n) (Γs n) (S n) (g n)
  let t (n : ℕ) := shiftLag (g n)
  have hE (n : ℕ) : 0 < E n := (comparison_pos hc n).1
  have hB (n : ℕ) : 0 < B n := Real.rpow_pos_of_pos (comparison_pos hc n).2.1 _
  have hD (n : ℕ) : 0 < D n := mul_pos hC (hB n)
  have hK (n : ℕ) : 1 ≤ K n := by dsimp [K]; omega
  have henergy := comparison_energy hc hC
  have hsmall (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in l, (K n + 1 : ℕ) * D n ≤ δ * E n := by
    filter_upwards [henergy.bound hδ] with n hn
    change ‖C * ((K n + 1 : ℕ) : ℝ) * B n‖ ≤ δ * ‖E n‖ at hn
    have hn₀ : 0 ≤ C * ((K n + 1 : ℕ) : ℝ) * B n :=
      mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (hB n).le
    rw [Real.norm_of_nonneg hn₀, Real.norm_of_nonneg (hE n).le] at hn
    simpa [D, mul_left_comm, mul_comm, mul_assoc] using hn
  have hlocal : ∀ᶠ n in l,
      (∀ k i : ℕ, i + k * b n ≤ (g n).N →
        P n (i + k * b n + 1) - P n i ≤ (k + 1 : ℕ) * D n) ∧
      (shiftMiddle (cs n) (Γs n) (S n) (g n)).Nonempty ∧
      (∀ i ∈ shiftMiddle (cs n) (Γs n) (S n) (g n), K n * b n ≤ i ∧ i + K n * b n ≤ (g n).N) ∧
      (∀ i, a n - b n ≤ i → E n / 4 ≤ P n i) ∧
      (∀ i, i ≤ e n + b n → E n / 4 ≤ P n ((g n).N + 1) - P n i) ∧
      (∀ i, i ≤ (g n).N → P n i ≤ ((t n i : ℝ) / (g n).T + 1) * D n) ∧
      |(∑ i ∈ shiftMiddle (cs n) (Γs n) (S n) (g n), shiftHeight (cs n) (Γs n) (S n) (g n) i ^ 2) -
        E n / 3| ≤ D n := by
    filter_upwards [hg, hsmall (1 / 24) (by norm_num)] with n hn hs
    obtain ⟨_, hpg, _, _, _, hblock, _, hdiscard, _, _⟩ := hn
    exact progression_middle hpg (hK n) (hD n) (hE n) hblock
      (by simpa [div_eq_mul_inv, mul_comm] using hs) hdiscard
  have hratio (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in l, ∀ i, a n - b n ≤ i → i ≤ (g n).N →
        ((K n : ℝ) * (g n).T) ≤ δ * (t n i : ℝ) := by
    filter_upwards [hg, hlocal, hsmall (δ / (4 * (δ + 1))) (by positivity)] with n hn hl hs
    obtain ⟨_, hpg, _⟩ := hn
    obtain ⟨_, _, _, hbefore, _, hpref, _⟩ := hl
    intro i hi hiN
    have hT : (0 : ℝ) < (g n).T := by exact_mod_cast hpg.1
    have hsmall' : ((K n : ℝ) + 1) * D n ≤ δ / (4 * (δ + 1)) * E n := by
      exact_mod_cast hs
    exact short_lag_bound (hD n) hT (by positivity) hδ
      (hbefore i hi) (hpref i hiN) hsmall'
  refine ⟨g, ?_, henergy, ?_, ?_⟩
  · filter_upwards [hg, hlocal, hratio p.η hc.2.1] with n hn hl hr
    obtain ⟨hret, hpg, _, _, _, hblock, hdn, hd, hcover, hcharts⟩ := hn
    obtain ⟨hblocks, hne, hshift, hbefore, hafter, hpref, _⟩ := hl
    have hκE : κ * E n ≤ E n / 4 := by
      simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hκ₁ (hE n).le
    refine ⟨hret, hpg, hblock, hdn, hd, hcover, hcharts, ?_, hne, hshift, ?_, ?_, ?_⟩
    · intro k _ i hi
      change P n (i + k * b n + 1) - P n i ≤ C * (k + 1 : ℕ) * B n
      simpa [D, mul_left_comm, mul_assoc, mul_comm] using hblocks k i hi
    · exact fun i hi hj => ⟨hκE.trans (hbefore i hi), hκE.trans (hafter i hj)⟩
    · intro i hi hiN
      have hh := lag_bound (hD n) (hbefore i hi) (hpref i hiN)
      have heq : E n / 4 / D n = (1 / (4 * C)) * E n / B n := by
        dsimp [D]
        field_simp
      have hκ' := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hκ₂ (hE n).le) (hB n).le
      change κ * E n / B n - 1 ≤ (t n i : ℝ) / (g n).T
      rw [heq] at hh
      linarith
    · intro i j hi hij hj hspan
      have ht := hr i hi (hij.trans hj)
      have hTd : b n * (g n).d = (g n).T := Nat.div_mul_cancel hpg.2.2.2.1
      have hlag : t n j ≤ t n i + K n * (g n).T := by
        change j - i ≤ K n * b n at hspan
        have hdiff := Nat.mul_le_mul_right (g n).d hspan
        rw [Nat.mul_assoc, hTd] at hdiff
        have hj' : j = i + (j - i) := by omega
        change (g n).t₀ + j * (g n).d ≤ (g n).t₀ + i * (g n).d + K n * (g n).T
        nth_rw 1 [hj']
        rw [Nat.add_mul]
        omega
      have hlag' : (t n j : ℝ) ≤ (t n i : ℝ) + (K n : ℝ) * (g n).T := by
        exact_mod_cast hlag
      change (t n j : ℝ) ≤ (1 + p.η) * (t n i : ℝ)
      nlinarith
  · apply IsLittleO.of_bound
    intro δ hδ
    filter_upwards [hlocal, hsmall δ hδ] with n hn hs
    have herr := hn.2.2.2.2.2.2
    have hk : (1 : ℝ) ≤ ((K n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K n + 1)
    have hDn : D n ≤ δ * E n := by
      exact (by simpa using mul_le_mul_of_nonneg_right hk (hD n).le : D n ≤ _).trans hs
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (hE n).le]
    exact herr.trans hDn
  · intro δ hδ
    filter_upwards [hg, hratio δ hδ] with n hn hr
    obtain ⟨_, hpg, _⟩ := hn
    intro i hi hiN
    have hT : (0 : ℝ) < (g n).T := by exact_mod_cast hpg.1
    have hK' : (0 : ℝ) < K n := by exact_mod_cast (by dsimp [K]; omega : 0 < K n)
    have ht := hr i hi hiN
    have htpos : (0 : ℝ) < t n i :=
      (mul_pos_iff_of_pos_left hδ).mp ((mul_pos hK' hT).trans_le ht)
    exact (div_le_iff₀ htpos).2 ht

theorem shift_count_limit : CMiddle.shift_count_limit_type := by
  intro l p c Γ S hc
  exact shift_count_limit_family l p (fun _ => c) (fun _ => Γ) S hc

theorem shift_middle : CMiddle.shift_middle_type := by
  obtain ⟨ε, j₀, C, κ, hε, hj₀, hC, hκ, hfamily⟩ := shift_middle_family
  refine ⟨ε, j₀, C, κ, hε, hj₀, hC, hκ, ?_⟩
  intro l p c Γ S hc hj
  exact hfamily l p (fun _ => c) (fun _ => Γ) S hc hj

end YeChenExp
