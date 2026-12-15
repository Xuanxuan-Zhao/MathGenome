import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSlots
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPairData
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDilate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology Classical ENNReal

namespace OrdinaryV89.CodingSlots

open CodingSlotsSpec CodingDrawsSpec
noncomputable section

/-- Averaging a distinguished slot against a permutation-invariant weight. -/
private theorem average_slots {A : Type*} [Fintype A] {n : ℕ} (k : Fin n)
    (g : (Fin n → A) → ℝ) (hg : ∀ a (e : Equiv.Perm (Fin n)), g (a ∘ e) = g a)
    (f : (Fin n → A) → Fin n → ℝ)
    (hf : ∀ a (e : Equiv.Perm (Fin n)) i, f (a ∘ e) i = f a (e i)) :
    (∑ a, g a * f a k) = ∑ a, g a * ((∑ i, f a i) / n) := by
  classical
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt))
  have he (i : Fin n) : (∑ a, g a * f a k) = ∑ a, g a * f a i := by
    let e := Equiv.swap i k
    refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl A)) _ _ fun a => ?_
    change g a * f a k = g (a ∘ e.symm) * f (a ∘ e.symm) i
    rw [hg, hf]
    simp [e]
  symm
  calc
    (∑ a, g a * ((∑ i, f a i) / n)) =
      (∑ i, ∑ a, g a * f a i) / n := by
        simp_rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        rw [Finset.sum_comm]
    _ = ∑ a, g a * f a k := by
      simp_rw [← he]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ hn

private theorem tupleMass_perm {A : Type*} (p : A → ℝ) {n : ℕ}
    (a : Fin n → A) (e : Equiv.Perm (Fin n)) :
    tupleMass p (a ∘ e) = tupleMass p a :=
  Fintype.prod_equiv e _ _ fun _ => rfl

private theorem multiset_perm {A : Type*} {n : ℕ} (a : Fin n → A)
    (e : Equiv.Perm (Fin n)) :
    Finset.univ.val.map (a ∘ e) = Finset.univ.val.map a := by
  rw [← Multiset.map_map]
  congr 1
  exact congrArg Finset.val (Finset.map_univ_equiv e)

theorem slotUniformity : slotUniformityStatement := by
  classical
  intro A _ p n k M f
  let g := fun a : Fin n → A => if Finset.univ.val.map a = M then tupleMass p a else 0
  have hg (a : Fin n → A) (e : Equiv.Perm (Fin n)) : g (a ∘ e) = g a := by
    simp only [g, multiset_perm, tupleMass_perm]
  simpa only [g, ite_mul, zero_mul] using
    average_slots k g hg (fun a i => f (a i)) (fun _ _ _ => rfl)

private theorem occupancy_moment {A B : Type*} [Fintype A] [DecidableEq B]
    (p : A → ℝ) (bin : A → B) (hp : (∑ a, p a) = 1) (b : B) (n : ℕ) :
    (∑ a : Fin n → A, tupleMass p a * (2 : ℝ) ^ binOccupancy bin a b) =
      (1 + ∑ a, if bin a = b then p a else 0) ^ n := by
  classical
  have hprod (a : Fin n → A) :
      (2 : ℝ) ^ binOccupancy bin a b = ∏ i, if bin (a i) = b then 2 else 1 := by
    simp [binOccupancy, Finset.prod_ite]
  simp_rw [hprod, tupleMass, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (v : A) => p v * (if bin v = b then 2 else 1))]
  have hterm : (∑ a, p a * (if bin a = b then (2 : ℝ) else 1)) =
      ∑ a, (p a + if bin a = b then p a else 0) := by
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp_all <;> ring
  simp only [hterm, Finset.sum_add_distrib, hp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem occupancyTail : occupancyTailStatement := by
  classical
  intro A B _ _ _ _ p bin hp hn hb n
  let J : ℝ := Fintype.card B
  have hJ : 0 < J := by dsimp [J]; exact_mod_cast Fintype.card_pos
  let bad := fun (a : Fin n → A) (b : B) => 2 * (n : ℝ) / J < (binOccupancy bin a b : ℝ)
  have hmass (a : Fin n → A) : 0 ≤ tupleMass p a :=
    Finset.prod_nonneg fun _ _ => hp _
  have hsingle (b : B) :
      (∑ a : Fin n → A, if bad a b then tupleMass p a else 0) ≤
        Real.exp (-(2 * Real.log 2 - 1) * n / J) := by
    let threshold := 2 * (n : ℝ) / J * Real.log 2
    calc
      _ ≤ ∑ a : Fin n → A,
          tupleMass p a * (2 : ℝ) ^ binOccupancy bin a b * Real.exp (-threshold) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases h : bad a b
        · rw [ite_eq_left h, mul_assoc]
          refine le_mul_of_one_le_right (hmass a) ?_
          change 2 * (n : ℝ) / J < _ at h
          have hlog := mul_le_mul_of_nonneg_right h.le (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
          rw [show (2 : ℝ) ^ binOccupancy bin a b =
            Real.exp ((binOccupancy bin a b : ℝ) * Real.log 2) by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
          rw [← Real.exp_add, ← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by dsimp [threshold]; linarith)
        · rw [ite_eq_right h]
          exact mul_nonneg (mul_nonneg (hmass a) (by positivity)) (Real.exp_nonneg _)
      _ = (1 + J⁻¹) ^ n * Real.exp (-threshold) := by
        rw [← Finset.sum_mul, occupancy_moment p bin hn b n, hb]
      _ ≤ Real.exp (J⁻¹ * n) * Real.exp (-threshold) := by
        rw [mul_comm J⁻¹ (n : ℝ), Real.exp_nat_mul]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp J⁻¹) _)
          (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        dsimp [threshold]
        ring
  calc
    _ ≤ ∑ a : Fin n → A, ∑ b : B, if bad a b then tupleMass p a else 0 := by
      apply Finset.sum_le_sum
      intro a _
      by_cases h : ∃ b : B, bad a b
      · rw [ite_eq_left h]
        obtain ⟨b, hb⟩ := h
        simpa [hb] using
          (Finset.single_le_sum (f := fun b : B => if bad a b then tupleMass p a else 0)
            (fun i _ => by split <;> simp [hmass]) (Finset.mem_univ b))
      · rw [ite_eq_right h]
        exact Finset.sum_nonneg fun b _ => by split <;> simp [hmass]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      simpa [J, nsmul_eq_mul] using (Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hsingle b)

/-- The remaining draw in the first difference has one possible matching bin. -/
private theorem average_matching_draw {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq B] [Nonempty B] (p : A → ℝ) (bin : A → B)
    (hb : ∀ b, (∑ a, if bin a = b then p a else 0) = (Fintype.card B : ℝ)⁻¹)
    (target : B → Prop) [DecidablePred target]
    (unique : ∀ b d, target b → target d → b = d) :
    (∑ a, p a * (if target (bin a) then (Fintype.card B : ℝ) else 0)) ≤ 1 := by
  classical
  by_cases h : ∃ b, target b
  · obtain ⟨b, h⟩ := h
    have he (a : A) : p a * (if target (bin a) then (Fintype.card B : ℝ) else 0) =
        (if bin a = b then p a else 0) * (Fintype.card B : ℝ) := by
      by_cases ha : bin a = b
      · simp [ha, h]
      · have hh : ¬ target (bin a) := fun hh => ha (unique _ _ hh h)
        simp [ha, hh]
    have hc : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := B))
    simp_rw [he, ← Finset.sum_mul, hb, inv_mul_cancel₀ hc]
    exact le_rfl
  · have hn (a : A) : ¬ target (bin a) := fun ha => h ⟨_, ha⟩
    simp [hn]

/-- A loss invariant under slot permutations can be estimated after the
distinguished slot has been averaged. -/
private theorem average_matching_slot {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq B] [Nonempty B] (p : A → ℝ) (bin : A → B)
    (hp : ∀ a, 0 ≤ p a) (hn : (∑ a, p a) = 1)
    (hb : ∀ b, (∑ a, if bin a = b then p a else 0) = (Fintype.card B : ℝ)⁻¹)
    {n : ℕ} (k : Fin n) (g : (Fin n → A) → ℝ) (M : ℝ)
    (hg : ∀ a, 0 ≤ g a ∧ g a ≤ M)
    (hs : ∀ a (e : Equiv.Perm (Fin n)), g (a ∘ e) = g a)
    (target : B → Prop) [DecidablePred target]
    (unique : ∀ b d, target b → target d → b = d) :
    let J : ℝ := Fintype.card B
    (∑ a, tupleMass p a * g a * (if target (bin (a k)) then J else 0)) ≤
      2 * (∑ a, tupleMass p a * g a) +
        J * M * (J * Real.exp (-(2 * Real.log 2 - 1) * n / J)) := by
  classical
  let J : ℝ := Fintype.card B
  have hJ : 0 < J := by dsimp [J]; exact_mod_cast Fintype.card_pos
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  let bad (a : Fin n → A) := ∃ b : B, 2 * (n : ℝ) / J < (binOccupancy bin a b : ℝ)
  let f (a : Fin n → A) (i : Fin n) : ℝ := if target (bin (a i)) then J else 0
  have hmass (a : Fin n → A) : 0 ≤ tupleMass p a :=
    Finset.prod_nonneg fun _ _ => hp _
  have hof (a : Fin n → A) : (∑ i, f a i) / n ≤ J := by
    apply (div_le_iff₀ hn₀).mpr
    rw [mul_comm J]
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_sum (g := fun _ : Fin n => J) fun i (_ : i ∈ Finset.univ) => by
        dsimp [f]
        split <;> linarith)
  have hgood (a : Fin n → A) (ha : ¬ bad a) : (∑ i, f a i) / n ≤ 2 := by
    by_cases he : ∃ b, target b
    · obtain ⟨b, hb⟩ := he
      have hh (i : Fin n) : f a i = if bin (a i) = b then J else 0 := by
        by_cases h : bin (a i) = b
        · simp [f, h, hb]
        · have hh : ¬ target (bin (a i)) := fun hh => h (unique _ _ hh hb)
          simp [f, h, hh]
      simp_rw [hh]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      change ((binOccupancy bin a b : ℝ) * J) / n ≤ 2
      have hc := le_of_not_gt (fun h => ha ⟨b, h⟩)
      exact (div_le_iff₀ hn₀).mpr ((le_div_iff₀ hJ).mp hc)
    · have hh (i : Fin n) : f a i = 0 := by
        exact ite_eq_right (fun h => he ⟨_, h⟩)
      simp [hh]
  change (∑ a, (tupleMass p a * g a) * f a k) ≤ _
  rw [average_slots k (fun a => tupleMass p a * g a)
    (fun a e => by rw [tupleMass_perm, hs]) f (fun _ _ _ => rfl)]
  calc
    _ ≤ ∑ a, (2 * (tupleMass p a * g a) + J * M * (if bad a then tupleMass p a else 0)) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : bad a
      · rw [ite_eq_left ha]
        have h₁ := mul_le_mul_of_nonneg_left (hof a) (mul_nonneg (hmass a) (hg a).1)
        have h₂ := mul_le_mul_of_nonneg_right (hg a).2
          (mul_nonneg hJ.le (hmass a))
        nlinarith [mul_nonneg (hmass a) (hg a).1]
      · rw [ite_eq_right ha, mul_zero, add_zero, mul_comm 2]
        exact mul_le_mul_of_nonneg_left (hgood a ha) (mul_nonneg (hmass a) (hg a).1)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hM : 0 ≤ M := by
        by_contra! h
        have ha (a : A) : p a = 0 := by
          have h' := hg (fun _ => a)
          linarith [h'.1, h'.2]
        simp [ha] at hn
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (occupancyTail p bin hp hn hb n) (mul_nonneg hJ.le hM)) _

/-- The two losses can be bounded separately at a fixed auxiliary sample. -/
private theorem two_draw_bound {A B Q : Type} [Fintype A] [Fintype B] [Fintype Q]
    [DecidableEq B] [Nonempty B] (p : A → ℝ) (bin : A → B)
    (hp : ∀ a, 0 ≤ p a) (hn : (∑ a, p a) = 1)
    (hb : ∀ b, (∑ a, if bin a = b then p a else 0) = (Fintype.card B : ℝ)⁻¹)
    {n : ℕ} (k : Fin n)
    (W : Q → ℝ) (hW : ∀ q, 0 ≤ W q) (hsum : (∑ q, W q) ≤ 1)
    (matched : Q → B → B → Prop) [∀ q b d, Decidable (matched q b d)]
    (hu₁ : ∀ q b d e, matched q b d → matched q b e → d = e)
    (hu₂ : ∀ q b d e, matched q d b → matched q e b → d = e)
    (F : (Fin n → A) → ℝ) (G : (Fin n → A) → A → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ a, 0 ≤ F a) (hG : ∀ a r, 0 ≤ G a r ∧ G a r ≤ M)
    (hperm : ∀ a (e : Equiv.Perm (Fin n)) r, G (a ∘ e) r = G a r) :
    let J : ℝ := Fintype.card B
    let L₁ := ∑ a, tupleMass p a * F a
    let L₂ := ∑ r, p r * ∑ a, tupleMass p a * G a r
    (∑ q, W q * ∑ r, ∑ a, tupleMass p a * p r *
      (if matched q (bin (a k)) (bin r) then J else 0) * (F a + G a r)) ≤
      L₁ + 2 * L₂ + J * M * (J * Real.exp (-(2 * Real.log 2 - 1) * n / J)) := by
  classical
  let J : ℝ := Fintype.card B
  let U (q : Q) (a : Fin n → A) (r : A) : ℝ :=
    if matched q (bin (a k)) (bin r) then J else 0
  let E := J * M * (J * Real.exp (-(2 * Real.log 2 - 1) * n / J))
  let L₁ := ∑ a, tupleMass p a * F a
  let L₂ := ∑ r, p r * ∑ a, tupleMass p a * G a r
  have hm (a : Fin n → A) : 0 ≤ tupleMass p a :=
    Finset.prod_nonneg fun _ _ => hp _
  have h₁ (q : Q) : (∑ r, ∑ a, tupleMass p a * p r * U q a r * F a) ≤ L₁ := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro a _
    have he (r : A) : tupleMass p a * p r * U q a r * F a =
        (tupleMass p a * F a) * (p r * U q a r) := by ring
    simp_rw [he, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (mul_nonneg (hm _) (hF _))
      (average_matching_draw p bin hb (matched q (bin (a k))) (hu₁ q _))
  have h₂ (q : Q) : (∑ r, ∑ a, tupleMass p a * p r * U q a r * G a r) ≤ 2 * L₂ + E := by
    calc
      _ ≤ ∑ r, p r * (2 * (∑ a, tupleMass p a * G a r) + E) := by
        apply Finset.sum_le_sum
        intro r _
        have he (a : Fin n → A) : tupleMass p a * p r * U q a r * G a r =
            p r * (tupleMass p a * G a r * U q a r) := by ring
        simp_rw [he, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (average_matching_slot p bin hp hn hb k (fun a => G a r) M (fun a => hG a r)
            (fun a e => hperm a e r) (fun b => matched q b (bin r)) (hu₂ q _)) (hp r)
      _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hn, one_mul]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        ring
  have hR : 0 ≤ L₁ + 2 * L₂ + E := by
    have hL₁ : 0 ≤ L₁ := Finset.sum_nonneg fun a _ => mul_nonneg (hm a) (hF a)
    have hL₂ : 0 ≤ L₂ := Finset.sum_nonneg fun r _ =>
      mul_nonneg (hp r) (Finset.sum_nonneg fun a _ => mul_nonneg (hm a) (hG a r).1)
    dsimp [E, J]
    positivity
  change (∑ q, W q * ∑ r, ∑ a, tupleMass p a * p r * U q a r * (F a + G a r)) ≤ _
  calc
    _ ≤ ∑ q, W q * (L₁ + (2 * L₂ + E)) := by
      apply Finset.sum_le_sum
      intro q _
      simp_rw [mul_add, Finset.sum_add_distrib]
      simpa only [mul_add] using mul_le_mul_of_nonneg_left (add_le_add (h₁ q) (h₂ q)) (hW q)
    _ = (∑ q, W q) * (L₁ + 2 * L₂ + E) := by rw [Finset.sum_mul, add_assoc]
    _ ≤ _ := mul_le_of_le_one_left hR hsum

private theorem slot_growth (C D : ℝ) (hD : 1 < D) (hCD : D + 20 < C) :
    ∀ᶠ H : ℕ in atTop,
      let L := logHeight H
      let y := L ^ (1 / 4 : ℝ)
      2 ≤ y ∧ 0 < (binCount H C : ℝ) ∧ (binCount H C : ℝ) ≤ y ∧
        (walkLength H C : ℝ) ≤ L ∧ y * (binCount H C : ℝ) ≤ (walkLength H C / 2 : ℕ) + 1 := by
  have hC : 1 < C := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : Tendsto logHeight atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto logLogHeight atTop atTop := Real.tendsto_log_atTop.comp ht
  have hty := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp ht
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp_tendsto ht
  have hsmall₁ := hsmall.bound (show 0 < Real.log 2 / (2 * C) by positivity)
  have hsmall₂ := hsmall.bound (show (0 : ℝ) < 1 / (400000 * C) by positivity)
  have h₁ : ∀ᶠ z : ℝ in 𝓝 1, 0 < z := Ioi_mem_nhds (by norm_num)
  have h₂ : ∀ᶠ z : ℝ in 𝓝 1, z < 2 := Iio_mem_nhds (by norm_num)
  have hratio := (OrdinaryV89.CodingBins.binCountLimit C D hD hCD).eventually (h₁.and h₂)
  filter_upwards [ht.eventually_ge_atTop 0, ht'.eventually_ge_atTop 1,
    hty.eventually_ge_atTop 2, hsmall₁, hsmall₂, hratio] with H hL hell hy hs₁ hs₂ hr
  dsimp only [Function.comp_apply] at hy hs₁ hs₂
  let L := logHeight H
  let y := L ^ (1 / 4 : ℝ)
  change 2 ≤ y at hy
  rw [Real.norm_of_nonneg (show 0 ≤ Real.log L from le_trans zero_le_one hell),
    Real.norm_of_nonneg (show 0 ≤ y by linarith)] at hs₁ hs₂
  have hscale : 0 < C * logLogHeight H / Real.log 2 := by positivity
  have hJ := (lt_div_iff₀ hscale).mp hr.1
  simp only [zero_mul] at hJ
  have hJy : (binCount H C : ℝ) ≤ y := by
    have h := (div_lt_iff₀ hscale).mp hr.2
    have hh : 2 * (C * logLogHeight H / Real.log 2) ≤ y := by
      dsimp [logLogHeight] at *
      have hs := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp
        (show Real.log L ≤ (Real.log 2 * y) / (2 * C) by
          simpa [div_mul_eq_mul_div] using hs₁)
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hlog2).mpr
      linarith
    exact h.le.trans hh
  have hy4 : y ^ (4 : ℕ) = L := by
    rw [show (4 : ℕ) = 4 by rfl, ← Real.rpow_natCast, ← Real.rpow_mul hL]
    norm_num [L]
  let ell := logLogHeight H
  let x := (1 / 100000 : ℝ) * L / (4 * C * ell)
  have hden : 0 < 4 * C * ell := by positivity
  have hx : 0 ≤ x := by positivity
  have hu : (walkLength H C : ℝ) ≤ L := by
    change ((4 * ⌊x⌋₊ : ℕ) : ℝ) ≤ L
    push_cast
    have hx' : 4 * x ≤ L := by
      -- The floor can only decrease the upper bound.
      rw [show 4 * x = (4 * ((1 / 100000 : ℝ) * L)) / (4 * C * ell) by
        dsimp [x]; ring]
      apply (div_le_iff₀ hden).mpr
      have hCe : 1 ≤ C * ell := one_le_mul_of_one_le_of_one_le hC.le hell
      nlinarith [mul_nonneg hL (sub_nonneg.mpr hCe)]
    linarith [Nat.floor_le hx]
  have hyx : y ^ 2 ≤ x := by
    apply (le_div_iff₀ hden).mpr
    have hs : 400000 * C * ell ≤ y := by
      have h := (le_div_iff₀ (show 0 < 400000 * C by positivity)).mp
        (show ell ≤ y / (400000 * C) by
          change Real.log L ≤ _
          simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hs₂)
      linarith
    have a := mul_le_mul_of_nonneg_left hs (show 0 ≤ y ^ 2 by positivity)
    have b : y ^ 3 ≤ y ^ 4 := by
      nlinarith [mul_nonneg (pow_nonneg (show 0 ≤ y by linarith) 3)
        (show 0 ≤ y - 1 by linarith)]
    nlinarith
  refine ⟨hy, hJ, hJy, hu, ?_⟩
  have hf := Nat.lt_floor_add_one x
  have hm : walkLength H C / 2 = 2 * ⌊x⌋₊ := by
    change (4 * ⌊x⌋₊) / 2 = _
    omega
  rw [hm]
  push_cast
  have a := mul_le_mul_of_nonneg_left hJy (show 0 ≤ y by linarith)
  nlinarith

theorem exceptionalDecay : exceptionalDecayStatement := by
  intro c C D hc hD hCD
  let y := fun H : ℕ => logHeight H ^ (1 / 4 : ℝ)
  have ht : Tendsto logHeight atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hty : Tendsto y atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp ht
  have hlim := tendsto_const_nhds (x := (2 : ℝ)) |>.mul
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 + 4 * D) c hc).comp hty)
  simp only [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun H => by dsimp [slotTail]; exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg (Real.log_natCast_nonneg H) _)))) (by positivity)
  filter_upwards [slot_growth C D hD hCD, ht.eventually_ge_atTop 1] with H h hL
  obtain ⟨hy, hJ, hJy, hm, hexp⟩ := h
  change 2 ≤ y H at hy
  change (binCount H C : ℝ) ≤ y H at hJy
  have hθ : (markProbability H D)⁻¹ = logHeight H ^ D := by
    rw [markProbability, Real.rpow_neg (zero_le_one.trans hL), inv_inv]
  have hy4 : (y H) ^ (4 : ℕ) = logHeight H := by
    change (logHeight H ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = logHeight H
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hL)]
    norm_num
  have hyD : logHeight H ^ D = y H ^ (4 * D) := by
    rw [Real.rpow_mul (show 0 ≤ y H by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hy4]
  have hM : (walkLength H C : ℝ) + (markProbability H D)⁻¹ ≤
      2 * y H ^ (4 * D) := by
    rw [hθ, hyD]
    have := Real.rpow_le_rpow_of_exponent_le hL hD.le
    rw [Real.rpow_one, hyD] at this
    linarith
  have he : Real.exp (-c * (walkLength H C / 2 + 1 : ℕ) / binCount H C) ≤
      Real.exp (-c * y H) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_div, neg_mul]
    apply neg_le_neg
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply (le_div_iff₀ hJ).mpr
    push_cast
    exact hexp
  change (binCount H C : ℝ) * ((walkLength H C : ℝ) + (markProbability H D)⁻¹) *
    slotTail c H C (walkLength H C / 2) ≤ 2 * (y H ^ (2 + 4 * D) * Real.exp (-c * y H))
  unfold slotTail
  calc
    _ ≤ y H * (2 * y H ^ (4 * D)) * (y H * Real.exp (-c * y H)) := by
      have hM₀ : 0 ≤ (walkLength H C : ℝ) + (markProbability H D)⁻¹ := by rw [hθ]; positivity
      gcongr
    _ = _ := by
      rw [Real.rpow_add (show 0 < y H by linarith), Real.rpow_ofNat]
      ring

theorem occupancyExponent_pos : 0 < 2 * Real.log 2 - 1 := by
  linarith [Real.log_two_gt_d9]

theorem slotTail_antitone {c : ℝ} (hc : 0 ≤ c) (H : ℕ) (C : ℝ) :
    Antitone (slotTail c H C) := by
  intro j k hjk
  unfold slotTail
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.succ_le_succ hjk) (neg_nonpos.mpr hc))
    (Nat.cast_nonneg _)

section Exchange

open CodingPairDataSpec
variable {H : ℕ} {C : ℝ}

/-- The mass of a single prime, first choosing its bin and then the label. -/
private def primeMass (p : PoolPrime H C) : ℝ :=
  1 / ((binCount H C : ℝ) * binSize (binExponent p).val)

private theorem primeMass_nonneg (p : PoolPrime H C) : 0 ≤ primeMass p := by
  unfold primeMass
  positivity

private theorem binSize_pos (p : PoolPrime H C) : 0 < binSize (binExponent p).val :=
  Finset.card_pos.mpr ⟨p.val, (CodingPairData.binExponent_correct p (binExponent p)).mpr rfl⟩

private theorem bin_fiber_sum (hb : ∀ i ∈ bins H C, (binPrimes i).Nonempty) (p : ↥(bins H C)) :
    (∑ a : PoolPrime H C, if binExponent a = p then primeMass a else 0) =
      (binCount H C : ℝ)⁻¹ := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  let E : {a : PoolPrime H C // binExponent a = p} ≃ ↥(binPrimes p.val) :=
    { toFun := fun a => ⟨a.val.val, (CodingPairData.binExponent_correct a.val p).mpr a.property⟩
      invFun := fun a =>
        let r : PoolPrime H C := ⟨a.val, Finset.mem_biUnion.mpr ⟨p.val, p.property, a.property⟩⟩
        ⟨r, (CodingPairData.binExponent_correct r p).mp a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (∑ a : {a : PoolPrime H C // binExponent a = p}, primeMass a.val) = _
  rw [Fintype.sum_equiv E _ (fun _ => 1 / ((binCount H C : ℝ) * binSize p.val))
    (fun a => by simp [primeMass, a.property])]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  change (binSize p.val : ℝ) * (1 / ((binCount H C : ℝ) * binSize p.val)) = _
  have hsize : binSize p.val ≠ 0 := (Finset.card_pos.mpr (hb p.val p.property)).ne'
  rw [one_div, mul_inv, ← mul_assoc, mul_comm (binSize p.val : ℝ), mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast hsize), mul_one]

private theorem pair_factor (hJ : 0 < binCount H C) (r q : PrimePair H C) :
    pairCoefficient r q ≤ primeMass r.1 * primeMass r.2 *
      (if pairBinIndex r = pairBinIndex q then (binCount H C : ℝ) else 0) := by
  classical
  by_cases h : pairBinIndex r = pairBinIndex q
  · rw [pairCoefficient, ite_eq_left h, ite_eq_left h]
    have hJ' : 0 < (binCount H C : ℝ) := by exact_mod_cast hJ
    have h₁ : 0 < (binSize (binExponent r.1).val : ℝ) := by exact_mod_cast binSize_pos r.1
    have h₂ : 0 < (binSize (binExponent r.2).val : ℝ) := by exact_mod_cast binSize_pos r.2
    calc
      _ ≤ 1 / ((binCount H C : ℝ) * (pairBinSize r : ℝ)) := by
        apply one_div_le_one_div_of_le
        · simp only [pairBinSize, Nat.cast_mul]
          positivity
        · gcongr
          exact le_max_right _ _
      _ = _ := by
        unfold primeMass pairBinSize
        push_cast
        field_simp
  · simp [pairCoefficient, h]

private theorem prime_valuation_pos (p : PoolPrime H C) (z : ProfiniteInt)
    (hz : z p.val ≠ 0) (h : ProfiniteInt.Divides p.val.val z) :
    1 ≤ valuationNat p.val z := by
  have hval : LocalUniformity.Compatible.residue p.val.val 1 (z p.val) = 0 := by
    -- Rewrite the prime as its first power while retaining the canonical modulus instance.
    obtain ⟨x, rfl⟩ := (CodingWeight.divides_iff ⟨p.val.val, p.val.property.pos⟩ z).mp h
    rw [← ProfiniteInt.residue_at_prime_power, map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr (by simp), zero_mul]
  have hv := (LocalUniformity.Compatible.Results.valuationResidue p.val.val (z p.val) 1).mpr hval
  rw [CodingDraws.valuationNatCorrect p.val z hz] at hv
  exact_mod_cast hv

private theorem primeMass_sum (hb : (bins H C).Nonempty)
    (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty) :
    (∑ p : PoolPrime H C, primeMass p) = 1 := by
  classical
  have hJ : (binCount H C : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hb).ne'
  calc
    _ = ∑ i : ↥(bins H C), ∑ p : PoolPrime H C,
        if binExponent p = i then primeMass p else 0 := by
      rw [Finset.sum_comm]
      simp
    _ = _ := by
      simp_rw [bin_fiber_sum hp]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_inv_cancel₀ hJ

private theorem binIndex_injective :
    Function.Injective (fun i : ↥(bins H C) => (((bins H C).orderIsoOfFin rfl).symm i).val + 1) :=
  fun _ _ h => ((bins H C).orderIsoOfFin rfl).symm.injective (Fin.ext (Nat.succ.inj h))

private def residuePairMass (z : ProfiniteInt) (q : PrimePair H C) : ℝ := by
  classical
  exact if q.1 ≠ q.2 ∧ PairDivides q z then
    1 / (totalValuationAtLeastOne H C z : ℝ) ^ 2 else 0

private theorem residuePairMass_nonneg (z : ProfiniteInt) (q : PrimePair H C) :
    0 ≤ residuePairMass z q := by
  classical
  unfold residuePairMass
  split <;> positivity

private theorem residuePairMass_sum (z : ProfiniteInt) (hz : ∀ p, z p ≠ 0) :
    (∑ q : PrimePair H C, residuePairMass z q) ≤ 1 := by
  classical
  let hits : Finset (PoolPrime H C) := Finset.univ.filter
    fun p => ProfiniteInt.Divides p.val.val z
  have hhits : hits.card ≤ totalValuationAtLeastOne H C z := by
    apply le_trans _ (le_max_right _ _)
    calc
      hits.card = ∑ p ∈ hits, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ hits, valuationNat p.val z := by
        exact Finset.sum_le_sum fun p hp =>
          prime_valuation_pos p z (hz p.val) (Finset.mem_filter.mp hp).2
      _ ≤ totalValuation H C z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
  let pairs : Finset (PrimePair H C) := Finset.univ.filter fun q => q.1 ≠ q.2 ∧ PairDivides q z
  have hsub : pairs ⊆ hits ×ˢ hits := by
    intro q hq
    have h := (Finset.mem_filter.mp hq).2.2
    haveI : NeZero (pairProduct q) := ⟨(pairProduct_pos q).ne'⟩
    change ProfiniteInt.residue (pairProduct q) z = 0 at h
    have h₁ := ProfiniteInt.residue_compatible q.1.val.val (pairProduct q)
      (dvd_mul_right _ _) z
    have h₂ := ProfiniteInt.residue_compatible q.2.val.val (pairProduct q)
      (dvd_mul_left _ _) z
    rw [h, map_zero] at h₁ h₂
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁.symm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂.symm⟩⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product] at hc
  have htotal : 0 < (totalValuationAtLeastOne H C z : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (totalValuation H C z)))
  unfold residuePairMass
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (pairs.card : ℝ) * (1 / (totalValuationAtLeastOne H C z : ℝ) ^ 2) ≤ 1
  rw [← div_eq_mul_one_div, div_le_one (by positivity)]
  have hc' : (pairs.card : ℝ) ≤ (hits.card : ℝ) * hits.card := by exact_mod_cast hc
  exact hc'.trans (by rw [pow_two]; gcongr <;> exact_mod_cast hhits)

open CodingModelSpec
variable {Ω : Type*} [MeasurableSpace Ω]

private def primeValue (p : PoolPrime H C) : ℕ := p.val.val

private def poolMultiplier {n : ℕ} (a : Fin n → PoolPrime H C) : ℕ :=
  ∏ i, primeValue (a i)

private theorem poolMultiplier_last {n : ℕ} (a : Fin (n + 1) → PoolPrime H C) :
    poolMultiplier a = poolMultiplier (Fin.init a) * primeValue (a (Fin.last n)) := by
  unfold poolMultiplier
  rw [Fin.prod_univ_castSucc]
  rfl

private theorem poolMultiplier_perm {n : ℕ} (a : Fin n → PoolPrime H C)
    (e : Equiv.Perm (Fin n)) : poolMultiplier (a ∘ e) = poolMultiplier a :=
  Fintype.prod_equiv e _ _ fun _ => rfl

private def exchangeSum (P : PrefixModel Ω) (x : Ω) (R : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ e ∈ admissiblePairExchanges H C b,
    exchangeWeight P e.1 e.2 x * (R b - R (b * pairProduct e.1))

private theorem exchangeSum_bound (P : PrefixModel Ω) (x : Ω)
    (hz : ∀ p, P.z x p ≠ 0) (hb : (bins H C).Nonempty)
    (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    (R : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hR : ∀ b, 0 ≤ R b ∧ R b ≤ M)
    (hm : ∀ b (r : PoolPrime H C), R (b * primeValue r) ≤ R b)
    (j : ℕ) :
    (∑ a : Fin (j + 1) → PoolPrime H C, ∑ r : PoolPrime H C,
      tupleMass primeMass a * primeMass r *
        (          ∑ q : PrimePair H C,
            if AdmissiblePairExchange (poolMultiplier (Fin.init a)) (a (Fin.last j), r) q then
              let b := poolMultiplier (Fin.init a)
              let e : PrimePair H C := (a (Fin.last j), r)
              (if PairDivides q (P.z x) ∧ P.u x * (pairProduct e : ℝ) ≤ (pairProduct q : ℝ)
                then (if pairBinIndex e = pairBinIndex q then (binCount H C : ℝ) else 0) /
                  (totalValuationAtLeastOne H C (P.z x) : ℝ) ^ 2 else 0) *
                (R b - R (b * pairProduct e))
            else 0)) ≤
      (∑ a : Fin (j + 1) → PoolPrime H C,
        tupleMass primeMass a * (R (poolMultiplier (Fin.init a)) - R (poolMultiplier a))) +
      2 * (∑ r : PoolPrime H C, primeMass r * ∑ a : Fin (j + 1) → PoolPrime H C,
        tupleMass primeMass a * (R (poolMultiplier a) - R (poolMultiplier a * primeValue r))) +
      (binCount H C : ℝ) * M * slotTail (2 * Real.log 2 - 1) H C j := by
  classical
  haveI : Nonempty ↥(bins H C) := ⟨⟨hb.choose, hb.choose_spec⟩⟩
  let idx (i : ↥(bins H C)) := (((bins H C).orderIsoOfFin rfl).symm i).val + 1
  let matched (q : PrimePair H C) (b d : ↥(bins H C)) :=
    idx b + idx d = pairBinIndex q
  have h₁ q b d e (hd : matched q b d) (he : matched q b e) : d = e :=
    binIndex_injective (Nat.add_left_cancel (hd.trans he.symm))
  have h₂ q b d e (hd : matched q d b) (he : matched q e b) : d = e :=
    binIndex_injective (Nat.add_right_cancel (hd.trans he.symm))
  let F (a : Fin (j + 1) → PoolPrime H C) :=
    R (poolMultiplier (Fin.init a)) - R (poolMultiplier a)
  let G (a : Fin (j + 1) → PoolPrime H C) (r : PoolPrime H C) :=
    R (poolMultiplier a) - R (poolMultiplier a * primeValue r)
  have hf a : 0 ≤ F a := by
    dsimp [F]
    rw [poolMultiplier_last a]
    exact sub_nonneg.mpr (hm _ _)
  have hg a r : 0 ≤ G a r ∧ G a r ≤ M :=
    ⟨sub_nonneg.mpr (hm _ _), (sub_le_self _ (hR _).1).trans (hR _).2⟩
  have he := two_draw_bound primeMass binExponent primeMass_nonneg
    (primeMass_sum hb hp) (by simpa only [Fintype.card_coe, binCount] using bin_fiber_sum hp)
    (Fin.last j) (residuePairMass (P.z x)) (residuePairMass_nonneg _)
    (residuePairMass_sum _ hz) matched h₁ h₂ F G hM hf hg
      (fun a e r => by simp [G, poolMultiplier_perm])
  simp only [Fintype.card_coe] at he
  refine le_trans ?_ he
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (PrimePair H C)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (PrimePair H C)))]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro q _
  have hh : 0 ≤ tupleMass primeMass a * primeMass r :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => primeMass_nonneg _) (primeMass_nonneg _)
  have hfg : 0 ≤ F a + G a r := add_nonneg (hf a) (hg a r).1
  have htel :
      R (poolMultiplier (Fin.init a)) -
        R (poolMultiplier (Fin.init a) * pairProduct (a (Fin.last j), r)) = F a + G a r := by
    simp only [F, G]
    rw [poolMultiplier_last a]
    change _ - R (_ * (primeValue _ * primeValue _)) = _
    rw [← mul_assoc]
    ring
  simp only [htel]
  let e : PrimePair H C := (a (Fin.last j), r)
  have hright : 0 ≤ residuePairMass (P.z x) q *
      (tupleMass primeMass a * primeMass r *
        (if pairBinIndex e = pairBinIndex q then (binCount H C : ℝ) else 0) *
        (F a + G a r)) :=
    mul_nonneg (residuePairMass_nonneg _ _) (mul_nonneg (mul_nonneg hh (by split <;> positivity)) hfg)
  change tupleMass primeMass a * primeMass r *
    (if AdmissiblePairExchange (poolMultiplier (Fin.init a)) e q then
      (if PairDivides q (P.z x) ∧ P.u x * (pairProduct e : ℝ) ≤ (pairProduct q : ℝ)
        then (if pairBinIndex e = pairBinIndex q then (binCount H C : ℝ) else 0) /
          (totalValuationAtLeastOne H C (P.z x) : ℝ) ^ 2 else 0) * (F a + G a r)
      else 0) ≤ residuePairMass (P.z x) q * (tupleMass primeMass a * primeMass r *
    (if pairBinIndex e = pairBinIndex q then (binCount H C : ℝ) else 0) * (F a + G a r))
  by_cases ha : AdmissiblePairExchange (poolMultiplier (Fin.init a)) e q
  · rw [ite_eq_left ha]
    by_cases hcut : PairDivides q (P.z x) ∧ P.u x * (pairProduct e : ℝ) ≤ (pairProduct q : ℝ)
    · have hdivq : q.1 ≠ q.2 ∧ PairDivides q (P.z x) := ⟨ha.2.1, hcut.1⟩
      simp only [ite_eq_left hcut, residuePairMass, ite_eq_left hdivq]
      by_cases hmatch : pairBinIndex e = pairBinIndex q
      · simp only [ite_eq_left hmatch]
        exact le_of_eq (by ring)
      · simp [hmatch]
    · rw [ite_eq_right hcut, zero_mul, mul_zero]
      exact hright
  · rw [ite_eq_right ha, mul_zero]
    exact hright


private theorem stepLaw_singleton (p : Nat.Primes) :
    stepLaw H C {p} = if hp : p ∈ pool H C then ENNReal.ofReal (primeMass ⟨p, hp⟩) else 0 := by
  classical
  unfold stepLaw
  rw [Measure.finsetSum_apply]
  by_cases hp : p ∈ pool H C
  · rw [dite_eq_left hp]
    let r : PoolPrime H C := ⟨p, hp⟩
    have hmem := (binExponent r).property
    rw [Finset.sum_eq_single_of_mem (binExponent r).val hmem]
    · rw [Measure.smul_apply, smul_eq_mul, primeLawInBin,
        Measure.uniformOfFinset_apply_singleton_of_mem
          ((CodingPairData.binExponent_correct r (binExponent r)).mpr rfl)]
      change (binCount H C : ℝ≥0∞)⁻¹ * (binSize (binExponent r).val : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (primeMass r)
      have hJ : 0 < binCount H C := Finset.card_pos.mpr ⟨_, hmem⟩
      simp only [primeMass, one_div, mul_inv]
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast hJ),
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast binSize_pos r)]
      simp
    · intro i hi hne
      have hi' : p ∉ binPrimes i := fun h =>
        hne (congrArg Subtype.val ((CodingPairData.binExponent_correct r ⟨i, hi⟩).mp h).symm)
      simp [primeLawInBin, Measure.uniformOfFinset_apply_singleton_of_notMem hi']
  · rw [dite_eq_right hp]
    exact Finset.sum_eq_zero fun i hi => by
      have hi' : p ∉ binPrimes i := fun h => hp (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)
      simp [primeLawInBin, Measure.uniformOfFinset_apply_singleton_of_notMem hi']

private theorem stepsLaw_atoms (hb : (bins H C).Nonempty)
    (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty) (n : ℕ) :
    stepsLaw H C n =
      ∑ a : Fin n → PoolPrime H C, ENNReal.ofReal (tupleMass primeMass a) •
        Measure.dirac (fun i => (a i).val) := by
  classical
  haveI := CodingDraws.stepLawProbability H C hb hp
  apply Measure.ext_of_singleton
  intro a
  rw [stepsLaw, Measure.pi_singleton, Measure.finsetSum_apply]
  by_cases ha : ∀ i, a i ∈ pool H C
  · let q (i : Fin n) : PoolPrime H C := ⟨a i, ha i⟩
    rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
    · have hq : (fun i => (q i).val) = a := rfl
      simp only [stepLaw_singleton, dite_eq_left (ha _), Measure.smul_apply, smul_eq_mul, hq,
        Measure.dirac_apply_of_mem (Set.mem_singleton a), mul_one, tupleMass,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => primeMass_nonneg _)]
      rfl
    · intro b _ hne
      have hh : (fun i => (b i).val) ≠ a := fun h => hne (funext fun i =>
        Subtype.ext (congrFun h i))
      simp [Measure.dirac_apply, measurableSet_singleton, hh]
  · push_neg at ha
    obtain ⟨i, hi⟩ := ha
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [stepLaw_singleton, hi])]
    symm
    apply Finset.sum_eq_zero
    intro b _
    have hh : (fun i => (b i).val) ≠ a := fun h => hi (congrFun h i ▸ (b i).property)
    simp [Measure.dirac_apply, measurableSet_singleton, hh]

private theorem multiplierLaw_atoms (hb : (bins H C).Nonempty)
    (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty) (n : ℕ) :
    multiplierLaw H C n = ∑ a : Fin n → PoolPrime H C,
      ENNReal.ofReal (tupleMass primeMass a) • Measure.dirac (poolMultiplier a) := by
  classical
  have hm : Measurable (multiplier (j := n)) := measurable_of_countable _
  rw [multiplierLaw, stepsLaw_atoms hb hp, ← MeasureTheory.Measure.mapₗ_apply_of_measurable hm,
    map_sum]
  simp [MeasureTheory.Measure.mapₗ_apply_of_measurable hm, Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm,
    poolMultiplier, primeValue, multiplier]

open CodingRiskSpec
variable {D : ℝ}

/-- Sample coordinates other than the prime labels. -/
private abbrev BaseSample (Ω : Type*) (H : ℕ) (C : ℝ) := Ω × (ℕ × Marks H C) × ℝ

private def insertMultiplier (b : ℕ) (s : BaseSample Ω H C) :
    Ω × ((ℕ × ℕ × Marks H C) × ℝ) := (s.1, (b, s.2.1), s.2.2)

private theorem measurable_insertMultiplier (b : ℕ) :
    Measurable (insertMultiplier (Ω := Ω) (H := H) (C := C) b) :=
  measurable_fst.prodMk ((measurable_const.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

private theorem sampleLaw_atoms {P : PrefixModel Ω} {primes : Finset Nat.Primes}
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (hb : (bins H C).Nonempty) (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    [IsFiniteMeasure (auxiliaryLaw H)] [IsFiniteMeasure (marksLaw H C D)]
    [IsFiniteMeasure offsetLaw] (n : ℕ) :
    let ν := (weightedPrefix P π wIn).prod (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw)
    weightedSampleLaw P π wIn H C D n =
      ∑ a : Fin n → PoolPrime H C, ENNReal.ofReal (tupleMass primeMass a) •
        ν.map (insertMultiplier (poolMultiplier a)) := by
  classical
  dsimp only [weightedSampleLaw, jointLaw]
  rw [multiplierLaw_atoms hb hp, ← Measure.sum_fintype, Measure.prod_sum_left,
    Measure.prod_sum_left, Measure.prod_sum_right, Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro a _
  rw [Measure.prod_smul_left, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.dirac_prod]
  rw [← Measure.map_id (μ := offsetLaw)]
  rw [Measure.map_prod_map _ _ measurable_prodMk_left measurable_id]
  rw [← Measure.map_id (μ := weightedPrefix P π wIn)]
  rw [Measure.map_prod_map _ _ measurable_id (measurable_prodMk_left.prodMap measurable_id)]
  simp only [Measure.map_id]
  rfl

private theorem integral_sampleLaw_atoms {P : PrefixModel Ω} {primes : Finset Nat.Primes}
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (hb : (bins H C).Nonempty) (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    [IsFiniteMeasure (auxiliaryLaw H)] [IsFiniteMeasure (marksLaw H C D)]
    [IsFiniteMeasure offsetLaw] (n : ℕ)
    (f : (Ω × ((ℕ × ℕ × Marks H C) × ℝ)) → ℝ)
    (hf : ∀ b, AEStronglyMeasurable f
      (((weightedPrefix P π wIn).prod (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw)).map
        (insertMultiplier b)))
    (hi : ∀ b, Integrable (f ∘ insertMultiplier b)
      ((weightedPrefix P π wIn).prod (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw))) :
    let ν := (weightedPrefix P π wIn).prod (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw)
    ∫ a, f a ∂weightedSampleLaw P π wIn H C D n =
      ∑ a : Fin n → PoolPrime H C, tupleMass primeMass a *
        ∫ s, f (insertMultiplier (poolMultiplier a) s) ∂ν := by
  classical
  dsimp only
  rw [sampleLaw_atoms π wIn hb hp n]
  rw [integral_finsetSum_measure (fun a _ =>
    ((integrable_map_measure (hf (poolMultiplier a))
      (measurable_insertMultiplier (poolMultiplier a)).aemeasurable).mpr (hi _)).smul_measure
        ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro a _
  have hm : 0 ≤ tupleMass primeMass a := Finset.prod_nonneg fun _ _ => primeMass_nonneg _
  rw [integral_smul_measure, integral_map (measurable_insertMultiplier _).aemeasurable (hf _),
    ENNReal.toReal_ofReal hm, smul_eq_mul]


open CodingObservableSpec CodingVersionsSpec
open private CodingPairData.prefix_map_residue from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPairData
open private CodingVersions.measurable_from_finset from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
open private CodingVersions.measurable_from_pieces from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

open private CodingBounds.integrable_bounded from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds

private theorem weightedPrefix_le_one {P : PrefixModel Ω} {primes : Finset Nat.Primes}
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes) :
    weightedPrefix P π wIn Set.univ ≤ 1 := by
  have h := CodingBounds.integral_weight π wIn
  have hi : Integrable (CodingWeightSpec.weight π wIn) ProfiniteInt.haar := by
    -- Each summand is bounded by its divisor times its mass.
    apply CodingBounds.integrable_bounded _ (CodingWeight.measurable_weight π wIn)
      (∑ a ∈ π.mass.support, ((a : ℕ) : ℝ) * π.mass a)
      (CodingBounds.nonnegative π wIn)
    intro z
    change CodingWeightSpec.weight π wIn z ≤ _
    unfold CodingWeightSpec.weight
    apply Finset.sum_le_sum
    intro a _
    split
    · exact mul_le_of_le_one_right
        (mul_nonneg (Nat.cast_nonneg _) (π.nonneg _)) (wIn.bounds _).2
    · exact mul_nonneg (Nat.cast_nonneg _) (π.nonneg _)
  rw [CodingPairData.weightedPrefix_mass, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (CodingBounds.nonnegative π wIn)), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (h.1.trans_le h.2)

private def baseRisk {P : PrefixModel Ω} (O : Observable P)
    (s : BaseSample Ω H C) (t : ℝ) (b : ℕ) : ℝ :=
  if hb : 0 < b then
    if hd : 0 < s.2.1.1 then
      dilatedRisk O H C ⟨b, hb⟩ ⟨s.2.1.1, hd⟩ s.2.1.2 s.1 s.2.2 t
    else 0
  else 0

set_option maxHeartbeats 1000000 in
private theorem baseRisk_aemeasurable {P : PrefixModel Ω}
    {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (O : Observable P)
    (hpool : PoolReadable H C) (t : ℝ) (b : ℕ) :
    let ν := (weightedPrefix P π wIn).prod (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw)
    AEMeasurable (fun s : BaseSample Ω H C => baseRisk O s t b) ν := by
  classical
  dsimp only
  let μ := weightedPrefix P π wIn
  let ν := μ.prod (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw)
  have hac : μ ≪ P.toPrefixData.reference :=
    (withDensity_absolutelyContinuous _ _).trans
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)
  have hfin A : Measurable[initial P H] (finiteRisk O H 0 A) := stronglyMeasurable_condExp.measurable
  choose g hg he using fun A => CodingModel.borel_version P.toPrefixData
    (CodingModel.information_le_completed P.toPrefixData (H : ℝ))
    (show P.toPrefixData.Readable (initial P H) (finiteRisk O H 0 A) from
      (hfin A).eventuallyMeasurable)
  have hae : ∀ᵐ y ∂P.toPrefixData.reference, ∀ A, finiteRisk O H 0 A y = g A y :=
    ae_all_iff.mpr he
  have had : ∀ a : ℕ+, ∀ᵐ x ∂μ, ∀ A, finiteRisk O H 0 A (P.D a x) = g A (P.D a x) :=
    fun a => hac.ae_le ((CodingObservable.dilation_nonsingular P a).ae hae)
  have hall : ∀ᵐ s ∂ν, ∀ (a : ℕ+) A, finiteRisk O H 0 A (P.D a s.1) = g A (P.D a s.1) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr had)
  let X := Ω × Marks H C × ℝ × ℝ
  have hsel : Measurable (fun x : X => revealedIndices P H C x.2.1 x.1 x.2.2.1 x.2.2.2) := by
    apply measurable_finset_iff.mpr
    intro i
    have ht : Measurable (fun x : X => x.2.2.2) := measurable_snd.comp (measurable_snd.comp measurable_snd)
    have hscore : Measurable (fun x : X => positionScore P H C x.2.1 x.1 i) := by
      let f : Marks H C × ProfiniteInt → ℝ := fun x => CodingDraws.score H C x.1 x.2
      let k : X → Marks H C × ProfiniteInt := fun x =>
        (x.2.1, P.z x.1 + (i : ProfiniteInt))
      change Measurable (f ∘ k)
      have hf : Measurable f := CodingDraws.measurable_score H C
      have hk : Measurable k := by
        have h₁ : Measurable (fun x : X => x.2.1) := measurable_fst.comp measurable_snd
        have h₂ : Measurable (fun x : X => P.z x.1 + (i : ProfiniteInt)) :=
          (P.measurable_z.comp measurable_fst).add_const _
        exact h₁.prodMk h₂
      exact hf.comp hk
    have hu : Measurable (fun x : X => (H : ℝ) * P.u x.1) :=
      (P.measurable_u.comp measurable_fst).const_mul _
    have hx : Measurable (fun x : X => x.2.2.1) := measurable_fst.comp (measurable_snd.comp measurable_snd)
    have heq : (fun x : X => i ∈ revealedIndices P H C x.2.1 x.1 x.2.2.1 x.2.2.2) =
        (fun x : X => (-((H : ℝ) * P.u x.1) * x.2.2.1 ≤ (i : ℝ) ∧
          (i : ℝ) < (H : ℝ) * P.u x.1 * (1 - x.2.2.1)) ∧
          x.2.2.2 ≤ positionScore P H C x.2.1 x.1 i) := by
      funext x
      exact propext (Finset.mem_filter.trans
        (and_congr (CodingRisk.mem_window P H x.1 x.2.2.1 i) Iff.rfl))
    rw [heq]
    have hi : Measurable (fun _ : X => (i : ℝ)) := measurable_const
    have hOne : Measurable (fun _ : X => (1 : ℝ)) := measurable_const
    exact (((hu.neg.mul hx).le' hi).and (hi.lt (hu.mul (hOne.sub hx)))).and (ht.le' hscore)
  let F (x : X) := g (revealedIndices P H C x.2.1 x.1 x.2.2.1 x.2.2.2) x.1
  have hF : Measurable F :=
    CodingVersions.measurable_from_finset _ hsel _ (fun A => (hg A).comp measurable_fst)
  let I := volume.restrict (Set.Ioc (0 : ℝ) (max t 0))
  let f (s : BaseSample Ω H C) :=
    if hb : 0 < b then
      if hd : 0 < s.2.1.1 then
        ∫ r, F (P.D (⟨b, hb⟩ * ⟨s.2.1.1, hd⟩) s.1, s.2.1.2, s.2.2, r) ∂I
      else 0
    else 0
  refine ⟨f, ?_, ?_⟩
  · unfold f
    split_ifs with hb
    · apply CodingVersions.measurable_from_pieces (ι := ℕ) _
          (fun d s => if hd : 0 < d then
            ∫ r, F (P.D (⟨b, hb⟩ * ⟨d, hd⟩) s.1, s.2.1.2, s.2.2, r) ∂I else 0)
          (fun d => {s | s.2.1.1 = d})
      · intro d
        split_ifs with hd
        · have hd' : Measurable (fun x : BaseSample Ω H C × ℝ =>
              P.D (⟨b, hb⟩ * ⟨d, hd⟩) x.1.1) :=
            (P.measurable_D _).comp (measurable_fst.comp measurable_fst)
          have hw' : Measurable (fun x : BaseSample Ω H C × ℝ => x.1.2.1.2) :=
            measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
          have hξ' : Measurable (fun x : BaseSample Ω H C × ℝ => x.1.2.2) :=
            measurable_snd.comp (measurable_snd.comp measurable_fst)
          exact (hF.comp (hd'.prodMk (hw'.prodMk (hξ'.prodMk measurable_snd)))).stronglyMeasurable.integral_prod_right'.measurable
        · exact measurable_const
      · intro d
        exact measurable_snd.fst.fst (measurableSet_singleton d)
      · exact fun s => ⟨s.2.1.1, rfl⟩
      · intro d s hs
        subst d
        rfl
    · exact measurable_const
  · filter_upwards [hall] with s hs
    unfold baseRisk f
    split_ifs with hb hd
    · unfold dilatedRisk integratedRisk
      rw [intervalIntegral.integral_of_le (le_max_right t 0)]
      apply integral_congr_ae
      exact ae_of_all _ fun r => hs _ _
    · rfl
    · rfl

private theorem baseRisk_properties {P : PrefixModel Ω}
    {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (O : Observable P)
    (hH : 0 < H) (hpool : PoolReadable H C) (hmark : markProbability H D ∈ Set.Icc 0 1)
    (t : ℝ) (ht : 0 ≤ t) :
    let ν := (weightedPrefix P π wIn).prod (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw)
    ∀ᵐ s ∂ν, (∀ p, P.z s.1 p ≠ 0) ∧
      (∀ b, 0 ≤ baseRisk O s t b ∧ baseRisk O s t b ≤ t) ∧
      ∀ b (r : PoolPrime H C), baseRisk O s t (b * primeValue r) ≤ baseRisk O s t b := by
  let μ := weightedPrefix P π wIn
  let ν := μ.prod (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw)
  have hac₁ : μ ≪ P.M unitCutoff := withDensity_absolutelyContinuous _ _
  have hac := hac₁.trans (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)
  have hz₀ : ∀ᵐ x ∂P.M unitCutoff, ∀ p, P.z x p ≠ 0 := by
    refine ae_of_ae_map (p := fun z : ProfiniteInt => ∀ p, z p ≠ 0) P.measurable_z.aemeasurable ?_
    rw [CodingPairData.prefix_map_residue]
    exact (CodingDraws.translatedCoordinatesNonzero).mono fun z h p => by simpa using h 0 p
  have hz := (Measure.quasiMeasurePreserving_fst (μ := μ)
    (ν := (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw))).ae (hac₁.ae_le hz₀)
  have hgood : ∀ᵐ y ∂P.toPrefixData.reference, ∀ (w : Marks H C) ξ,
      (∀ s, risk O H C w y ξ s ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone (risk O H C w y ξ) :=
    (CodingVersions.riskComparisons O H).mono fun y hy w ξ =>
      ⟨fun _ => (hy 0).1 _, ((hy 0).2.2.2.2 C w w ξ).1⟩
  have hgoodD : ∀ᵐ x ∂μ, ∀ (a : ℕ+) (w : Marks H C) ξ,
      (∀ s, risk O H C w (P.D a x) ξ s ∈ Set.Icc (0 : ℝ) 1) ∧
      Monotone (risk O H C w (P.D a x) ξ) :=
    ae_all_iff.mpr fun a => hac.ae_le ((CodingObservable.dilation_nonsingular P a).ae hgood)
  have hcomp := CodingDilate.dilationComparisons O H hH
  have hcompD := ae_all_iff.mpr (fun a : ℕ+ =>
    hac.ae_le ((CodingObservable.dilation_nonsingular P a).ae hcomp))
  have hfst : QuasiMeasurePreserving (fun s : BaseSample Ω H C => s.1) ν μ :=
    Measure.quasiMeasurePreserving_fst
  have hs₁ := hfst.ae hgoodD
  have hs₂ := hfst.ae hcompD
  have hi : ∀ᵐ ξ ∂offsetLaw, ξ ∈ Set.Ico (0 : ℝ) 1 := CodingRisk.offsetLaw_ae_mem
  have hw₀ : ∀ᵐ w ∂singleMarkLaw H D, w ∈ Set.Icc (0 : ℝ) 1 := by
    unfold singleMarkLaw uniformUnit
    exact ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp [ae_dirac_eq]) _,
      Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => ⟨h.1.le, h.2.le⟩) _⟩
  haveI : IsProbabilityMeasure (singleMarkLaw H D) := CodingDraws.singleMarkLawProbability H D hmark
  have hw : ∀ᵐ w ∂marksLaw H C D, ∀ p, w p ∈ Set.Icc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun p => (measurePreserving_eval (μ := fun _ : PoolPrime H C => singleMarkLaw H D) p).quasiMeasurePreserving.ae hw₀
  let v := (auxiliaryLaw H).prod (marksLaw H C D)
  have hright : QuasiMeasurePreserving (fun s : BaseSample Ω H C => s.2) ν (v.prod offsetLaw) :=
    Measure.quasiMeasurePreserving_snd
  have haux : QuasiMeasurePreserving Prod.fst (v.prod offsetLaw) v :=
    Measure.quasiMeasurePreserving_fst
  have hmarks : QuasiMeasurePreserving Prod.snd v (marksLaw H C D) :=
    Measure.quasiMeasurePreserving_snd
  have hoff : QuasiMeasurePreserving Prod.snd (v.prod offsetLaw) offsetLaw :=
    Measure.quasiMeasurePreserving_snd
  have hs₃ := (hmarks.comp (haux.comp hright)).ae hw
  have hs₄ := (hoff.comp hright).ae hi
  change ∀ᵐ s ∂ν, _
  filter_upwards [hz, hs₁, hs₂, hs₃, hs₄] with s hzs hgs hcs hws hξ
  have hbounds (a : ℕ+) (v : ℝ) (hv : 0 ≤ v) :
      0 ≤ integratedRisk O H C s.2.1.2 (P.D a s.1) s.2.2 v ∧
        integratedRisk O H C s.2.1.2 (P.D a s.1) s.2.2 v ≤ v := by
    unfold integratedRisk
    rw [max_eq_left hv]
    obtain ⟨h, hmono⟩ := hgs a s.2.1.2 s.2.2
    refine ⟨intervalIntegral.integral_nonneg hv (fun r _ => (h r).1), ?_⟩
    calc
      _ ≤ ∫ _ : ℝ in (0 : ℝ)..v, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hv hmono.intervalIntegrable
          intervalIntegrable_const (fun r _ => (h r).2)
      _ = v := by simp
  have hm (a : ℕ+) (v v' : ℝ) (hv : v ≤ v') :
      integratedRisk O H C s.2.1.2 (P.D a s.1) s.2.2 v ≤
      integratedRisk O H C s.2.1.2 (P.D a s.1) s.2.2 v' := by
    obtain ⟨h, hmono⟩ := hgs a s.2.1.2 s.2.2
    unfold integratedRisk
    exact intervalIntegral.integral_mono_interval (le_refl _) (le_max_right _ _)
      (max_le_max_right _ hv) (ae_of_all _ fun r => (h r).1) hmono.intervalIntegrable
  refine ⟨hzs, ?_, ?_⟩
  · intro b
    unfold baseRisk
    split_ifs
    · exact hbounds _ _ ht
    · exact ⟨le_rfl, ht⟩
    · exact ⟨le_rfl, ht⟩
  · intro b r
    have hr : 0 < primeValue r := r.val.property.pos
    by_cases hb : 0 < b
    · have hbr := Nat.mul_pos hb hr
      unfold baseRisk
      rw [dite_eq_left hb, dite_eq_left hbr]
      split_ifs with hd
      · let a : ℕ+ := ⟨b, hb⟩ * ⟨s.2.1.1, hd⟩
        let p : ℕ+ := ⟨primeValue r, hr⟩
        have hdil := (hcs a C hpool r s.2.1.2 hws s.2.2 hξ).2 t
        have he : P.D p (P.D a s.1) =
            P.D (⟨b * primeValue r, hbr⟩ * ⟨s.2.1.1, hd⟩) s.1 := by
          rw [← Function.comp_apply (f := P.D p), P.dilate_mul]
          apply congrArg (fun b : ℕ+ => P.D b s.1)
          apply Subtype.ext
          change primeValue r * (b * s.2.1.1) = (b * primeValue r) * s.2.1.1
          ac_rfl
        change integratedRisk O H C s.2.1.2 (P.D _ s.1) s.2.2 t ≤
          integratedRisk O H C s.2.1.2 (P.D a s.1) s.2.2 t
        rw [← he]
        exact hdil.trans (hm a _ _ (sub_le_self _ (hws r).1))
      · rfl
    · have h0 : b = 0 := by omega
      simp [h0, baseRisk]

private theorem weightedSum_snoc (j : ℕ) (f : (Fin (j + 1) → PoolPrime H C) → ℝ) :
    (∑ a : Fin (j + 1) → PoolPrime H C, tupleMass primeMass a * f a) =
      ∑ r : PoolPrime H C, primeMass r *
        ∑ a : Fin j → PoolPrime H C, tupleMass primeMass a * f (Fin.snoc a r) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (f := fun x : PoolPrime H C × (Fin j → PoolPrime H C) =>
    primeMass x.1 * (tupleMass primeMass x.2 * f (Fin.snoc x.2 x.1)))]
  apply Fintype.sum_equiv (Fin.snocEquiv (fun _ => PoolPrime H C)).symm
  intro a
  rw [tupleMass, Fin.prod_univ_castSucc]
  change _ * f a = primeMass (a (Fin.last j)) * (tupleMass primeMass (Fin.init a) * _)
  change _ * f a = _ * (tupleMass primeMass (Fin.init a) * f (Fin.snoc (Fin.init a) (a (Fin.last j))))
  rw [Fin.snoc_init_self]
  simp only [tupleMass, Fin.init]
  ring

private theorem exchangeSum_le_reweighted (P : PrefixModel Ω) (x : Ω)
    (hJ : 0 < binCount H C) (R : ℕ → ℝ)
    (hm : ∀ b (r : PoolPrime H C), R (b * primeValue r) ≤ R b) (b : ℕ) :
    exchangeSum (H := H) (C := C) P x R b ≤
      ∑ r : PrimePair H C, (primeMass r.1 * primeMass r.2) *
        ∑ q : PrimePair H C, if AdmissiblePairExchange b r q then
          (if PairDivides q (P.z x) ∧ P.u x * (pairProduct r : ℝ) ≤ (pairProduct q : ℝ)
            then (if pairBinIndex r = pairBinIndex q then (binCount H C : ℝ) else 0) /
              (totalValuationAtLeastOne H C (P.z x) : ℝ) ^ 2 else 0) *
              (R b - R (b * pairProduct r))
        else 0 := by
  classical
  unfold exchangeSum admissiblePairExchanges
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  by_cases he : AdmissiblePairExchange b r q
  · rw [ite_eq_left he, ite_eq_left he, exchangeWeight]
    have hdiff : 0 ≤ R b - R (b * pairProduct r) := by
      apply sub_nonneg.mpr
      change R (b * (primeValue r.1 * primeValue r.2)) ≤ R b
      rw [← mul_assoc]
      exact (hm _ _).trans (hm _ _)
    simp only [Prod.fst, Prod.snd]
    let cut := PairDivides q (P.z x) ∧ P.u x * (pairProduct r : ℝ) ≤ (pairProduct q : ℝ)
    by_cases hc : cut
    · rw [ite_eq_left hc, ite_eq_left hc]
      have h := div_le_div_of_nonneg_right (pair_factor hJ r q)
        (sq_nonneg (totalValuationAtLeastOne H C (P.z x) : ℝ))
      refine (mul_le_mul_of_nonneg_right h hdiff).trans_eq ?_
      ring
    · rw [ite_eq_right hc, ite_eq_right hc]
      simp
  · simp [he]

private theorem exchangeSum_pointwise (P : PrefixModel Ω) (x : Ω)
    (hz : ∀ p, P.z x p ≠ 0) (hb : (bins H C).Nonempty)
    (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    (R : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hR : ∀ b, 0 ≤ R b ∧ R b ≤ M)
    (hm : ∀ b (r : PoolPrime H C), R (b * primeValue r) ≤ R b)
    (j : ℕ) :
    let L (n : ℕ) := ∑ a : Fin n → PoolPrime H C, tupleMass primeMass a * R (poolMultiplier a)
    (∑ a : Fin j → PoolPrime H C, tupleMass primeMass a * exchangeSum (H := H) (C := C) P x R
      (poolMultiplier a)) ≤
        (L j - L (j + 1)) + 2 * (L (j + 1) - L (j + 2)) +
          (binCount H C : ℝ) * M * slotTail (2 * Real.log 2 - 1) H C j := by
  classical
  have hJ : 0 < binCount H C := Finset.card_pos.mpr hb
  have h₁ := exchangeSum_bound P x hz hb hp R M hM hR hm j
  conv at h₁ =>
    lhs
    tactic => simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [weightedSum_snoc j]
    simp only [Fin.init_snoc, Fin.snoc_last]
  let L (n : ℕ) := ∑ a : Fin n → PoolPrime H C, tupleMass primeMass a * R (poolMultiplier a)
  have hF : (∑ r, primeMass r * ∑ a : Fin j → PoolPrime H C, tupleMass primeMass a *
      (R (poolMultiplier a) - R (poolMultiplier (Fin.snoc a r)))) = L j - L (j + 1) := by
    dsimp [L]
    rw [weightedSum_snoc j (fun a => R (poolMultiplier a))]
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_mul]
    change (∑ r : PoolPrime H C, primeMass r) * _ = _
    rw [primeMass_sum hb hp, one_mul]
  conv at h₁ =>
    rhs
    rw [weightedSum_snoc j (fun a => R (poolMultiplier (Fin.init a)) - R (poolMultiplier a))]
    simp only [Fin.init_snoc]
    rw [hF]
  have hG : (∑ r : PoolPrime H C, primeMass r * ∑ a : Fin (j + 1) → PoolPrime H C, tupleMass primeMass a *
      (R (poolMultiplier a) - R (poolMultiplier a * primeValue r))) = L (j + 1) - L (j + 2) := by
    dsimp [L]
    rw [weightedSum_snoc (j + 1) (fun a => R (poolMultiplier a))]
    have hs (r : PoolPrime H C) (a : Fin (j + 1) → PoolPrime H C) :
        poolMultiplier (Fin.snoc a r) = poolMultiplier a * primeValue r := by
      simp only [poolMultiplier_last, Fin.init_snoc, Fin.snoc_last]
    simp_rw [hs, mul_sub, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_mul]
    change (∑ r : PoolPrime H C, primeMass r) * _ = _
    rw [primeMass_sum hb hp, one_mul]
  rw [hG] at h₁
  refine le_trans ?_ h₁
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have hmass : 0 ≤ tupleMass primeMass a :=
    Finset.prod_nonneg fun _ _ => primeMass_nonneg _
  refine (mul_le_mul_of_nonneg_left (exchangeSum_le_reweighted P x hJ R hm _) hmass).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring


private theorem exchangeWeight_measurable (P : PrefixModel Ω) (r q : PrimePair H C) :
    Measurable (exchangeWeight P r q) := by
  classical
  haveI : NeZero (pairProduct q) := ⟨(pairProduct_pos q).ne'⟩
  have hq : MeasurableSet {x | PairDivides q (P.z x)} :=
    ((ProfiniteInt.continuous_residue (pairProduct q)).measurable.comp P.measurable_z)
      (measurableSet_singleton 0)
  unfold exchangeWeight
  apply Measurable.ite
  · exact hq.inter (measurableSet_le (P.measurable_u.mul_const _) measurable_const)
  · have hc : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
    exact measurable_const.div
      ((hc.comp ((CodingDraws.measurable_totalValuationAtLeastOne H C).comp P.measurable_z)).pow_const _)
  · exact measurable_const

private theorem exchangeWeight_bounds (P : PrefixModel Ω) (r q : PrimePair H C) (x : Ω)
    (hJ : 0 < binCount H C) : 0 ≤ exchangeWeight P r q x ∧ exchangeWeight P r q x ≤ 1 := by
  have hJ' : 1 ≤ (binCount H C : ℝ) := by exact_mod_cast hJ
  have hn : 1 ≤ (pairBinSize r : ℝ) := by
    exact_mod_cast (Nat.mul_pos (binSize_pos r.1) (binSize_pos r.2))
  have hm : 1 ≤ (max (pairBinSize q) (pairBinSize r) : ℝ) :=
    hn.trans (by exact_mod_cast le_max_right (pairBinSize q) (pairBinSize r))
  have hden : 1 ≤ (totalValuationAtLeastOne H C (P.z x) : ℝ) := by
    exact_mod_cast le_max_left 1 (totalValuation H C (P.z x))
  have hk : 0 ≤ pairCoefficient r q ∧ pairCoefficient r q ≤ 1 := by
    unfold pairCoefficient
    split
    · have hh := one_le_mul_of_one_le_of_one_le hJ' hm
      exact ⟨by positivity, (div_le_one (by linarith)).mpr hh⟩
    · norm_num
  unfold exchangeWeight
  split
  · exact ⟨div_nonneg hk.1 (sq_nonneg _), (div_le_one (by positivity)).mpr (hk.2.trans (one_le_pow₀ hden))⟩
  · norm_num

private theorem exchangeSum_integrable {P : PrefixModel Ω}
    {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (O : Observable P)
    [IsFiniteMeasure (auxiliaryLaw H)] [IsFiniteMeasure (marksLaw H C D)] [IsFiniteMeasure offsetLaw]
    [IsFiniteMeasure (weightedPrefix P π wIn)]
    (hJ : 0 < binCount H C) (hpool : PoolReadable H C) (t : ℝ) (ht : 0 ≤ t)
    (b : ℕ)
    (hR : ∀ᵐ s ∂(weightedPrefix P π wIn).prod (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw),
      ∀ b, 0 ≤ baseRisk O s t b ∧ baseRisk O s t b ≤ t) :
    Integrable (fun s : BaseSample Ω H C => exchangeSum (H := H) (C := C) P s.1 (baseRisk O s t) b)
      ((weightedPrefix P π wIn).prod (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw)) := by
  classical
  unfold exchangeSum
  apply integrable_finsetSum
  intro e _
  apply (integrable_const t).mono'
  · have h₁ := baseRisk_aemeasurable (D := D) π wIn O hpool t b
    have h₂ := baseRisk_aemeasurable (D := D) π wIn O hpool t (b * pairProduct e.1)
    exact (((exchangeWeight_measurable P e.1 e.2).comp measurable_fst).aemeasurable.mul
      (h₁.sub h₂)).aestronglyMeasurable
  · filter_upwards [hR] with s hs
    have hw := exchangeWeight_bounds P e.1 e.2 s.1 hJ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw.1]
    apply (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans
    exact abs_le.mpr ⟨by linarith [(hs b).1, (hs (b * pairProduct e.1)).2],
      by linarith [(hs b).2, (hs (b * pairProduct e.1)).1]⟩

private theorem insertMultiplier_embedding (b : ℕ) :
    MeasurableEmbedding (insertMultiplier (Ω := Ω) (H := H) (C := C) b) :=
  MeasurableEmbedding.id.prodMap ((measurableEmbedding_prodMk_left b).prodMap MeasurableEmbedding.id)

private theorem baseRisk_integral_bound {P : PrefixModel Ω}
    {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (O : Observable P)
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    [IsProbabilityMeasure offsetLaw] (hH : 0 < H)
    (hb : (bins H C).Nonempty) (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    (hpool : PoolReadable H C) (hw : markProbability H D ∈ Set.Icc 0 1)
    (j : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    let h := fun k => meanDilatedRisk O π wIn H C D k t
    CodingSlotsSpec.exchangeLoss O π wIn H C D j t ≤
      (h j - h (j + 1)) + 2 * (h (j + 1) - h (j + 2)) +
        (binCount H C : ℝ) * t * slotTail (2 * Real.log 2 - 1) H C j := by
  classical
  have hw₁ := weightedPrefix_le_one (P := P) π wIn
  haveI : IsFiniteMeasure (weightedPrefix P π wIn) := ⟨hw₁.trans_lt ENNReal.one_lt_top⟩
  let ν := (weightedPrefix P π wIn).prod (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw)
  have hν : ν.real Set.univ ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    apply ENNReal.toReal_mono ENNReal.one_ne_top
    simp only [ν, Measure.prod_apply MeasurableSet.univ, Set.preimage_univ, measure_univ,
      lintegral_const, one_mul]
    exact hw₁
  have hae := baseRisk_properties (D := D) π wIn O hH hpool hw t ht
  have hB : ∀ᵐ s ∂ν, ∀ b, 0 ≤ baseRisk O s t b ∧ baseRisk O s t b ≤ t :=
    hae.mono fun _ h => h.2.1
  have hI (b : ℕ) : Integrable (fun s => baseRisk O s t b) ν :=
    (integrable_const t).mono' (baseRisk_aemeasurable (D := D) π wIn O hpool t b).aestronglyMeasurable
      (hB.mono fun s hs => by simpa [Real.norm_eq_abs, abs_of_nonneg (hs b).1] using (hs b).2)
  have hE (b : ℕ) : Integrable (fun s : BaseSample Ω H C =>
      exchangeSum (H := H) (C := C) P s.1 (baseRisk O s t) b) ν :=
    exchangeSum_integrable π wIn O (Finset.card_pos.mpr hb) hpool t ht b hB
  let f (a : Ω × ((ℕ × ℕ × Marks H C) × ℝ)) : ℝ :=
    baseRisk O (a.1, a.2.1.2, a.2.2) t a.2.1.1
  let e (a : Ω × ((ℕ × ℕ × Marks H C) × ℝ)) : ℝ :=
    exchangeSum (H := H) (C := C) P a.1 (baseRisk O (a.1, a.2.1.2, a.2.2) t) a.2.1.1
  have hf (b : ℕ) : Integrable (f ∘ insertMultiplier b) ν := hI b
  have he (b : ℕ) : Integrable (e ∘ insertMultiplier b) ν := hE b
  let L (n : ℕ) (s : BaseSample Ω H C) :=
    ∑ a : Fin n → PoolPrime H C, tupleMass primeMass a * baseRisk O s t (poolMultiplier a)
  let G (s : BaseSample Ω H C) :=
    ∑ a : Fin j → PoolPrime H C, tupleMass primeMass a *
      exchangeSum (H := H) (C := C) P s.1 (baseRisk O s t) (poolMultiplier a)
  have iL (n : ℕ) : Integrable (L n) ν :=
    integrable_finsetSum _ fun a _ => (hI (poolMultiplier a)).const_mul _
  have iG : Integrable G ν :=
    integrable_finsetSum _ fun a _ => (hE (poolMultiplier a)).const_mul _
  have hL (n : ℕ) : meanDilatedRisk O π wIn H C D n t = ∫ s, L n s ∂ν := by
    change (∫ a, f a ∂weightedSampleLaw P π wIn H C D n) = _
    rw [integral_sampleLaw_atoms π wIn hb hp n f
      (fun b => (insertMultiplier_embedding b).aestronglyMeasurable_map_iff.mpr (hf b).aestronglyMeasurable) hf]
    dsimp only [L]
    rw [integral_finsetSum _ (fun a _ => (hI (poolMultiplier a)).const_mul _)]
    simp only [f, insertMultiplier, integral_const_mul]
    rfl
  have heEq : CodingSlotsSpec.exchangeLoss O π wIn H C D j t = ∫ s, G s ∂ν := by
    have heq (a : Ω × ((ℕ × ℕ × Marks H C) × ℝ)) :
        e a = (let (x, (b, d, w), ξ) := a
          if hb : 0 < b then
            if hd : 0 < d then
              ∑ eq ∈ admissiblePairExchanges H C b, exchangeWeight P eq.1 eq.2 x *
                (dilatedRisk O H C ⟨b, hb⟩ ⟨d, hd⟩ w x ξ t -
                  dilatedRisk O H C (⟨b, hb⟩ * ⟨pairProduct eq.1, pairProduct_pos eq.1⟩) ⟨d, hd⟩ w x ξ t)
            else 0
          else 0) := by
      obtain ⟨x, ⟨b, d, w⟩, ξ⟩ := a
      dsimp only [e, exchangeSum, baseRisk]
      by_cases hb : 0 < b
      · by_cases hd : 0 < d
        · simp only [dite_eq_left hb, dite_eq_left hd]
          apply Finset.sum_congr rfl
          intro q _
          simp only [dite_eq_left hb, dite_eq_left (Nat.mul_pos hb (pairProduct_pos q.1)),
            dite_eq_left hd]
          rfl
        · simp only [dite_eq_left hb, dite_eq_right hd, dite_eq_ite, ite_self, sub_self,
            mul_zero, Finset.sum_const_zero]
      · have h0 : b = 0 := by omega
        simp [h0]
    unfold CodingSlotsSpec.exchangeLoss
    simp_rw [← heq]
    rw [integral_sampleLaw_atoms π wIn hb hp j e
      (fun b => (insertMultiplier_embedding b).aestronglyMeasurable_map_iff.mpr (he b).aestronglyMeasurable) he]
    dsimp only [G]
    rw [integral_finsetSum _ (fun a _ => (hE (poolMultiplier a)).const_mul _)]
    simp only [e, insertMultiplier, integral_const_mul]
    rfl
  let E := (binCount H C : ℝ) * t * slotTail (2 * Real.log 2 - 1) H C j
  have hpoint : ∀ᵐ s ∂ν, G s ≤ (L j s - L (j + 1) s) +
      2 * (L (j + 1) s - L (j + 2) s) + E := by
    filter_upwards [hae] with s hs
    exact exchangeSum_pointwise P s.1 hs.1 hb hp _ ht hs.2.1 hs.2.2 j
  have hineq := integral_mono_ae iG
    (((iL j).sub (iL (j + 1))).add (((iL (j + 1)).sub (iL (j + 2))).const_mul 2)
      |>.add (integrable_const E)) hpoint
  change (∫ s, G s ∂ν) ≤ ∫ s, (L j s - L (j + 1) s) +
    2 * (L (j + 1) s - L (j + 2) s) + E ∂ν at hineq
  have i₁ : Integrable (fun s => L j s - L (j + 1) s) ν := (iL j).sub (iL (j + 1))
  have i₂ : Integrable (fun s => L (j + 1) s - L (j + 2) s) ν := (iL (j + 1)).sub (iL (j + 2))
  have i₃ : Integrable (fun s => 2 * (L (j + 1) s - L (j + 2) s)) ν := i₂.const_mul 2
  have hIE : (∫ s, (L j s - L (j + 1) s) +
      2 * (L (j + 1) s - L (j + 2) s) + E ∂ν) =
      ((∫ s, L j s ∂ν) - (∫ s, L (j + 1) s ∂ν)) +
      2 * ((∫ s, L (j + 1) s ∂ν) - (∫ s, L (j + 2) s ∂ν)) + ν.real Set.univ * E :=
    calc
      _ = (∫ s, (L j s - L (j + 1) s) + 2 * (L (j + 1) s - L (j + 2) s) ∂ν) +
          (∫ _ : BaseSample Ω H C, E ∂ν) := integral_add (i₁.add i₃) (integrable_const E)
      _ = _ := by
        rw [integral_add i₁ i₃, integral_sub (iL j) (iL (j + 1)),
          integral_const_mul, integral_sub (iL (j + 1)) (iL (j + 2)), integral_const, smul_eq_mul]
  rw [hIE] at hineq
  dsimp only
  rw [heEq, hL, hL, hL]
  have hE₀ : 0 ≤ E := by dsimp [E, slotTail]; positivity
  exact hineq.trans (add_le_add_right (mul_le_of_le_one_left hE₀ hν) _)

end Exchange

def exchangeLoss : exchangeLossType := CodingSlotsSpec.exchangeLoss

theorem exchangeLossBound : exchangeLossBoundStatement := by
  intro Ω mΩ P primes O π wIn C D hD hCD
  have ht : Tendsto logHeight atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [CodingBins.validDraws C D hD hCD, CodingBins.separatedPrimes C D hD hCD ∅,
    ht.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℕ)] with H hvalid hps hL hH
  obtain ⟨hb, hp, hd, _, _, hdLaw, _, _⟩ := hvalid
  haveI := hdLaw
  have hpool : CodingVersionsSpec.PoolReadable H C := fun p hp => by
    exact_mod_cast hps.2.2 p (Finset.mem_union_left _ hp)
  have hw := CodingDraws.markProbability_mem_Icc hL hD
  haveI := CodingDraws.singleMarkLawProbability H D hw
  haveI : IsProbabilityMeasure (marksLaw H C D) := by unfold marksLaw; infer_instance
  haveI := CodingRisk.offsetLaw_probability
  intro j _ _ t ht htm
  refine (baseRisk_integral_bound π wIn O hH hb hp hpool hw j t ht).trans ?_
  dsimp only
  gcongr
  unfold slotTail
  positivity

end
end OrdinaryV89.CodingSlots
