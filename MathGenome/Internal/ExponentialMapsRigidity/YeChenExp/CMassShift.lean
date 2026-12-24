import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CMassShift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAngle
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Intervals

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInclusionLoss
noncomputable section

open Filter Asymptotics
open scoped ENNReal

namespace YeChenExp

open Specs.YeChenExp
open CShiftData CShiftCompare CSpacing COneShift CMassShift
open private shift_alpha_data from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAngle

private theorem ratio_change_left {a a' b : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (hb : 0 < b) :
    |(a-b)/(a+b) - (a'-b)/(a'+b)| ≤ 2 * |a-a'| / a := by
  have h1 : 0 < a+b := by positivity
  have h2 : 0 < a'+b := by positivity
  have he : (a-b)/(a+b) - (a'-b)/(a'+b) =
      (2*b)*(a-a')/((a+b)*(a'+b)) := by
    field_simp
    ring
  rw [he, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*b),
    abs_of_nonneg (by positivity : 0 ≤ (a+b)*(a'+b))]
  apply (div_le_div_iff₀ (by positivity) ha).2
  calc
    2 * b * |a-a'| * a = 2 * |a-a'| * (a*b) := by ring
    _ ≤ _ := by gcongr <;> linarith

private theorem ratio_change_square {a r s h : ℝ} (ha : 0 < a)
    (hh : 0 < h) (hr : h ≤ r) (hs : h ≤ s) :
    |(a-r^2)/(a+r^2) - (a-s^2)/(a+s^2)| ≤ 4 * |r-s| / h := by
  wlog hrs : s ≤ r generalizing r s
  · simpa only [abs_sub_comm] using this (r := s) (s := r) hs hr (le_of_not_ge hrs)
  have hr₀ := hh.trans_le hr
  have hs₀ := hh.trans_le hs
  have he : (a-r^2)/(a+r^2) - (a-s^2)/(a+s^2) =
      - ((r^2-a)/(r^2+a) - (s^2-a)/(s^2+a)) := by ring
  rw [he, abs_neg]
  refine (ratio_change_left (sq_pos_of_pos hr₀) (sq_pos_of_pos hs₀) ha).trans ?_
  rw [show r^2 - s^2 = (r-s)*(r+s) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ r+s)]
  apply (div_le_div_iff₀ (by positivity) hh).2
  calc
    2 * (|r-s| * (r+s)) * h = 2 * |r-s| * ((r+s)*h) := by ring
    _ ≤ 2 * |r-s| * ((2*r)*r) := by gcongr; linarith
    _ = _ := by ring

private theorem poisson_test_change {z z' ξ ξ' : ℂ} {h : ℝ}
    (hh : 0 < h) (hz : ‖z‖ ≤ 1-h) (hz' : ‖z'‖ ≤ 1-h)
    (hξ : ‖ξ‖ = 1) (hξ' : ‖ξ'‖ = 1) :
    let P := CChainDef.chainPoissonKernel z ξ
    let P' := CChainDef.chainPoissonKernel z' ξ'
    |(P-1)/(P+1) - (P'-1)/(P'+1)| ≤
      4 * (2 * ‖z-z'‖ + ‖ξ-ξ'‖) / h := by
  dsimp only
  let a := 1 - ‖z‖^2
  let a' := 1 - ‖z'‖^2
  let r := ‖ξ-z‖
  let s := ‖ξ'-z'‖
  have hzn : ‖z‖ ≤ 1 := by linarith
  have hz'n : ‖z'‖ ≤ 1 := by linarith
  have hlow (u : ℂ) (hu : ‖u‖ ≤ 1-h) : h ≤ 1 - ‖u‖^2 := by
    have hsq : ‖u‖^2 ≤ ‖u‖ := by
      nlinarith [mul_nonneg (norm_nonneg u) (show 0 ≤ 1 - ‖u‖ by linarith)]
    linarith
  have ha : h ≤ a := hlow _ hz
  have ha' : h ≤ a' := hlow _ hz'
  have hr : h ≤ r := by
    have := norm_sub_norm_le ξ z
    dsimp [r]
    linarith
  have hs : h ≤ s := by
    have := norm_sub_norm_le ξ' z'
    dsimp [s]
    linarith
  have hrewrite {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      (x / y ^ 2 - 1) / (x / y ^ 2 + 1) = (x-y^2)/(x+y^2) := by
    have hxy : x + y ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hdiv : x / y^2 + 1 ≠ 0 := ne_of_gt (by positivity)
    field_simp
  change |(a/r^2-1)/(a/r^2+1) - (a'/s^2-1)/(a'/s^2+1)| ≤ _
  rw [hrewrite (hh.trans_le ha) (hh.trans_le hr), hrewrite (hh.trans_le ha') (hh.trans_le hs)]
  have hA : |a-a'| ≤ 2 * ‖z-z'‖ := by
    dsimp [a, a']
    rw [show 1-‖z‖^2-(1-‖z'‖^2) = (‖z'‖-‖z‖)*(‖z'‖+‖z‖) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z'‖+‖z‖),
      abs_sub_comm ‖z'‖ ‖z‖]
    calc
      |‖z‖-‖z'‖| *(‖z'‖+‖z‖) ≤ ‖z-z'‖ * 2 :=
        mul_le_mul (abs_norm_sub_norm_le z z') (by linarith)
        (by positivity) (norm_nonneg _)
      _ = _ := by ring
  have hB : |r-s| ≤ ‖ξ-ξ'‖ + ‖z-z'‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show ξ-z-(ξ'-z') = (ξ-ξ')-(z-z') by abel]
    exact norm_sub_le _ _
  calc
    _ ≤ |(a-r^2)/(a+r^2) - (a'-r^2)/(a'+r^2)| +
          |(a'-r^2)/(a'+r^2) - (a'-s^2)/(a'+s^2)| := by
        conv_lhs =>
          rw [show (a-r^2)/(a+r^2) - (a'-s^2)/(a'+s^2) =
              ((a-r^2)/(a+r^2) - (a'-r^2)/(a'+r^2)) +
                ((a'-r^2)/(a'+r^2) - (a'-s^2)/(a'+s^2)) by ring]
        exact abs_add_le _ _
    _ ≤ 2 * |a-a'| / a + 4 * |r-s| / h :=
      add_le_add (ratio_change_left (hh.trans_le ha) (hh.trans_le ha') (sq_pos_of_pos (hh.trans_le hr)))
        (ratio_change_square (hh.trans_le ha') hh hr hs)
    _ ≤ 2 * (2 * ‖z-z'‖) / h + 4 * (‖ξ-ξ'‖ + ‖z-z'‖) / h := by
      exact add_le_add
        (div_le_div_of_nonneg_left (by positivity) hh ha |>.trans
          (div_le_div_of_nonneg_right (by gcongr) hh.le))
        (div_le_div_of_nonneg_right (by gcongr) hh.le)
    _ = _ := by ring

private theorem shift_sum_difference (f : ℕ → ℝ) {j k b : ℕ} (hjk : j ≤ k) :
    (∑ i ∈ Finset.Ico j k, (f (i+b) - f i)) =
      (∑ i ∈ Finset.Ico k (k+b), f i) - (∑ i ∈ Finset.Ico j (j+b), f i) := by
  rw [Finset.sum_sub_distrib]
  have he : (∑ i ∈ Finset.Ico j k, f (i+b)) = ∑ i ∈ Finset.Ico (j+b) (k+b), f i := by
    simpa only [Nat.add_comm b] using Finset.sum_Ico_add f j k b
  rw [he,
    Finset.sum_Ico_eq_sub _ (Nat.add_le_add_right hjk b), Finset.sum_Ico_eq_sub _ hjk,
    Finset.sum_Ico_eq_sub _ (Nat.le_add_right k b), Finset.sum_Ico_eq_sub _ (Nat.le_add_right j b)]
  ring

private theorem middle_eq_Ico {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} (h : (shiftMiddle c Γ s g).Nonempty) :
    shiftMiddle c Γ s g =
      Finset.Ico (shiftMiddleFirst c Γ s g) (shiftMiddleLast c Γ s g + 1) := by
  classical
  let I := shiftMiddle c Γ s g
  have hm : Monotone (shiftPrefixEnergy c Γ s g) := by
    apply monotone_nat_of_le_succ
    intro i
    change (∑ h ∈ Finset.range i, shiftHeight c Γ s g h ^ 2) ≤
      ∑ h ∈ Finset.range (i+1), shiftHeight c Γ s g h ^ 2
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hmem (i : ℕ) : i ∈ I ↔ i ≤ g.N ∧
      shiftEnergy c Γ s / 3 ≤ shiftPrefixEnergy c Γ s g i ∧
      shiftPrefixEnergy c Γ s g i ≤ 2 * shiftEnergy c Γ s / 3 := by
    simp [I, Specs.YeChenExp.CShiftData.shiftMiddle]
  change I = Finset.Ico (CShiftData.shiftMiddleFirst c Γ s g)
    (CShiftData.shiftMiddleLast c Γ s g + 1)
  rw [CShiftData.shiftMiddleFirst, CShiftData.shiftMiddleLast,
    dite_eq_left h, dite_eq_left h]
  ext i
  constructor
  · intro hi
    exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hi, Nat.lt_succ_of_le (Finset.le_max' _ _ hi)⟩
  · intro hi
    obtain ⟨hj, hk⟩ := Finset.mem_Ico.mp hi
    have hk' := Nat.le_of_lt_succ hk
    have hf := (hmem _).mp (Finset.min'_mem I h)
    have hl := (hmem _).mp (Finset.max'_mem I h)
    exact (hmem _).mpr ⟨hk'.trans hl.1, hf.2.1.trans (hm hj), (hm hk').trans hl.2.2⟩

private theorem discrete_mass_bounds (m P : ℕ → ℝ) {j k b : ℕ} {E τ D V : ℝ}
    (hjk : j ≤ k) (hm : ∀ i, 0 ≤ m i) (hP : ∀ i < k+b, 0 ≤ P i)
    (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hτE : τ ≤ E) (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hleft : (∑ i ∈ Finset.Ico j (j+b), m i) ≤ D * τ^2)
    (hright : (∑ i ∈ Finset.Ico k (k+b), m i) ≤ D * τ^2)
    (hmass : (∑ i ∈ Finset.Ico j k, m i) ≤ E)
    (hmass' : (∑ i ∈ Finset.Ico j k, m (i+b)) ≤ E)
    (herr : (∑ i ∈ Finset.Ico j k, |m i * P i^2 - m (i+b)|) ≤ τ)
    (hvar : let Z := fun i => (P i-1)/(P i+1)
      (∑ i ∈ Finset.Ico j k, m (i+b) * |Z i-Z (i+b)|) ≤ V*τ) :
    let B := 1+V+2*D
    (∑ i ∈ Finset.Ico j k, m i * (P i-1)^2) ≤ B*τ ∧
    (∑ i ∈ Finset.Ico j k, m i * (P i+1)^2) ≤ 6*E ∧
    (∑ i ∈ Finset.Ico j k, |m i-m (i+b)|) ≤ (1+3*B)*Real.sqrt E*Real.sqrt τ := by
  let Z := fun i => (P i-1)/(P i+1)
  let I := Finset.Ico j k
  let B := 1+V+2*D
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hZ (i : ℕ) (hi : i < k+b) : |Z i| ≤ 1 := by
    rw [show Z i = (P i-1)/(P i+1) from rfl, abs_div,
      abs_of_nonneg (by linarith [hP i hi] : 0 ≤ P i+1),
      div_le_iff₀ (by linarith [hP i hi] : 0 < P i+1), one_mul]
    exact abs_le.mpr ⟨by linarith [hP i hi], by linarith⟩
  have hend : ∀ i ∈ I, i < k+b ∧ i+b < k+b := by
    intro i hi
    have hh := (Finset.mem_Ico.mp hi).2
    omega
  have hid : ∀ i ∈ I, m i * (P i-1)^2 =
      (m i*P i^2-m (i+b))*Z i + (m (i+b)-m i)*Z i := by
    intro i hi
    have hden : P i+1 ≠ 0 := ne_of_gt (by linarith [hP i (hend i hi).1])
    dsimp only [Z]
    field_simp
    ring
  have hweighted : ∀ i < k+b, |m i * Z i| ≤ m i := by
    intro i hi
    rw [abs_mul, abs_of_nonneg (hm i)]
    exact mul_le_of_le_one_right (hm i) (hZ i hi)
  have hsbp :
      (∑ i ∈ I, (m (i+b)-m i)*Z i) ≤ V*τ + 2*D*τ^2 := by
    have hsplit (i : ℕ) : (m (i+b)-m i)*Z i =
        m (i+b)*(Z i-Z (i+b)) + (m (i+b)*Z (i+b)-m i*Z i) := by ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, shift_sum_difference (fun i => m i * Z i) hjk]
    have hu : (∑ i ∈ Finset.Ico k (k+b), m i*Z i) ≤ D*τ^2 :=
      le_trans (Finset.sum_le_sum fun i hi =>
        (le_abs_self _).trans (hweighted _ (Finset.mem_Ico.mp hi).2)) hright
    have hl : -(D*τ^2) ≤ ∑ i ∈ Finset.Ico j (j+b), m i*Z i := by
      rw [neg_le, ← Finset.sum_neg_distrib]
      refine (Finset.sum_le_sum fun i hi => (neg_le_abs _).trans (hweighted _ ?_)).trans hleft
      have hh := (Finset.mem_Ico.mp hi).2
      omega
    have hv : (∑ i ∈ I, m (i+b)*(Z i-Z (i+b))) ≤ V*τ :=
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hm _)).trans hvar
    linarith
  have hminus : (∑ i ∈ I, m i * (P i-1)^2) ≤ B*τ := by
    have ht2 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hτ hτ₁) hD
    calc
      _ = ∑ i ∈ I, ((m i*P i^2-m (i+b))*Z i + (m (i+b)-m i)*Z i) :=
        Finset.sum_congr rfl hid
      _ ≤ τ + (V*τ + 2*D*τ^2) := by
        rw [Finset.sum_add_distrib]
        apply add_le_add _ hsbp
        refine (Finset.sum_le_sum fun i hi => (le_abs_self _).trans ?_).trans herr
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hZ i (hend i hi).1)
      _ ≤ _ := by dsimp [B]; nlinarith
  have hp2 : (∑ i ∈ I, m i * P i^2) ≤ E+τ := by
    calc
      _ ≤ ∑ i ∈ I, (m (i+b) + |m i*P i^2-m (i+b)|) := by
        apply Finset.sum_le_sum
        intro i _
        linarith [le_abs_self (m i*P i^2-m (i+b))]
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
  have hplus : (∑ i ∈ I, m i * (P i+1)^2) ≤ 6*E := by
    calc
      _ ≤ ∑ i ∈ I, (2*(m i*P i^2)+2*m i) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [mul_nonneg (hm i) (sq_nonneg (P i-1))]
      _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
  refine ⟨hminus, hplus, ?_⟩
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt I
    (fun i => Real.sqrt (m i) * |P i-1|) (fun i => Real.sqrt (m i) * (P i+1))
  simp only [mul_pow, sq_abs, Real.sq_sqrt (hm _)] at hcs
  have hp : (∑ i ∈ I, m i * |P i-1| * (P i+1)) ≤
      Real.sqrt (B*τ) * Real.sqrt (6*E) := by
    calc
      _ = ∑ i ∈ I, (Real.sqrt (m i)*|P i-1|)*(Real.sqrt (m i)*(P i+1)) := by
        apply Finset.sum_congr rfl
        intro i _
        linear_combination -( |P i-1| * (P i+1)) * Real.sq_sqrt (hm i)
      _ ≤ _ := hcs.trans (by gcongr)
  have htot : (∑ i ∈ I, |m i-m (i+b)|) ≤ Real.sqrt (B*τ)*Real.sqrt (6*E)+τ := by
    calc
      _ ≤ ∑ i ∈ I, (m i * |P i-1| * (P i+1) + |m i*P i^2-m (i+b)|) := by
        apply Finset.sum_le_sum
        intro i hi
        have he : m i-m (i+b) = -(m i*(P i-1)*(P i+1)) + (m i*P i^2-m (i+b)) := by ring
        conv_lhs => rw [he]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (hm i),
          abs_of_nonneg (by linarith [hP i (hend i hi).1] : 0 ≤ P i+1)]
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hp herr
  have hB' : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [mul_nonneg (show 0 ≤ B by linarith) (sub_nonneg.mpr hB)]⟩
  have h6 : Real.sqrt 6 ≤ 3 := Real.sqrt_le_iff.mpr (by norm_num)
  have hτroot : τ ≤ Real.sqrt E * Real.sqrt τ := by
    conv_lhs => rw [← Real.sq_sqrt hτ, pow_two]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hτE) (Real.sqrt_nonneg _)
  refine htot.trans ?_
  rw [Real.sqrt_mul (by linarith : 0 ≤ B), Real.sqrt_mul (by norm_num : 0 ≤ (6:ℝ))]
  calc
    _ ≤ (B*Real.sqrt τ)*(3*Real.sqrt E) + Real.sqrt E*Real.sqrt τ := by gcongr
    _ = _ := by ring

private theorem progression_mass_le {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} (hg : IsShiftProgression c Γ s g)
    (J : Finset ℕ) (t : ℕ) (hj : ∀ i ∈ J, i+t ≤ g.N) :
    (∑ i ∈ J, shiftHeight c Γ s g (i+t)^2) ≤ shiftEnergy c Γ s := by
  classical
  let a := fun i => CShiftData.shiftLag g (i+t)
  let f := fun j => (CHeightDef.lagHeight c Γ s.x s.q s.m j).toReal ^ 2
  have hinj : Function.Injective a := by
    intro i j hij
    have h := Nat.add_left_cancel hij
    have he := (Nat.mul_left_inj hg.2.2.1.ne').mp h
    omega
  change (∑ i ∈ J, f (a i)) ≤ ∑ j ∈ Finset.Icc s.lo s.hi, f j
  rw [← Finset.sum_image hinj.injOn]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have h := Finset.mem_Icc.mp (hg.2.2.2.2.2.1 (i+t) (hj i hi)).1
  change CShiftData.shiftLag g (i+t) ∈ Finset.Icc s.lo s.hi
  exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩

private theorem square_expansion_error {β v P L σ θ : ℝ}
    (hβ : 0 < β) (hv : 0 ≤ v) (hP : 0 ≤ P) (hL : 0 ≤ L)
    (hσ : 0 ≤ σ) (hθ : 0 < θ)
    (hPmax : P ≤ L/θ) (hvmax : v ≤ L*β/θ)
    (herror : |v/β-P| ≤ L*σ/θ^2) :
    |v^2-β^2*P^2| ≤ 2*L^2*β^2*σ*θ⁻¹^3 := by
  have hd : |v-β*P| ≤ β*(L*σ/θ^2) := by
    rw [show v-β*P = β*(v/β-P) by field_simp,
      abs_mul, abs_of_nonneg hβ.le]
    exact mul_le_mul_of_nonneg_left herror hβ.le
  have hp : v+β*P ≤ 2*(L*β/θ) := by
    have := mul_le_mul_of_nonneg_left hPmax hβ.le
    rw [← mul_div_assoc, mul_comm β L] at this
    linarith
  rw [show v^2-β^2*P^2 = (v-β*P)*(v+β*P) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ v+β*P)]
  calc
    _ ≤ (β*(L*σ/θ^2))*(2*(L*β/θ)) :=
      mul_le_mul hd hp (by positivity) (by positivity)
    _ = _ := by field_simp

set_option maxHeartbeats 1200000 in
/-- The squared-height estimates on the middle third of a varying family. -/
theorem mass_shift_family : mass_shift_family_type := by
  intro ε δ D hε hδ hD
  obtain ⟨ji, hji, hinc⟩ := comparison_inclusion_loss_family ε δ D hε hδ hD
  obtain ⟨ja, hja, hangle⟩ := shift_angle_family ε δ D hε hδ hD
  obtain ⟨js, hjs, hsingle⟩ := one_shift_family ε δ D hε hδ hD
  refine ⟨min ji (min ja js), lt_min hji (lt_min hja hjs), ?_⟩
  intro E₀ η M hE₀ hη hM
  obtain ⟨C₀, _, _, Ci, hC₀, _, _, hCi, hinc⟩ := hinc E₀ η M hE₀ hη hM
  obtain ⟨K, hK, hangle⟩ := hangle E₀ hE₀
  obtain ⟨a, L, ha, hL, hsingle⟩ := hsingle E₀ hE₀
  obtain ⟨_, _, _, _, hcompare⟩ := shift_compare_family
  let R := 2*L^2*E₀+Ci
  let V := (4/a)*(2*L^2+L)*K*E₀
  let B := 1+V+2*D
  have hR : 0 < R := by dsimp [R]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C := R+V+B+6+(1+3*B)
  have hCR : R ≤ C := by dsimp only [C]; linarith
  have hCV : V ≤ C := by dsimp only [C]; linarith
  have hCB : B ≤ C := by dsimp only [C]; linarith
  have hC6 : 6 ≤ C := by dsimp only [C]; linarith
  have hCf : 1+3*B ≤ C := by dsimp only [C]; linarith
  refine ⟨C₀, C, hC₀, hR.trans_le hCR, ?_⟩
  intro l p cs Γs S hcomp hEp hηp hMp hjp hCp ρ hρ
  have hi' := hinc l p cs Γs S hcomp hEp hηp hMp (hjp.trans (min_le_left ..)) hCp
  have ha' := hangle l p cs Γs S hcomp hEp
    (hjp.trans ((min_le_right ..).trans (min_le_left ..)))
  have hs' := hsingle l p cs Γs S hcomp hEp
    (hjp.trans ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨_, _, hc⟩ := hcompare 1 zero_lt_one
  have hc' := hc l p cs Γs S hcomp 1 zero_lt_one
  let u := min ρ 1
  have hu : 0 < u := lt_min hρ zero_lt_one
  have hu₁ : u ≤ 1 := min_le_right ..
  have huρ : u ≤ ρ := min_le_left ..
  obtain ⟨hEp₁, _, _, _, hCp₁, hA, hdata, _, hrates⟩ := hcomp
  filter_upwards [hi', ha', hs', hc', hrates.bound zero_lt_one,
    hrates.bound (div_pos hu hR)] with n hincn hanglen hsinglen hcmpn hr₁ hr₂
  let c := cs n
  let Γ := Γs n
  let s := S n
  let θ := shiftTheta p c Γ s
  let E := shiftEnergy c Γ s
  let σ := shiftSigma c Γ s
  let τ := shiftTau c Γ s
  let r : ℝ := σ ^ (1/8 : ℝ)
  obtain ⟨hinterval, _, _, _, hE, hEmax, hσ⟩ := hdata n
  change 0 < E at hE
  change 0 < σ at hσ
  have hθ : 0 < θ := div_pos hE (by linarith)
  have hθ₁ : θ ≤ 1 := (div_le_one (by linarith)).2 hEmax
  have hθE : θ * E₀ = E := by
    change E / p.E₀ * E₀ = E
    rw [hEp, div_mul_cancel₀ _ (by linarith)]
  have htE : θ ≤ E := by
    change E/p.E₀ ≤ E
    exact div_le_self hE.le hEp₁
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hσ.le _
  have rate {x : ℝ} (hx : ‖r‖ ≤ x * ‖θ^4‖) : r ≤ x * θ^4 := by
    simpa only [Real.norm_of_nonneg hr₀, Real.norm_of_nonneg (pow_nonneg hθ.le 4)] using hx
  have hpow : θ^4 ≤ θ := by
    simpa using pow_le_pow_of_le_one hθ.le hθ₁ (show 1 ≤ (4 : ℕ) by decide)
  have hrθ : r ≤ θ := (by simpa using rate hr₁ : r ≤ θ^4).trans hpow
  have hτr : τ = r^2 := by
    change σ ^ (1/4 : ℝ) = (σ ^ (1/8 : ℝ))^2
    rw [← Real.rpow_mul_natCast hσ.le]
    norm_num
  have hhalf : τ^2 = σ ^ (1/2 : ℝ) := by
    change (σ ^ (1/4 : ℝ))^2 = _
    rw [← Real.rpow_mul_natCast hσ.le]
    norm_num
  have hsqrt : τ^2 = Real.sqrt σ := hhalf.trans (Real.sqrt_eq_rpow σ).symm
  have hσpow : σ = τ ^ 4 := by
    change σ = (σ ^ (1/4 : ℝ))^4
    rw [← Real.rpow_mul_natCast hσ.le]
    norm_num
  have hτ₀ : 0 ≤ τ := Real.rpow_nonneg hσ.le _
  have hτθ : τ ≤ θ := by
    rw [hτr]
    have hrr : r^2 ≤ r := by
      simpa using pow_le_pow_of_le_one hr₀ (hrθ.trans hθ₁) (show 1 ≤ (2 : ℕ) by decide)
    exact hrr.trans hrθ
  have hτE := hτθ.trans htE
  have hτ₁ := hτθ.trans hθ₁
  have hσsmall : σ ≤ τ^2 := by rw [hσpow]; exact pow_le_pow_of_le_one hτ₀ hτ₁ (by decide)
  have hsmall : R * θ⁻¹ ^ 3 * τ^2 ≤ u*τ := by
    have htiny : τ ≤ (u/R)*θ^3 := by
      rw [hτr]
      have hrr : r^2 ≤ r := by
        simpa using pow_le_pow_of_le_one hr₀ (hrθ.trans hθ₁) (show 1 ≤ (2 : ℕ) by decide)
      exact hrr.trans ((rate hr₂).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ.le hθ₁ (by decide)) (by positivity)))
    have hh : R*τ ≤ u*θ^3 := by
      calc
        R*τ ≤ R*((u/R)*θ^3) := mul_le_mul_of_nonneg_left htiny hR.le
        _ = _ := by field_simp
    calc
      _ = (R*τ/θ^3)*τ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2 hh) hτ₀
  have hkmax : 1 ≤ shiftMax p c Γ s := by
    change 0 < Nat.ceil (p.A * θ ^ (-3 : ℤ) * Real.log (p.C₀ / θ))
    apply Nat.ceil_pos.mpr
    have hCp' := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hCp₁
    exact mul_pos (mul_pos (by linarith) (zpow_pos hθ _))
      (Real.log_pos ((lt_div_iff₀ hθ).2 (by linarith)))
  dsimp only at hincn hanglen hsinglen hcmpn ⊢
  intro g χ hT hg hcov hχ hnon hend hblock hside
  let b := shiftBlock g
  let j := shiftMiddleFirst c Γ s g
  let k := shiftMiddleLast c Γ s g + 1
  let I := shiftMiddle c Γ s g
  let β := shiftHeight c Γ s g
  let P := shiftPoissonKernel c Γ s g χ
  let m := fun i => β i ^ 2
  let Z := fun i => (P i-1)/(P i+1)
  let v := fun i => (shiftGreenAtZero c Γ s g i b).toReal
  have hI : I = Finset.Ico j k := middle_eq_Ico hnon
  have hjk : j ≤ k := by
    obtain ⟨i, hi⟩ := hnon
    change i ∈ I at hi
    rw [hI] at hi
    exact (Finset.mem_Ico.mp hi).1.trans (Nat.le_of_lt (Finset.mem_Ico.mp hi).2)
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hg.1 hg.2.2.2.1) hg.2.2.1
  change shiftMiddleLast c Γ s g + 2*b ≤ g.N at hend
  have hkb : k+b ≤ g.N := by dsimp only [k]; omega
  have hiK (i : ℕ) (hi : i ∈ I) : i < k := by rw [hI] at hi; exact (Finset.mem_Ico.mp hi).2
  have hiN (i : ℕ) (hi : i ∈ I) : i+b ≤ g.N := by have := hiK i hi; omega
  have hstd : OneShiftBounds p c Γ s g χ δ a L :=
    hsinglen g χ hT hg hcov hχ hnon hend hblock hside
  have hP (i : ℕ) (hi : i < k+b) : 0 ≤ P i := by
    have hl : i ≤ shiftMiddleLast c Γ s g + b := by dsimp only [k] at hi; omega
    exact (mul_nonneg ha.le hθ.le).trans (hstd.2.1 i hl).2.2.1
  have hgeom := hcmpn g hg hcov 1 le_rfl hkmax
  simp only [Specs.YeChenExp.CShiftData.shiftOffset, one_mul] at hgeom
  have he1 (i : ℕ) (hi : i ∈ I) :
      |v i^2-m i*P i^2| ≤ 2*L^2*m i*σ*θ⁻¹^3 := by
    have hin := hiN i hi
    have hβ := (shift_alpha_data hinterval hg hχ (show i ≤ g.N by omega)).2.1
    have hl' : i ≤ shiftMiddleLast c Γ s g + b := by
      have hh := hiK i hi
      dsimp only [k] at hh
      omega
    obtain ⟨_, _, hl, hu, he, _, hv, _⟩ := hstd.2.1 i hl'
    exact square_expansion_error hβ ENNReal.toReal_nonneg ((mul_nonneg ha.le hθ.le).trans hl)
      hL.le hσ.le hθ hu hv he
  have hmass : (∑ i ∈ I, m i) ≤ E := by
    simpa only [Nat.add_zero] using progression_mass_le hg I 0 (fun i hi => by
      have := hiN i hi
      omega)
  have hmass' : (∑ i ∈ I, m (i+b)) ≤ E := progression_mass_le hg I b hiN
  have hincbound : (∑ i ∈ I, (v i^2-m (i+b))) ≤ Ci*θ⁻¹^3*τ^2 := by
    simpa only [hsqrt] using (hincn g χ hT hg hcov hχ hnon hend hblock hside).2.2
  let err := ∑ i ∈ I, |m i*P i^2-m (i+b)|
  have herr : err ≤ R*θ⁻¹^3*τ^2 := by
    calc
      _ ≤ ∑ i ∈ I, (2*L^2*m i*σ*θ⁻¹^3 + (v i^2-m (i+b))) := by
        apply Finset.sum_le_sum
        intro i hi
        have hh : β (i+b) ≤ v i := (hgeom i (hiN i hi)).1
        have hle : 0 ≤ v i^2-m (i+b) := by
          dsimp only [m]
          exact sub_nonneg.mpr (pow_le_pow_left₀ ENNReal.toReal_nonneg hh _)
        rw [show m i*P i^2-m (i+b) = (m i*P i^2-v i^2)+(v i^2-m (i+b)) by ring]
        exact (abs_add_le _ _).trans (by
          rw [abs_of_nonneg hle, abs_sub_comm]
          exact add_le_add (he1 i hi) le_rfl)
      _ = (2*L^2*σ*θ⁻¹^3) * (∑ i ∈ I, m i) + ∑ i ∈ I, (v i^2-m (i+b)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ (2*L^2*σ*θ⁻¹^3)*E₀ + Ci*θ⁻¹^3*τ^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hmass.trans (hEp ▸ hEmax)) (by positivity)) hincbound
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hσsmall
          (show 0 ≤ 2*L^2*θ⁻¹^3*E₀ by positivity)
        dsimp [R]
        linarith only [hh]
  have herru := herr.trans hsmall
  have herrτ := herru.trans (mul_le_of_le_one_left hτ₀ hu₁)
  have hvar : (∑ i ∈ I, m (i+b)*|Z i-Z (i+b)|) ≤ V*τ := by
    let w := shiftDiskPoint c s g χ
    let ζ := shiftDirection c Γ s g χ
    have hlocal (i : ℕ) (hi : i ∈ I) :
        m (i+b)*|Z i-Z (i+b)| ≤ ((4/a)*(2*L^2+L)*K*τ/θ)*m i := by
      have hin := hiN i hi
      have hik := hiK i hi
      have hj' : i+b ≤ shiftMiddleLast c Γ s g+b := by dsimp only [k] at hik; omega
      have hw := (hstd.2.1 i ((Nat.le_add_right i b).trans hj')).2.1
      have hw' := (hstd.2.1 (i+b) hj').2.1
      have hz := (shift_alpha_data hinterval hg hχ (show i ≤ g.N by omega)).2.2.2
      have hz' := (shift_alpha_data hinterval hg hχ hin).2.2.2
      have hpo := poisson_test_change (mul_pos ha hθ) hw hw' hz hz'
      change |Z i-Z (i+b)| ≤ 4*(2*‖w i-w (i+b)‖+‖ζ i-ζ (i+b)‖)/(a*θ) at hpo
      obtain ⟨_, _, _, _, _, _, hmove, hdir⟩ :=
        hanglen g χ hT hg hcov hχ hnon hend hblock hside i hi
      change ‖w i-w (i+b)‖ ≤ K*τ at hmove
      change β (i+b)*‖ζ i-ζ (i+b)‖ ≤ K*τ*β i at hdir
      have hβ (j : ℕ) : 0 ≤ β j := ENNReal.toReal_nonneg
      have hratio : β (i+b) ≤ L*β i := (hstd.1 i hin).2.1.trans (hstd.1 i hin).2.2
      have hm' : m (i+b) ≤ L^2*m i := by
        dsimp only [m]
        rw [← mul_pow]
        exact pow_le_pow_left₀ (hβ _) hratio _
      have hwprod := mul_le_mul hm' hmove (norm_nonneg _) (by positivity : 0 ≤ L^2*m i)
      have hzprod := mul_le_mul hratio hdir (mul_nonneg (hβ _) (norm_nonneg _))
        (mul_nonneg hL.le (hβ _))
      calc
        _ ≤ m (i+b) * (4*(2*‖w i-w (i+b)‖+‖ζ i-ζ (i+b)‖)/(a*θ)) :=
          mul_le_mul_of_nonneg_left hpo (sq_nonneg _)
        _ = 4*(2*(m (i+b)*‖w i-w (i+b)‖) +
              β (i+b)*(β (i+b)*‖ζ i-ζ (i+b)‖))/(a*θ) := by dsimp [m]; ring
        _ ≤ 4*(2*(L^2*m i*(K*τ)) + (L*β i)*(K*τ*β i))/(a*θ) := by gcongr
        _ = _ := by dsimp only [m]; field_simp
    calc
      _ ≤ ∑ i ∈ I, ((4/a)*(2*L^2+L)*K*τ/θ)*m i := Finset.sum_le_sum hlocal
      _ ≤ ((4/a)*(2*L^2+L)*K*τ/θ)*E := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = _ := by dsimp only [V]; rw [← hθE]; field_simp
  have endblock (x : ℕ) (hx : x+b ≤ g.N) : (∑ i ∈ Finset.Ico x (x+b), m i) ≤ D*τ^2 := by
    rw [Finset.sum_Ico_eq_sub _ (Nat.le_add_right _ _), hhalf]
    exact hblock x hx
  obtain ⟨hminus, hplus, hfinal⟩ := discrete_mass_bounds m P hjk (fun _ => sq_nonneg _) hP
    hτ₀ hτ₁ hτE hD.le hV (endblock j (by omega)) (endblock k hkb)
    (hI ▸ hmass) (hI ▸ hmass') (hI ▸ herrτ) (hI ▸ hvar)
  rw [← hI] at hminus hplus hfinal
  rw [hτr, Real.sqrt_sq hr₀] at hfinal
  refine ⟨herr.trans (by gcongr), herru.trans (by gcongr), hvar.trans (by gcongr),
    hminus.trans (by gcongr), hplus.trans (by gcongr), hfinal.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCf (Real.sqrt_nonneg _)) hr₀

/-- The fixed-pair mass comparison is the constant-family specialization. -/
theorem mass_shift : mass_shift_type := by
  intro ε δ D E₀ η M hε hδ hD hE₀ hη hM
  obtain ⟨j₀, hj₀, hfamily⟩ := mass_shift_family ε δ D hε hδ hD
  obtain ⟨C₀, C, hC₀, hC, hbounds⟩ := hfamily E₀ η M hE₀ hη hM
  refine ⟨j₀, C₀, C, hj₀, hC₀, hC, ?_⟩
  intro l p c Γ S hcomp
  exact hbounds l p (fun _ => c) (fun _ => Γ) S hcomp

end YeChenExp
