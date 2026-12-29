import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C01_UNIQUENESS
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals

open Filter Finset
open scoped ENNReal Topology
namespace JointExpansions.AN15
noncomputable section
universe u v
variable {P : Type u} {K : Type v} [NormedField K] [NormedAlgebra ℝ K]
  {F G : ℝ → P → K} {a b : ℕ → P → K}

theorem powerRemainder (ha : HasExpansion F a (fun j h => h ^ j)) :
    ∀ N : ℕ, UniformBigO (fun h p => F h p - ∑ j ∈ range N, h ^ j • a j p)
        (fun h => h ^ N) :=
  (hasExpansion_iff_uniformBigO ha.1 ha.2.1).mp ha

private def B (f : P → K) := ∃ C : ℝ, 0 < C ∧ ∀ p, ‖f p‖ ≤ C

private theorem bounded {f : P → K} (hf : uniformNorm f < ⊤) : B f := by
  refine ⟨(uniformNorm f).toReal + 1, by positivity, fun p => ?_⟩
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hf.ne]
  exact le_iSup (fun q => ENNReal.ofReal ‖f q‖) p

private theorem finiteB {f : P → K} (hf : B f) : uniformNorm f < ⊤ := by
  obtain ⟨C, _, hc⟩ := hf
  exact lt_of_le_of_lt (iSup_le fun p => ENNReal.ofReal_le_ofReal (hc p))
    ENNReal.ofReal_lt_top

private theorem addB {f g : P → K} (hf : B f) (hg : B g) : B (fun p => f p + g p) := by
  obtain ⟨C, hc, fc⟩ := hf
  obtain ⟨D, hd, gd⟩ := hg
  exact ⟨_, add_pos hc hd, fun p => (norm_add_le _ _).trans (add_le_add (fc p) (gd p))⟩

private theorem mulB {f g : P → K} (hf : B f) (hg : B g) : B (fun p => f p * g p) := by
  obtain ⟨C, hc, fc⟩ := hf
  obtain ⟨D, hd, gd⟩ := hg
  refine ⟨_, mul_pos hc hd, fun p => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (fc p) (gd p) (norm_nonneg _) hc.le

private theorem sumB (f : ℕ → P → K) (n : ℕ) (hf : ∀ k < n, B (f k)) :
    B (fun p => ∑ k ∈ range n, f k p) := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, by simp⟩
  | succ n ih =>
    simp only [sum_range_succ]
    exact addB (ih fun k hk => hf k (by omega)) (hf n (by omega))

private def S (a : ℕ → P → K) (n : ℕ) (h : ℝ) (p : P) :=
  ∑ j ∈ range n, h ^ j • a j p

private def conv (a b : ℕ → P → K) (n : ℕ) (p : P) :=
  ∑ k ∈ range (n+1), a k p * b (n-k) p

private def Err (n : ℕ) (F : ℝ → P → K) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ p, ‖F h p‖ ≤ C * h ^ n

private theorem posH : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin

private theorem err (ha : HasExpansion F a (fun j h => h ^ j)) (n : ℕ) :
    Err n (fun h p => F h p - S a n h p) := by
  obtain ⟨_, C, hc, he⟩ := powerRemainder ha n
  refine ⟨C, hc, ?_⟩
  filter_upwards [he, posH] with h hh hp p
  exact (ENNReal.ofReal_le_ofReal_iff (mul_pos hc (pow_pos hp n)).le).mp
    ((le_iSup (fun q => ENNReal.ofReal ‖F h q - S a n h q‖) p).trans hh)

private theorem finishPower (hs : IsScale (fun j h => h ^ j)) (hb : ∀ j, B (a j))
    (he : ∀ n, Err n (fun h p => F h p - S a n h p)) :
    HasExpansion F a (fun j h => h ^ j) := by
  apply (hasExpansion_iff_uniformBigO hs (fun j => finiteB (hb j))).mpr
  intro n
  obtain ⟨C, hc, hh⟩ := he n
  refine ⟨(hs n).1, C, hc, ?_⟩
  filter_upwards [hh] with h hh'
  exact iSup_le fun p => ENNReal.ofReal_le_ofReal (hh' p)

theorem powerAdd (ha : HasExpansion F a (fun j h => h ^ j))
    (hb : HasExpansion G b (fun j h => h ^ j)) :
    HasExpansion (fun h p => F h p + G h p) (fun j p => a j p + b j p)
      (fun j h => h ^ j) := by
  refine finishPower ha.1 (fun j => addB (bounded (ha.2.1 j)) (bounded (hb.2.1 j))) ?_
  intro n
  obtain ⟨C, hc, hf⟩ := err ha n
  obtain ⟨D, hd, hg⟩ := err hb n
  refine ⟨_, add_pos hc hd, ?_⟩
  filter_upwards [hf, hg] with h hf' hg' p
  simp only [S, smul_add, sum_add_distrib, add_mul, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (hf' p) (hg' p))

private theorem splitS (a : ℕ → P → K) (n : ℕ) (h : ℝ) (p : P) :
    S a (n+1) h p = h • S (fun k => a (k+1)) n h p + a 0 p := by
  unfold S
  rw [sum_range_succ']
  simp only [pow_succ', mul_smul, smul_sum, pow_zero, one_smul]

private theorem splitConv (a b : ℕ → P → K) (n : ℕ) (h : ℝ) (p : P) :
    S (conv a b) (n+1) h p =
    h • S (conv (fun k => a (k+1)) b) n h p + a 0 p * S b (n+1) h p := by
  rw [splitS, splitS b]
  have e (j : ℕ) : conv a b (j+1) p =
      conv (fun k => a (k+1)) b j p + a 0 p * b (j+1) p := by
    unfold conv
    rw [sum_range_succ']
    simp
  simp only [S, e, smul_add, sum_add_distrib, mul_add, mul_smul_comm, mul_sum]
  simp [conv, add_assoc, mul_smul_comm]

/-- Multiplying by a finite truncation only requires boundedness of its coefficients. -/
private theorem truncMul (hb : HasExpansion G b (fun j h => h ^ j))
    (ha : ∀ j, B (a j)) (n : ℕ) :
    Err n (fun h p => S a n h p * G h p - S (conv a b) n h p) := by
  induction n generalizing a with
  | zero => exact ⟨1, zero_lt_one, by simp [S]⟩
  | succ n ih =>
    obtain ⟨C, hc, ht⟩ := ih (a := fun k => a (k+1)) (fun k => ha (k+1))
    obtain ⟨D, hd, hg⟩ := err hb (n+1)
    obtain ⟨A, ha', hA⟩ := ha 0
    refine ⟨_, add_pos hc (mul_pos ha' hd), ?_⟩
    filter_upwards [ht, hg, posH] with h ht' hg' hp p
    rw [splitS, splitConv, add_mul, smul_mul_assoc, add_sub_add_comm,
      ← smul_sub, ← mul_sub, add_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, pow_succ', mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (ht' p) hp.le
    · rw [norm_mul, mul_assoc]
      exact mul_le_mul (hA p) (hg' p) (norm_nonneg _) ha'.le

theorem powerMul (ha : HasExpansion F a (fun j h => h ^ j))
    (hb : HasExpansion G b (fun j h => h ^ j)) :
    HasExpansion (fun h p => F h p * G h p)
      (fun n p => ∑ k ∈ range (n+1), a k p * b (n-k) p)
      (fun j h => h ^ j) := by
  refine finishPower (a := conv a b) ha.1 (fun j =>
    sumB (fun k p => a k p * b (j-k) p) (j+1) fun k _ =>
      mulB (bounded (ha.2.1 k)) (bounded (hb.2.1 (j-k)))) ?_
  intro n
  obtain ⟨C, hc, ht⟩ := truncMul hb (fun j => bounded (ha.2.1 j)) n
  obtain ⟨D, hd, hf⟩ := err ha n
  obtain ⟨A, ha', hg⟩ := err hb 0
  simp only [S, range_zero, sum_empty, sub_zero, pow_zero, mul_one] at hg
  refine ⟨_, add_pos (mul_pos hd ha') hc, ?_⟩
  filter_upwards [ht, hf, hg, posH] with h ht' hf' hg' hp p
  rw [← sub_add_sub_cancel (F h p * G h p) (S a n h p * G h p),
    ← sub_mul, add_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ (ht' p)
  rw [norm_mul, mul_right_comm D]
  exact mul_le_mul (hf' p) (hg' p) (norm_nonneg _) (mul_pos hd (pow_pos hp n)).le

private def recip (a : ℕ → P → K) : ℕ → P → K
  | 0 => fun p => (a 0 p)⁻¹
  | n+1 => fun p => -(a 0 p)⁻¹ *
      ∑ k ∈ range (n+1), a (k+1) p * recip a (n-k) p
termination_by n => n
decreasing_by omega

private theorem recipB {m : ℝ} (ha : ∀ j, B (a j)) (hm : 0 < m)
    (hl : ∀ p, m ≤ ‖a 0 p‖) (j : ℕ) : B (recip a j) := by
  have hi (p : P) : ‖(a 0 p)⁻¹‖ ≤ m⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hm (hl p)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [recip]
      exact ⟨_, inv_pos.mpr hm, hi⟩
    | succ n =>
      rw [recip]
      refine mulB (f := fun p => -(a 0 p)⁻¹) ⟨_, inv_pos.mpr hm, ?_⟩
        (sumB (fun k p => a (k+1) p * recip a (n-k) p) (n+1) fun k _ =>
          mulB (ha (k+1)) (ih (n-k) (by omega)))
      simpa using hi

private theorem convComm (a b : ℕ → P → K) (n : ℕ) (p : P) :
    conv b a n p = conv a b n p := by
  unfold conv
  rw [← sum_range_reflect (fun k => b k p * a (n-k) p)]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self (show k ≤ n by omega), mul_comm]

private theorem recipS (a : ℕ → P → K) (n : ℕ) (h : ℝ) (p : P) (hp : a 0 p ≠ 0) :
    S (conv (recip a) a) (n+1) h p = 1 := by
  have e (j : ℕ) : conv (recip a) a (j+1) p = 0 := by
    rw [convComm]
    unfold conv
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [recip.eq_2, ← mul_assoc, mul_neg, mul_inv_cancel₀ hp, neg_one_mul, add_neg_cancel]
  rw [splitS]
  simp [S, e, show conv (recip a) a 0 p = 1 by simp [conv, recip, hp]]

private theorem lowerPower {m : ℝ} (ha : HasExpansion F a (fun j h => h ^ j))
    (hm : 0 < m) (hl : ∀ p, m ≤ ‖a 0 p‖) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ p, m / 2 ≤ ‖F h p‖ := by
  obtain ⟨C, hc, he⟩ := err ha 1
  simp only [S, sum_range_one, pow_zero, one_smul, pow_one] at he
  have small : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < m / 2 / C :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  filter_upwards [he, small] with h hh hs p
  have hh' := (lt_div_iff₀ hc).mp hs
  rw [mul_comm] at hh'
  have ht := norm_le_norm_sub_add (a 0 p) (F h p)
  rw [norm_sub_rev] at ht
  linarith [hl p, hh p]

theorem powerInv {m : ℝ} (ha : HasExpansion F a (fun j h => h ^ j))
    (hm : 0 < m) (hl : ∀ p, m ≤ ‖a 0 p‖) :
    ∃ b : ℕ → P → K, (∀ p, b 0 p = (a 0 p)⁻¹) ∧
      (∀ n : ℕ, ∀ p, b (n+1) p =
        -(a 0 p)⁻¹ * ∑ k ∈ range (n+1), a (k+1) p * b (n-k) p) ∧
      HasExpansion (fun h p => (F h p)⁻¹) b (fun j h => h ^ j) := by
  have hb := recipB (fun j => bounded (ha.2.1 j)) hm hl
  refine ⟨recip a, fun p => by rw [recip], fun n p => by rw [recip], finishPower ha.1 hb ?_⟩
  have hp : 0 < m / 2 := half_pos hm
  have he := lowerPower ha hm hl
  intro N
  cases N with
  | zero =>
    refine ⟨_, inv_pos.mpr hp, ?_⟩
    filter_upwards [he] with h hh p
    simpa [S, norm_inv] using inv_anti₀ hp (hh p)
  | succ n =>
    obtain ⟨C, hc, ht⟩ := truncMul ha hb (n+1)
    refine ⟨_, mul_pos (inv_pos.mpr hp) hc, ?_⟩
    filter_upwards [he, ht] with h hh ht' p
    have hne := norm_pos_iff.mp (hp.trans_le (hh p))
    have h0 := norm_pos_iff.mp (hm.trans_le (hl p))
    have hx := ht' p
    rw [recipS a n h p h0] at hx
    have eq (x y : K) (hn : x ≠ 0) : x⁻¹ - y = x⁻¹ * (1 - y * x) := by
      rw [mul_sub, mul_one, mul_comm y, inv_mul_cancel_left₀ hn]
    rw [eq _ _ hne, norm_mul, norm_inv, norm_sub_rev, mul_assoc]
    exact mul_le_mul (inv_anti₀ hp (hh p)) hx (norm_nonneg _) (inv_pos.mpr hp).le

end
end JointExpansions.AN15
