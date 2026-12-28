import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ResolventRange
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_07
import Mathlib.Tactic.Positivity

noncomputable section
namespace FourVolumeAnalysis.AN09
universe u

abbrev EulerGrid := Specs.FourVolumeAnalysis.AN09.EulerGrid
abbrev eulerValue := @Specs.FourVolumeAnalysis.AN09.eulerValue

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B : Set (X × X)} {x a : X} {t s : ℕ → ℝ} {N M : ℕ}

@[simp] theorem eulerValue_zero : eulerValue B x t 0 = x := rfl

theorem eulerValue_succ (i : ℕ) : eulerValue B x t (i+1) =
    resolvent B (t (i+1) - t i) (eulerValue B x t i) := rfl

theorem euler_increment (hb : MAccretive B) {x a : X} (ha : (x,a) ∈ B) {t : ℕ → ℝ} {N : ℕ}
    (ht : EulerGrid t N) (i : ℕ) (hi : i < N) :
    ‖eulerValue B x t (i+1) - eulerValue B x t i‖ ≤ ‖a‖ * (t (i+1) - t i) ∧
    ∃ b, (eulerValue B x t (i+1), b) ∈ B ∧
      eulerValue B x t i = eulerValue B x t (i+1) + (t (i+1) - t i) • b ∧ ‖b‖ ≤ ‖a‖ := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have prev : ∃ c, (eulerValue B x t i, c) ∈ B ∧ ‖c‖ ≤ ‖a‖ := by
      cases i with
      | zero => exact ⟨a, ha, le_rfl⟩
      | succ j =>
        obtain ⟨b,hb',_,bl⟩ := (ih j (Nat.lt_succ_self j) (Nat.lt_of_succ_lt hi)).2
        exact ⟨b,hb',bl⟩
    obtain ⟨c,hc,cl⟩ := prev
    have hp := ht.2 i hi
    have inc : ‖eulerValue B x t (i+1) - eulerValue B x t i‖ ≤
        (t (i+1) - t i) * ‖a‖ :=
      (norm_resolvent_sub_le hb hp hc).trans (mul_le_mul_of_nonneg_left cl hp.le)
    obtain ⟨b,hb',eq⟩ := (resolvent_iff hb hp _ _).mp (eulerValue_succ (B := B) (x := x) (t := t) i).symm
    refine ⟨inc.trans_eq (mul_comm _ _), b, hb', eq, ?_⟩
    apply le_of_mul_le_mul_left _ hp
    rw [norm_sub_rev, eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at inc
    exact inc

private theorem edge (hb : MAccretive B) (ha : (x,a) ∈ B)
    (ht : EulerGrid t N) (i : ℕ) (hi : i ≤ N) :
    ‖eulerValue B x t i - x‖ ≤ ‖a‖ * t i := by
  induction i with
  | zero => simp [ht.1]
  | succ i ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ (eulerValue B x t i) _).trans ?_
    exact (add_le_add (euler_increment hb ha ht i hi).1 (ih (Nat.le_of_succ_le hi))).trans_eq
      (by ring)

private theorem cross_step {u v b : X} {h k : ℝ} (hb : MAccretive B)
    (hu : (u,a) ∈ B) (hv : (v,b) ∈ B) (hh : 0 < h) (hk : 0 < k) :
    (h+k) * ‖u-v‖ ≤ k * ‖u + h • a - v‖ + h * ‖u - (v + k • b)‖ := by
  have hp := add_pos hh hk
  have ac := hb.1 hu hv (h*k/(h+k)) (div_pos (mul_pos hh hk) hp)
  have eq : (h+k) • (u-v + (h*k/(h+k)) • (a-b)) =
      k • (u + h • a - v) + h • (u - (v + k • b)) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hp.ne']
    module
  refine (mul_le_mul_of_nonneg_left ac hp.le).trans ?_
  rw [← Real.norm_of_nonneg hp.le, ← norm_smul, Real.norm_of_nonneg hp.le, eq]
  simpa only [norm_smul, Real.norm_of_nonneg hh.le, Real.norm_of_nonneg hk.le] using
    norm_add_le (k • (u + h • a - v)) (h • (u - (v + k • b)))

private theorem sqrt_mean {h k A C D : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (eq : k*A + h*C = (h+k)*D) :
    k * Real.sqrt A + h * Real.sqrt C ≤ (h+k) * Real.sqrt D := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ (h+k) * (k * (Real.sqrt A)^2 + h * (Real.sqrt C)^2) := by
      linarith only [mul_nonneg (mul_pos hh hk).le (sq_nonneg (Real.sqrt A - Real.sqrt C))]
    _ = _ := by rw [Real.sq_sqrt hA, Real.sq_sqrt hC, eq, mul_pow, Real.sq_sqrt hD]; ring

private def phi (t s : ℕ → ℝ) (i j : ℕ) :=
  (t i - s j)^2 + (∑ p ∈ Finset.range i, (t (p+1) - t p)^2) +
    ∑ q ∈ Finset.range j, (s (q+1) - s q)^2

private theorem phi_nonneg (t s : ℕ → ℝ) (i j : ℕ) : 0 ≤ phi t s i j := by
  unfold phi
  positivity

private theorem phi_mean (t s : ℕ → ℝ) (i j : ℕ) :
    (s (j+1) - s j) * phi t s i (j+1) + (t (i+1) - t i) * phi t s (i+1) j =
    ((t (i+1) - t i) + (s (j+1) - s j)) * phi t s (i+1) (j+1) := by
  simp only [phi, Finset.sum_range_succ]
  ring

theorem euler_comparison (hb : MAccretive B) {x a : X} (ha : (x,a) ∈ B) {t s : ℕ → ℝ} {N M : ℕ}
    (ht : EulerGrid t N) (hs : EulerGrid s M) (i : ℕ) (hi : i ≤ N) (j : ℕ) (hj : j ≤ M) :
    ‖eulerValue B x t i - eulerValue B x s j‖ ≤ ‖a‖ * Real.sqrt
      ((t i - s j)^2 + (∑ p ∈ Finset.range i, (t (p+1) - t p)^2) +
        ∑ q ∈ Finset.range j, (s (q+1) - s q)^2) := by
  change _ ≤ ‖a‖ * Real.sqrt (phi t s i j)
  induction i generalizing j with
  | zero =>
    rw [eulerValue_zero, norm_sub_rev]
    refine (edge hb ha hs j hj).trans (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le ?_) (norm_nonneg _))
    simp only [phi, ht.1, zero_sub, neg_sq, Finset.range_zero, Finset.sum_empty, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  | succ i ih =>
    induction j with
    | zero =>
      rw [eulerValue_zero]
      refine (edge hb ha ht _ hi).trans (mul_le_mul_of_nonneg_left
        (Real.le_sqrt_of_sq_le ?_) (norm_nonneg _))
      simp only [phi, hs.1, sub_zero, Finset.range_zero, Finset.sum_empty, add_zero]
      exact le_add_of_nonneg_right (by positivity)
    | succ j jh =>
      have hh := ht.2 i hi
      have hk := hs.2 j hj
      obtain ⟨c,hc,ec,_⟩ := (euler_increment hb ha ht i hi).2
      obtain ⟨b,hb',eb,_⟩ := (euler_increment hb ha hs j hj).2
      have cross := cross_step hb hc hb' hh hk
      rw [← ec, ← eb] at cross
      apply le_of_mul_le_mul_left _ (add_pos hh hk)
      refine cross.trans ((add_le_add
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi) _ hj) hk.le)
        (mul_le_mul_of_nonneg_left (jh (Nat.le_of_succ_le hj)) hh.le)).trans ?_)
      have mean := sqrt_mean hh hk (phi_nonneg _ _ _ _) (phi_nonneg _ _ _ _)
        (phi_nonneg _ _ _ _) (phi_mean t s i j)
      convert mul_le_mul_of_nonneg_left mean (norm_nonneg a) using 1 <;> ring

end FourVolumeAnalysis.AN09
