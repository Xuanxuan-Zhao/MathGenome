import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_ATTAINMENT
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace JointExpansions.AN13
open Finset

universe u v

private def cut (m : ℕ) := (m + 1) / 2
private def prevDegree (m : ℕ) := (m - 1) / 2

private lemma blockBound (r : ℕ) (hr : 1 ≤ r) (E : ℕ → ℝ)
    (he : ∀ k, 0 ≤ E k) (hd : Antitone E) (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) ^ r * E (prevDegree m) ≤ 4 ^ r *
      ∑ k ∈ Ico (cut (prevDegree m)) (cut m), ((k : ℝ) + 1) ^ (r - 1) * E k := by
  let a := cut (prevDegree m)
  let b := cut m
  have len : m ≤ 4 * (b - a) := by unfold a b cut prevDegree; omega
  have hlen : (m : ℝ) ≤ 4 * ((b - a : ℕ) : ℝ) := by exact_mod_cast len
  have hp := he (prevDegree m)
  calc
    _ = (m : ℝ) * ((m : ℝ) ^ (r - 1) * E (prevDegree m)) := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr]
    _ ≤ 4 * ((b - a : ℕ) : ℝ) * ((m : ℝ) ^ (r - 1) * E (prevDegree m)) :=
      mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = ∑ _k ∈ Ico a b, 4 * ((m : ℝ) ^ (r - 1) * E (prevDegree m)) := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      obtain ⟨ha,hb⟩ := mem_Ico.mp hk
      have hk₁ : k ≤ prevDegree m := by unfold b cut prevDegree at *; omega
      have hk₂ : m ≤ 4 * (k + 1) := by unfold a cut prevDegree at ha; omega
      have hk₃ : (m : ℝ) ≤ 4 * ((k : ℝ) + 1) := by exact_mod_cast hk₂
      calc
        _ ≤ 4 * ((4 * ((k : ℝ) + 1)) ^ (r - 1) * E k) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (pow_le_pow_left₀ (by positivity) hk₃ _) (hd hk₁) hp
              (by positivity)) (by norm_num)
        _ = _ := by
          have h4 : (4 : ℝ) ^ r = 4 ^ (r - 1) * 4 := by
            rw [← pow_succ, Nat.sub_add_cancel hr]
          rw [mul_pow, h4]
          ring

theorem inverseBlocks :
  ∀ (r : ℕ), 1 ≤ r → ∀ (C : ℝ), 0 ≤ C →
    ∃ D : ℝ, 0 < D ∧
    ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      (V : ℕ → Submodule 𝕜 X), Monotone V → (∀ m, FiniteDimensional 𝕜 (V m)) →
    ∀ (n : ℕ), 1 ≤ n → ∀ (W : X → ℝ),
      (∀ x y, W (x + y) ≤ W x + W y) →
      (∀ x ∈ V 0, W x = 0) →
      (∀ x, W x ≤ 2 ^ r * ‖x‖) →
      (∀ m : ℕ, 1 ≤ m → ∀ x ∈ V m, W x ≤ C * ((m : ℝ) * (1 / (n : ℝ))) ^ r * ‖x‖) →
      ∀ f : X, W f ≤ D * (1 / (n : ℝ)) ^ r *
        ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ (r - 1) * Metric.infDist f (V k : Set X) := by
  intro r hr C hC
  let B := (2 : ℝ) ^ r + 2 * C
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B * 4 ^ r, by positivity, ?_⟩
  intro 𝕜 _ X _ _ V hV hfin n hn W hadd hz hall hpoly f
  choose P hP using fun m => @exists_isBest_of_finiteDimensional 𝕜 _ X _ _ (V m) (hfin m) f
  let E := fun m => Metric.infDist f (V m : Set X)
  have he : ∀ k, 0 ≤ E k := fun _ => Metric.infDist_nonneg
  have hd : Antitone E := by
    intro i j hij
    change Metric.infDist f (V j : Set X) ≤ Metric.infDist f (V i : Set X)
    rw [← (hP j).2, ← (hP i).2]
    exact ((isBest_iff _ _ _).mp (hP j)).2 _ (hV hij (hP i).1)
  let w := fun k : ℕ => ((k : ℝ) + 1) ^ (r - 1) * E k
  let t := 1 / (n : ℝ)
  have ht : 0 < t := by unfold t; positivity
  let D := B * 4 ^ r * t ^ r
  have hD : 0 ≤ D := by unfold D; positivity
  let S := fun m => D * ∑ k ∈ range (cut m), w k
  have step (m : ℕ) (hm : 1 ≤ m) (x : X)
      (ih : W (P (prevDegree m)) ≤ S (prevDegree m))
      (hx : W (x - P (prevDegree m)) ≤ B * t ^ r * ((m : ℝ) ^ r * E (prevDegree m))) :
      W x ≤ S m := by
    have hb := blockBound r hr E he hd m hm
    have hl : cut (prevDegree m) ≤ cut m := by unfold cut prevDegree; omega
    rw [sum_Ico_eq_sub _ hl] at hb
    calc
      W x ≤ W (x - P (prevDegree m)) + W (P (prevDegree m)) := by
        simpa using hadd (x - P (prevDegree m)) (P (prevDegree m))
      _ ≤ B * t ^ r * (4 ^ r * ((∑ k ∈ range (cut m), w k) -
            ∑ k ∈ range (cut (prevDegree m)), w k)) + S (prevDegree m) :=
        add_le_add (hx.trans (mul_le_mul_of_nonneg_left hb (by positivity))) ih
      _ = S m := by unfold S D; ring
  have hp : ∀ m, W (P m) ≤ S m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases h : m = 0
      · subst m
        rw [hz _ (hP 0).1]
        simp [S, cut]
      have hm : 1 ≤ m := by omega
      have hl : prevDegree m < m := by unfold prevDegree; omega
      apply step m hm _ (ih _ hl)
      have hmem : P m - P (prevDegree m) ∈ V m :=
        (V m).sub_mem (hP m).1 (hV hl.le (hP _).1)
      have hnorm : ‖P m - P (prevDegree m)‖ ≤ 2 * E (prevDegree m) := by
        calc
          _ ≤ ‖P m - f‖ + ‖f - P (prevDegree m)‖ := by
            simpa only [dist_eq_norm] using dist_triangle (P m) f (P (prevDegree m))
          _ ≤ _ := by
            rw [norm_sub_rev, (hP m).2, (hP _).2, two_mul]
            exact add_le_add (hd hl.le) le_rfl
      calc
        _ ≤ C * ((m : ℝ) * t) ^ r * (2 * E (prevDegree m)) :=
          (hpoly m hm _ hmem).trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
        _ = 2 * C * t ^ r * ((m : ℝ) ^ r * E (prevDegree m)) := by rw [mul_pow]; ring
        _ ≤ _ := by
          have := he (prevDegree m)
          gcongr
          exact le_add_of_nonneg_left (by positivity)
  have htail : W f ≤ S n := by
    apply step n hn _ (hp _)
    have hnt : (n : ℝ) * t = 1 := by unfold t; field_simp
    calc
      _ ≤ 2 ^ r * E (prevDegree n) := by
        simpa only [(hP _).2, E] using hall (f - P (prevDegree n))
      _ ≤ B * E (prevDegree n) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (he _)
      _ = _ := by
        rw [show B * t ^ r * ((n : ℝ) ^ r * E (prevDegree n)) =
          B * ((n : ℝ) * t) ^ r * E (prevDegree n) by rw [mul_pow]; ring, hnt, one_pow, mul_one]
  apply htail.trans
  apply mul_le_mul_of_nonneg_left _ hD
  apply sum_le_sum_of_subset_of_nonneg (range_mono (show cut n ≤ n + 1 by unfold cut; omega))
  intro k _ _
  exact mul_nonneg (by positivity) (he k)

end JointExpansions.AN13
