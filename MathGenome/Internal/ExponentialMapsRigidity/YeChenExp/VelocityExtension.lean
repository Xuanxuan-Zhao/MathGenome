import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.VelocityExtension
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MotionQuotients
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaPlane
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicDensity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.UniformSpace.CompleteSeparated

noncomputable section

open Filter Metric Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.MotionQuotients (periodicLocus IsPeriodicMotion DistinctPeriodicTriple)
open Specs.YeChenExp.VelocityExtension

private def chordSlope (v : ℂ → ℂ) (b z : ℂ) : ℂ :=
  (v z - v b) / (z - b)

private lemma norm_sub_velocity (v : ℂ → ℂ) {b z : ℂ} (hs : 0 < ‖z - b‖) :
    ‖v z - v b‖ = ‖chordSlope v b z‖ * ‖z - b‖ := by
  rw [chordSlope, norm_div, div_mul_cancel₀ _ hs.ne']

private lemma dense_annulus {P : Set ℂ} (hP : Dense P) (b : ℂ) {u w : ℝ}
    (hu : 0 ≤ u) (huw : u < w) :
    ∃ z ∈ P, u < ‖z - b‖ ∧ ‖z - b‖ < w := by
  let A := {z : ℂ | u < ‖z - b‖ ∧ ‖z - b‖ < w}
  have hA : IsOpen A :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  let t := (u + w) / 2
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hn : ‖(b + (t : ℂ)) - b‖ = t := by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hx : b + (t : ℂ) ∈ A := by
    change u < ‖_‖ ∧ ‖_‖ < w
    rw [hn]
    dsimp [t]
    constructor <;> linarith
  obtain ⟨z, hzA, hzP⟩ := (dense_iff_inter_open.mp hP) A hA ⟨_, hx⟩
  exact ⟨z, hzP, hzA⟩

private lemma bounded_velocity {P : Set ℂ} (hP : Dense P) {v : ℂ → ℂ}
    (hchord : ∀ m M : ℝ, 0 < m → m ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, 0 < ‖c - b‖ →
        ‖d - b‖ / ‖c - b‖ ∈ Icc m M →
        ‖chordSlope v b d - chordSlope v b c‖ ≤ C) :
    ∀ R : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ z ∈ P, ‖z‖ ≤ R → ‖v z‖ ≤ B := by
  intro R
  let T := max R 1
  obtain ⟨b, hb, hb₁, _⟩ := dense_annulus hP 0 (show 0 ≤ T from by dsimp [T]; positivity)
    (lt_add_one T)
  rw [sub_zero] at hb₁
  obtain ⟨c, hc, hc₁, _⟩ := dense_annulus hP b (show (0 : ℝ) ≤ 0 from le_rfl) zero_lt_one
  let m := (‖b‖ - T) / ‖c - b‖
  let M := (T + ‖b‖) / ‖c - b‖
  have hT : 0 ≤ T := by dsimp [T]; positivity
  obtain ⟨C, hC, hcompare⟩ := hchord m M (div_pos (sub_pos.mpr hb₁) hc₁)
    (div_le_div_of_nonneg_right (by linarith) hc₁.le)
  refine ⟨‖v b‖ + (‖chordSlope v b c‖ + C) * (T + ‖b‖) + 1, by positivity, ?_⟩
  intro z hzP hz
  have hzT := hz.trans (le_max_left R 1)
  have hlo : ‖b‖ - T ≤ ‖z - b‖ :=
    by
      have h := norm_le_norm_add_norm_sub z b
      linarith
  have hhi : ‖z - b‖ ≤ T + ‖b‖ := (norm_sub_le _ _).trans (by gcongr)
  have hs := (sub_pos.mpr hb₁).trans_le hlo
  have h := hcompare b hb c hc z hzP hc₁
    ⟨div_le_div_of_nonneg_right hlo hc₁.le, div_le_div_of_nonneg_right hhi hc₁.le⟩
  have hnorm := (norm_le_norm_add_norm_sub' (chordSlope v b z) (chordSlope v b c)).trans
    (add_le_add_right h _)
  calc
    ‖v z‖ ≤ ‖v b‖ + ‖v z - v b‖ := norm_le_norm_add_norm_sub' _ _
    _ = ‖v b‖ + ‖chordSlope v b z‖ * ‖z - b‖ := by rw [norm_sub_velocity v hs]
    _ ≤ ‖v b‖ + (‖chordSlope v b c‖ + C) * (T + ‖b‖) := by gcongr
    _ ≤ _ := by linarith

private lemma log_step {s t : ℝ} (hs : 0 < s) (hstep : 2 * s ≤ t) :
    Real.log 2 + Real.log s ≤ Real.log t := by
  rw [← Real.log_mul (by norm_num) hs.ne']
  exact Real.log_le_log (by positivity) hstep

private lemma small_chord {P : Set ℂ} (hP : Dense P) {v : ℂ → ℂ} {C : ℝ}
    (hC : 0 < C)
    (hcompare : ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, 0 < ‖c - b‖ →
      ‖d - b‖ / ‖c - b‖ ∈ Icc (1/3 : ℝ) 3 →
      ‖chordSlope v b d - chordSlope v b c‖ ≤ C)
    {b : ℂ} (hb : b ∈ P) {K : ℝ}
    (hbase : ∀ z ∈ P, 1 ≤ ‖z - b‖ → ‖z - b‖ ≤ 3 → ‖chordSlope v b z‖ ≤ K) :
    ∀ z ∈ P, 0 < ‖z - b‖ → ‖z - b‖ ≤ 3 →
      ‖chordSlope v b z‖ ≤ K + C + (C / Real.log 2) * max 0 (-Real.log ‖z - b‖) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hunit : C / Real.log 2 * Real.log 2 = C := div_mul_cancel₀ _ hlog.ne'
  -- The dyadic budget decreases at every step. The logarithmic term pays for the comparisons.
  have haux (n : ℕ) : ∀ z ∈ P, 0 < ‖z - b‖ → ‖z - b‖ ≤ 3 →
      1 ≤ ‖z - b‖ * (2 : ℝ)^n →
      ‖chordSlope v b z‖ ≤ K + C + (C / Real.log 2) * max 0 (-Real.log ‖z - b‖) := by
    induction n with
    | zero =>
      intro z hz hs h3 hn
      simp only [pow_zero, mul_one] at hn
      exact (hbase z hz hn h3).trans (le_trans (le_add_of_nonneg_right hC.le) (le_add_of_nonneg_right (by positivity)))
    | succ n ih =>
      intro z hz hs h3 hn
      by_cases h1 : 1 ≤ ‖z - b‖
      · exact (hbase z hz h1 h3).trans (le_trans (le_add_of_nonneg_right hC.le) (le_add_of_nonneg_right (by positivity)))
      · let s := ‖z - b‖
        obtain ⟨w, hw, hlo, hhi⟩ := dense_annulus hP b (show 0 ≤ 2 * s by positivity)
          (show 2 * s < 3 * s by linarith [hs])
        let t := ‖w - b‖
        have ht : 0 < t := by dsimp [t]; linarith
        have ht3 : t ≤ 3 := by
          change ¬1 ≤ s at h1
          change t < 3 * s at hhi
          linarith [lt_of_not_ge h1]
        have hnt : 1 ≤ t * (2 : ℝ)^n := by
          rw [pow_succ, mul_comm ((2 : ℝ)^n) 2, ← mul_assoc, mul_comm ‖z - b‖ 2] at hn
          exact hn.trans (mul_le_mul_of_nonneg_right hlo.le (by positivity))
        have hratio : t / s ∈ Icc (1/3 : ℝ) 3 := by
          constructor
          · apply (le_div_iff₀ hs).mpr
            change 2 * s < t at hlo
            change 0 < s at hs
            linarith
          · exact (div_le_iff₀ hs).mpr hhi.le
        have hdiff := hcompare b hb z hz w hw hs hratio
        rw [norm_sub_rev] at hdiff
        have hnorm := (norm_le_norm_add_norm_sub' (chordSlope v b z)
          (chordSlope v b w)).trans (add_le_add_right hdiff _)
        by_cases ht1 : 1 ≤ t
        · have hend := hbase w hw ht1 ht3
          exact (hnorm.trans (add_le_add_left hend C)).trans
            (le_add_of_nonneg_right (by positivity))
        · have hend := ih w hw ht ht3 hnt
          rw [max_eq_right (by linarith [Real.log_neg ht (lt_of_not_ge ht1)])] at hend
          have hlogs := log_step hs hlo.le
          have hright : -Real.log s ≤ max 0 (-Real.log s) := le_max_right _ _
          have hcalc : Real.log 2 + -Real.log t ≤ max 0 (-Real.log s) := by linarith
          have := mul_le_mul_of_nonneg_left hcalc (show 0 ≤ C / Real.log 2 by positivity)
          rw [mul_add, hunit] at this
          linarith
  intro z hz hs h3
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖z - b‖) (one_lt_two : (1 : ℝ) < 2)
  exact haux n z hz hs h3 (by simpa [mul_comm] using (div_le_iff₀ hs).mp hn.le)


private lemma large_chord {P : Set ℂ} (hP : Dense P) {v : ℂ → ℂ} {C : ℝ}
    (hC : 0 < C)
    (hcompare : ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, 0 < ‖c - b‖ →
      ‖d - b‖ / ‖c - b‖ ∈ Icc (1/3 : ℝ) 3 →
      ‖chordSlope v b d - chordSlope v b c‖ ≤ C)
    {b : ℂ} (hb : b ∈ P) {K : ℝ}
    (hbase : ∀ z ∈ P, 1 ≤ ‖z - b‖ → ‖z - b‖ ≤ 3 → ‖chordSlope v b z‖ ≤ K) :
    ∀ z ∈ P, 1 ≤ ‖z - b‖ →
      ‖chordSlope v b z‖ ≤ K + (C / Real.log 2) * Real.log ‖z - b‖ := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcoef : 0 ≤ C / Real.log 2 := by positivity
  have hunit : C / Real.log 2 * Real.log 2 = C := div_mul_cancel₀ _ hlog.ne'
  -- Halving the length reduces the dyadic upper bound by one power.
  have haux (n : ℕ) : ∀ z ∈ P, 1 ≤ ‖z - b‖ → ‖z - b‖ ≤ (2 : ℝ)^n →
      ‖chordSlope v b z‖ ≤ K + (C / Real.log 2) * Real.log ‖z - b‖ := by
    induction n with
    | zero =>
      intro z hz hs hn
      simp only [pow_zero] at hn
      exact (hbase z hz hs (hn.trans (by norm_num))).trans
        (le_add_of_nonneg_right (mul_nonneg hcoef (Real.log_nonneg hs)))
    | succ n ih =>
      intro z hz hs hn
      by_cases h3 : ‖z - b‖ ≤ 3
      · exact (hbase z hz hs h3).trans
          (le_add_of_nonneg_right (mul_nonneg hcoef (Real.log_nonneg hs)))
      · let s := ‖z - b‖
        have hs3 : 3 < s := lt_of_not_ge h3
        have hs0 : 0 < s := by linarith
        obtain ⟨w, hw, hlo, hhi⟩ := dense_annulus hP b (show 0 ≤ s / 3 by positivity)
          (show s / 3 < s / 2 by linarith)
        let t := ‖w - b‖
        change s / 3 < t at hlo
        change t < s / 2 at hhi
        have ht : 1 ≤ t := by linarith
        have ht0 : 0 < t := by linarith
        have hnt : t ≤ (2 : ℝ)^n := by
          change s ≤ (2 : ℝ)^(n+1) at hn
          rw [pow_succ] at hn
          linarith
        have hratio : t / s ∈ Icc (1/3 : ℝ) 3 := by
          constructor
          · exact (le_div_iff₀ hs0).mpr (by linarith)
          · exact (div_le_iff₀ hs0).mpr (by linarith)
        have hdiff := hcompare b hb z hz w hw hs0 hratio
        rw [norm_sub_rev] at hdiff
        have hnorm := (norm_le_norm_add_norm_sub' (chordSlope v b z)
          (chordSlope v b w)).trans (add_le_add_right hdiff _)
        have hend := ih w hw ht hnt
        have hlogs := mul_le_mul_of_nonneg_left (log_step ht0 (by linarith : 2 * t ≤ s)) hcoef
        rw [mul_add, hunit] at hlogs
        change ‖chordSlope v b z‖ ≤ K + (C / Real.log 2) * Real.log s
        change ‖chordSlope v b w‖ ≤ K + (C / Real.log 2) * Real.log t at hend
        linarith
  intro z hz hs
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖z - b‖ (one_lt_two : (1 : ℝ) < 2)
  exact haux n z hz hs hn.le

private lemma terminal_chord {P : Set ℂ} {v : ℂ → ℂ} {R B : ℝ}
    (hB : ∀ z ∈ P, ‖z‖ ≤ R + 3 → ‖v z‖ ≤ B)
    {b : ℂ} (hb : b ∈ P) (hbR : ‖b‖ ≤ R) :
    ∀ z ∈ P, 1 ≤ ‖z - b‖ → ‖z - b‖ ≤ 3 → ‖chordSlope v b z‖ ≤ 2 * B := by
  intro z hz hs h3
  have hzR : ‖z‖ ≤ R + 3 :=
    (norm_le_norm_add_norm_sub' z b).trans (add_le_add hbR h3)
  rw [chordSlope, norm_div, div_le_iff₀ (by linarith : 0 < ‖z - b‖)]
  have hsum := (norm_sub_le (v z) (v b)).trans
    (add_le_add (hB z hz hzR) (hB b hb (by linarith)))
  have hB0 := (norm_nonneg _).trans (hB b hb (by linarith))
  nlinarith

private lemma local_modulus {P : Set ℂ} (hP : Dense P) {v : ℂ → ℂ} {C : ℝ}
    (hC : 0 < C)
    (hcompare : ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, 0 < ‖c - b‖ →
      ‖d - b‖ / ‖c - b‖ ∈ Icc (1/3 : ℝ) 3 →
      ‖chordSlope v b d - chordSlope v b c‖ ≤ C)
    (hbounded : ∀ R : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ z ∈ P, ‖z‖ ≤ R → ‖v z‖ ≤ B) :
    ∀ R : ℝ, ∃ A : ℝ, 0 < A ∧ ∀ x ∈ P, ∀ y ∈ P, ‖x‖ ≤ R → 0 < ‖y - x‖ →
      ‖y - x‖ < 1 → ‖v y - v x‖ ≤ A * ‖y - x‖ * (1 + |Real.log ‖y - x‖|) := by
  intro R
  obtain ⟨B, hB0, hB⟩ := hbounded (R + 3)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  let A := 2 * B + C + C / Real.log 2
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro x hx y hy hxR hs hs1
  have h := small_chord hP hC hcompare hx (terminal_chord hB hx hxR) y hy hs
    (by linarith : ‖y - x‖ ≤ 3)
  have hn := (Real.log_neg hs hs1).le
  rw [max_eq_right (neg_nonneg.mpr hn), ← abs_of_nonpos hn] at h
  rw [norm_sub_velocity v hs, mul_right_comm A _ (1 + |Real.log ‖y - x‖|)]
  apply mul_le_mul_of_nonneg_right _ hs.le
  refine h.trans ?_
  dsimp [A]
  have hprod := mul_nonneg (show 0 ≤ 2 * B + C by positivity) (abs_nonneg (Real.log ‖y - x‖))
  have hcoef : 0 ≤ C / Real.log 2 := by positivity
  nlinarith


private lemma periodic_growth {P : Set ℂ} (hP : Dense P) {v : ℂ → ℂ} {C : ℝ}
    (hC : 0 < C)
    (hcompare : ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, 0 < ‖c - b‖ →
      ‖d - b‖ / ‖c - b‖ ∈ Icc (1/3 : ℝ) 3 →
      ‖chordSlope v b d - chordSlope v b c‖ ≤ C)
    (hbounded : ∀ R : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ z ∈ P, ‖z‖ ≤ R → ‖v z‖ ≤ B) :
    ∃ A R : ℝ, 0 < A ∧ 1 < R ∧ ∀ z ∈ P, R ≤ ‖z‖ → ‖v z‖ ≤ A * ‖z‖ * Real.log ‖z‖ := by
  obtain ⟨b, hb⟩ := hP.nonempty
  obtain ⟨B, hB0, hB⟩ := hbounded (‖b‖ + 3)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let D := C / Real.log 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let R := max (2 * ‖b‖ + 4) (Real.exp 1)
  have hR4 : 4 ≤ R := by
    exact (by linarith [norm_nonneg b] : 4 ≤ 2 * ‖b‖ + 4).trans (le_max_left _ _)
  refine ⟨‖v b‖ + 4 * B + 4 * D + 1, R, by positivity, by linarith, ?_⟩
  intro z hz hzR
  let t := ‖z‖
  let s := ‖z - b‖
  have ht4 : 4 ≤ t := hR4.trans hzR
  have ht1 : 1 ≤ t := by linarith
  have htb : 2 * ‖b‖ + 4 ≤ t := (le_max_left _ _).trans hzR
  have hsl : t - ‖b‖ ≤ s := by
    have h := norm_le_norm_add_norm_sub' z b
    change t ≤ ‖b‖ + s at h
    linarith
  have hsu : s ≤ 2 * t := (norm_sub_le z b).trans (by change t + ‖b‖ ≤ 2 * t; linarith)
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hlt : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hzR)
  have hls : Real.log s ≤ 2 * Real.log t := by
    calc
      Real.log s ≤ Real.log (2 * t) := Real.log_le_log hs0 hsu
      _ = Real.log 2 + Real.log t := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 2 * Real.log t := by
        have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show 2 ≤ t by linarith)
        linarith
  have h := large_chord hP hC hcompare hb (terminal_chord hB hb le_rfl) z hz hs1
  change ‖chordSlope v b z‖ ≤ 2 * B + D * Real.log s at h
  have hnorm : ‖chordSlope v b z‖ ≤ (2 * B + 2 * D) * Real.log t := by
    have hmul := mul_le_mul_of_nonneg_left hls hD
    have hBmul := mul_le_mul_of_nonneg_left hlt (show 0 ≤ 2 * B by positivity)
    nlinarith
  have hconst : ‖v b‖ ≤ ‖v b‖ * (t * Real.log t) := by
    apply le_mul_of_one_le_right (norm_nonneg _)
    exact one_le_mul_of_one_le_of_one_le ht1 hlt
  calc
    ‖v z‖ ≤ ‖v b‖ + ‖v z - v b‖ := norm_le_norm_add_norm_sub' _ _
    _ = ‖v b‖ + ‖chordSlope v b z‖ * s := by rw [norm_sub_velocity v hs0]
    _ ≤ ‖v b‖ * (t * Real.log t) + ((2 * B + 2 * D) * Real.log t) * (2 * t) :=
      add_le_add hconst (mul_le_mul hnorm hsu (norm_nonneg _) (by positivity))
    _ = (‖v b‖ + 4 * B + 4 * D) * t * Real.log t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
      (by linarith)

private lemma local_variation {P : Set ℂ} {v : ℂ → ℂ}
    (hm : ∀ R : ℝ, ∃ A : ℝ, 0 < A ∧ ∀ x ∈ P, ∀ y ∈ P, ‖x‖ ≤ R → 0 < ‖y - x‖ →
      ‖y - x‖ < 1 → ‖v y - v x‖ ≤ A * ‖y - x‖ * (1 + |Real.log ‖y - x‖|))
    (b : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ P ∩ ball b δ, ∀ y ∈ P ∩ ball b δ, dist (v y) (v x) < ε := by
  obtain ⟨A, _, hA⟩ := hm (‖b‖ + 1)
  have hcont : Continuous fun s : ℝ => A * (s - s * Real.log s) :=
    continuous_const.mul (continuous_id.sub Real.continuous_mul_log)
  have hlim : Tendsto (fun s : ℝ => A * (s - s * Real.log s)) (𝓝 0) (𝓝 0) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  obtain ⟨η, hη, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp
    (hlim.eventually_lt tendsto_const_nhds hε)
  let δ := min η 1 / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy
  have hxb := Metric.mem_ball.mp hx.2
  have hyb := Metric.mem_ball.mp hy.2
  have hδα : 2 * δ ≤ η := by dsimp [δ]; linarith [min_le_left η 1]
  have hδ1 : 2 * δ ≤ 1 := by dsimp [δ]; linarith [min_le_right η 1]
  have hxR : ‖x‖ ≤ ‖b‖ + 1 := by
    have h := norm_le_norm_add_norm_sub' x b
    rw [dist_eq_norm] at hxb
    linarith
  by_cases hxy : y = x
  · simpa [hxy] using hε
  have hs : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hsδ : ‖y - x‖ < 2 * δ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y x b]
  have hs1 := hsδ.trans_le hδ1
  have hmem : ‖y - x‖ ∈ ball (0 : ℝ) η := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
    exact hsδ.trans_le hδα
  have hbound := hA x hx.1 y hy.1 hxR hs hs1
  rw [abs_of_neg (Real.log_neg hs hs1)] at hbound
  rw [dist_eq_norm]
  refine hbound.trans_lt ?_
  convert hsmall _ hmem using 1
  ring

private lemma extend_velocity {P : Set ℂ} {v : ℂ → ℂ} (hP : Dense P)
    (hm : ∀ R : ℝ, ∃ A : ℝ, 0 < A ∧ ∀ x ∈ P, ∀ y ∈ P, ‖x‖ ≤ R → 0 < ‖y - x‖ →
      ‖y - x‖ < 1 → ‖v y - v x‖ ≤ A * ‖y - x‖ * (1 + |Real.log ‖y - x‖|)) :
    ∃ V : ℂ → ℂ, Continuous V ∧ EqOn V v P := by
  let w : P → ℂ := fun x => v x
  let L (b : ℂ) := comap ((↑) : P → ℂ) (𝓝 b)
  have hlim (b : ℂ) : ∃ z, Tendsto w (L b) (𝓝 z) := by
    apply CompleteSpace.complete
    apply Metric.cauchy_iff.mpr
    refine ⟨(hP.comap_val_nhds_neBot b).map _, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hvar⟩ := local_variation hm b hε
    let S := ((↑) : P → ℂ) ⁻¹' ball b δ
    have hS : S ∈ L b := preimage_mem_comap (ball_mem_nhds b hδ)
    refine ⟨w '' S, image_mem_map hS, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hvar y ⟨y.property, hy⟩ x ⟨x.property, hx⟩
  refine ⟨hP.extend w, hP.continuous_extend hlim, ?_⟩
  intro b hb
  apply hP.extend_eq_of_tendsto
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hv⟩ := local_variation hm b hε
  filter_upwards [preimage_mem_comap (m := ((↑) : P → ℂ)) (ball_mem_nhds b hδ)] with x hx
  exact hv b ⟨hb, mem_ball_self hδ⟩ x ⟨x.property, hx⟩

private lemma tendsto_chordSlope {V : ℂ → ℂ} (hV : Continuous V)
    {l : Filter ℕ} {b z : ℂ} {B Z : ℕ → ℂ}
    (hb : Tendsto B l (𝓝 b)) (hz : Tendsto Z l (𝓝 z)) (hne : z - b ≠ 0) :
    Tendsto (fun j => chordSlope V (B j) (Z j)) l (𝓝 (chordSlope V b z)) :=
  ((hV.continuousAt.tendsto.comp hz).sub (hV.continuousAt.tendsto.comp hb)).div (hz.sub hb) hne

/-- The velocity on the periodic locus has a continuous extension with the local
logarithmic modulus, the logarithmic growth bound, and the same-radius chord bound. -/
theorem motionVelocity_extension : motionVelocity_extension_type := by
  intro a r param₀ h hp hp0 hrep hmotion
  dsimp only
  let P := periodicLocus param₀
  let v := motionVelocity h param₀
  have hP : Dense P := by
    have hJ := julia_eq_univ_of_all_periodic_repelling param₀ hp0 hrep
    have hd := repelling_periodic_dense hp0
    change closure {z | ∃ n, Repelling param₀ n z} = J param₀ at hd
    rw [hJ] at hd
    intro z
    apply closure_mono (s := {z | ∃ n, Repelling param₀ n z}) _ (hd.symm ▸ mem_univ z)
    rintro w ⟨n, hn⟩
    exact ⟨n, hn.1⟩
  have hchord : ∀ m M : ℝ, 0 < m → m ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P, 0 < ‖c - b‖ →
        ‖d - b‖ / ‖c - b‖ ∈ Icc m M →
        ‖chordSlope v b d - chordSlope v b c‖ ≤ C := by
    intro m M hm hmM
    obtain ⟨C, hC, hcmp⟩ := motionVelocity_chord_bound a r param₀ h hp hmotion m M hm hmM
    refine ⟨C, hC, ?_⟩
    intro b hb c hc d hd hc₀ hratio
    by_cases he : d = c
    · simpa [he] using hC.le
    have hdb : d ≠ b := by
      intro heq
      subst d
      exact hm.not_ge (by simpa using hratio.1)
    have htr : DistinctPeriodicTriple param₀ b c d :=
      ⟨hb, hc, hd, sub_ne_zero.mp (norm_pos_iff.mp hc₀), hdb, he⟩
    apply hcmp b c d htr
    rwa [norm_div]
  have hbounded := bounded_velocity hP hchord
  obtain ⟨C, hC, hcmp⟩ := hchord (1/3) 3 (by norm_num) (by norm_num)
  have hmod := local_modulus hP hC hcmp hbounded
  obtain ⟨V, hV, heq⟩ := extend_velocity hP hmod
  have approx (z : ℂ) : ∃ Z : ℕ → ℂ, (∀ j, Z j ∈ P) ∧ Tendsto Z atTop (𝓝 z) :=
    mem_closure_iff_seq_limit.mp (hP z)
  refine ⟨hbounded, V, hV, heq, ?_, ?_, C, hC, ?_⟩
  · intro R
    obtain ⟨A, hA, hbound⟩ := hmod (R + 1)
    refine ⟨A, hA, ?_⟩
    intro x y hx _ hs hs1
    obtain ⟨X, hX, hXt⟩ := approx x
    obtain ⟨Y, hY, hYt⟩ := approx y
    have hst := (hYt.sub hXt).norm
    have hlt : ‖x‖ < R + 1 := by linarith
    have hnormV := ((hV.continuousAt.tendsto.comp hYt).sub
      (hV.continuousAt.tendsto.comp hXt)).norm
    have hlog := (Real.continuousAt_log hs.ne').tendsto.comp hst
    apply le_of_tendsto_of_tendsto hnormV
      ((tendsto_const_nhds.mul hst).mul (tendsto_const_nhds.add hlog.abs))
    filter_upwards [hXt.norm.eventually_lt tendsto_const_nhds hlt,
      tendsto_const_nhds.eventually_lt hst hs, hst.eventually_lt tendsto_const_nhds hs1]
      with j hjR hj0 hj1
    simp only [Function.comp_apply, heq (hY j), heq (hX j)]
    exact hbound _ (hX j) _ (hY j) hjR.le hj0 hj1
  · obtain ⟨A, R, hA, hR, hbound⟩ := periodic_growth hP hC hcmp hbounded
    refine ⟨A, R + 1, hA, by linarith, ?_⟩
    intro z hz
    have hlt : R < ‖z‖ := by linarith
    have hz0 : ‖z‖ ≠ 0 := by linarith
    obtain ⟨Z, hZ, hZt⟩ := approx z
    have hlog := (Real.continuousAt_log hz0).tendsto.comp hZt.norm
    apply le_of_tendsto_of_tendsto (hV.continuousAt.tendsto.comp hZt).norm
      ((tendsto_const_nhds.mul hZt.norm).mul hlog)
    filter_upwards [tendsto_const_nhds.eventually_lt hZt.norm hlt] with j hj
    simp only [Function.comp_apply, heq (hZ j)]
    exact hbound _ (hZ j) hj.le
  · intro b c d hc hsame
    obtain ⟨B, hB, hBt⟩ := approx b
    obtain ⟨F, hF, hFt⟩ := approx c
    obtain ⟨G, hG, hGt⟩ := approx d
    have hd : 0 < ‖d - b‖ := hsame.symm ▸ hc
    have hc0 := norm_pos_iff.mp hc
    have hd0 := norm_pos_iff.mp hd
    have hratio := ((hGt.sub hBt).norm).div ((hFt.sub hBt).norm) hc.ne'
    rw [hsame, div_self hc.ne'] at hratio
    apply le_of_tendsto_of_tendsto
      (((tendsto_chordSlope hV hBt hGt hd0).sub (tendsto_chordSlope hV hBt hFt hc0)).norm)
      tendsto_const_nhds
    filter_upwards [tendsto_const_nhds.eventually_lt ((hFt.sub hBt).norm) hc,
      tendsto_const_nhds.eventually_lt hratio (show (1/3 : ℝ) < 1 by norm_num),
      hratio.eventually_lt tendsto_const_nhds (show (1 : ℝ) < 3 by norm_num)]
      with j hj hcj hdj
    simpa only [chordSlope, heq (hB j), heq (hF j), heq (hG j)] using
      hcmp _ (hB j) _ (hF j) _ (hG j) hj ⟨hcj.le, hdj.le⟩

end YeChenExp
