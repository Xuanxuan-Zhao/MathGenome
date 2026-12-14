import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ScalarGluing
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ScalarLeading
import Mathlib.Analysis.Real.Pi.Bounds
import Batteries.Tactic.OpenPrivate

open Finset Filter
open scoped BigOperators Topology
open private phase_add phase_int phase_conj norm_sq_as_mul_conj
  norm_segment_average initialSegment_card card_integer_interval
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ScalarLeading

namespace LocalUniformity.ScalarGluing

private theorem phase_near_integer (x : ℝ) (z : ℤ) :
    ‖additivePhase x - 1‖ ≤ 8 * |x - (z : ℝ)| := by
  have he : additivePhase x = additivePhase (x - (z : ℝ)) := by
    conv_lhs => rw [← sub_add_cancel x (z : ℝ), phase_add, phase_int, mul_one]
  rw [he]
  unfold additivePhase
  rw [mul_comm _ Complex.I]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  gcongr
  linarith [Real.pi_lt_four]

/-- A positive trigonometric polynomial detects visits to the short arc. -/
private theorem shortArc_frequency (N : ℕ) (S : Finset ℕ) (M ε : ℝ) (f : ℕ → ℝ)
    (hN : 0 < N) (hM : 1 ≤ M) (hε : ε ≤ 1 / (512 * M))
    (hS : S ⊆ initialSegment N) (hdens : (N : ℝ) / M ≤ S.card)
    (hhit : ∀ n ∈ S, ∃ z : ℤ, |f n - z| ≤ ε) :
    ∃ k : ℤ, k ≠ 0 ∧ |(k : ℝ)| ≤ 17 * M ∧
      1 / (16 * M) ≤ ‖finiteAverage (initialSegment N)
        (fun n => additivePhase ((k : ℝ) * f n))‖ := by
  classical
  let K := ⌈16 * M⌉₊
  have hM0 : 0 < M := by linarith
  have hlo : 16 * M ≤ (K : ℝ) := Nat.le_ceil _
  have hhi : (K : ℝ) ≤ 17 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 16 * M by positivity)
    dsimp [K]
    linarith
  have hK : 0 < (K : ℝ) := by linarith
  let F (n : ℕ) := ∑ k ∈ range K, additivePhase ((k : ℝ) * f n)
  have hpeak (n : ℕ) (hn : n ∈ S) : (K : ℝ) / 2 ≤ ‖F n‖ := by
    obtain ⟨z, hz⟩ := hhit n hn
    have hphase (k : ℕ) (hk : k ∈ range K) :
        (1 / 2 : ℝ) ≤ (additivePhase ((k : ℝ) * f n)).re := by
      have hk' : (k : ℝ) ≤ 17 * M :=
        (Nat.cast_le.mpr (mem_range.mp hk).le).trans hhi
      have hb := phase_near_integer ((k : ℝ) * f n) ((k : ℤ) * z)
      push_cast at hb
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at hb
      have hh : 8 * ((k : ℝ) * |f n - z|) ≤ 1 / 2 := calc
        _ ≤ 8 * (17 * M * (1 / (512 * M))) := by gcongr; exact hz.trans hε
        _ ≤ _ := by field_simp; norm_num
      have hre := (Complex.abs_re_le_norm _).trans (hb.trans hh)
      rw [Complex.sub_re, Complex.one_re] at hre
      linarith [(abs_le.mp hre).1]
    calc
      _ = ∑ _k ∈ range K, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ (F n).re := by
        simp only [F, Complex.re_sum]
        exact sum_le_sum hphase
      _ ≤ _ := Complex.re_le_norm _
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hlower : (N : ℝ) / M * ((K : ℝ) / 2) ^ 2 ≤
      ∑ n ∈ initialSegment N, ‖F n‖ ^ 2 := calc
    _ ≤ (S.card : ℝ) * ((K : ℝ) / 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hdens (sq_nonneg _)
    _ = ∑ _n ∈ S, ((K : ℝ) / 2) ^ 2 := by simp
    _ ≤ ∑ n ∈ S, ‖F n‖ ^ 2 :=
      sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (hpeak n hn) 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS fun n _ _ => sq_nonneg _
  by_contra! hc
  let G (k j : ℕ) := ∑ n ∈ initialSegment N, additivePhase (((k : ℝ) - j) * f n)
  have hG (k j : ℕ) (hk : k ∈ range K) (hj : j ∈ range K) (hne : j ≠ k) :
      (G k j).re ≤ (N : ℝ) / (16 * M) := by
    have hkc : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (mem_range.mp hk).le
    have hjc : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (mem_range.mp hj).le
    have hh := hc ((k : ℤ) - j) (by omega) (by
      push_cast
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg k (α := ℝ), Nat.cast_nonneg j (α := ℝ)])
    push_cast at hh
    rw [norm_segment_average, div_lt_iff₀ hN0] at hh
    exact (Complex.re_le_norm _).trans (by dsimp [G]; simpa [div_eq_mul_inv, mul_comm] using hh.le)
  have hdiag (k : ℕ) : (G k k).re = (N : ℝ) := by
    simp [G, additivePhase, initialSegment_card]
  have hexp :
      (∑ n ∈ initialSegment N, ‖F n‖ ^ 2) =
        ∑ k ∈ range K, ∑ j ∈ range K, (G k j).re := by
    have hterm (n : ℕ) (k j : ℕ) :
        (additivePhase ((k : ℝ) * f n) * star (additivePhase ((j : ℝ) * f n))).re =
          (additivePhase (((k : ℝ) - j) * f n)).re := by
      change (additivePhase _ * conjugate (additivePhase _)).re = _
      rw [phase_conj, ← phase_add, sub_mul, sub_eq_add_neg]
    simp only [F, norm_sq_as_mul_conj, conjugate, star_sum, Finset.sum_mul,
      Finset.mul_sum, Complex.re_sum, hterm, G]
    rw [sum_comm (s := initialSegment N), sum_comm (s := range K) (t := range K)]
    apply sum_congr rfl
    intro k _
    rw [sum_comm (s := initialSegment N)]
  have hu (k : ℕ) (hk : k ∈ range K) :
      (∑ j ∈ range K, (G k j).re) ≤ (K : ℝ) * ((N : ℝ) / (16 * M)) + N := by
    rw [← sum_erase_add _ _ hk, hdiag]
    gcongr
    calc
      _ ≤ ∑ _j ∈ (range K).erase k, (N : ℝ) / (16 * M) :=
        sum_le_sum fun j hj => hG k j hk (mem_of_mem_erase hj) (ne_of_mem_erase hj)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (card_le_card (erase_subset k (range K))).trans_eq (card_range K)
  have hupper := sum_le_sum hu
  rw [sum_const, nsmul_eq_mul, card_range, ← hexp] at hupper
  have hdiag' : (N : ℝ) ≤ (K : ℝ) * ((N : ℝ) / (16 * M)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (show 0 < 16 * M by positivity)).mpr
    simpa only [mul_comm (N : ℝ)] using mul_le_mul_of_nonneg_right hlo hN0.le
  have hbound := hlower.trans (hupper.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hdiag' _) hK.le))
  have hpositive : 0 < (N : ℝ) * (K : ℝ) ^ 2 / M := by positivity
  ring_nf at hbound hpositive
  linarith

private theorem large_fiber {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (hm : ∀ n ∈ S, f n ∈ T) (hT : T.Nonempty)
    (B : ℝ) (hB : 0 < B) (hcard : (T.card : ℝ) ≤ B) :
    ∃ b ∈ T, (S.card : ℝ) / B ≤ ((S.filter (fun n => f n = b)).card : ℝ) := by
  apply exists_le_card_fiber_of_nsmul_le_card_of_maps_to hm hT
  rw [nsmul_eq_mul]
  calc
    _ ≤ B * ((S.card : ℝ) / B) := by gcongr
    _ = _ := by field_simp

private theorem common_denominator (S : Finset ℕ) (P Q e : ℝ) (f : ℕ → ℝ)
    (hQ : 1 ≤ Q) (hcard : P / Q ≤ (S.card : ℝ))
    (hhit : ∀ p ∈ S, ∃ (a : ℤ) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ Q ∧
      |f p - (a : ℝ) / b| ≤ e) :
    ∃ (d : ℕ) (U : Finset ℕ), 0 < d ∧ (d : ℝ) ≤ Q ∧ U ⊆ S ∧
      P / Q ^ 2 ≤ (U.card : ℝ) ∧
      ∀ p ∈ U, ∃ a : ℤ, |(d : ℝ) * f p - a| ≤ Q * e := by
  classical
  have hQ0 : 0 < Q := by linarith
  choose! a b hb hbQ hbErr using hhit
  let T := initialSegment ⌊Q⌋₊
  have hm : ∀ p ∈ S, b p ∈ T := by
    intro p hp
    exact mem_Icc.mpr ⟨hb p hp, Nat.le_floor (hbQ p hp)⟩
  have hT : T.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hQ)⟩⟩
  have hTc : (T.card : ℝ) ≤ Q := by rw [initialSegment_card]; exact Nat.floor_le hQ0.le
  obtain ⟨d, hd, hU⟩ := large_fiber S T b hm hT Q hQ0 hTc
  have hd0 := (mem_Icc.mp hd).1
  have hdQ := (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le hQ0.le)
  refine ⟨d, S.filter (fun p => b p = d), hd0, hdQ, filter_subset _ _, ?_, ?_⟩
  · rw [pow_two, ← div_div]
    exact (div_le_div_of_nonneg_right hcard hQ0.le).trans hU
  · intro p hp
    obtain ⟨hp, hpd⟩ := mem_filter.mp hp
    have h := hbErr p hp
    rw [hpd] at h
    refine ⟨a p, ?_⟩
    calc
      _ = (d : ℝ) * |f p - (a p : ℝ) / d| := by
        have hdne : (d : ℝ) ≠ 0 := by positivity
        have hh : (d : ℝ) * (f p - (a p : ℝ) / d) = (d : ℝ) * f p - a p := by
          field_simp
        rw [← hh, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
      _ ≤ _ := by gcongr

private theorem separated_hits (S : Finset ℕ) (L : ℝ)
    (hL : 2 ≤ L) (hc : L ≤ (S.card : ℝ)) :
    ∃ u ∈ S, ∃ v ∈ S, L / 2 ≤ (v : ℝ) - u := by
  have hS : S.Nonempty := card_pos.mp (by
    by_contra! h
    have hzero : S.card = 0 := by omega
    simp [hzero] at hc
    linarith)
  let u := S.min' hS
  let v := S.max' hS
  refine ⟨u, min'_mem _ _, v, max'_mem _ _, ?_⟩
  have hcard : S.card ≤ (Icc u v).card := card_le_card fun n hn =>
    mem_Icc.mpr ⟨min'_le _ _ hn, le_max' _ _ hn⟩
  have huv : u ≤ v := min'_le _ _ (max'_mem _ _)
  rw [Nat.card_Icc, show v + 1 - u = v - u + 1 by omega] at hcard
  have hreal : (S.card : ℝ) ≤ (v : ℝ) - u + 1 := by
    have hh : (S.card : ℝ) ≤ ((v - u + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    simpa [Nat.cast_sub huv] using hh
  linarith

private theorem power_gap (i : ℕ) (hi : 0 < i) (P u v : ℝ)
    (hP : 0 ≤ P) (hu : P ≤ u) (huv : u ≤ v) :
    P ^ (i - 1) * (v - u) ≤ v ^ i - u ^ i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  simp only [Nat.succ_sub_one, pow_succ]
  calc
    _ ≤ u ^ j * (v - u) := by gcongr
    _ = u ^ j * v - u ^ j * u := by ring
    _ ≤ _ := by
      have hu0 := hP.trans hu
      have hv0 := hu0.trans huv
      gcongr

open Polynomial ScalarLeadingSpec in
private theorem coarse_approximation (i : ℕ) (hi : 1 ≤ i) :
    ∃ (C : ℝ) (A : ℕ), 1 ≤ C ∧
    ∀ (U : Finset ℕ) (P Q H α : ℝ) (d : ℕ), 1 ≤ P → 1 ≤ Q →
      1024 * Q ^ 4 ≤ H → 0 < d → (d : ℝ) ≤ Q →
      P / Q ^ 2 ≤ (U.card : ℝ) →
      (∀ p ∈ U, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p ∈ U, ∃ a : ℤ, |(d : ℝ) * ((p : ℝ) ^ i * α) - a| ≤ Q ^ 2 / H ^ i) →
      ∃ (a : ℤ) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ C * Q ^ A ∧
        |α - (a : ℝ) / b| ≤ C * Q ^ A / P ^ i := by
  obtain ⟨C, A, hC, hW⟩ := ScalarLeading.scalarLeadingCoefficient i hi
  refine ⟨max 1 (34 * (C * 32 ^ A)), 2 * A + 3, le_max_left _ _, ?_⟩
  intro U P Q H α d hP hQ hH hd hdQ hsize hband hhit
  have hQ0 : 0 < Q := by linarith
  have hH1 : 1 ≤ H := by
    have hh := one_le_pow₀ hQ (n := 4)
    linarith
  let N := ⌊2 * P⌋₊
  have hNP : P ≤ (N : ℝ) := by
    have hh := Nat.lt_floor_add_one (2 * P)
    dsimp [N]
    linarith
  have hN0 : 0 < N := by
    have hh : (0 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast hh
  have hsub : U ⊆ initialSegment N := by
    intro p hp
    refine mem_Icc.mpr ⟨?_, Nat.le_floor (hband p hp).2⟩
    exact_mod_cast hP.trans (hband p hp).1
  have hdens : (N : ℝ) / (2 * Q ^ 2) ≤ U.card := by
    refine le_trans ?_ hsize
    rw [← div_div]
    gcongr
    have hh := Nat.floor_le (show 0 ≤ 2 * P by positivity)
    dsimp [N]
    linarith
  have hsmall : Q ^ 2 / H ^ i ≤ 1 / (512 * (2 * Q ^ 2)) := by
    have hHp : H ≤ H ^ i := by simpa using pow_le_pow_right₀ hH1 hi
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ = 1024 * Q ^ 4 := by ring
      _ ≤ H ^ i := hH.trans hHp
      _ = _ := (one_mul _).symm
  obtain ⟨k, hk, hkQ, hkAvg⟩ := shortArc_frequency N U (2 * Q ^ 2) (Q ^ 2 / H ^ i)
    (fun n => (d : ℝ) * ((n : ℝ) ^ i * α)) hN0 (by linarith [one_le_pow₀ hQ (n := 2)])
    hsmall hsub hdens hhit
  let δ := 1 / (32 * Q ^ 2)
  let F := Polynomial.monomial i ((k : ℝ) * d * α)
  have hAvg : δ ≤ ‖finiteAverage (initialSegment N)
      (fun n => additivePhase (F.eval (n : ℝ)))‖ := by
    have hδ : δ = 1 / (16 * (2 * Q ^ 2)) := by dsimp [δ]; ring
    rw [hδ, show (fun n : ℕ => additivePhase (F.eval (n : ℝ))) =
        (fun n : ℕ => additivePhase ((k : ℝ) * ((d : ℝ) * ((n : ℝ) ^ i * α)))) by
      funext n
      simp only [F, eval_monomial]
      congr 1
      ring]
    exact hkAvg
  obtain ⟨q, hq, hqQ, hqErr⟩ := hW F N δ (natDegree_monomial_le _) hN0
    (by dsimp [δ]; positivity) hAvg
  let w : ℤ := (q : ℤ) * k * d
  have hw : w ≠ 0 := by dsimp [w]; positivity
  have hwR : ((w : ℤ) : ℝ) = (q : ℝ) * k * d := by simp [w]
  have hbR : (w.natAbs : ℝ) = |(w : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  let z := round ((w : ℝ) * α)
  let a := if 0 ≤ w then z else -z
  have hb : 0 < w.natAbs := Int.natAbs_pos.mpr hw
  have hb0 : 0 < (w.natAbs : ℝ) := by exact_mod_cast hb
  have hδpow : C / δ ^ A = C * 32 ^ A * Q ^ (2 * A) := by
    dsimp [δ]
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one, mul_pow, ← pow_mul]
    ring
  rw [hδpow] at hqQ hqErr
  refine ⟨a, w.natAbs, hb, ?_, ?_⟩
  · rw [hbR, hwR, abs_mul, abs_mul, abs_of_nonneg (a := (q : ℝ)) (Nat.cast_nonneg q),
      abs_of_nonneg (a := (d : ℝ)) (Nat.cast_nonneg d)]
    calc
      _ ≤ (C * 32 ^ A * Q ^ (2 * A)) * (17 * (2 * Q ^ 2)) * Q := by gcongr
      _ = (34 * (C * 32 ^ A)) * Q ^ (2 * A + 3) := by rw [pow_add]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have herr : |(w : ℝ) * α - (z : ℝ)| ≤ C * 32 ^ A * Q ^ (2 * A) / (N : ℝ) ^ i := by
      rw [hwR, mul_assoc (q : ℝ)]
      simpa only [integerDistance, F, coeff_monomial, ite_true, z, hwR, mul_assoc] using hqErr
    have hscale : |α - (a : ℝ) / w.natAbs| * (w.natAbs : ℝ) =
        |(w : ℝ) * α - (z : ℝ)| := by
      have hcancel : (((a : ℝ) / w.natAbs - α) * (w.natAbs : ℝ)) =
          (a : ℝ) - (w.natAbs : ℝ) * α := by field_simp
      rw [abs_sub_comm α, show |(a : ℝ) / w.natAbs - α| * (w.natAbs : ℝ) =
          |((a : ℝ) / w.natAbs - α) * (w.natAbs : ℝ)| by rw [abs_mul, abs_of_nonneg hb0.le],
          hcancel, hbR]
      by_cases hsgn : 0 ≤ w
      · dsimp only [a]
        rw [ite_eq_left hsgn, abs_of_nonneg (a := (w : ℝ)) (by exact_mod_cast hsgn), abs_sub_comm]
      · dsimp only [a]
        rw [ite_eq_right hsgn, Int.cast_neg, abs_of_neg (a := (w : ℝ)) (by exact_mod_cast lt_of_not_ge hsgn)]
        congr 1
        ring
    calc
      _ ≤ |α - (a : ℝ) / w.natAbs| * (w.natAbs : ℝ) := le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hb)
      _ = _ := hscale
      _ ≤ _ := herr
      _ ≤ _ := by
        apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr)
        have hh : C * 32 ^ A ≤ max 1 (34 * (C * 32 ^ A)) := by
          refine le_trans ?_ (le_max_right _ _)
          nlinarith [show 0 ≤ C * 32 ^ A by positivity]
        exact mul_le_mul hh (pow_le_pow_right₀ hQ (by omega)) (by positivity) (by positivity)

private theorem refine_approximation (i : ℕ) (hi : 0 < i)
    (U : Finset ℕ) (P Q H D α : ℝ) (d b : ℕ) (a : ℤ)
    (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hQD : Q ≤ D) (h2D : (2 : ℝ) ^ i ≤ D)
    (hP : 10 * D ^ 6 ≤ P) (hd : 0 < d) (hdQ : (d : ℝ) ≤ Q)
    (hb : 0 < b) (hbD : (b : ℝ) ≤ D)
    (hsize : P / Q ^ 2 ≤ (U.card : ℝ))
    (hband : ∀ p ∈ U, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P)
    (hhit : ∀ p ∈ U, ∃ z : ℤ, |(d : ℝ) * ((p : ℝ) ^ i * α) - z| ≤ Q ^ 2 / H ^ i)
    (hcoarse : |α - (a : ℝ) / b| ≤ D / P ^ i) :
    |α - (a : ℝ) / b| ≤ 20 * D ^ 8 / (P * H) ^ i := by
  classical
  have hD : 1 ≤ D := hQ.trans hQD
  have hD0 : 0 < D := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hH0 : 0 < H := by linarith
  have hQ0 : 0 < Q := by linarith
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast hb
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  let η := α - (a : ℝ) / b
  let E := (b : ℝ) * Q ^ 2 / H ^ i
  -- Multiplying by both denominators places the errors near integers.
  choose! z hz using hhit
  let w (p : ℕ) : ℤ := (b : ℤ) * z p - (d : ℤ) * a * (p : ℤ) ^ i
  have hw (p : ℕ) (hp : p ∈ U) :
      |(d : ℝ) * b * (p : ℝ) ^ i * η - w p| ≤ E := by
    have hh := mul_le_mul_of_nonneg_left (hz p hp) hb0.le
    rw [← abs_of_nonneg (a := (b : ℝ)) hb0.le, ← abs_mul, abs_of_nonneg hb0.le] at hh
    have heq : (d : ℝ) * b * (p : ℝ) ^ i * η - w p =
        (b : ℝ) * ((d : ℝ) * ((p : ℝ) ^ i * α) - z p) := by
      dsimp [η, w]
      push_cast
      field_simp
      ring
    rw [heq]
    simpa only [E, mul_div_assoc] using hh
  have hE : E ≤ D ^ 3 := calc
    E ≤ (b : ℝ) * Q ^ 2 / 1 :=
      div_le_div_of_nonneg_left (by positivity) one_pos (one_le_pow₀ hH)
    _ ≤ D * D ^ 2 := by rw [div_one]; gcongr
    _ = _ := by ring
  let R := 2 * D ^ 4
  let T := Icc (Int.ceil (-R)) (Int.floor R)
  have hm (p : ℕ) (hp : p ∈ U) : w p ∈ T := by
    let X := (d : ℝ) * b * (p : ℝ) ^ i * η
    have hx : |X| ≤ D ^ 4 := by
      dsimp [X]
      simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d),
        abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b),
        abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) i)]
      calc
        _ ≤ Q * D * (2 * P) ^ i * (D / P ^ i) := by gcongr; exact (hband p hp).2
        _ = Q * D * 2 ^ i * D := by rw [mul_pow]; field_simp
        _ ≤ D * D * D * D := by gcongr
        _ = _ := by ring
    have hh : |(w p : ℝ)| ≤ |X| + E := by
      calc
        _ = |X - (X - (w p : ℝ))| := by rw [sub_sub_cancel]
        _ ≤ |X| + |X - (w p : ℝ)| := abs_sub _ _
        _ ≤ _ := add_le_add_right (hw p hp) _
    have hpow : D ^ 3 ≤ D ^ 4 := pow_le_pow_right₀ hD (by decide)
    change w p ∈ Icc (Int.ceil (-R)) (Int.floor R)
    rw [mem_Icc, Int.ceil_le, Int.le_floor, ← abs_le]
    dsimp [R]
    linarith
  have hT : T.Nonempty := ⟨0, by simp [T, Int.ceil_le, Int.le_floor, R, pow_nonneg hD0.le]⟩
  have hTcard : (T.card : ℝ) ≤ 5 * D ^ 4 := by
    have hh := card_integer_interval (-R) R (by dsimp [R]; linarith [show 0 ≤ D ^ 4 by positivity])
    have hh' := one_le_pow₀ hD (n := 4)
    dsimp [T, R] at *
    linarith
  obtain ⟨k, _, hk⟩ := large_fiber U T w hm hT (5 * D ^ 4) (by positivity) hTcard
  let L := P / (5 * D ^ 6)
  have hL : 2 ≤ L := by apply (le_div_iff₀ (by positivity)).mpr; linarith only [hP]
  have hc : L ≤ ((U.filter (fun p => w p = k)).card : ℝ) := calc
    L = (P / D ^ 2) / (5 * D ^ 4) := by dsimp [L]; field_simp
    _ ≤ _ := by
      apply le_trans _ hk
      gcongr
      exact (div_le_div_of_nonneg_left hP0.le (by positivity) (by gcongr)).trans hsize
  obtain ⟨u, hu, v, hv, huv⟩ := separated_hits _ L hL hc
  obtain ⟨hu, hwu⟩ := mem_filter.mp hu
  obtain ⟨hv, hwv⟩ := mem_filter.mp hv
  have hgap := power_gap i hi P (u : ℝ) (v : ℝ) hP0.le (hband u hu).1 (by linarith)
  have hgap' : P ^ i / (10 * D ^ 6) ≤ (v : ℝ) ^ i - (u : ℝ) ^ i := calc
    _ = P ^ (i - 1) * (L / 2) := by
      have hpi : i - 1 + 1 = i := by omega
      conv_lhs => rw [← hpi, pow_succ]
      dsimp [L]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left huv (by positivity)).trans hgap
  have hdiff : (d : ℝ) * b * ((v : ℝ) ^ i - (u : ℝ) ^ i) * |η| ≤ 2 * E := by
    have h1 := hw u hu
    have h2 := hw v hv
    rw [hwu] at h1
    rw [hwv] at h2
    have hp : 0 ≤ (d : ℝ) * b * ((v : ℝ) ^ i - (u : ℝ) ^ i) :=
      mul_nonneg (by positivity) (le_trans (by positivity) hgap')
    rw [← abs_of_nonneg hp, ← abs_mul]
    have heq : (d : ℝ) * b * ((v : ℝ) ^ i - (u : ℝ) ^ i) * η =
        ((d : ℝ) * b * (v : ℝ) ^ i * η - k) -
        ((d : ℝ) * b * (u : ℝ) ^ i * η - k) := by ring
    rw [heq]
    linarith [abs_sub ((d : ℝ) * b * (v : ℝ) ^ i * η - k)
      ((d : ℝ) * b * (u : ℝ) ^ i * η - k)]
  have hmain : (b : ℝ) * (P ^ i / (10 * D ^ 6)) * |η| ≤ 2 * E := by
    refine le_trans ?_ hdiff
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hh : (b : ℝ) ≤ (d : ℝ) * b := by simpa using mul_le_mul_of_nonneg_right hd1 hb0.le
    exact mul_le_mul hh hgap' (by positivity) (by positivity)
  change |η| ≤ _
  rw [mul_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  dsimp [E] at hmain
  have hmain' : |η| * (P ^ i * H ^ i) ≤ 20 * D ^ 6 * Q ^ 2 := by
    have hfactor : 0 ≤ 10 * D ^ 6 * H ^ i / (b : ℝ) := by positivity
    have hh := mul_le_mul_of_nonneg_right hmain hfactor
    convert hh using 1
    all_goals field_simp
    all_goals ring
  refine hmain'.trans ?_
  calc
    _ ≤ 20 * D ^ 6 * D ^ 2 := by gcongr
    _ = _ := by ring

private theorem exp_mul_pow_eventually_le {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) (A K : ℝ) (hA : 0 ≤ A) (r : ℕ) :
    ∀ᶠ x in l, K * (Real.exp (t x ^ A)) ^ r ≤ Real.exp (t x ^ (A + 1)) := by
  filter_upwards [ht.eventually_ge_atTop (max 1 (max K 0 + r))] with x hx
  have hx1 := (le_max_left _ _).trans hx
  have hxr : max K 0 + (r : ℝ) ≤ t x := (le_max_right _ _).trans hx
  have hp : 1 ≤ t x ^ A := Real.one_le_rpow hx1 hA
  have hK : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  calc
    _ ≤ Real.exp K * (Real.exp (t x ^ A)) ^ r :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    _ = Real.exp (K + r * t x ^ A) := by rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [Real.rpow_add (by linarith : 0 < t x), Real.rpow_one]
      have hdiff := mul_le_mul_of_nonneg_right hxr (zero_le_one.trans hp)
      nlinarith [mul_le_mul_of_nonneg_left hp (le_max_right K 0), le_max_left K 0]

open private log_h_ge_rpow from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant

theorem scalarEstimate : ScalarGluingSpec.scalarEstimateStatement := by
  intro i j hi hj c d A hc _ hA
  obtain ⟨C, r, hC, hcoarse⟩ := coarse_approximation i hi
  refine ⟨A + 2, by linarith, ?_⟩
  intro ι l t h P V α S hg hV hS
  let Q (x : ι) := Real.exp (t x ^ A)
  let D (x : ι) := Real.exp (t x ^ (A + 1))
  have hQD : ∀ᶠ x in l, Q x ≤ D x := by
    simpa [Q, D] using exp_mul_pow_eventually_le hg.1 A 1 hA.le 1
  have hCD : ∀ᶠ x in l, C * Q x ^ r ≤ D x :=
    exp_mul_pow_eventually_le hg.1 A C hA.le r
  have h2D : ∀ᶠ x in l, (2 : ℝ) ^ i ≤ D x := by
    simpa [D] using exp_mul_pow_eventually_le hg.1 A ((2 : ℝ) ^ i) hA.le 0
  have hbound : ∀ᶠ x in l, 20 * D x ^ 8 ≤ Real.exp (t x ^ (A + 2)) := by
    simpa only [D, show A + 1 + 1 = A + 2 by ring] using
      exp_mul_pow_eventually_le hg.1 (A + 1) 20 (by linarith) 8
  have hbig : ∀ᶠ x in l, Real.exp (t x ^ (A + 2)) ≤ h x ∧
      (1024 / c) * Q x ^ 4 ≤ h x := by
    have h₁ := log_h_ge_rpow hg (A + 2)
    have h₂ := log_h_ge_rpow hg (A + 1)
    filter_upwards [h₁, h₂, hg.2.1, exp_mul_pow_eventually_le hg.1 A (1024 / c) hA.le 4] with
      x h₁ h₂ hp h₃
    refine ⟨(Real.exp_le_exp.mpr h₁).trans_eq (Real.exp_log (by linarith)), ?_⟩
    exact h₃.trans ((Real.exp_le_exp.mpr h₂).trans_eq (Real.exp_log (by linarith [hp.1])))
  have hhp : ∀ᶠ x in l, h x ≤ P x := by
    filter_upwards [(tendsto_order.mp (Quant.comparison_length l t h P hg)).2 1 zero_lt_one,
      hg.2.1] with x hh hp
    exact le_of_lt ((div_lt_iff₀ (by linarith [hp.2])).mp hh |>.trans_eq (one_mul _))
  filter_upwards [hQD, hCD, h2D, hbound, hbig, hhp, hS, hV, hg.2.1, hg.1.eventually_ge_atTop 0] with
    x hQD hCD h2D hbound hbig hhp hS hV hp ht
  let H := V x / P x
  have hP0 : 0 < P x := by linarith [hp.2]
  have hHlow : c * h x ≤ H := by
    apply (le_div_iff₀ hP0).mpr
    have hpow : P x ≤ P x ^ j := by simpa using pow_le_pow_right₀ hp.2.le hj
    calc
      _ ≤ c * (h x * P x ^ j) := by rw [mul_assoc]; gcongr; linarith [hp.1]
      _ ≤ V x := hV.1
  have hH : 1024 * Q x ^ 4 ≤ H := by
    have hh := mul_le_mul_of_nonneg_left hbig.2 hc.le
    have he : c * ((1024 / c) * Q x ^ 4) = 1024 * Q x ^ 4 := by field_simp
    rw [he] at hh
    exact hh.trans hHlow
  have hQ : 1 ≤ Q x := Real.one_le_exp (Real.rpow_nonneg ht A)
  have hH1 : 1 ≤ H := by
    linarith [one_le_pow₀ hQ (n := 4)]
  have hD : 1 ≤ D x := hQ.trans hQD
  have hP : 10 * D x ^ 6 ≤ P x := calc
    _ ≤ 20 * D x ^ 8 := mul_le_mul (by norm_num) (pow_le_pow_right₀ hD (by decide)) (by positivity) (by norm_num)
    _ ≤ _ := hbound.trans (hbig.1.trans hhp)
  obtain ⟨m, U, hm, hmQ, hU, hsize, hhit⟩ := common_denominator (S x) (P x) (Q x)
    (Q x / H ^ i) (fun p => (p : ℝ) ^ i * α x) hQ hS.1
    (fun p hp => (hS.2 p hp).2.2)
  have hits : ∀ p ∈ U, ∃ a : ℤ, |(m : ℝ) * ((p : ℝ) ^ i * α x) - a| ≤ Q x ^ 2 / H ^ i := by
    simpa only [pow_two, mul_div_assoc] using hhit
  have band : ∀ p ∈ U, P x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P x :=
    fun p hp => ⟨(hS.2 p (hU hp)).1, (hS.2 p (hU hp)).2.1⟩
  obtain ⟨a, b, hb, hbQ, hbErr⟩ := hcoarse U (P x) (Q x) H (α x) m hp.2.le hQ hH hm hmQ
    hsize band hits
  have hDerr := (hbErr.trans (div_le_div_of_nonneg_right hCD (by positivity : 0 ≤ P x ^ i)))
  have hh := refine_approximation i hi U (P x) (Q x) H (D x) (α x) m b a
    hQ hH1 hQD h2D hP hm hmQ hb (hbQ.trans hCD) hsize band hits hDerr
  have hPH : P x * H = V x := by dsimp [H]; field_simp
  rw [hPH] at hh
  have hbFinal : (b : ℝ) ≤ Real.exp (t x ^ (A + 2)) := calc
    _ ≤ D x := hbQ.trans hCD
    _ ≤ D x ^ 8 := by simpa using pow_le_pow_right₀ hD (show 1 ≤ 8 by decide)
    _ ≤ 20 * D x ^ 8 := le_mul_of_one_le_left (by positivity) (by norm_num)
    _ ≤ _ := hbound
  exact ⟨a, b, hb, hbFinal, hh.trans (div_le_div_of_nonneg_right hbound (by rw [← hPH]; positivity))⟩

end LocalUniformity.ScalarGluing
