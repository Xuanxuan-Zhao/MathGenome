import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIterate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticImprove
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticInitial
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTranspose

namespace OrdinaryV89.SexticIterate

open LocalUniformity.Eisenstein
open SexticSieveDefs.Spec (hypothesisValue sieveNormValue)

private noncomputable abbrev benchmark (β A B : ℝ) : ℝ :=
  A + B ^ β + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) +
    A ^ (1 / 3 : ℝ) * B ^ (5 / 6 : ℝ)

theorem exponent_step : Spec.stepStatement := by
  intro S hS β hβ hβ₂ hH
  let τ : ℝ := (12 * β - 8) / (6 * β - 1)
  let β' : ℝ := 2 - 5 / (6 * β - 1)
  have hd : 0 < 6 * β - 1 := by linarith
  have hτ₁ : 1 ≤ τ := (le_div_iff₀ hd).2 (by linarith)
  have hτ₂ : τ ≤ 2 := (div_le_iff₀ hd).2 (by linarith)
  have hτβ : τ ≤ β' := by
    have hid : β' - τ = 1 / (6 * β - 1) := by
      dsimp [β', τ]
      field_simp [hd.ne']
      ring
    exact sub_nonneg.mp (hid ▸ (by positivity : 0 ≤ 1 / (6 * β - 1)))
  have hτd : τ * (6 * β - 1) = 12 * β - 8 := div_mul_cancel₀ _ hd.ne'
  have hβd : β' * (6 * β - 1) = 2 * (6 * β - 1) - 5 := by
    dsimp [β']
    rw [sub_mul, div_mul_cancel₀ _ hd.ne']
  have hmidexp : τ * (5 / 6) + 1 / 3 = β' := by
    apply mul_right_cancel₀ hd.ne'
    linear_combination (5 / 6 : ℝ) * hτd - hβd
  have hlastexp : τ * (1 - β) + (2 * β - 1) = β' := by
    apply mul_right_cancel₀ hd.ne'
    linear_combination (1 - β) * hτd - hβd
  obtain ⟨_, hImprove⟩ := SexticImprove.improve S hS β hβ hβ₂ hH
  change hypothesisValue S β'
  refine ⟨?_, ?_⟩
  · intro p hA hB
    exact ⟨(hH.1 p hA hB).1, by
      change 0 ≤ benchmark β' p.1 p.2
      have : 0 ≤ p.1 := by linarith
      have : 0 ≤ p.2 := by linarith
      positivity⟩
  intro ε hε
  obtain ⟨C, hC, hCbound⟩ := hImprove (ε / 3) (by positivity)
  refine ⟨3 * C, by positivity, ?_⟩
  rintro ⟨A, B⟩ (hA : 1 ≤ A) (hB : 1 ≤ B)
  change sieveNormValue S A B ≤ 3 * C * (2 * A * B) ^ ε * benchmark β' A B
  have hA₀ : 0 < A := by linarith
  have hB₀ : 0 < B := by linarith
  let T := max A (B ^ τ)
  have hAT : A ≤ T := le_max_left _ _
  have hBT : B ≤ T :=
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB hτ₁ :
      B ≤ B ^ τ).trans (le_max_right _ _)
  have hT : 1 ≤ T := hA.trans hAT
  have hT₀ : 0 < T := by linarith
  have hmid : (B ^ τ) ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) = B ^ β' := by
    rw [← Real.rpow_mul hB₀.le, ← Real.rpow_add hB₀, hmidexp]
  have htail : T ^ (1 - β) * B ^ (2 * β - 1) ≤ B ^ β' := calc
    _ ≤ (B ^ τ) ^ (1 - β) * B ^ (2 * β - 1) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _) (by linarith))
        (by positivity)
    _ = _ := by rw [← Real.rpow_mul hB₀.le, ← Real.rpow_add hB₀, hlastexp]
  have hterms : T + T ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) +
      T ^ (1 - β) * B ^ (2 * β - 1) ≤ 3 * benchmark β' A B := by
    have hn : 0 ≤ A ^ (1 / 3 : ℝ) * B ^ (5 / 6 : ℝ) := by positivity
    have hm : 0 ≤ A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) := by positivity
    have hb : 0 ≤ B ^ β' := by positivity
    by_cases hlarge : B ^ τ ≤ A
    · rw [show T = A from max_eq_left hlarge] at htail ⊢
      dsimp [benchmark]
      linarith
    · have hsmall : T = B ^ τ := max_eq_right (le_of_not_ge hlarge)
      have hrow : T ≤ B ^ β' := by
        rw [hsmall]
        exact Real.rpow_le_rpow_of_exponent_le hB hτβ
      rw [hsmall, hmid, ← hsmall]
      dsimp [benchmark]
      linarith
  let D := 2 * A * B
  have hD₀ : 0 < D := by dsimp [D]; positivity
  have hAD : A ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg hA₀.le (sub_nonneg.mpr hB)]
  have hBD : B ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg hB₀.le (sub_nonneg.mpr hA)]
  have hD : 1 ≤ D := hA.trans hAD
  have hDpow : D ≤ D ^ (2 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hD (show (1 : ℝ) ≤ 2 by norm_num)
  have hTD : T ≤ D ^ (2 : ℝ) :=
    max_le (hAD.trans hDpow)
      ((Real.rpow_le_rpow_of_exponent_le hB hτ₂).trans
        (Real.rpow_le_rpow hB₀.le hBD (by norm_num)))
  have hscale : 2 * T * B ≤ D ^ (3 : ℝ) := calc
    2 * T * B = T * (2 * B) := by ring
    _ ≤ D ^ (2 : ℝ) * D := by
      apply mul_le_mul hTD _ (by positivity) (by positivity)
      dsimp [D]
      nlinarith [mul_nonneg hB₀.le (sub_nonneg.mpr hA)]
    _ = D ^ (2 : ℝ) * D ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hD₀]; norm_num
  have hloss : (2 * T * B) ^ (ε / 3) ≤ D ^ ε := calc
    _ ≤ (D ^ (3 : ℝ)) ^ (ε / 3) :=
      Real.rpow_le_rpow (by positivity) hscale (by positivity)
    _ = _ := by rw [← Real.rpow_mul hD₀.le]; congr 1; ring
  calc
    sieveNormValue S A B ≤ sieveNormValue S T B :=
      SexticTranspose.monotonicity S A T B B hAT le_rfl
    _ ≤ C * (2 * T * B) ^ (ε / 3) *
        (T + T ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) + T ^ (1 - β) * B ^ (2 * β - 1)) :=
      hCbound ⟨(T, B), hBT⟩ hT hB
    _ ≤ C * D ^ ε * (3 * benchmark β' A B) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hloss hC.le) hterms
        (by positivity) (by positivity)
    _ = _ := by ring

private theorem exponent_gap {β : ℝ} (hβ : 7 / 6 < β) :
    0 < (2 - 5 / (6 * β - 1)) - 7 / 6 ∧
      (2 - 5 / (6 * β - 1)) - 7 / 6 ≤ (5 / 6) * (β - 7 / 6) := by
  have hd : 0 < 6 * β - 1 := by linarith
  have hg : 0 < β - 7 / 6 := by linarith
  have hid : (2 - 5 / (6 * β - 1)) - 7 / 6 = (5 * (β - 7 / 6)) / (6 * β - 1) := by
    field_simp [hd.ne']
    ring
  rw [hid]
  refine ⟨by positivity, (div_le_iff₀ hd).2 ?_⟩
  nlinarith [mul_nonneg hg.le (show 0 ≤ 6 * β - 1 - 6 by linarith)]

theorem exponent_convergence : Spec.convergenceStatement := by
  intro β hzero hsucc
  have hg (n : ℕ) : 7 / 6 < β n ∧
      β n - 7 / 6 ≤ (5 / 6 : ℝ) ^ n * (5 / 6) := by
    induction n with
    | zero => rw [hzero]; norm_num
    | succ n ih =>
      have ⟨hp, hle⟩ := exponent_gap ih.1
      rw [← hsucc n] at hp hle
      refine ⟨by linarith, hle.trans ?_⟩
      calc
        (5 / 6 : ℝ) * (β n - 7 / 6) ≤ (5 / 6) * ((5 / 6) ^ n * (5 / 6)) :=
          mul_le_mul_of_nonneg_left ih.2 (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hanti : StrictAnti β := strictAnti_nat_of_succ_lt fun n => by
    have h := (exponent_gap (hg n).1).2
    rw [← hsucc n] at h
    linarith [(hg n).1]
  refine ⟨fun n => ⟨(hg n).1, hzero ▸ hanti.antitone (Nat.zero_le n)⟩, hanti, ?_⟩
  have hlim : Filter.Tendsto (fun n : ℕ => 7 / 6 + (5 / 6 : ℝ) ^ n * (5 / 6))
      Filter.atTop (nhds (7 / 6)) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 5 / 6)
        (by norm_num : (5 / 6 : ℝ) < 1)).mul_const (5 / 6 : ℝ) |>.const_add (7 / 6)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (hg n).1.le) (fun n => by linarith [(hg n).2])

private theorem symmetric_benchmark (A B : ℝ) :
    benchmark 1 B A = benchmark 1 A B := by
  simp only [benchmark, Real.rpow_one]
  ring

private theorem benchmark_near_endpoint {A B β ε : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : B ≤ A) (hε : 0 < ε)
    (hβ : β - 7 / 6 ≤ ε / 2) :
    benchmark β A B ≤ 2 * (2 * A * B) ^ (ε / 2) * benchmark 1 A B := by
  have hA₀ : 0 < A := by linarith
  have hB₀ : 0 < B := by linarith
  let D := 2 * A * B
  let L := D ^ (ε / 2)
  have hBD : B ≤ D := by
    dsimp [D]
    nlinarith [mul_nonneg hB₀.le (sub_nonneg.mpr hA)]
  have hL : 1 ≤ L := Real.one_le_rpow (hB.trans hBD) (by positivity)
  have hmix : B ^ (7 / 6 : ℝ) ≤ A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) := calc
    _ = B ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hB₀]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hB₀.le hAB (by norm_num)) (by positivity)
  have hsmall : B ^ (β - 7 / 6) ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le hB hβ).trans
      (Real.rpow_le_rpow hB₀.le hBD (by positivity))
  have hpow : B ^ β ≤ L * benchmark 1 A B := calc
    _ = B ^ (β - 7 / 6) * B ^ (7 / 6 : ℝ) := by
      rw [← Real.rpow_add hB₀, sub_add_cancel]
    _ ≤ L * benchmark 1 A B := by
      refine mul_le_mul hsmall (hmix.trans ?_) (by positivity) (by positivity)
      simp only [benchmark, Real.rpow_one]
      have : 0 ≤ A ^ (1 / 3 : ℝ) * B ^ (5 / 6 : ℝ) := by positivity
      linarith
  have hrest : A + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) +
      A ^ (1 / 3 : ℝ) * B ^ (5 / 6 : ℝ) ≤ L * benchmark 1 A B := calc
    _ ≤ benchmark 1 A B := by simp only [benchmark, Real.rpow_one]; linarith
    _ ≤ _ := le_mul_of_one_le_left (by dsimp [benchmark]; positivity) hL
  change benchmark β A B ≤ 2 * L * benchmark 1 A B
  dsimp [benchmark] at hpow hrest ⊢
  linarith

theorem hypothesis_one : Spec.hypothesisOne := by
  intro S hS
  let β : ℕ → ℝ := Nat.rec 2 (fun _ t => 2 - 5 / (6 * t - 1))
  have hzero : β 0 = 2 := rfl
  have hsucc (n : ℕ) : β (n + 1) = 2 - 5 / (6 * β n - 1) := rfl
  obtain ⟨hrange, _, hlim⟩ := exponent_convergence β hzero hsucc
  have hiter (n : ℕ) : hypothesisValue S (β n) := by
    induction n with
    | zero => rw [hzero]; exact SexticInitial.hypothesis_two ∅ S hS
    | succ n ih =>
      rw [hsucc]
      exact exponent_step S hS (β n) (hrange n).1 (hrange n).2 ih
  refine ⟨?_, ?_⟩
  · intro p hA hB
    refine ⟨((hiter 0).1 p hA hB).1, ?_⟩
    change 0 ≤ benchmark 1 p.1 p.2
    have : 0 ≤ p.1 := by linarith
    have : 0 ≤ p.2 := by linarith
    positivity
  intro ε hε
  have hnear := hlim.eventually_lt tendsto_const_nhds (show (7 / 6 : ℝ) < 7 / 6 + ε / 2 by linarith)
  obtain ⟨n, hn⟩ := hnear.exists
  obtain ⟨C, hC, hbound⟩ := (hiter n).2 (ε / 2) (by positivity)
  have hordered (A B : ℝ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : B ≤ A) :
      sieveNormValue S A B ≤ (2 * C) * (2 * A * B) ^ ε * benchmark 1 A B := by
    have hA₀ : 0 < A := by linarith
    have hB₀ : 0 < B := by linarith
    let D := 2 * A * B
    have hD₀ : 0 < D := by dsimp [D]; positivity
    have hDpow : D ^ (ε / 2) * D ^ (ε / 2) = D ^ ε := by
      rw [← Real.rpow_add hD₀, add_halves]
    calc
      _ ≤ C * D ^ (ε / 2) * benchmark (β n) A B := hbound (A, B) hA hB
      _ ≤ C * D ^ (ε / 2) * (2 * D ^ (ε / 2) * benchmark 1 A B) :=
        mul_le_mul_of_nonneg_left
          (benchmark_near_endpoint hA hB hAB hε (by linarith)) (by positivity)
      _ = _ := by
        change _ = (2 * C) * D ^ ε * benchmark 1 A B
        rw [← hDpow]
        ring
  obtain ⟨K, hK, htranspose⟩ := SexticTranspose.transpose_bound S hS
  refine ⟨max 1 K * (2 * C), by positivity, ?_⟩
  rintro ⟨A, B⟩ (hA : 1 ≤ A) (hB : 1 ≤ B)
  change sieveNormValue S A B ≤ max 1 K * (2 * C) * (2 * A * B) ^ ε * benchmark 1 A B
  have hA₀ : 0 < A := by linarith
  have hB₀ : 0 < B := by linarith
  have hpos : 0 ≤ (2 * C) * (2 * A * B) ^ ε * benchmark 1 A B := by
    dsimp [benchmark]
    positivity
  have hfinish (k : ℝ) (hk : k ≤ max 1 K) :
      k * ((2 * C) * (2 * A * B) ^ ε * benchmark 1 A B) ≤
        max 1 K * (2 * C) * (2 * A * B) ^ ε * benchmark 1 A B := by
    convert mul_le_mul_of_nonneg_right hk hpos using 1
    ring
  rcases le_total B A with hab | hba
  · exact (hordered A B hA hB hab).trans (by simpa only [one_mul] using hfinish 1 (le_max_left _ _))
  · calc
      _ ≤ K * sieveNormValue S B A := htranspose A B hA hB
      _ ≤ K * ((2 * C) * (2 * A * B) ^ ε * benchmark 1 A B) := by
        rw [show 2 * A * B = 2 * B * A by ring, ← symmetric_benchmark A B]
        exact mul_le_mul_of_nonneg_left (hordered B A hB hA hba) hK.le
      _ ≤ _ := hfinish K (le_max_right _ _)

end OrdinaryV89.SexticIterate
