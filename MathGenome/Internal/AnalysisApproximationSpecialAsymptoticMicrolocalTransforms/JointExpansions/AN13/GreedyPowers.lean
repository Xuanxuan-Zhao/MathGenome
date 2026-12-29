import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D02_GREEDY_BLOCK
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.GreedyPowers

namespace JointExpansions.AN13

/-- A fixed integral block ratio lets us use strong induction at every index. -/
private lemma powerIteration (s C₀ C a e p : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (hc : 0 ≤ C) (he : e ≤ 0)
    (hexp : e * (1 / (L : ℝ)) + a * (1 - 1 / (L : ℝ)) + p ≤ e) :
    ∃ D : ℝ, 0 < D ∧ ∀ σ d : ℕ → ℝ, Antitone σ → (∀ i, 0 ≤ σ i) →
      (∀ i, 0 ≤ d i) → σ 0 = s →
      (∀ n : ℕ, 1 ≤ n → d n ≤ C₀ * (n : ℝ) ^ a) →
      (∀ m : ℕ, 1 ≤ m →
        σ (m + L*m) ≤ C * σ m ^ (1 / (L : ℝ)) *
          d m ^ (1 - 1 / (L : ℝ)) * (m : ℝ) ^ p) →
      ∀ n : ℕ, 1 ≤ n → σ n ≤ D * (n : ℝ) ^ e := by
  let δ := 1 / (L : ℝ)
  have hl : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hl0 : 0 < (L : ℝ) := by linarith
  have hd : 0 ≤ δ := by unfold δ; positivity
  have hd' : 2 * δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ hl0]
    linarith
  have hd1 : 0 ≤ 1 - δ := by linarith
  let T : ℝ := 2 * (1 + (L : ℝ))
  have ht : 0 < T := by unfold T; positivity
  have ht' : 0 < T ^ e := by positivity
  let A := max 1 C₀
  have ha : 1 ≤ A := le_max_left _ _
  have ha0 : 0 < A := zero_lt_one.trans_le ha
  let B := max 1 (max s (C*A) / T ^ e)
  have hb : 1 ≤ B := le_max_left _ _
  have hb0 : 0 < B := zero_lt_one.trans_le hb
  have bound : max s (C*A) ≤ B * T ^ e :=
    (div_le_iff₀ ht').mp (le_max_right _ _)
  have coeff : C * B * A ≤ B ^ 2 * T ^ e := by
    have h := (le_max_right _ _).trans bound
    nlinarith only [mul_le_mul_of_nonneg_left h hb0.le]
  refine ⟨B ^ 2, by positivity, ?_⟩
  intro σ d mono hs hd0 init width step n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    by_cases small : n < 1 + L
    · have hnT : (n : ℝ) ≤ T := by
        have : (n : ℝ) ≤ 1 + L := by exact_mod_cast small.le
        unfold T
        linarith
      calc
        σ n ≤ σ 0 := mono (Nat.zero_le _)
        _ = s := init
        _ ≤ B * T ^ e := (le_max_left _ _).trans bound
        _ ≤ B ^ 2 * (n : ℝ) ^ e := mul_le_mul (by nlinarith)
          (Real.rpow_le_rpow_of_nonpos hn0 hnT he) ht'.le (sq_nonneg _)
    let m := n / (1 + L)
    have hm : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).2 (by simp; omega)
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hmn : m + L*m ≤ n := by
      simpa only [add_mul, one_mul] using Nat.mul_div_le n (1 + L)
    have hlt : m < n := by have : 0 < L*m := by positivity
                           omega
    have hnT : (n : ℝ) ≤ T * m := by
      have aux : n ≤ 2 * (1 + L) * m := by
        have hmod := Nat.mod_lt n (show 0 < 1 + L by omega)
        have heq : n % (1+L) + (1+L)*m = n := Nat.mod_add_div _ _
        have hmul : 1 + L ≤ (1+L)*m := Nat.le_mul_of_pos_right _ hm
        rw [mul_assoc]
        omega
      unfold T
      exact_mod_cast aux
    have hσ : σ m ^ δ ≤ B * (m : ℝ) ^ (e * δ) := by
      refine (Real.rpow_le_rpow (hs _) (ih m hlt hm) hd).trans ?_
      rw [Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_mul hm0.le,
        ← Real.rpow_natCast_mul hb0.le]
      norm_num
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le hb hd').trans_eq (Real.rpow_one B)) (by positivity)
    have hw : d m ^ (1 - δ) ≤ A * (m : ℝ) ^ (a * (1 - δ)) := by
      have w := (width m hm).trans (mul_le_mul_of_nonneg_right
        (show C₀ ≤ A from le_max_right _ _) (by positivity))
      refine (Real.rpow_le_rpow (hd0 _) w hd1).trans ?_
      rw [Real.mul_rpow ha0.le (by positivity), ← Real.rpow_mul hm0.le]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le ha (sub_le_self 1 hd)).trans_eq
          (Real.rpow_one A)) (by positivity)
    calc
      σ n ≤ σ (m + L*m) := mono hmn
      _ ≤ C * σ m ^ δ * d m ^ (1 - δ) * (m : ℝ) ^ p := step m hm
      _ ≤ C * (B * (m : ℝ) ^ (e * δ)) * (A * (m : ℝ) ^ (a * (1 - δ))) *
          (m : ℝ) ^ p := by
            have := hd0 m
            gcongr
      _ = C * B * A * (m : ℝ) ^ (e * δ + a * (1 - δ) + p) := by
        rw [Real.rpow_add hm0, Real.rpow_add hm0]
        ring
      _ ≤ B ^ 2 * T ^ e * (m : ℝ) ^ e :=
        mul_le_mul coeff (Real.rpow_le_rpow_of_exponent_le hm1 hexp)
          (by positivity) (by positivity)
      _ = B ^ 2 * (T * m) ^ e := by rw [Real.mul_rpow ht.le hm0.le, mul_assoc]
      _ ≤ B ^ 2 * (n : ℝ) ^ e := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hn0 hnT he) (sq_nonneg _)

private lemma blockRatio {L m : ℕ} (hL : 2 ≤ L) (hm : 1 ≤ m) :
    m < L*m ∧ (m : ℝ) / ((L*m : ℕ) : ℝ) = 1 / (L : ℝ) := by
  constructor
  · nlinarith
  · have hl : 0 < (L : ℝ) := by positivity
    have hp : 0 < (m : ℝ) := by positivity
    rw [Nat.cast_mul]
    field_simp

theorem greedyPowersHilbert : Specs.JointExpansions.AN13.greedyPowersHilbert := by
  intro γ α C₀ s hg ha
  obtain ⟨D, hD, aux⟩ := powerIteration s C₀ (Real.sqrt 2 * γ⁻¹) (-α) (-α) 0 2
    le_rfl (by positivity) (by linarith) (by ring_nf; exact le_rfl)
  refine ⟨D, hD, ?_⟩
  intro 𝕜 _ X _ _ _ F V f run init width
  have conv := greedy_convergence 𝕜 F γ run.1 run.2.1 hg run.2.2.2.1
  have h := (conv.2.2.2.2 V f run).2.2.2
  refine aux _ _ h.1 (h.1.le_of_tendsto h.2)
    (conv.2.2.1.le_of_tendsto conv.2.2.2.1) init width ?_
  intro m hm
  obtain ⟨hlt, eq⟩ := blockRatio (L := 2) le_rfl hm
  simpa only [kolmogorovWidth, eq, Real.rpow_zero, mul_one] using
    (greedyBlockHilbert run m (2*m) m hm hlt).2

theorem greedyPowersBanach : Specs.JointExpansions.AN13.greedyPowersBanach := by
  intro γ α C₀ s hg ha η heta
  by_cases he : 0 ≤ -α + 1/2 + η
  · refine ⟨max 1 s, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro 𝕜 _ X _ _ _ F V f run init _ n hn
    have conv := greedy_convergence 𝕜 F γ run.1 run.2.1 hg run.2.2.2.1
    have h := (conv.2.2.2.2 V f run).2.2.2
    exact (h.1 (Nat.zero_le n)).trans (init.le.trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (by exact_mod_cast hn) he))))
  obtain ⟨L, hL⟩ := exists_nat_gt (max (2 : ℝ) ((1/2 + η) / η))
  have hl := (le_max_left _ _).trans hL.le
  have hl' : 2 ≤ L := by exact_mod_cast hl
  have hl0 : 0 < (L : ℝ) := by linarith
  have hr := (div_le_iff₀ heta).mp ((le_max_right _ _).trans hL.le)
  have hexp : (-α + 1/2 + η) * (1 / (L : ℝ)) + -α * (1 - 1 / (L : ℝ)) +
      1/2 ≤ -α + 1/2 + η := by
    field_simp
    linarith
  obtain ⟨D, hD, aux⟩ := powerIteration s C₀ (Real.sqrt 2 * γ⁻¹ * Real.sqrt L)
    (-α) (-α + 1/2 + η) (1/2) L hl' (by positivity) (le_of_not_ge he) hexp
  refine ⟨D, hD, ?_⟩
  intro 𝕜 _ X _ _ _ F V f run init width
  have conv := greedy_convergence 𝕜 F γ run.1 run.2.1 hg run.2.2.2.1
  have h := (conv.2.2.2.2 V f run).2.2.2
  refine aux _ _ h.1 (h.1.le_of_tendsto h.2)
    (conv.2.2.1.le_of_tendsto conv.2.2.2.1) init width ?_
  intro m hm
  obtain ⟨hlt, eq⟩ := blockRatio hl' hm
  refine (greedyBlockBanach run m (L*m) m hm hlt).2.trans_eq ?_
  rw [kolmogorovWidth, eq, Nat.cast_mul, Real.sqrt_mul hl0.le, Real.sqrt_eq_rpow (m : ℝ)]
  ring

end JointExpansions.AN13
