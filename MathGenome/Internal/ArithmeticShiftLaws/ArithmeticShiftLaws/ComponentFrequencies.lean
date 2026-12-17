import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ComponentFrequencies
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Stabilize
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterLattice
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import Batteries.Tactic.OpenPrivate

open Filter Module Matrix
open scoped BigOperators Topology

namespace ArithmeticShiftLaws

open ComponentFrequencySpec
open BackgroundSpec (HasPolynomialFrequencyGrowth)
open ComplexShiftLimits.LatticeSpec (ExponentVector)
open LocalUniformity (primesUpTo mem_primesUpTo)
open ShiftLimits.Phase (delta sqrt_delta_mul sqrt_delta_triangle)

noncomputable section

abbrev removeComponentFrequencies := @ComponentFrequencySpec.removeComponentFrequencies
abbrev FixedCharacterDistance := ComponentFrequencySpec.FixedCharacterDistance

open private extract_comparison_family delta_div_one from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Stabilize
open private twist_zero twist_sub delta_le_of_agree_above changeLevel_apply_nat
  sqrt_le_bound_add_one from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup

private theorem cutoff_le (q n : ℕ+) : (n : ℕ) ≤ ((q * n : ℕ+) : ℕ) :=
  Nat.le_mul_of_pos_left _ q.pos

theorem primeMassAtMultiple : primeMassAtMultipleStatement := by
  intro N q hN
  obtain ⟨C, hC, h⟩ := PrimeEstimates.weightedInterval
  have hNreal : Tendsto (fun j => ((N j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast q.pos
  have hx : ∀ᶠ j in atTop, (3 : ℝ) ≤ (N j : ℝ) := hNreal.eventually_ge_atTop 3
  have hz : Tendsto (fun j => (Real.log (q : ℝ) + C) / Real.log (N j : ℝ)) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp hNreal).const_div_atTop _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => by positivity
  filter_upwards [hx] with j hj
  have hn : (0 : ℝ) < (N j : ℝ) := by linarith
  have hle : (N j : ℝ) ≤ (q : ℝ) * (N j : ℝ) := by
    calc (N j : ℝ) = 1 * (N j : ℝ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast q.pos) hn.le
  have hb := le_of_abs_le (h (N j : ℝ) ((q : ℝ) * (N j : ℝ)) hj hle)
  rw [mul_div_cancel_right₀ _ hn.ne'] at hb
  apply (le_div_iff₀ (Real.log_pos (by linarith : 1 < (N j : ℝ)))).2
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun p hp => ?_).trans (by linarith [hb])
  have hp' : (N j : ℝ) < p := by
    have hs := Finset.mem_sdiff.mp hp
    exact lt_of_not_ge fun hpn =>
      hs.2 ((mem_primesUpTo _ _).mpr ⟨((mem_primesUpTo _ _).mp hs.1).1, hpn⟩)
  rw [one_div, div_eq_mul_inv, mul_comm _ ((p : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hn hp'.le) (by positivity)

private theorem primeCutoff (n : ℕ+) :
    primesUpTo (n : ℝ) = (Finset.Icc 1 (n : ℕ)).filter Nat.Prime := by
  simp [primesUpTo]

private theorem delta_multiple (q n : ℕ+) (f g : CompletePhase) :
    delta n f g ≤ delta (q * n : ℕ+) f g ∧
    delta (q * n : ℕ+) f g ≤ delta n f g +
      4 * ∑ p ∈ primesUpTo ((q : ℝ) * (n : ℝ)) \ primesUpTo (n : ℝ), 1 / (p : ℝ) := by
  have hcast : (q : ℝ) * (n : ℝ) = ((q * n : ℕ+) : ℝ) := by norm_cast
  have hs : primesUpTo (n : ℝ) ⊆ primesUpTo ((q : ℝ) * (n : ℝ)) := by
    rw [hcast, primeCutoff, primeCutoff]
    intro p hp
    obtain ⟨hp, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hhi.trans (cutoff_le q n)⟩, hprime⟩
  let g' (p : ℕ) := ‖(f p : ℂ) - (g p : ℂ)‖ ^ 2 / (p : ℝ)
  have addSum := Finset.sum_sdiff (f := g') hs
  have he : delta (q * n : ℕ+) f g = delta n f g +
      ∑ p ∈ primesUpTo ((q : ℝ) * (n : ℝ)) \ primesUpTo (n : ℝ), g' p := by
    rw [hcast, primeCutoff, primeCutoff] at addSum ⊢
    exact addSum.symm.trans (add_comm _ _)
  rw [he]
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by dsimp [g']; positivity), ?_⟩
  apply add_le_add_right
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have hnorm : ‖(f p : ℂ) - (g p : ℂ)‖ ≤ 2 := by
    simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (f p : ℂ) (g p : ℂ)
  calc
    g' p ≤ (2 : ℝ) ^ 2 / (p : ℝ) := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (Nat.cast_nonneg _)
    _ = 4 * (1 / (p : ℝ)) := by ring

private theorem eventually_delta_multiple (N : ℕ → ℕ+) (q : ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∀ᶠ j in atTop, ∀ f g : CompletePhase, delta (q * N j : ℕ+) f g ≤ delta (N j) f g + 4 := by
  filter_upwards [(primeMassAtMultiple N q hN).eventually_le_const (by norm_num : (0 : ℝ) < 1)]
    with j hj f g
  exact (delta_multiple q (N j) f g).2.trans (by linarith)

private theorem natHeight_scale_up (q n : ℕ+) {C D : ℕ} (h : C ≤ D) :
    (C : ℝ) * (n : ℝ) ^ C ≤ (D : ℝ) * ((q * n : ℕ+) : ℝ) ^ D := by
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hqn : (n : ℝ) ≤ ((q * n : ℕ+) : ℝ) := by exact_mod_cast cutoff_le q n
  exact mul_le_mul (by exact_mod_cast h)
    ((pow_le_pow_left₀ (by positivity) hqn C).trans (pow_le_pow_right₀ (hn.trans hqn) h))
    (by positivity) (Nat.cast_nonneg _)

private theorem natHeight_scale_down (q n : ℕ+) {C : ℕ} :
    (C : ℝ) * ((q * n : ℕ+) : ℝ) ^ C ≤
      ((C * (q : ℕ) ^ C + C : ℕ) : ℝ) * (n : ℝ) ^ (C * (q : ℕ) ^ C + C) := by
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  push_cast
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (pow_le_pow_right₀ hn (Nat.le_add_left _ _)) (by positivity) (by positivity)

theorem componentComparisonCutoff : componentComparisonCutoffStatement := by
  intro N q f d hN
  unfold CharacterDataSpec.IsCharacterComparisonAlong
  constructor
  · rintro ⟨⟨C, hC, hmod, hb⟩, hp⟩
    refine ⟨⟨C + 4, by omega, hmod.trans (by omega), ?_⟩, hp⟩
    filter_upwards [hb, eventually_delta_multiple N q hN] with j hj hd
    exact ⟨hj.1.trans (natHeight_scale_up q (N j) (Nat.le_add_right _ _)),
      (hd _ _).trans (by push_cast; exact add_le_add_left hj.2 _)⟩
  · rintro ⟨⟨C, hC, hmod, hb⟩, hp⟩
    let D := C * (q : ℕ) ^ C + C
    have hCD : C ≤ D := Nat.le_add_left _ _
    refine ⟨⟨D, hC.trans hCD, hmod.trans hCD, ?_⟩, hp⟩
    filter_upwards [hb] with j hj
    exact ⟨hj.1.trans (natHeight_scale_down q (N j)),
      ((delta_multiple q (N j) _ _).1.trans hj.2).trans (by exact_mod_cast hCD)⟩

private theorem comparison_multiple_up (q n : ℕ+) {f : CompletePhase} {C : ℕ}
    (hd : ∀ u v : CompletePhase, delta (q * n : ℕ+) u v ≤ delta n u v + 4)
    (h : ComparisonSucceeds n f C) : ComparisonSucceeds (q * n) f (C + 4) := by
  rcases h with ⟨hC, k, χ, t, hk, ht, hdist⟩
  exact ⟨by omega, k, χ, t, hk.trans (by omega),
    ht.trans (natHeight_scale_up q n (Nat.le_add_right _ _)),
    (hd _ _).trans (by push_cast; exact add_le_add_left hdist _)⟩

private theorem comparison_multiple_down (q n : ℕ+) {f : CompletePhase} {C : ℕ}
    (h : ComparisonSucceeds (q * n) f C) : ComparisonSucceeds n f (C * (q : ℕ) ^ C + C) := by
  rcases h with ⟨hC, k, χ, t, hk, ht, hd⟩
  have hCD : C ≤ C * (q : ℕ) ^ C + C := Nat.le_add_left _ _
  exact ⟨hC.trans hCD, k, χ, t, hk.trans hCD, ht.trans (natHeight_scale_down q n),
    ((delta_multiple q n _ _).1.trans hd).trans (by exact_mod_cast hCD)⟩

private theorem admissible_multiple {s : ℕ} (N : ℕ → ℕ+) (q : ℕ+)
    (v : ℕ → Fin s → CompletePhase) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    admissibleExponents (fun j => q * N j) v = admissibleExponents N v := by
  ext a
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨C * (q : ℕ) ^ C + C, hC.trans (Nat.le_add_left _ _),
      h.mono fun j hj => comparison_multiple_down q (N j) hj⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨C + 4, by omega, ?_⟩
    filter_upwards [h, eventually_delta_multiple N q hN] with j hj hd
    exact comparison_multiple_up q (N j) hd hj

private theorem polynomial_multiple {I : Type*} {N : ℕ → ℕ+} {t : ℕ → I → ℝ}
    (q : ℕ+) (h : HasPolynomialFrequencyGrowth N t) :
    HasPolynomialFrequencyGrowth (fun j => q * N j) t := by
  intro i
  obtain ⟨C, hC, h⟩ := h i
  refine ⟨C, hC, fun j => (h j).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast cutoff_le q (N j)) (by linarith)

private theorem polynomial_weighted_sum {I : Type*} [Fintype I] {N : ℕ → ℕ+}
    {t : ℕ → I → ℝ} (h : HasPolynomialFrequencyGrowth N t) (a : I → ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j, |∑ i, a i * t j i| ≤ D * (N j : ℝ) ^ D := by
  classical
  choose C hC hb using h
  let B := 1 + ∑ i, C i
  have hCi : ∀ i, C i ≤ B := by
    intro i
    exact (Finset.single_le_sum (fun k _ => (zero_le_one.trans (hC k))) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hB : 1 ≤ B := by
    dsimp [B]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => zero_le_one.trans (hC i))
  let D := max B (∑ i, |a i| * C i)
  refine ⟨D, hB.trans (le_max_left _ _), fun j => ?_⟩
  have hn : (1 : ℝ) ≤ (N j : ℝ) := by exact_mod_cast (N j).pos
  calc
    |∑ i, a i * t j i| ≤ ∑ i, |a i * t j i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (|a i| * C i) * (N j : ℝ) ^ D := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hb i j).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn ((hCi i).trans (le_max_left _ _)))
        (zero_le_one.trans (hC i)))) (abs_nonneg _)
    _ ≤ D * (N j : ℝ) ^ D := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem polynomial_linear {m s : ℕ} {N : ℕ → ℕ+} {r : ℕ → Fin m → ℝ}
    (h : HasPolynomialFrequencyGrowth N r) (S : (Fin m → ℝ) →ₗ[ℝ] (Fin s → ℝ)) :
    HasPolynomialFrequencyGrowth N (fun j => S (r j)) := by
  intro i
  obtain ⟨D, hD, hb⟩ := polynomial_weighted_sum h (fun k => S (Pi.single k 1) i)
  refine ⟨D, hD, fun j => ?_⟩
  change |S (r j) i| ≤ _
  rw [show S (r j) i = ∑ k, S (Pi.single k 1) i * r j k from ?_]
  · exact hb j
  · have he : (∑ k : Fin m, r j k • Pi.single k (1 : ℝ)) = r j := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← he, map_sum]
    simp [Finset.sum_apply, mul_comm]

private theorem polynomial_nat {N : ℕ → ℕ+} {t : ℕ → ℝ}
    (D : ℝ) (hD : 1 ≤ D) (h : ∀ j, |t j| ≤ D * (N j : ℝ) ^ D) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ j, |t j| ≤ (K : ℝ) * (N j : ℝ) ^ K := by
  obtain ⟨K, hK⟩ := exists_nat_ge D
  refine ⟨K, by exact_mod_cast hD.trans hK, fun j => (h j).trans ?_⟩
  rw [← Real.rpow_natCast]
  exact mul_le_mul hK (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (N j).pos) hK) (by positivity) (zero_le_one.trans (hD.trans hK))

private theorem twist_add' (s t : ℝ) : twist (s + t) = twist s * twist t := by
  apply ShiftLimits.Phase.ext_on_primes
  intro p _
  change Circle.exp ((s + t) * Real.log (p : ℝ)) =
    Circle.exp (s * Real.log (p : ℝ)) * Circle.exp (t * Real.log (p : ℝ))
  rw [add_mul, Circle.exp_add]

private def twistHom : Multiplicative ℝ →* CompletePhase where
  toFun x := twist x.toAdd
  map_one' := twist_zero
  map_mul' x y := twist_add' x.toAdd y.toAdd

private theorem monomial_remove {s : ℕ} (v : Fin s → CompletePhase)
    (t : ℕ → Fin s → ℝ) (j : ℕ) (a : CharacterExponent (Fin s)) :
    characterMonomial (removeComponentFrequencies v t j) a =
      characterMonomial v a / twist (∑ i, (a i : ℝ) * t j i) := by
  have he (f : Fin s → CompletePhase) :
      characterMonomial f a = ∏ i, f i ^ a i :=
    Finsupp.prod_fintype a (fun i k => f i ^ k) (fun i => zpow_zero (f i))
  simp only [he, removeComponentFrequencies, ComponentFrequencySpec.removeComponentFrequencies,
    div_zpow, Finset.prod_div_distrib]
  congr 1
  rw [show twist (∑ i, (a i : ℝ) * t j i) =
    twistHom (∏ i, Multiplicative.ofAdd ((a i) • t j i)) by
      change twist _ = twist (Multiplicative.toAdd (∏ i, Multiplicative.ofAdd _))
      rw [← ofAdd_sum]
      simp [zsmul_eq_mul]]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact (map_zpow twistHom (Multiplicative.ofAdd (t j i)) (a i)).symm

private theorem delta_div_right (N : ℕ) (f g z : CompletePhase) :
    delta N (f / z) (g / z) = delta N f g := by
  rw [← delta_div_one, ← delta_div_one N f g, div_div_div_cancel_right]

private theorem distance_remove (N : ℕ → ℕ+) {f : ℕ → CompletePhase} {t : ℕ → ℝ}
    (h : FixedCharacterDistance N f t) :
    FixedCharacterDistance N (fun j => f j / twist (t j)) (fun _ => 0) := by
  obtain ⟨q, χ, B, hB⟩ := h
  refine ⟨q, χ, B, ?_⟩
  filter_upwards [hB] with j hj
  change delta (N j) (f j / twist (t j)) (characterStar χ * twist 0) ≤ B
  change delta (N j) (f j) (characterStar χ * twist (t j)) ≤ B at hj
  rw [← delta_div_right (N j) (f j) (characterStar χ * twist (t j)) (twist (t j))] at hj
  change delta (N j) (f j / twist (t j)) (characterStar χ * ShiftLimits.Phase.twist 0) ≤ B
  rw [twist_zero, mul_one]
  simpa only [mul_div_cancel_right] using hj

theorem fixedCharacterDistanceAtMultiple : fixedCharacterDistanceAtMultipleStatement := by
  intro N q f t k χ B hN hB
  filter_upwards [hB, eventually_delta_multiple N q hN] with j hj hd
  exact (hd _ _).trans (add_le_add_left hj _)

private theorem fixed_multiple (N : ℕ → ℕ+) (q : ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    {f : ℕ → CompletePhase} {t : ℕ → ℝ} (h : FixedCharacterDistance N f t) :
    FixedCharacterDistance (fun j => q * N j) f t := by
  obtain ⟨k, χ, B, hB⟩ := h
  exact ⟨k, χ, B + 4, fixedCharacterDistanceAtMultiple N q f t k χ B hN hB⟩

private theorem fixed_implies_test {N : ℕ → ℕ+} {f : ℕ → CompletePhase} {t : ℕ → ℝ}
    (h : FixedCharacterDistance N f t) (hp : HasPolynomialFrequencyGrowth N (fun j (_ : Unit) => t j)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ j in atTop, ComparisonSucceeds (N j) (f j) C := by
  obtain ⟨q, χ, B, hB⟩ := h
  obtain ⟨D, hD, hd⟩ := hp ()
  obtain ⟨K, hK, hk⟩ := polynomial_nat D hD hd
  obtain ⟨L, hL⟩ := exists_nat_ge B
  let C := K + (q : ℕ) + L
  have hKC : K ≤ C := by dsimp [C]; omega
  refine ⟨C, hK.trans hKC, ?_⟩
  filter_upwards [hB] with j hj
  refine ⟨hK.trans hKC, q, χ, t j, by dsimp [C]; omega,
    (hk j).trans ?_, hj.trans (hL.trans (by exact_mod_cast (show L ≤ C by dsimp [C]; omega)))⟩
  simpa using natHeight_scale_up 1 (N j) hKC

private theorem restore_comparison (N : ℕ → ℕ+) {f : ℕ → CompletePhase} {t : ℕ → ℝ}
    (h : ∃ K : ℕ, 1 ≤ K ∧ ∀ j, |t j| ≤ (K : ℝ) * (N j : ℝ) ^ K) (C : ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ j, ComparisonSucceeds (N j) (f j / twist (t j)) C →
      ComparisonSucceeds (N j) (f j) D := by
  obtain ⟨K, hK, hk⟩ := h
  let D := C + K
  have hCD : C ≤ D := Nat.le_add_right _ _
  have hKD : K ≤ D := Nat.le_add_left _ _
  refine ⟨D, hK.trans hKD, fun j ⟨_, q, χ, r, hq, hr, hdist⟩ => ?_⟩
  refine ⟨hK.trans hKD, q, χ, r + t j, hq.trans hCD, ?_, ?_⟩
  · have hn : (1 : ℝ) ≤ (N j : ℝ) := by exact_mod_cast (N j).pos
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn hCD) (Nat.cast_nonneg (α := ℝ) C)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn hKD) (Nat.cast_nonneg (α := ℝ) K)
    calc
      |r + t j| ≤ |r| + |t j| := abs_add_le _ _
      _ ≤ (C : ℝ) * (N j : ℝ) ^ D + (K : ℝ) * (N j : ℝ) ^ D :=
        add_le_add (hr.trans h1) ((hk j).trans h2)
      _ = _ := by simp only [D, Nat.cast_add, add_mul]
  · change delta (N j) (f j) (characterStar χ * twist (r + t j)) ≤ (D : ℝ)
    rw [← delta_div_right (N j) _ _ (twist (t j)), twist_add', ← mul_assoc, mul_div_cancel_right]
    exact hdist.trans (by exact_mod_cast hCD)

private theorem fixed_zero_one (N : ℕ → ℕ+) :
    FixedCharacterDistance N (fun _ => 1) (fun _ => 0) := by
  refine ⟨1, 1, 0, Eventually.of_forall fun j => ?_⟩
  change delta (N j) 1 (characterStar (1 : DirichletCharacter ℂ 1) * ShiftLimits.Phase.twist 0) ≤ 0
  rw [characterStar_modulus_one, twist_zero, mul_one]
  simp [delta]

private theorem fixed_zero_div (N : ℕ → ℕ+) {f g : ℕ → CompletePhase}
    (hf : FixedCharacterDistance N f (fun _ => 0)) (hg : FixedCharacterDistance N g (fun _ => 0)) :
    FixedCharacterDistance N (fun j => f j / g j) (fun _ => 0) := by
  obtain ⟨q, χ, B, hf⟩ := hf
  obtain ⟨r, ψ, C, hg⟩ := hg
  let l : ℕ+ := q * r
  let dq : (q : ℕ) ∣ (l : ℕ) := dvd_mul_right _ _
  let dr : (r : ℕ) ∣ (l : ℕ) := dvd_mul_left _ _
  let η : DirichletCharacter ℂ (l : ℕ) := χ.changeLevel dq / ψ.changeLevel dr
  let K := max B 0 + max C 0 + 4 * (l : ℝ) + 3
  refine ⟨l, η, K ^ 2, ?_⟩
  filter_upwards [hf, hg] with j hj hk
  let x := characterStar χ
  let y := characterStar ψ
  let z := characterStar η
  change delta (N j) (f j) (x * ShiftLimits.Phase.twist 0) ≤ B at hj
  change delta (N j) (g j) (y * ShiftLimits.Phase.twist 0) ≤ C at hk
  change delta (N j) (f j / g j) (z * ShiftLimits.Phase.twist 0) ≤ K ^ 2
  simp only [twist_zero, mul_one] at hj hk ⊢
  have hd : delta (N j) (x / y) z ≤ 4 * (l : ℝ) := by
    apply delta_le_of_agree_above
    intro p hp _ hpl
    have hnd : ¬ p ∣ (l : ℕ) := fun h => (not_le_of_gt hpl) (Nat.le_of_dvd l.pos h)
    apply Subtype.ext
    change (↑(CharacterPhaseSpec.characterStar χ p / CharacterPhaseSpec.characterStar ψ p) : ℂ) =
      (CharacterPhaseSpec.characterStar η p : ℂ)
    rw [Circle.coe_div, characterStar_apply_prime χ p hp, characterStar_apply_prime ψ p hp,
      characterStar_apply_prime η p hp, ite_eq_right (fun h => hnd (h.trans dq)),
      ite_eq_right (fun h => hnd (h.trans dr)), ite_eq_right hnd]
    dsimp only [η]
    rw [div_eq_mul_inv (χ.changeLevel dq) (ψ.changeLevel dr), MulChar.mul_apply, MulChar.inv_apply_eq_inv',
      changeLevel_apply_nat dq _ hp hnd, changeLevel_apply_nat dr _ hp hnd, div_eq_mul_inv]
  have hmul : √(delta (N j) (f j / g j) (x / y)) ≤ √(delta (N j) (f j) x) +
      √(delta (N j) (g j) y) := by
    have h := sqrt_delta_mul (N j) (f j) (g j).conj x y.conj
    rw [ShiftLimits.Phase.delta_conj] at h
    simpa only [div_eq_mul_inv, ShiftLimits.Phase.conj] using h
  have h₁ := sqrt_le_bound_add_one (le_max_right B 0) (hj.trans (le_max_left B 0))
  have h₂ := sqrt_le_bound_add_one (le_max_right C 0) (hk.trans (le_max_left C 0))
  have h₃ := sqrt_le_bound_add_one (show 0 ≤ 4 * (l : ℝ) by positivity) hd
  have htri := sqrt_delta_triangle (N j) (f j / g j) (x / y) z
  exact (Real.sqrt_le_iff.mp (show √(delta (N j) (f j / g j) z) ≤ K by
    dsimp [K]
    linarith)).2

private theorem monomial_sub {I G : Type*} [CommGroup G] (f : I → G)
    (a b : CharacterExponent I) :
    characterMonomial f (a - b) = characterMonomial f a / characterMonomial f b := by
  apply eq_div_iff_mul_eq'.mpr
  rw [← characterMonomial_add, sub_add_cancel]

private def fixedExponentSubgroup {s : ℕ} (N : ℕ → ℕ+) (w : ℕ → Fin s → CompletePhase) :
    AddSubgroup (CharacterExponent (Fin s)) :=
  let P (a : CharacterExponent (Fin s)) :=
    FixedCharacterDistance N (fun j => characterMonomial (w j) a) (fun _ => 0)
  AddSubgroup.ofSub {a | P a}
    ⟨0, by
      change P 0
      have h0 : (fun j => characterMonomial (w j) 0) = fun _ => 1 :=
        funext fun j => characterMonomial_zero (w j)
      dsimp only [P]
      rw [h0]
      exact fixed_zero_one N⟩
    (fun a ha b hb => by
      rw [← sub_eq_add_neg]
      change FixedCharacterDistance N (fun j => characterMonomial (w j) (a - b)) (fun _ => 0)
      simpa only [monomial_sub] using fixed_zero_div N (show P a from ha) (show P b from hb))

private theorem fixed_on_basis {s m : ℕ} {Γ : Submodule ℤ (ExponentVector s)}
    (b : Basis (Fin m) ℤ Γ) (N : ℕ → ℕ+) (w : ℕ → Fin s → CompletePhase)
    (h : ∀ i, FixedCharacterDistance N
      (fun j => characterMonomial (w j)
        ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin s)).symm (b i : ExponentVector s))) (fun _ => 0)) :
    ∀ a : CharacterExponent (Fin s),
    Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin s) a ∈ Γ →
    FixedCharacterDistance N (fun j => characterMonomial (w j) a) (fun _ => 0) := by
  let e := Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin s)
  let A := fixedExponentSubgroup N w
  have hb : ∀ i, e.symm (b i : ExponentVector s) ∈ A := h
  intro a ha
  change a ∈ A
  let x : Γ := ⟨e a, ha⟩
  let L := e.symm.toLinearMap.comp Γ.subtype
  have he : (∑ i, (b.repr x i) • b i) = x := b.sum_repr x
  have hsum : (∑ i, (b.repr x i) • e.symm (b i : ExponentVector s)) = a := by
    simpa only [L, LinearMap.coe_comp, Function.comp_apply, map_sum, map_smul, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearEquiv.coe_coe, show (x : ExponentVector s) = e a from rfl, e.symm_apply_apply] using
      congrArg L he
  rw [← hsum]
  exact A.sum_mem fun i _ => A.zsmul_mem (hb i) _

theorem componentFrequencies : componentFrequenciesStatement := by
  classical
  intro s N v hN
  let e := Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin s)
  obtain ⟨φ, hφ, hs⟩ := stabilizeComparisonTests N (fun _ => v)
  change StabilizedComparisonTests (N ∘ φ) (fun _ => v) at hs
  obtain ⟨A, hA⟩ := admissibleSubgroup (N ∘ φ) (fun _ => v)
  change (A : Set _) = admissibleExponents (N ∘ φ) (fun _ => v) at hA
  let Γ : Submodule ℤ (ExponentVector s) := A.toIntSubmodule.comap e.symm.toLinearMap
  have hΓ (a : CharacterExponent (Fin s)) : e a ∈ Γ ↔ a ∈ A := by
    change e.symm (e a) ∈ A ↔ _
    rw [e.symm_apply_apply]
  obtain ⟨m, ⟨b⟩⟩ := CharacterLattice.basisExists Γ
  let a (i : Fin m) := e.symm (b i : ExponentVector s)
  have ha (i : Fin m) : a i ∈ admissibleExponents (N ∘ φ) (fun _ => v) := by
    rw [← hA]
    exact (hΓ _).mp (by simpa only [a, e.apply_symm_apply] using (b i).property)
  obtain ⟨ψ, d, hψ, hd, hheight⟩ := extract_comparison_family (N ∘ φ) (fun _ => v) a ha
  obtain ⟨hstable, hadm⟩ := stabilizedTestsSubsequence (N ∘ φ) (fun _ => v) ψ hs hψ
  let M := N ∘ φ ∘ ψ
  change admissibleExponents M (fun _ => v) = admissibleExponents (N ∘ φ) (fun _ => v) at hadm
  change IsCharacterComparisonFamily M (fun _ => v) a d at hd
  change HasPolynomialFrequencyGrowth M (fun j i => (d i).frequency j) at hheight
  have hM : Tendsto (fun j => (M j : ℕ)) atTop atTop := hN.comp (hφ.comp hψ).tendsto_atTop
  obtain ⟨_, S, hS, hzero⟩ := CharacterLattice.realBasisRightInverse b
  let t (j : ℕ) := S (fun i => (d i).frequency j)
  have ht : HasPolynomialFrequencyGrowth M t := polynomial_linear hheight S
  let w := removeComponentFrequencies v t
  have hb (i : Fin m) : FixedCharacterDistance M (fun j => characterMonomial (w j) (a i))
      (fun _ => 0) := by
    obtain ⟨C, _, _, hC⟩ := (hd i).1.1
    have hfix : FixedCharacterDistance M (fun _ => characterMonomial v (a i)) (d i).frequency :=
      ⟨(d i).modulus, (d i).character, C, hC.mono fun _ hj => hj.2⟩
    have he (j : ℕ) : (∑ k, (a i k : ℝ) * t j k) = (d i).frequency j := by
      have hj := congrArg (fun L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) => L (fun i => (d i).frequency j) i) hS
      simpa [CharacterLatticeSpec.realBasisMatrix, Matrix.mulVec, dotProduct, a, e, t] using hj
    simpa only [w, monomial_remove, he] using distance_remove M hfix
  have hpositive := fixed_on_basis b M w hb
  have hnegative (u : CharacterExponent (Fin s)) (hu : e u ∉ Γ) (C : ℕ) :
      ∀ᶠ j in atTop, ¬ ComparisonSucceeds (M j) (characterMonomial (w j) u) C := by
    obtain ⟨D, hD, hbound⟩ := polynomial_weighted_sum ht (fun i => (u i : ℝ))
    obtain ⟨K, hK, hnat⟩ := polynomial_nat D hD hbound
    obtain ⟨E, hE, hrestore⟩ := restore_comparison M
      (f := fun _ => characterMonomial v u) ⟨K, hK, hnat⟩ C
    have hnot : u ∉ admissibleExponents M (fun _ => v) := by
      rw [hadm, ← hA]
      exact fun h => hu ((hΓ _).mpr h)
    rcases hstable u E hE with hpos | hneg
    · exact (hnot ⟨E, hE, hpos⟩).elim
    · filter_upwards [hneg] with j hj hcomp
      exact hj (hrestore j (by simpa only [w, monomial_remove] using hcomp))
  refine ⟨φ ∘ ψ, Γ, m, b, d, S, t, hφ.comp hψ, hstable, hS, fun _ => rfl,
    fun hm => funext fun j => hzero hm _, fun q => ?_⟩
  refine ⟨polynomial_multiple q ht, ?_, ?_, ?_, ?_⟩
  · change admissibleExponents (fun j => q * M j) (fun _ => v) = _
    rw [admissible_multiple M q _ hM, hadm, ← hA]
    exact Set.ext fun u => (hΓ u).symm
  · exact fun i => ⟨(componentComparisonCutoff M q _ _ hM).mp (hd i).1, (hd i).2⟩
  · exact fun u hu => fixed_multiple M q hM (hpositive u hu)
  · intro u hu C
    filter_upwards [hnegative u hu (C * (q : ℕ) ^ C + C)] with j hj h
    exact hj (comparison_multiple_down q (M j) h)

theorem givenComponentFrequencies : givenComponentFrequenciesStatement := by
  classical
  intro s N v t hN ht hfix q
  let w := removeComponentFrequencies v t
  let A := fixedExponentSubgroup N w
  have hsingle (i : Fin s) : Finsupp.single i 1 ∈ A := by
    change FixedCharacterDistance N (fun j => characterMonomial (w j) (Finsupp.single i 1))
      (fun _ => 0)
    simpa [characterMonomial, CharacterDataSpec.characterMonomial, Finsupp.prod_single_index, w,
      removeComponentFrequencies, ComponentFrequencySpec.removeComponentFrequencies] using
      distance_remove N (hfix i)
  have hpos (u : CharacterExponent (Fin s)) :
      FixedCharacterDistance N (fun j => characterMonomial (w j) u) (fun _ => 0) := by
    change u ∈ A
    rw [← Finsupp.univ_sum_single u]
    apply A.sum_mem
    intro i _
    rw [show Finsupp.single i (u i) = u i • Finsupp.single i 1 by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    exact A.zsmul_mem (hsingle i) _
  refine ⟨polynomial_multiple q ht, ?_, fun u => fixed_multiple N q hN (hpos u)⟩
  change admissibleExponents (fun j => q * N j) (fun _ => v) = Set.univ
  rw [admissible_multiple N q _ hN]
  refine Set.eq_univ_of_forall fun u => ?_
  obtain ⟨C, hC, hc⟩ := fixed_implies_test (hpos u) (fun _ => ⟨1, le_rfl, by simp⟩)
  obtain ⟨D, hD, hd⟩ := polynomial_weighted_sum ht (fun i => (u i : ℝ))
  obtain ⟨K, hK, hk⟩ := polynomial_nat D hD hd
  obtain ⟨E, hE, he⟩ := restore_comparison N (f := fun _ => characterMonomial v u)
    ⟨K, hK, hk⟩ C
  exact ⟨E, hE, hc.mono fun j hj => he j (by simpa only [w, monomial_remove] using hj)⟩

end
end ArithmeticShiftLaws
