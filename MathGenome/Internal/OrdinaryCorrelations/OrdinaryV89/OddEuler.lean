import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OddEuler
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CharacterDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds

open LocalUniformity Finset Real

namespace OrdinaryV89.OddEuler

noncomputable section

abbrev oddCharacter := @OddEulerSpec.oddCharacter

theorem oddCharacterValues : OddEulerSpec.oddCharacterValues := by
  intro q _ _ χ n
  by_cases h : n.Coprime (q.lcm 2)
  · have hu := (ZMod.isUnit_iff_coprime n (q.lcm 2)).2 h
    have ho := Nat.coprime_two_right.1 (h.of_dvd_right (Nat.dvd_lcm_right q 2))
    obtain ⟨u, hu⟩ := hu
    simp only [ho, ite_true]
    change (oddCharacter χ) (n : ZMod (q.lcm 2)) = χ (n : ZMod q)
    unfold oddCharacter OddEulerSpec.oddCharacter
    rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd, hu, ZMod.cast_natCast]
    exact Nat.dvd_lcm_left q 2
  · rw [characterSequence_eq_zero _ _ (mt (ZMod.isUnit_iff_coprime _ _).1 h)]
    split_ifs with ho
    · symm
      apply characterSequence_eq_zero
      intro hu
      apply h
      exact (((ZMod.isUnit_iff_coprime n q).1 hu).mul_right
        (Nat.coprime_two_right.2 ho)).of_dvd_right
          (Nat.lcm_dvd (Nat.dvd_mul_right q 2) (Nat.dvd_mul_left 2 q))
    · rfl

/-- Express the odd summand using the induced character itself. -/
theorem summand_eq_induced {q : ℕ} [NeZero q] [NeZero (q.lcm 2)]
    (b : ArithmeticSequence) (χ : DirichletCharacter ℂ q) (v X : ℝ) (n : ℕ) :
    OddEulerSpec.summand b χ v X n =
      OddEulerSpec.twistedCoefficient b (oddCharacter χ) v n *
        (↑((n : ℝ) ^ (-1 - (Real.log X)⁻¹)) : ℂ) := by
  unfold OddEulerSpec.summand OddEulerSpec.twistedCoefficient oddCharacter
  rw [oddCharacterValues]
  by_cases h : Odd n <;> simp [h]

private theorem coefficient_bound {q : ℕ} [NeZero q] {b : ArithmeticSequence}
    (hb : OneBounded b) (χ : DirichletCharacter ℂ q) (v : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ‖OddEulerSpec.twistedCoefficient b χ v n‖ ≤ 1 := by
  have ht : ‖archimedeanTwist (-v) n‖ = 1 := by
    simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_zero, Real.exp_zero]
  rw [OddEulerSpec.twistedCoefficient, norm_mul, ht, mul_one, norm_mul, norm_star]
  exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
    (hb n (Nat.pos_of_ne_zero hn))

private def dirichletWeight {q : ℕ} [NeZero q] (b : ArithmeticSequence)
    (χ : DirichletCharacter ℂ q) (v X : ℝ) : ArithmeticFunction ℂ :=
  ⟨OddEulerSpec.summand b χ v X, by simp [OddEulerSpec.summand]⟩

private theorem weight_multiplicative {q : ℕ} [NeZero q] {b : ArithmeticSequence}
    (hb : Multiplicative b) (χ : DirichletCharacter ℂ q) (v X : ℝ) :
    (dirichletWeight b χ v X).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.2
  refine ⟨?_, fun {m n} hm hn hc => ?_⟩
  · change OddEulerSpec.summand b χ v X 1 = 1
    simp [OddEulerSpec.summand, OddEulerSpec.twistedCoefficient, LocalUniformity.characterSequence,
      archimedeanTwist, hb.1]
  · change OddEulerSpec.summand b χ v X (m * n) =
      OddEulerSpec.summand b χ v X m * OddEulerSpec.summand b χ v X n
    simp only [OddEulerSpec.summand, Nat.odd_mul]
    by_cases hmo : Odd m <;> by_cases hno : Odd n <;> simp only [hmo, hno, and_self,
      and_true, and_false, ite_true, ite_false, zero_mul, mul_zero]
    simp only [OddEulerSpec.twistedCoefficient, LocalUniformity.characterSequence, hb.2 m n
      (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hc, Nat.cast_mul, map_mul, star_mul,
      archimedeanTwist]
    rw [Real.log_mul (by positivity) (by positivity), Real.mul_rpow (by positivity)
      (by positivity), Complex.ofReal_add, Complex.ofReal_mul, mul_add, Complex.exp_add]
    ring

private theorem weight_bound {q : ℕ} [NeZero q] {b : ArithmeticSequence}
    (hb : OneBounded b) (χ : DirichletCharacter ℂ q) (v X : ℝ) (n : ℕ) :
    ‖dirichletWeight b χ v X n‖ ≤ (n : ℝ) ^ (-1 - (Real.log X)⁻¹) := by
  change ‖OddEulerSpec.summand b χ v X n‖ ≤ _
  rw [OddEulerSpec.summand]
  split_ifs with h
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (coefficient_bound hb χ v
      (by intro he; subst n; simp at h))
  · simpa only [norm_zero] using (Real.rpow_nonneg (by positivity) _)

private theorem odd_prime_power_estimates (f : ArithmeticFunction ℂ)
    (hs : Summable (fun n : ℕ => ‖f n‖)) (hf : f.IsMultiplicative)
    (u : ℝ) (hu : 0 < u)
    (hbound : ∀ n : ℕ, ‖f n‖ ≤ (n : ℝ) ^ (-1 - u))
    (heven : ∀ n : ℕ, ¬ Odd n → f n = 0) (p : Nat.Primes) :
    let L := ∑' k : ℕ, f (p.val ^ k)
    ‖L - 1‖ ≤ 1 / 2 ∧ ‖Complex.log L - f p.val‖ ≤ 4 * (p.val : ℝ) ^ (-2 : ℝ) := by
  dsimp only
  let L := ∑' k : ℕ, f (p.val ^ k)
  have hs₀ : Summable (fun k : ℕ => ‖f (p.val ^ k)‖) :=
    hs.comp_injective (Nat.pow_right_injective p.prop.one_lt)
  have hs₁ := (summable_nat_add_iff 1).2 hs₀
  have hs₂ := (summable_nat_add_iff 2).2 hs₀
  have hL : L - 1 = ∑' k : ℕ, f (p.val ^ (k + 1)) := by
    rw [show L = _ from hs₀.of_norm.tsum_eq_zero_add, pow_zero, hf.1, add_sub_cancel_left]
  have hL₂ : (L - 1) - f p.val = ∑' k : ℕ, f (p.val ^ (k + 2)) := by
    rw [hL, hs₁.of_norm.tsum_eq_zero_add]
    simp only [zero_add, pow_one, add_sub_cancel_left]
  by_cases hp₂ : p.val = 2
  · have hzero (k : ℕ) : f (p.val ^ (k + 1)) = 0 := by
      apply heven
      rw [hp₂, pow_succ, Nat.odd_mul]
      simp
    have hLp : L = 1 := sub_eq_zero.mp (by rw [hL]; simp [hzero])
    have hfp : f p.val = 0 := by simpa using hzero 0
    change ‖L - 1‖ ≤ 1 / 2 ∧
      ‖Complex.log L - f p.val‖ ≤ 4 * (p.val : ℝ) ^ (-2 : ℝ)
    rw [hLp, hfp]
    constructor
    · norm_num
    · simp only [Complex.log_one, sub_zero, norm_zero]
      positivity
  have hp₃ : (3 : ℝ) ≤ p.val := by exact_mod_cast (show 3 ≤ p.val from by
    have := p.prop.two_le
    omega)
  let r : ℝ := (p.val : ℝ)⁻¹
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : r ≤ 1 / 3 := by
    simpa [r, one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 3) hp₃
  have hr : r < 1 := by linarith
  have hgeo := summable_geometric_of_lt_one hr₀ hr
  have hmajor (k : ℕ) : ‖f (p.val ^ k)‖ ≤ r ^ k := by
    calc
      _ ≤ ((p.val ^ k : ℕ) : ℝ) ^ (-1 - u) := hbound _
      _ ≤ ((p.val ^ k : ℕ) : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by
          exact_mod_cast Nat.one_le_pow k _ p.prop.pos) (by linarith)
      _ = r ^ k := by simp [r, Real.rpow_neg_one]
  have hgeom (j : ℕ) : (∑' k : ℕ, r ^ (k + j)) = r ^ j / (1 - r) := by
    simp_rw [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hr₀ hr, div_eq_mul_inv, mul_comm]
  have hnorm₁ : ‖L - 1‖ ≤ r / (1 - r) := by
    rw [hL, ← (by simpa only [pow_one] using hgeom 1 :
      (∑' k : ℕ, r ^ (k + 1)) = r / (1 - r))]
    exact (norm_tsum_le_tsum_norm hs₁).trans
      (hs₁.tsum_le_tsum (fun k => hmajor (k+1)) ((summable_nat_add_iff 1).2 hgeo))
  have hnorm₂ : ‖(L - 1) - f p.val‖ ≤ r ^ 2 / (1 - r) := by
    rw [hL₂, ← hgeom 2]
    exact (norm_tsum_le_tsum_norm hs₂).trans
      (hs₂.tsum_le_tsum (fun k => hmajor (k+2)) ((summable_nat_add_iff 2).2 hgeo))
  have hsmall : ‖L - 1‖ ≤ (3 / 2) * r := hnorm₁.trans (by
    apply (div_le_iff₀ (by linarith)).2
    nlinarith [mul_nonneg hr₀ (show 0 ≤ 1 / 3 - r by linarith)])
  have hhalf : ‖L - 1‖ ≤ 1 / 2 := by linarith
  refine ⟨hhalf, ?_⟩
  have hlog := ApSeries.logOneAddEstimate (L - 1) hhalf
  rw [show 1 + (L - 1) = L by ring] at hlog
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← inv_pow]
  change ‖Complex.log L - f p.val‖ ≤ 4 * (r ^ 2)
  calc
    _ ≤ ‖Complex.log L - (L - 1)‖ + ‖(L - 1) - f p.val‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖L - 1‖ ^ 2 + r ^ 2 / (1 - r) := add_le_add hlog hnorm₂
    _ ≤ ((3 / 2) * r) ^ 2 + (3 / 2) * r ^ 2 := by
      gcongr
      apply (div_le_iff₀ (by linarith)).2
      nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 1 / 3 - r by linarith)]
    _ ≤ _ := by nlinarith [sq_nonneg r]


private theorem odd_prime_logarithm (f : ArithmeticFunction ℂ)
    (hs : Summable (fun n : ℕ => ‖f n‖)) (hf : f.IsMultiplicative)
    (u : ℝ) (hu : 0 < u)
    (hbound : ∀ n : ℕ, ‖f n‖ ≤ (n : ℝ) ^ (-1 - u))
    (heven : ∀ n : ℕ, ¬ Odd n → f n = 0) :
    (∑' n, f n) ≠ 0 ∧
    |Real.log ‖∑' n, f n‖ - (∑' p : Nat.Primes, (f p.val).re)| ≤
      ∑' p : Nat.Primes, 4 * (p.val : ℝ) ^ (-2 : ℝ) := by
  let L (p : Nat.Primes) := ∑' k : ℕ, f (p.val ^ k)
  obtain ⟨_, _, hsumL, hprod⟩ := ApSeries.eulerProduct f hf hs
  have hlocal := odd_prime_power_estimates f hs hf u hu hbound heven
  change Summable (fun p => ‖L p - 1‖) at hsumL
  change HasProd L _ at hprod
  have hne (p : Nat.Primes) : L p ≠ 0 := by
    intro h
    have hh : ‖L p - 1‖ ≤ 1 / 2 := (hlocal p).1
    rw [h] at hh
    norm_num at hh
  have hlogs : Summable (fun p => Real.log ‖L p‖) := by
    refine hsumL.summable_log_norm_one_add.congr fun p => ?_
    rw [show 1 + (L p - 1) = L p by ring]
  have heq : Real.exp (∑' p, Real.log ‖L p‖) = ‖∑' n, f n‖ :=
    (Real.rexp_tsum_eq_tprod (fun p => norm_pos_iff.mpr (hne p)) hlogs).trans
      hprod.norm.tprod_eq
  have hF : Summable (fun p : Nat.Primes => ‖f p.val‖) :=
    hs.comp_injective Subtype.val_injective
  have hRe : Summable (fun p : Nat.Primes => (f p.val).re) :=
    hF.of_norm_bounded (fun p => Complex.abs_re_le_norm _)
  have hmajor : Summable (fun p : Nat.Primes => 4 * (p.val : ℝ) ^ (-2 : ℝ)) :=
    (((Real.summable_nat_rpow).2 (by norm_num : (-2 : ℝ) < -1)).subtype
      (fun p : ℕ => p.Prime)).mul_left 4
  have herr (p : Nat.Primes) :
      ‖Real.log ‖L p‖ - (f p.val).re‖ ≤ 4 * (p.val : ℝ) ^ (-2 : ℝ) := by
    simpa only [Real.norm_eq_abs, Complex.sub_re, Complex.log_re] using
      (Complex.abs_re_le_norm (Complex.log (L p) - f p.val)).trans (hlocal p).2
  refine ⟨?_, ?_⟩
  · intro h
    rw [h, norm_zero] at heq
    exact Real.exp_ne_zero _ heq
  · have hlogeq := congrArg Real.log heq
    rw [Real.log_exp] at hlogeq
    simp only [← hlogeq, ← hlogs.tsum_sub hRe, ← Real.norm_eq_abs]
    have hsErr := hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) herr
    exact (norm_tsum_le_tsum_norm hsErr).trans (hsErr.tsum_le_tsum herr hmajor)

private theorem one_le_log {X : ℝ} (hX : 3 ≤ X) : 1 ≤ Real.log X := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (by positivity) (Real.exp_one_lt_three.le.trans hX)

private theorem weight_difference {p u : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) :
    0 ≤ p⁻¹ - p ^ (-1 - u) ∧ p⁻¹ - p ^ (-1 - u) ≤ u * (Real.log p / p) := by
  have hp₀ : 0 < p := by linarith
  have hm : p ^ (-1 - u) ≤ p⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  refine ⟨sub_nonneg.mpr hm, ?_⟩
  rw [show -1 - u = (-1 : ℝ) + (-u) by ring, Real.rpow_add hp₀, Real.rpow_neg_one,
    Real.rpow_def_of_pos hp₀]
  have h := Real.one_sub_le_exp_neg (Real.log p * u)
  rw [← mul_neg] at h
  calc
    _ = p⁻¹ * (1 - Real.exp (Real.log p * -u)) := by ring
    _ ≤ p⁻¹ * (Real.log p * u) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

private theorem truncate_prime_sum (f : ArithmeticFunction ℂ)
    (hs : Summable (fun n : ℕ => ‖f n‖)) (X : ℝ) (hX : 3 ≤ X)
    (a : ℕ → ℂ) (ha : ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1)
    (hweight : ∀ p : ℕ, p.Prime →
      f p = a p * (↑((p : ℝ) ^ (-1 - (Real.log X)⁻¹)) : ℂ))
    (C D : ℝ) (hC : 0 ≤ C)
    (hm : |(∑ p ∈ primesUpTo X, Real.log (p : ℝ) / (p : ℝ)) - Real.log X| ≤ C)
    (ht : Summable (fun p : ℕ =>
      if p.Prime ∧ X < (p : ℝ) then (p : ℝ) ^ (-1 - (Real.log X)⁻¹) else 0))
    (htD : (∑' p : ℕ,
      if p.Prime ∧ X < (p : ℝ) then (p : ℝ) ^ (-1 - (Real.log X)⁻¹) else 0) ≤ D) :
    |(∑' p : Nat.Primes, (f p.val).re) -
      ∑ p ∈ primesUpTo X, (a p).re / (p : ℝ)| ≤ D + (1 + C) := by
  classical
  let S := primesUpTo X
  let g (n : ℕ) := if n.Prime then (f n).re else 0
  have hg : Summable (fun n => ‖g n‖) := hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
    dsimp [g]
    split_ifs
    · exact Complex.abs_re_le_norm _
    · simp
  have hprime : (∑' p : Nat.Primes, (f p.val).re) = ∑' n, g n := by
    rw [show (∑' p : Nat.Primes, (f p.val).re) =
      ∑' p : {p : ℕ // p.Prime}, (f p.val).re from rfl]
    refine (_root_.tsum_subtype {p : ℕ | p.Prime} (fun n => (f n).re)).trans ?_
    apply tsum_congr
    intro n
    by_cases hn : n.Prime <;> simp [g, Set.indicator, hn]
  have htail : |∑' n : {n // n ∉ S}, g n.val| ≤ D := by
    let t (n : ℕ) := if n.Prime ∧ X < (n : ℝ) then (n : ℝ) ^ (-1 - (Real.log X)⁻¹) else 0
    change Summable t at ht
    have ht' : Summable (fun n : {n // n ∉ S} => t n.val) := ht.subtype _
    have hterm (n : {n // n ∉ S}) : ‖g n.val‖ ≤ t n.val := by
      by_cases hn : n.val.Prime
      · have hx : X < (n.val : ℝ) := lt_of_not_ge fun h => n.prop
          ((mem_primesUpTo X n.val).2 ⟨hn, h⟩)
        simp only [g, t, hn, hx, and_self, ite_true]
        rw [hweight _ hn]
        apply (Complex.abs_re_le_norm _).trans
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (by positivity) (ha _ hn)
      · simp [g, t, hn]
    exact ((norm_tsum_le_tsum_norm (hg.subtype _)).trans
      ((hg.subtype _).tsum_le_tsum hterm ht')).trans
        ((ht.tsum_subtype_le t {n | n ∉ S} (fun n => by
          dsimp [t]; split_ifs <;> positivity)).trans htD)
  let u := (Real.log X)⁻¹
  have hlog : 1 ≤ Real.log X := one_le_log hX
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := inv_le_one_of_one_le₀ hlog
  have hdifference :
      |(∑ n ∈ S, g n) - ∑ p ∈ S, (a p).re / (p : ℝ)| ≤ 1 + C := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ S, u * (Real.log (p : ℝ) / (p : ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hpp := ((mem_primesUpTo X p).1 hp).1
        have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
        have hd := weight_difference hp₁ hu
        simp only [g, hpp, ite_true, hweight p hpp, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
        change |(a p).re * (p : ℝ) ^ (-1 - u) - (a p).re / (p : ℝ)| ≤ _
        rw [div_eq_mul_inv, ← mul_sub, abs_mul,
          abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hd.1))]
        exact (mul_le_of_le_one_left (by linarith [hd.1])
          ((Complex.abs_re_le_norm _).trans (ha _ hpp))).trans (by linarith [hd.2])
      _ = u * (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) := by rw [mul_sum]
      _ ≤ u * (Real.log X + C) := mul_le_mul_of_nonneg_left (by
        have := (abs_le.mp hm).2
        dsimp [S]
        linarith) hu
      _ ≤ 1 + C := by
        rw [mul_add, inv_mul_cancel₀ (by linarith : Real.log X ≠ 0)]
        linarith [mul_le_of_le_one_left hC hu₁]
  change |(∑' p : Nat.Primes, (f p.val).re) - ∑ p ∈ S, (a p).re / (p : ℝ)| ≤ _
  rw [hprime, ← hg.of_norm.sum_add_tsum_subtype_compl S]
  calc
    _ = |(∑' n : {n // n ∉ S}, g n.val) +
        ((∑ n ∈ S, g n) - ∑ p ∈ S, (a p).re / (p : ℝ))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add htail hdifference)


theorem logarithmEstimate : OddEulerSpec.logarithmEstimate := by
  classical
  obtain ⟨C, hC, hM⟩ := PrimeCounts.weightedMertens
  obtain ⟨D, hD, hT⟩ := PrimeCounts.primeTail 1 zero_lt_one
  let E := ∑' p : Nat.Primes, 4 * (p.val : ℝ) ^ (-2 : ℝ)
  have hE : 0 ≤ E := tsum_nonneg (fun _ => by positivity)
  refine ⟨E + (D + (1 + C)), by positivity, ?_⟩
  intro b hb hm q _ χ v X hX
  have hl := one_le_log hX
  let u := (Real.log X)⁻¹
  have hu : 0 < u := by dsimp [u]; positivity
  have hu₁ : u ≤ 1 := inv_le_one_of_one_le₀ hl
  have huX : u * Real.log X = 1 := inv_mul_cancel₀ (by linarith)
  obtain ⟨ht, htD⟩ := hT X u (by linarith) hu hu₁ huX.ge
  let f := dirichletWeight b χ v X
  have hbound (n : ℕ) : ‖f n‖ ≤ (n : ℝ) ^ (-1 - u) := weight_bound hb χ v X n
  have hs : Summable (fun n : ℕ => ‖f n‖) :=
    (Real.summable_nat_rpow.2 (by linarith : -1 - u < -1)).of_nonneg_of_le
      (fun _ => norm_nonneg _) hbound
  have heven (n : ℕ) (hn : ¬ Odd n) : f n = 0 := by
    change OddEulerSpec.summand b χ v X n = _
    simp [OddEulerSpec.summand, hn]
  obtain ⟨hne, hEuler⟩ :=
    odd_prime_logarithm f hs (weight_multiplicative hm χ v X) u hu hbound heven
  let a (p : ℕ) := if 3 ≤ p then OddEulerSpec.twistedCoefficient b χ v p else 0
  have ha (p : ℕ) (hpp : p.Prime) : ‖a p‖ ≤ 1 := by
    dsimp [a]
    split_ifs
    · exact coefficient_bound hb χ v hpp.ne_zero
    · simp
  have hweight (p : ℕ) (hpp : p.Prime) :
      f p = a p * (↑((p : ℝ) ^ (-1 - u)) : ℂ) := by
    change OddEulerSpec.summand b χ v X p = _
    by_cases h : 3 ≤ p
    · have ho := hpp.odd_of_ne_two (by omega)
      simp [OddEulerSpec.summand, ho, a, h, u]
    · have hh := hpp.two_le
      have h₂ : p = 2 := by omega
      subst p
      norm_num [OddEulerSpec.summand, a]
  have hcut := truncate_prime_sum f hs X hX a ha hweight C D hC
    (hM X (by linarith)) ht htD
  have ha_sum :
      (∑ p ∈ primesUpTo X, (a p).re / (p : ℝ)) =
        ∑ p ∈ (primesUpTo X).filter (fun p => 3 ≤ p),
          (OddEulerSpec.twistedCoefficient b χ v p).re / (p : ℝ) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases h : 3 ≤ p <;> simp [a, h]
  rw [ha_sum] at hcut
  refine ⟨hs, hne, ?_⟩
  change |Real.log ‖∑' n, f n‖ - _| ≤ _
  exact (abs_sub_le _ (∑' p : Nat.Primes, (f p.val).re) _).trans
    (add_le_add hEuler hcut)

theorem lowerBound : OddEulerSpec.lowerBound := by
  classical
  intro K
  obtain ⟨E, _, hE⟩ := logarithmEstimate
  obtain ⟨B, C, hC, hM⟩ := PrimeCounts.reciprocalMertens
  refine ⟨Real.exp (B - C - K - 1 / 2 - E), Real.exp_pos _, ?_⟩
  intro b hb hm q _ χ v X hX hdist
  have hl := one_le_log hX
  obtain ⟨_, hne, herr⟩ := hE b hb hm χ v X hX
  let S := primesUpTo X
  let a (p : ℕ) := (OddEulerSpec.twistedCoefficient b χ v p).re / (p : ℝ)
  rw [pretentiousDistanceSq_twist] at hdist
  have hsum : (∑ p ∈ S, (p : ℝ)⁻¹) - K ≤ ∑ p ∈ S, a p := by
    change (∑ p ∈ S, (1 - (OddEulerSpec.twistedCoefficient b χ v p).re) / (p : ℝ)) ≤ K
      at hdist
    simp_rw [sub_div, one_div, sum_sub_distrib] at hdist
    dsimp only [a]
    linarith
  have h₂ : 2 ∈ S := (mem_primesUpTo X 2).2 ⟨Nat.prime_two, by norm_num; linarith⟩
  have hfilter : S.filter (fun p => 3 ≤ p) = S.erase 2 := by
    ext p
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hp, hp₃⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hp₂, hp⟩
      have := ((mem_primesUpTo X p).1 hp).1.two_le
      exact ⟨hp, by omega⟩
  have htwo : a 2 ≤ 1 / 2 := by
    have hnorm := coefficient_bound hb χ v (n := 2) (by decide)
    have hre := (Complex.abs_re_le_norm (OddEulerSpec.twistedCoefficient b χ v 2)).trans hnorm
    dsimp [a]
    norm_num
    linarith [(abs_le.mp hre).2]
  have hodd : (∑ p ∈ S, a p) - 1 / 2 ≤ ∑ p ∈ S.filter (fun p => 3 ≤ p), a p := by
    rw [hfilter]
    linarith [sum_erase_add S a h₂]
  have hrec : Real.log (Real.log X) + B - C ≤ ∑ p ∈ S, (p : ℝ)⁻¹ := by
    have h := (abs_le.mp (hM X (by linarith))).1
    have hc : C / Real.log X ≤ C := div_le_self hC hl
    change -(C / Real.log X) ≤ (∑ p ∈ S, (p : ℝ)⁻¹) - Real.log (Real.log X) - B at h
    linarith
  have hlog : Real.log (Real.log X) + (B - C - K - 1 / 2 - E) ≤
      Real.log ‖∑' n, OddEulerSpec.summand b χ v X n‖ := by
    have h := (abs_le.mp herr).1
    change -E ≤ Real.log ‖∑' n, OddEulerSpec.summand b χ v X n‖ -
      ∑ p ∈ S.filter (fun p => 3 ≤ p), a p at h
    linarith
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_log (norm_pos_iff.mpr hne), mul_comm] at h
  exact h

end
end OrdinaryV89.OddEuler
