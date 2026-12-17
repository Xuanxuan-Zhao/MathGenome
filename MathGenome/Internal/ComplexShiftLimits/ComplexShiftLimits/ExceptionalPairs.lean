import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExceptionalPairs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Sqrt

open scoped BigOperators

namespace ComplexShiftLimits

noncomputable section

abbrev exceptionalProduct := ExceptionalPairsSpec.exceptionalProduct
abbrev exceptionalPoints := ExceptionalPairsSpec.exceptionalPoints

/-- The divisor count grows more slowly than any fixed positive power. -/
private theorem divisor_count_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 0 < l → (l.divisors.card : ℝ) ≤ C * (l : ℝ)^ε := by
  classical
  let T := ⌈(2 : ℝ)^(1 / ε)⌉₊
  let b : ℝ := 2^ε - 1
  let K : ℝ := max 1 b⁻¹
  have hb : 0 < b := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  have hK : 1 ≤ K := le_max_left _ _
  have hKb : 1 ≤ K * b := by
    simpa [inv_mul_cancel₀ hb.ne'] using
      mul_le_mul_of_nonneg_right (le_max_right 1 b⁻¹) hb.le
  let weight (p : ℕ) : ℝ := if p < T then K else 1
  have local_bound (p e : ℕ) (hp : p.Prime) :
      (e : ℝ) + 1 ≤ weight p * ((p : ℝ)^e)^ε := by
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (e : ℝ) ε,
      Real.rpow_mul_natCast (by positivity)]
    unfold weight
    split_ifs with h
    · have bern := one_add_mul_le_pow (show (-2 : ℝ) ≤ b by linarith) e
      have eq_base : 1 + b = (2 : ℝ)^ε := by dsimp [b]; ring
      rw [eq_base] at bern
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      calc
        (e : ℝ) + 1 ≤ K * (1 + (e : ℝ) * b) := by
          have he := mul_le_mul_of_nonneg_left hKb (Nat.cast_nonneg (α := ℝ) e)
          nlinarith only [he, hK]
        _ ≤ K * ((2 : ℝ)^ε)^e :=
          mul_le_mul_of_nonneg_left bern (zero_le_one.trans hK)
        _ ≤ K * ((p : ℝ)^ε)^e := by
          gcongr
    · rw [one_mul]
      have hpT : (2 : ℝ)^(1 / ε) ≤ p :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_not_gt h)
      have hbase := Real.rpow_le_rpow (by positivity) hpT hε.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        one_div_mul_cancel hε.ne', Real.rpow_one] at hbase
      have bern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) e
      norm_num at bern
      exact (by simpa [add_comm] using bern : (e : ℝ) + 1 ≤ (2 : ℝ)^e).trans
        (pow_le_pow_left₀ (by norm_num) hbase _)
  refine ⟨K^T, pow_pos (zero_lt_one.trans_le hK) _, fun l hl => ?_⟩
  let P := l.primeFactors
  have weight_prod : (∏ p ∈ P, weight p) ≤ K^T := by
    have hcard : (P.filter (· < T)).card ≤ T := by
      simpa using Finset.card_le_card (t := Finset.range T)
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    simp only [weight, ← Finset.prod_filter, Finset.prod_const]
    exact pow_le_pow_right₀ hK hcard
  have prime_prod : (∏ p ∈ P, (p : ℝ)^l.factorization p) = l := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hl.ne').symm
  calc
    (l.divisors.card : ℝ) = ∏ p ∈ P, ((l.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hl.ne']
      push_cast
      rfl
    _ ≤ ∏ p ∈ P, weight p * ((p : ℝ)^l.factorization p)^ε :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun p hp => local_bound p _ (Nat.prime_of_mem_primeFactors hp))
    _ = (∏ p ∈ P, weight p) * (l : ℝ)^ε := by
      rw [Finset.prod_mul_distrib, Real.finsetProd_rpow P
        (fun p => (p : ℝ)^l.factorization p) (fun _ _ => by positivity) ε, prime_prod]
    _ ≤ K^T * (l : ℝ)^ε := mul_le_mul_of_nonneg_right weight_prod (by positivity)

/-- Split each prime exponent into its remainder and quotient modulo s. -/
private theorem exists_divisor_mul_pow {L k s : ℕ} (hL : 0 < L) (hk : 0 < k)
    (hs : 2 ≤ s) (h : ∀ p : ℕ, p.Prime → ¬p ∣ L → s ∣ k.factorization p) :
    ∃ d v : ℕ, 0 < d ∧ 0 < v ∧ d ∣ L^(s-1) ∧ d * v^s = k := by
  let r := k.factorization.mapRange (· % s) (Nat.zero_mod s)
  let q := k.factorization.mapRange (· / s) (Nat.zero_div s)
  have prime_of_support (f : ℕ →₀ ℕ) (hf : f.support ⊆ k.factorization.support) :
      ∀ p ∈ f.support, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors (hf hp)
  have hr := prime_of_support r Finsupp.support_mapRange
  have hq := prime_of_support q Finsupp.support_mapRange
  let d := r.prod (· ^ ·)
  let v := q.prod (· ^ ·)
  have hd : 0 < d := Finset.prod_pos fun p hp => pow_pos (hr p hp).pos _
  have hv : 0 < v := Finset.prod_pos fun p hp => pow_pos (hq p hp).pos _
  have hdr : d.factorization = r := Nat.factorization_prod_pow_eq_self hr
  have hvq : v.factorization = q := Nat.factorization_prod_pow_eq_self hq
  refine ⟨d, v, hd, hv, ?_, ?_⟩
  · apply (Nat.factorization_le_iff_dvd hd.ne' (pow_ne_zero _ hL.ne')).mp
    rw [hdr, Nat.factorization_pow]
    intro p
    change k.factorization p % s ≤ (s - 1) * L.factorization p
    by_cases hp : p.Prime
    · by_cases hpL : p ∣ L
      · have hpos := hp.factorization_pos_of_dvd hL.ne' hpL
        have hrem := Nat.mod_lt (k.factorization p) (by omega : 0 < s)
        exact (show k.factorization p % s ≤ s - 1 by omega).trans
          (Nat.le_mul_of_pos_right _ hpos)
      · simp [Nat.mod_eq_zero_of_dvd (h p hp hpL)]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · apply Nat.eq_of_factorization_eq (mul_ne_zero hd.ne' (pow_ne_zero _ hv.ne')) hk.ne'
    rw [Nat.factorization_mul hd.ne' (pow_ne_zero _ hv.ne'), Nat.factorization_pow, hdr, hvq]
    intro p
    change k.factorization p % s + s * (k.factorization p / s) = k.factorization p
    exact Nat.mod_add_div _ _

private theorem exceptional_points_card {H : Finset ℤ} {h₀ : ℤ} {N L s B : ℕ}
    (hh : h₀ ∈ H) (hL : 0 < L) (hs : 2 ≤ s) (hB : ((N : ℤ) + h₀).toNat ≤ B) :
    (exceptionalPoints H h₀ N
      (fun k => ∀ p : ℕ, p.Prime → ¬p ∣ L → s ∣ k.factorization p)).card ≤
      (L^(s-1)).divisors.card * B.sqrt := by
  classical
  let A := exceptionalPoints H h₀ N
    (fun k => ∀ p : ℕ, p.Prime → ¬p ∣ L → s ∣ k.factorization p)
  have witnesses (m : A) :
      ∃ d v : ℕ, d ∈ (L^(s-1)).divisors ∧ v ∈ Finset.Icc 1 B.sqrt ∧
        d * v^s = ((m.val : ℤ) + h₀).toNat := by
    have hm := Finset.mem_filter.mp m.property
    have hshift := hm.2.1 h₀ hh
    have hk : 0 < ((m.val : ℤ) + h₀).toNat := by omega
    obtain ⟨d, v, hd, hv, hdvd, he⟩ := exists_divisor_mul_pow hL hk hs hm.2.2
    refine ⟨d, v, Nat.mem_divisors.mpr ⟨hdvd, pow_ne_zero _ hL.ne'⟩,
      Finset.mem_Icc.mpr ⟨hv, Nat.le_sqrt'.mpr ?_⟩, he⟩
    have hmN := (Finset.mem_Icc.mp hm.1).2
    calc
      v^2 ≤ v^s := pow_le_pow_right₀ hv hs
      _ ≤ d * v^s := Nat.le_mul_of_pos_left _ hd
      _ = ((m.val : ℤ) + h₀).toNat := he
      _ ≤ ((N : ℤ) + h₀).toNat := by omega
      _ ≤ B := hB
  choose d v hd hv he using witnesses
  let f (m : A) : ↑((L^(s-1)).divisors ×ˢ Finset.Icc 1 B.sqrt) :=
    ⟨(d m, v m), Finset.mem_product.mpr ⟨hd m, hv m⟩⟩
  have inj : Function.Injective f := by
    intro m m' h
    have hm := (Finset.mem_filter.mp m.property).2.1 h₀ hh
    have hm' := (Finset.mem_filter.mp m'.property).2.1 h₀ hh
    have hd' := congrArg (fun z => z.val.1) h
    have hv' := congrArg (fun z => z.val.2) h
    change d m = d m' at hd'
    change v m = v m' at hv'
    have heq := he m
    rw [hd', hv', he m'] at heq
    exact Subtype.ext (by omega)
  simpa [A, Finset.card_product, Nat.card_Icc] using Finset.card_le_card_of_injective inj

/-- Uniform count for exceptional pairs with a fixed finite order. -/
theorem exceptionalPairsBound : ExceptionalPairsSpec.exceptionalPairsBoundStatement := by
  classical
  intro H h₀ hh s hs ε hε
  let D : ℕ := 1 + ∑ h ∈ H, h.natAbs
  let differences : ℕ := ∏ h ∈ H.erase h₀, (h - h₀).natAbs
  let A : ℕ := (D^H.card * differences)^(s-1)
  let E : ℕ := H.card * (s-1)
  let δ : ℝ := ε / E
  have hD : 0 < D := by dsimp [D]; omega
  have hdiff : 0 < differences := by
    apply Finset.prod_pos
    intro h hm
    exact Nat.pos_of_ne_zero fun hn =>
      (Finset.mem_erase.mp hm).1 (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hn))
  have hA : 0 < A := pow_pos (mul_pos (pow_pos hD _) hdiff) _
  have hE : 0 < E := Nat.mul_pos (Finset.card_pos.mpr ⟨h₀, hh⟩) (by omega)
  have hEr : 0 < (E : ℝ) := by exact_mod_cast hE
  have hδ : 0 < δ := div_pos hε hEr
  obtain ⟨C, hC, divisor_bound⟩ := divisor_count_bound δ hδ
  refine ⟨C * (A : ℝ)^δ * (D : ℝ)^(1 / 2 : ℝ), by positivity, ?_⟩
  intro N n hn hnN hshift
  let L := exceptionalProduct H h₀ n
  let P := exceptionalPoints H h₀ N
    (fun k => ∀ p : ℕ, p.Prime → ¬p ∣ L → s ∣ k.factorization p)
  change (P.card : ℝ) ≤ _
  have hN : 0 < N := hn.trans hnN
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have shifted_le (m : ℕ) (hm : m ≤ N) (h : ℤ) (hhH : h ∈ H) :
      ((m : ℤ) + h).toNat ≤ D * N := by
    have hsum := Finset.single_le_sum (f := fun h : ℤ => h.natAbs)
      (fun _ _ => Nat.zero_le _) hhH
    have hle : h.natAbs + 1 ≤ D := by dsimp [D]; omega
    have habs : h ≤ (h.natAbs : ℤ) := Int.le_natAbs
    calc
      ((m : ℤ) + h).toNat ≤ N + h.natAbs := by omega
      _ ≤ N + h.natAbs * N :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hN) _
      _ = (h.natAbs + 1) * N := by rw [add_mul, one_mul, add_comm]
      _ ≤ D * N := Nat.mul_le_mul_right _ hle
  have hL : 0 < L := by
    apply Nat.mul_pos _ hdiff
    exact Finset.prod_pos fun h hm => by have := hshift h hm; omega
  have hLpow : L^(s-1) ≤ A * N^E := by
    have hprod : (∏ h ∈ H, ((n : ℤ) + h).toNat) ≤ (D * N)^H.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun h hm => shifted_le n hnN h hm)
    have hpoly : L ≤ (D^H.card * differences) * N^H.card := by
      calc
        L ≤ (D * N)^H.card * differences := Nat.mul_le_mul_right _ hprod
        _ = _ := by rw [mul_pow, mul_right_comm]
    simpa only [A, E, mul_pow, pow_mul] using Nat.pow_le_pow_left hpoly (s-1)
  have hLreal : ((L^(s-1) : ℕ) : ℝ)^δ ≤ (A : ℝ)^δ * (N : ℝ)^ε := by
    have hle : ((L^(s-1) : ℕ) : ℝ) ≤ (A : ℝ) * (N : ℝ)^E := by exact_mod_cast hLpow
    have hδE : (E : ℝ) * δ = ε := by rw [mul_comm]; exact div_mul_cancel₀ ε hEr.ne'
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg (L^(s-1))) hle hδ.le
    rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hNr.le,
      hδE] at hpow
  have hsqrt : (((D*N).sqrt : ℕ) : ℝ) ≤ (D : ℝ)^(1 / 2 : ℝ) * (N : ℝ)^(1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' (D*N)
  have hcard : P.card ≤ (L^(s-1)).divisors.card * (D*N).sqrt :=
    exceptional_points_card hh hL hs (shifted_le N le_rfl h₀ hh)
  calc
    (P.card : ℝ) ≤ ((L^(s-1)).divisors.card : ℝ) * ((D*N).sqrt : ℝ) := by
      exact_mod_cast hcard
    _ ≤ (C * ((L^(s-1) : ℕ) : ℝ)^δ) *
        ((D : ℝ)^(1 / 2 : ℝ) * (N : ℝ)^(1 / 2 : ℝ)) := by
      exact mul_le_mul (divisor_bound _ (pow_pos hL _)) hsqrt (by positivity) (by positivity)
    _ ≤ (C * ((A : ℝ)^δ * (N : ℝ)^ε)) *
        ((D : ℝ)^(1 / 2 : ℝ) * (N : ℝ)^(1 / 2 : ℝ)) := by
      gcongr
    _ = _ := by rw [Real.rpow_add hNr]; ring

/-- Vanishing valuations outside the exceptional product satisfy the order-two test. -/
theorem exceptionalPairsZeroBound : ExceptionalPairsSpec.exceptionalPairsZeroBoundStatement := by
  classical
  intro H h₀ hh ε hε
  obtain ⟨C, hC, hbound⟩ := exceptionalPairsBound H h₀ hh 2 le_rfl ε hε
  refine ⟨C, hC, ?_⟩
  intro N n hn hnN hshift
  refine le_trans ?_ (hbound N n hn hnN hshift)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hmN, hpositive, hzero⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hmN, hpositive, fun p hp hL => by
    rw [hzero p hp hL]
    exact dvd_zero _⟩

end
end ComplexShiftLimits
