import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CentredLocal
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.DivisorVariance
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Mertens
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointApproximation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WindowConvergence
import Batteries.Tactic.OpenPrivate

open Filter Finset
open MeasureTheory hiding average average_add
open scoped BigOperators Topology
open ShiftLimits.ValuationCostSpec (average)
open ShiftLimits.RotationTailData (divides tailPrimes smallPrimes largePrimes)
open private average_mono average_congr average_add average_mul average_const small_card_pow tail_mem
  eventual_tail_sums circle_exp_sum
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RotationTail
open private phase_as_product
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ValuationCost

namespace ComplexShiftLimits.CentredLocal

open CentredLocalSpec ResidueSpec
noncomputable section

private def coeff (a : Nat.Primes → ℝ) (p : ℕ) : ℝ :=
  if hp : p.Prime then a ⟨p, hp⟩ else 0

private def energy (a : Nat.Primes → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, coeff a p ^ 2 / (p : ℝ)

private theorem energy_nonneg (a : Nat.Primes → ℝ) (S : Finset ℕ) :
    0 ≤ energy a S :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private theorem coeff_summable {a : Nat.Primes → ℝ} (ha : SquareSummablePrimeWeights a) :
    Summable (fun p : ℕ => coeff a p ^ 2 / (p : ℝ)) := by
  have hs : Summable ((fun p : ℕ => coeff a p ^ 2 / (p : ℝ)) ∘
      (Subtype.val : Nat.Primes → ℕ)) := by
    unfold SquareSummablePrimeWeights at ha
    have he : ((fun p : ℕ => coeff a p ^ 2 / (p : ℝ)) ∘
        (Subtype.val : Nat.Primes → ℕ)) =
        (fun p : Nat.Primes => a p ^ 2 / (p.val : ℝ)) := by
      funext p
      obtain ⟨p, hp⟩ := p
      simp [coeff, hp]
    rwa [he]
  convert summable_subtype_iff_indicator.mp hs using 1
  funext p
  change _ = Set.indicator {p : ℕ | p.Prime} _ p
  by_cases hp : p.Prime
  · rw [Set.indicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp)]
  · rw [Set.indicator_of_notMem (show p ∉ {p : ℕ | p.Prime} from hp)]
    simp [coeff, hp]

private theorem primeSet_eq (N : ℕ) :
    ShiftLimits.ValuationCostSpec.primesUpTo N = LocalUniformity.primesUpTo (N : ℝ) := by
  simp [ShiftLimits.ValuationCostSpec.primesUpTo, LocalUniformity.primesUpTo]

private theorem mem_primeSet {N p : ℕ} :
    p ∈ ShiftLimits.ValuationCostSpec.primesUpTo N ↔ p.Prime ∧ p ≤ N := by
  simp only [ShiftLimits.ValuationCostSpec.primesUpTo, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.one_lt.le, h.2⟩, h.1⟩⟩

private theorem mem_primesThrough {N : ℕ} {p : Nat.Primes} :
    p ∈ primesThrough N ↔ p.val ≤ N := by
  simp [primesThrough]

private theorem sum_primesThrough (a : Nat.Primes → ℝ) (F : ℕ → ℝ) (N : ℕ) :
    (∑ p ∈ primesThrough N, a p * F p.val) =
      ∑ p ∈ ShiftLimits.ValuationCostSpec.primesUpTo N, coeff a p * F p := by
  apply sum_bij (fun p _ => p.val)
  · intro p hp
    exact mem_primeSet.mpr ⟨p.property, mem_primesThrough.mp hp⟩
  · intro p _ q _ h
    exact Subtype.ext h
  · intro p hp
    exact ⟨⟨p, (mem_primeSet.mp hp).1⟩, mem_primesThrough.mpr (mem_primeSet.mp hp).2, rfl⟩
  · rintro ⟨p, hp⟩ _
    simp [coeff, hp]

private theorem centred_on_prefix (a : Nat.Primes → ℝ) {B N n : ℕ}
    (hBN : B ≤ N) (hn : n ∈ Icc 1 N) :
    integerCentred a N n - integerTruncation a B n =
      ∑ p ∈ tailPrimes B N, coeff a p *
        ((n.factorization p : ℝ) - 1 / ((p : ℝ) - 1)) := by
  have hnpos : 0 < (n : ℤ) := by exact_mod_cast (mem_Icc.mp hn).1
  simp only [integerCentred, integerTruncation, ShiftSpec.extend, dite_eq_left hnpos,
    Int.toNat_natCast]
  change ((∑ p ∈ primesThrough n, a p * (n.factorization p.val : ℝ)) -
    (∑ p ∈ primesThrough N, a p * (1 / ((p.val : ℝ) - 1)))) -
    (∑ p ∈ primesThrough B, a p * ((n.factorization p.val : ℝ) - 1 / ((p.val : ℝ) - 1))) = _
  rw [sum_primesThrough a (fun p => (n.factorization p : ℝ)),
    sum_primesThrough a (fun p => 1 / ((p : ℝ) - 1)),
    sum_primesThrough a (fun p => (n.factorization p : ℝ) - 1 / ((p : ℝ) - 1))]
  have hm : (∑ p ∈ ShiftLimits.ValuationCostSpec.primesUpTo n,
      coeff a p * (n.factorization p : ℝ)) =
      ∑ p ∈ ShiftLimits.ValuationCostSpec.primesUpTo N, coeff a p * (n.factorization p : ℝ) := by
    apply sum_subset
    · intro p hp
      exact mem_primeSet.mpr ⟨(mem_primeSet.mp hp).1,
        (mem_primeSet.mp hp).2.trans (mem_Icc.mp hn).2⟩
    · intro p hp hpn
      have hnd : ¬ p ∣ n := fun hd => hpn (mem_primeSet.mpr ⟨(mem_primeSet.mp hp).1,
        Nat.le_of_dvd (mem_Icc.mp hn).1 hd⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  rw [hm, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  have he : (ShiftLimits.ValuationCostSpec.primesUpTo N).filter (fun p => p ≤ B) =
      ShiftLimits.ValuationCostSpec.primesUpTo B := by
    ext p
    simp only [mem_filter, mem_primeSet]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hBN⟩, h.2⟩⟩
  rw [← he]
  have hd := sum_filter_add_sum_filter_not (ShiftLimits.ValuationCostSpec.primesUpTo N)
    (fun p => p ≤ B) (fun p => coeff a p * ((n.factorization p : ℝ) - 1 / ((p : ℝ) - 1)))
  simp only [not_le] at hd
  unfold tailPrimes
  linarith

private theorem average_abs_le_sqrt (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ) :
    average N (fun n => |f n|) ≤ Real.sqrt (average N (fun n => f n ^ 2)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  apply (Real.le_sqrt (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hN'.le)
    (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hN'.le)).2
  have hcs := sq_sum_le_card_mul_sum_sq (s := Icc 1 N) (f := fun n => |f n|)
  simp only [Nat.card_Icc, Nat.add_sub_cancel, sq_abs] at hcs
  rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero hN'.ne')]
  -- Compare after multiplying by the positive square of the cutoff.
  convert hcs using 1
  field_simp

private theorem small_prime_moment (a : Nat.Primes → ℝ) (B N : ℕ) (hN : 0 < N) :
    average N (fun n => (∑ p ∈ smallPrimes B N,
      coeff a p * (divides p n - 1 / (p : ℝ))) ^ 2) ≤ 4 * energy a (smallPrimes B N) := by
  let S := smallPrimes B N
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := (tail_mem (mem_filter.mp hp).1).1
  have hpos (p : ℕ) (hp : p ∈ S) : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun p => |coeff a p|) (f := fun p => coeff a p ^ 2 / (p : ℝ)) (g := fun p => (p : ℝ))
    (fun p hp => div_nonneg (sq_nonneg _) (hpos p hp).le)
    (fun _ _ => Nat.cast_nonneg _) (fun p hp => by
      rw [sq_abs, div_mul_cancel₀ _ (hpos p hp).ne'])
  have hsum : (∑ p ∈ S, (p : ℝ)) ≤ N := by
    rcases S.eq_empty_or_nonempty with he | he
    · simp [he]
    let m := S.max' he
    have hm := S.max'_mem he
    have hmN : m ^ 4 ≤ N := (mem_filter.mp hm).2
    have hm1 : 1 ≤ m := (hprime m hm).one_lt.le
    have hc : S.card ≤ m := by
      have hs : S ⊆ Icc 1 m := fun p hp =>
        mem_Icc.mpr ⟨(hprime p hp).one_lt.le, S.le_max' p hp⟩
      simpa using card_le_card hs
    have hcast (p : ℕ) (hp : p ∈ S) : (p : ℝ) ≤ m := by exact_mod_cast S.le_max' p hp
    calc
      _ ≤ ∑ _p ∈ S, (m : ℝ) := sum_le_sum hcast
      _ = (S.card : ℝ) * (m : ℝ) := by simp
      _ ≤ N := by
        exact_mod_cast (calc
          S.card * m ≤ m * m := Nat.mul_le_mul_right _ hc
          _ = m ^ 2 := (pow_two m).symm
          _ ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by decide)
          _ ≤ N := hmN)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcs' : (∑ p ∈ S, |coeff a p|) ^ 2 ≤ energy a S * N :=
    hcs.trans (mul_le_mul_of_nonneg_left hsum (energy_nonneg a S))
  refine (DivisorVariance.centeredSecondMoment N S (coeff a) hN hprime).trans ?_
  have hd : (∑ p ∈ S, |coeff a p|) ^ 2 / (N : ℝ) ≤ energy a S :=
    (div_le_iff₀ hN').2 hcs'
  rw [mul_div_assoc]
  change energy a S + _ ≤ _
  linarith

private theorem large_prime_harmonic :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B N : ℕ, 3 ≤ N →
      (∑ p ∈ largePrimes B N, 1 / (p : ℝ)) ≤ K := by
  obtain ⟨C, hC, hM⟩ := weightedMertens
  refine ⟨4 * (1 + C / Real.log 3), by positivity, ?_⟩
  intro B N hN
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlN : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN'
  have hp {p : ℕ} (hp : p ∈ largePrimes B N) :
      p.Prime ∧ N < p ^ 4 ∧ p ∈ LocalUniformity.primesUpTo (N : ℝ) := by
    have h := mem_filter.mp hp
    exact ⟨(tail_mem h.1).1, h.2, primeSet_eq N ▸ (mem_filter.mp h.1).1⟩
  have h₁ : (Real.log (N : ℝ) / 4) * (∑ p ∈ largePrimes B N, 1 / (p : ℝ)) ≤
      ∑ p ∈ largePrimes B N, Real.log (p : ℝ) / (p : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hps
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hp hps).1.pos
    have hpow : (N : ℝ) ≤ (p : ℝ) ^ 4 := by exact_mod_cast (hp hps).2.1.le
    have he := Real.log_le_log (by linarith : (0 : ℝ) < N) hpow
    rw [Real.log_pow] at he
    norm_num at he
    rw [← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  have h₂ : (∑ p ∈ largePrimes B N, Real.log (p : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ LocalUniformity.primesUpTo (N : ℝ), Real.log (p : ℝ) / (p : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg (fun _ hps => (hp hps).2.2)
    intro p hps _
    rw [← primeSet_eq] at hps
    have hge : (1 : ℝ) ≤ p := by exact_mod_cast (mem_primeSet.mp hps).1.one_lt.le
    exact div_nonneg (Real.log_nonneg hge) (Nat.cast_nonneg _)
  have h₃ := (le_abs_self _).trans (hM N hN')
  have h₄ := mul_le_mul_of_nonneg_left hlN (div_nonneg hC hl3.le)
  have he : C / Real.log 3 * Real.log 3 = C := div_mul_cancel₀ _ hl3.ne'
  rw [he] at h₄
  apply le_of_mul_le_mul_left _ (by linarith : 0 < Real.log (N : ℝ) / 4)
  calc
    _ ≤ Real.log (N : ℝ) + C := by linarith [h₁.trans h₂]
    _ ≤ _ := by nlinarith only [h₄]

private theorem repeat_bound (a : Nat.Primes → ℝ) (B N : ℕ) :
    (∑ p ∈ tailPrimes B N, |coeff a p| / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      energy a (tailPrimes B N) + 2 * ∑ p ∈ tailPrimes B N, 1 / (p : ℝ) ^ 2 := by
  rw [energy, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (tail_mem hp).1.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [div_le_iff₀ (mul_pos hp0 hp1)]
  have h₁ : |coeff a p| ≤ coeff a p ^ 2 + 1 := by
    have h := sq_nonneg (|coeff a p| - 1 / 2)
    rw [sub_sq, sq_abs] at h
    linarith
  have h₂ : coeff a p ^ 2 ≤ coeff a p ^ 2 * ((p : ℝ) - 1) := by
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  have h₃ : 1 ≤ 2 * ((p : ℝ) - 1) / (p : ℝ) := (le_div_iff₀ hp0).2 (by linarith)
  calc
    _ ≤ coeff a p ^ 2 + 1 := h₁
    _ ≤ coeff a p ^ 2 * ((p : ℝ) - 1) + 2 * ((p : ℝ) - 1) / (p : ℝ) :=
      add_le_add h₂ h₃
    _ = _ := by field_simp

private theorem large_centre_bound (a : Nat.Primes → ℝ) (B N : ℕ) {K : ℝ}
    (hK : 0 ≤ K) (hKN : (∑ p ∈ largePrimes B N, 1 / (p : ℝ)) ≤ K) :
    |∑ p ∈ largePrimes B N, coeff a p / (p : ℝ)| ≤
      Real.sqrt (energy a (largePrimes B N) * K) := by
  apply (Real.le_sqrt (abs_nonneg _) (mul_nonneg (energy_nonneg _ _) hK)).2
  rw [sq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_left hKN (energy_nonneg _ _))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro p _
    positivity
  · intro p _
    positivity
  · intro p hp
    have hp0 : (0 : ℝ) < p := by
      exact_mod_cast (tail_mem (mem_filter.mp hp).1).1.pos
    rw [div_pow]
    ring_nf
    simp [mul_comm]

private theorem mean_error (a : Nat.Primes → ℝ) (B N : ℕ) (hN : 0 < N) (hBN : B ≤ N)
    (K : ℝ) (hK : 0 ≤ K) (hKN : (∑ p ∈ largePrimes B N, 1 / (p : ℝ)) ≤ K) :
    average N (fun n => |integerCentred a N n - integerTruncation a B n|) ≤
      2 * (energy a (tailPrimes B N) + 2 * ∑ p ∈ tailPrimes B N, 1 / (p : ℝ) ^ 2) +
      Real.sqrt (4 * energy a (smallPrimes B N)) +
      Real.sqrt (4 * energy a (largePrimes B N)) +
      Real.sqrt (energy a (largePrimes B N) * K) := by
  let T := tailPrimes B N
  let S := smallPrimes B N
  let L := largePrimes B N
  let v (n : ℕ) := ∑ p ∈ T, coeff a p * ((n.factorization p : ℝ) - 1 / ((p : ℝ) - 1))
  let d (n : ℕ) := ∑ p ∈ T, coeff a p * (divides p n - 1 / (p : ℝ))
  let s (n : ℕ) := ∑ p ∈ S, coeff a p * (divides p n - 1 / (p : ℝ))
  let l (n : ℕ) := ∑ p ∈ L, coeff a p * divides p n
  let c := ∑ p ∈ L, coeff a p / (p : ℝ)
  have hsplit (n : ℕ) : d n = s n + l n - c := by
    calc
      _ = s n + ∑ p ∈ L, coeff a p * (divides p n - 1 / (p : ℝ)) := by
        simpa only [T, S, L, d, s, smallPrimes, largePrimes, not_le] using
          (sum_filter_add_sum_filter_not (tailPrimes B N) (fun p => p ^ 4 ≤ N)
            (fun p => coeff a p * (divides p n - 1 / (p : ℝ)))).symm
      _ = _ := by simp only [mul_sub, sum_sub_distrib, c, l, div_eq_mul_inv, one_mul]; ring
  have hvd := DivisorVariance.centeredPrimeError N T (coeff a) hN
    (fun _ hp => (tail_mem hp).1)
  have hL := DivisorVariance.largePrimeSecondMoment N L (coeff a) hN
    (fun _ hp => ⟨(tail_mem (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
  calc
    _ = average N (fun n => |v n|) :=
      average_congr fun n hn => congrArg abs (centred_on_prefix a hBN hn)
    _ ≤ average N (fun n => |v n - d n| + |s n| + |l n| + |c|) := by
      apply average_mono
      intro n _
      have h₁ := abs_sub_le (v n) (d n) 0
      simp only [sub_zero] at h₁
      have h₂ : |s n + l n - c| ≤ |s n + l n| + |c| := by
        simpa [sub_eq_add_neg] using abs_add_le (s n + l n) (-c)
      rw [← hsplit n] at h₂
      have h₃ := abs_add_le (s n) (l n)
      linarith
    _ ≤ _ := by
      simp only [average_add, average_const hN]
      exact add_le_add
        (add_le_add
          (add_le_add (hvd.trans (mul_le_mul_of_nonneg_left (repeat_bound a B N) (by norm_num)))
            ((average_abs_le_sqrt _ hN s).trans
              (Real.sqrt_le_sqrt (small_prime_moment a B N hN))))
          ((average_abs_le_sqrt _ hN l).trans (Real.sqrt_le_sqrt hL)))
        (large_centre_bound a B N hK hKN)

private theorem eventually_small_mean {a : Nat.Primes → ℝ} (ha : SquareSummablePrimeWeights a)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ B in atTop, ∀ᶠ N in atTop,
      average N (fun n => |integerCentred a N n - integerTruncation a B n|) < η := by
  obtain ⟨K, hK, hKN⟩ := large_prime_harmonic
  let u (δ : ℝ) := 2 * (δ + 2 * δ) + Real.sqrt (4 * δ) +
    Real.sqrt (4 * δ) + Real.sqrt (δ * K)
  have hu : Continuous u := by unfold u; fun_prop
  have hz : u 0 = 0 := by simp [u]
  have ht : ∀ᶠ δ in 𝓝 (0 : ℝ), u δ < η :=
    hu.continuousAt.eventually_lt continuousAt_const (by rwa [hz] : u 0 < η)
  obtain ⟨δ, hδ, hδη⟩ := Metric.eventually_nhds_iff.mp ht
  have huδ : u (δ / 2) < η := hδη (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  have hf : Summable (fun p : ℕ => 1 / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  filter_upwards [eventual_tail_sums (coeff_summable ha)
      (fun _ => by positivity) (show 0 < δ / 2 by positivity),
    eventual_tail_sums hf (fun _ => by positivity) (show 0 < δ / 2 by positivity)]
    with B hE hP
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop (3 : ℕ)] with N hBN hN
  have hT : ∀ p ∈ tailPrimes B N, B < p := fun _ hp => (tail_mem hp).2
  refine (mean_error a B N (by omega) hBN K hK (hKN B N hN)).trans_lt ?_
  apply lt_of_le_of_lt _ huδ
  unfold u
  have hS : energy a (smallPrimes B N) ≤ δ / 2 :=
    hE _ fun p hp => hT p (mem_filter.mp hp).1
  have hL : energy a (largePrimes B N) ≤ δ / 2 :=
    hE _ fun p hp => hT p (mem_filter.mp hp).1
  have hEt : energy a (tailPrimes B N) ≤ δ / 2 := hE _ hT
  have hPt := hP _ hT
  gcongr

private theorem site_mass_bound (a : Nat.Primes → ℝ) (N : ShiftSpec.Positive)
    (B : ℕ) (h : ℤ) {ε : ℝ} (hε : 0 < ε) :
    (ShiftSpec.uniformPrefix N : Measure ℕ).real
      {n | ε < |integerCentred a N.val ((n : ℤ) + h) - integerTruncation a B ((n : ℤ) + h)|} ≤
      average N.val (fun n => |integerCentred a N.val n - integerTruncation a B n|) / ε +
        (h.natAbs : ℝ) / N.val := by
  let d (m : ℤ) := |integerCentred a N.val m - integerTruncation a B m|
  let f (m : ℤ) : ℝ := if ε < d m then 1 else 0
  have hf₀ (m : ℤ) : 0 ≤ f m := by unfold f; split <;> norm_num
  have hf₁ (m : ℤ) : f m ≤ 1 := by unfold f; split <;> norm_num
  let U : Set ℕ := {n | ε < d ((n : ℤ) + h)}
  have he : (ShiftSpec.uniformPrefix N : Measure ℕ).real U =
      average N.val (fun n => f ((n : ℤ) + h)) := by
    rw [DivisorVariance.average_eq_integral N]
    rw [← integral_indicator_one (μ := (ShiftSpec.uniformPrefix N : Measure ℕ))
      ((Set.to_countable U).measurableSet)]
    congr 1
  change (ShiftSpec.uniformPrefix N : Measure ℕ).real U ≤ _
  rw [he]
  have hshift := (le_abs_self _).trans
    (ShiftLimits.ValuationCost.endpointMeanError N.val h f 1 N.property hf₀ hf₁)
  rw [one_mul] at hshift
  have hm : average N.val (fun n => f n) ≤ average N.val (fun n => d n) / ε := by
    rw [div_eq_mul_inv, mul_comm, ← average_mul]
    apply average_mono
    intro n _
    unfold f
    split
    · rename_i hn
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ hε).2 (by simpa using hn.le)
    · positivity
  have h := (sub_le_iff_le_add.mp hshift).trans (add_le_add_right hm _)
  simpa only [add_comm] using h

private theorem window_eventually_small {a : Nat.Primes → ℝ}
    (ha : SquareSummablePrimeWeights a) (N : ℕ → ShiftSpec.Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (H : Finset ℤ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ B in atTop, ∀ᶠ j in atTop,
      (ShiftSpec.uniformPrefix (N j) : Measure ℕ).real
        {n | ∃ h ∈ H, ε < |integerCentred a (N j).val ((n : ℤ) + h) -
          integerTruncation a B ((n : ℤ) + h)|} < η := by
  let δ := η / (2 * ((H.card : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [eventually_small_mean ha (show 0 < ε * δ by positivity)] with B hB
  have hh (h : ℤ) :
      Tendsto (fun j => (h.natAbs : ℝ) / (N j).val) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hN).const_mul
      (h.natAbs : ℝ)
  have hh' : ∀ᶠ j in atTop, ∀ h ∈ H, (h.natAbs : ℝ) / (N j).val < δ := by
    exact (eventually_all_finset H).mpr fun h _ => (hh h).eventually_lt_const hδ
  filter_upwards [hN.eventually hB, hh'] with j hj hshift
  let U (h : ℤ) : Set ℕ := {n | ε < |integerCentred a (N j).val ((n : ℤ) + h) -
    integerTruncation a B ((n : ℤ) + h)|}
  have hU : {n | ∃ h ∈ H, n ∈ U h} = ⋃ h ∈ H, U h := by ext n; simp
  change (ShiftSpec.uniformPrefix (N j) : Measure ℕ).real {n | ∃ h ∈ H, n ∈ U h} < η
  rw [hU]
  refine (measureReal_biUnion_finset_le H U).trans_lt ?_
  have hsite (h : ℤ) (hm : h ∈ H) :
      (ShiftSpec.uniformPrefix (N j) : Measure ℕ).real (U h) ≤ 2 * δ := by
    refine (site_mass_bound a (N j) B h hε).trans ?_
    have hb : average (N j).val (fun n => |integerCentred a (N j).val n -
        integerTruncation a B n|) / ε ≤ δ :=
      (div_le_iff₀ hε).2 (by simpa only [mul_comm δ ε] using hj.le)
    have hs := (hshift h hm).le
    linarith
  calc
    _ ≤ ∑ _h ∈ H, 2 * δ := sum_le_sum hsite
    _ = (H.card : ℝ) * (2 * δ) := by simp
    _ < η := by
      have he : δ * (2 * ((H.card : ℝ) + 1)) = η :=
        div_mul_cancel₀ _ (by positivity)
      nlinarith

theorem truncation : truncationStatement := by
  intro a ha H ε hε
  let N (n : ℕ) : ShiftSpec.Positive := ⟨n + 1, Nat.succ_pos _⟩
  have hN : Tendsto (fun j => (N j : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  let f (B j : ℕ) := (ShiftSpec.uniformPrefix (N j) : Measure ℕ).real
    {n | ∃ h ∈ H, ε < |integerCentred a (N j).val ((n : ℤ) + h) -
      integerTruncation a B ((n : ℤ) + h)|}
  change Tendsto (fun B => limsup (f B) atTop) atTop (𝓝 0)
  have hb B : IsBoundedUnder (· ≤ ·) atTop (f B) :=
    isBoundedUnder_of_eventually_le (a := 1) (.of_forall fun _ => measureReal_le_one)
  have h₀ (B : ℕ) : 0 ≤ limsup (f B) atTop := by
    apply le_limsup_of_le (hb B)
    intro b hb'
    obtain ⟨j, hj⟩ := hb'.exists
    exact measureReal_nonneg.trans hj
  refine tendsto_order.mpr ⟨fun x hx => .of_forall fun B => hx.trans_le (h₀ B), ?_⟩
  intro η hη
  filter_upwards [window_eventually_small ha N hN H hε (half_pos hη)] with B hB
  exact (limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => measureReal_nonneg))
    (hB.mono fun _ h => h.le)).trans_lt (half_lt_self hη)

open private integral_difference_le from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointApproximation
open private probability_map_comp prefix_initial_tendsto weak_map_with_boundary residue_marginal
  valuation_continuousAt character_continuousAt from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

open scoped BoundedContinuousFunction

/-- Combine fixed-truncation weak convergence with small truncation errors. -/
private theorem weak_of_truncations {P E : Type}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (ν : ℕ → ProbabilityMeasure ℕ) (μ : ProbabilityMeasure P)
    (X : ℕ → ℕ → P) (Y : ℕ → ℕ → E) (Y₀ : P → E)
    (W : ℕ → ℕ → ℕ → E) (W₀ : ℕ → P → E)
    (hY₀ : Measurable Y₀) (hW₀ : ∀ b, Measurable (W₀ b))
    (hfixed : ∀ b, Tendsto (fun j => (ν j).map (fun n => (X j n, W b j n)))
      atTop (𝓝 (μ.map fun x => (x, W₀ b x))))
    (h₀ : TendstoInMeasure (μ : Measure P) W₀ atTop Y₀)
    (hrow : ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ b in atTop, ∀ᶠ j in atTop,
      (ν j : Measure ℕ).real {n | ε < dist (Y j n) (W b j n)} < δ) :
    Tendsto (fun j => (ν j).map (fun n => (X j n, Y j n)))
      atTop (𝓝 (μ.map fun x => (x, Y₀ x))) := by
  let : PseudoMetricSpace P := TopologicalSpace.pseudoMetrizableSpacePseudoMetric P
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  let t : (P × E) →ᵇ ℝ := ⟨⟨f, hL.continuous⟩, ⟨C, hC⟩⟩
  let M := max C 0
  have hM : ∀ x y, dist (t x) (t y) ≤ M := fun x y => (hC x y).trans (le_max_left _ _)
  have hM₀ : 0 ≤ M := le_max_right _ _
  have ht : LipschitzWith L t := hL
  simp only [ProbabilityMeasure.toMeasure_map, integral_map (measurable_of_countable _).aemeasurable
    hL.continuous.measurable.aestronglyMeasurable,
    Metric.tendsto_nhds, Real.dist_eq]
  have hmap (g : P → E) (hg : Measurable g) :
      (∫ z, f z ∂(μ : Measure P).map (fun x => (x, g x))) =
        ∫ x, f (x, g x) ∂(μ : Measure P) :=
    integral_map (measurable_id.prodMk hg).aemeasurable hL.continuous.measurable.aestronglyMeasurable
  rw [hmap Y₀ hY₀]
  intro η hη
  let ε := η / (8 * ((L : ℝ) + M + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε * (8 * ((L : ℝ) + M + 1)) = η := div_mul_cancel₀ _ (by positivity)
  have hWfar : ∀ᶠ b in atTop, (μ : Measure P).real {x | ε ≤ dist (W₀ b x) (Y₀ x)} < ε :=
    ((tendstoInMeasure_iff_measureReal_dist.mp h₀) ε hε).eventually_lt_const hε
  obtain ⟨b, hb₀, hb⟩ := (hWfar.and (hrow ε hε ε hε)).exists
  have hmid := (tendsto_iff_forall_lipschitz_integral_tendsto.mp (hfixed b)) f ⟨C, hC⟩ ⟨L, hL⟩
  simp only [ProbabilityMeasure.toMeasure_map, integral_map (measurable_of_countable _).aemeasurable
    hL.continuous.measurable.aestronglyMeasurable,
    Metric.tendsto_nhds, Real.dist_eq] at hmid
  rw [hmap (W₀ b) (hW₀ b)] at hmid
  filter_upwards [hb, hmid (η / 2) (half_pos hη)] with j hj hmiddle
  have ha := integral_difference_le (ν j : Measure ℕ)
    (measurable_of_countable (X j)).aemeasurable (measurable_of_countable (Y j)).aemeasurable
    (measurable_of_countable (W b j)).aemeasurable ht hM hM₀ hε.le
  have hz := integral_difference_le (μ : Measure P) measurable_id.aemeasurable
    (hW₀ b).aemeasurable hY₀.aemeasurable ht hM hM₀ hε.le
  change |(∫ n, f (X j n, Y j n) ∂(ν j : Measure ℕ)) -
    ∫ n, f (X j n, W b j n) ∂(ν j : Measure ℕ)| ≤ _ at ha
  change |(∫ x, f (x, W₀ b x) ∂(μ : Measure P)) -
    ∫ x, f (x, Y₀ x) ∂(μ : Measure P)| ≤ _ at hz
  have hz' : (μ : Measure P).real {x | ε < dist (W₀ b x) (Y₀ x)} ≤ ε :=
    (measureReal_mono (μ := (μ : Measure P)) (s₂ := {x | ε ≤ dist (W₀ b x) (Y₀ x)})
      (fun x hx => (show ε < dist (W₀ b x) (Y₀ x) from hx).le)).trans hb₀.le
  let iY := ∫ n, f (X j n, Y j n) ∂(ν j : Measure ℕ)
  let iW := ∫ n, f (X j n, W b j n) ∂(ν j : Measure ℕ)
  let iW₀ := ∫ x, f (x, W₀ b x) ∂(μ : Measure P)
  let iY₀ := ∫ x, f (x, Y₀ x) ∂(μ : Measure P)
  have hout : |iY - iW| ≤ (L : ℝ) * ε + M * ε :=
    ha.trans (add_le_add_right (mul_le_mul_of_nonneg_left hj.le hM₀) _)
  have hin : |iW₀ - iY₀| ≤ (L : ℝ) * ε + M * ε :=
    hz.trans (add_le_add_right (mul_le_mul_of_nonneg_left hz' hM₀) _)
  have hmid' : |iW - iW₀| < η / 2 := hmiddle
  change |iY - iY₀| < η
  have ht₁ := abs_sub_le iY iW iY₀
  have ht₂ := abs_sub_le iW iW₀ iY₀
  have hcost : (L : ℝ) * ε + M * ε < η / 8 := by
    calc
      _ = ε * ((L : ℝ) + M + 1) - ε := by ring
      _ < ε * ((L : ℝ) + M + 1) := sub_lt_self _ hε
      _ = η / 8 := by linear_combination he / 8
  linarith only [hout, hin, hmid', ht₁, ht₂, hcost, hη]

private theorem translate_nat (n : ℕ) (h : ℤ) (hn : 0 < (n : ℤ) + h) :
    translate h (n : ProfiniteInt) = (((n : ℤ) + h).toNat : ProfiniteInt) := by
  calc
    _ = (((n : ℤ) + h : ℤ) : ProfiniteInt) := by
      simp only [ResidueSpec.translate, ResidueSpec.diagonal, Int.cast_add, Int.cast_natCast]
    _ = _ := by
      conv_rhs => rw [← Int.cast_natCast (((n : ℤ) + h).toNat : ℕ)]
      rw [Int.toNat_of_nonneg hn.le]

private theorem full_valuations {P : Type} [TopologicalSpace P] [PolishSpace P]
    [MeasurableSpace P] [BorelSpace P] (μ : ProbabilityMeasure (P × ProfiniteInt))
    (hm : (μ : Measure (P × ProfiniteInt)).map Prod.snd = residueHaar) :
    ∀ᵐ x ∂(μ : Measure (P × ProfiniteInt)),
      ∀ (p : Nat.Primes) (h : ℤ), extendedValuation p (translate h x.2) ≠ ⊤ := by
  have hg : MeasurableSet {z : ProfiniteInt | ∀ (p : Nat.Primes) (h : ℤ),
        extendedValuation p (translate h z) ≠ ⊤} := by
    have he : {z : ProfiniteInt | ∀ (p : Nat.Primes) (h : ℤ),
        extendedValuation p (translate h z) ≠ ⊤} =
        {z : ProfiniteInt | ∀ (p : Nat.Primes) (h : ℤ), (translate h z) p ≠ 0} := by
      ext z
      refine ⟨fun he p h hz => he p h (ComplexShiftLimits.extendedValuationAtZero p _ hz),
        fun he p h => ?_⟩
      exact (ComplexShiftLimits.extendedValuationOfNonzero p _ (he p h)).trans_ne WithTop.coe_ne_top
    rw [he]
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun h =>
      (isClosed_singleton.preimage ((continuous_apply p).comp
        (continuous_id.add continuous_const))).isOpen_compl.measurableSet
  apply (ae_map_iff measurable_snd.aemeasurable hg).mp
  rw [hm]
  exact ResidueBasics.valuationsFinite

private theorem finite_series_in_measure {P : Type} [TopologicalSpace P] [PolishSpace P]
    [MeasurableSpace P] [BorelSpace P] (μ : ProbabilityMeasure (P × ProfiniteInt))
    (hm : (μ : Measure (P × ProfiniteInt)).map Prod.snd = residueHaar)
    (H : Finset ℤ) {a : Nat.Primes → ℝ} (ha : SquareSummablePrimeWeights a) :
    TendstoInMeasure (μ : Measure (P × ProfiniteInt))
      (fun B x (h : H) => centredPrimeSum a B (translate h x.2)) atTop
      (fun x (h : H) => centredSeries a (translate h x.2)) := by
  have ht (h : H) : TendstoInMeasure residueHaar
      (fun B z => centredPrimeSum a B (translate h z)) atTop
      (fun z => centredSeries a (translate h z)) := by
    obtain ⟨_, _, hp⟩ := LocalSeries.centredSeriesL2 a ha h
    exact tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (by
      exact hp)
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  let U (B : ℕ) (h : H) : Set ProfiniteInt := {z | ε ≤
    dist (centredPrimeSum a B (translate h z)) (centredSeries a (translate h z))}
  have hmeas (B : ℕ) (h : H) : MeasurableSet (U B h) := by
    have hc : Continuous (translate h) := continuous_id.add continuous_const
    exact measurableSet_le measurable_const
      (((ComplexShiftLimits.measurableCentredPrimeSum a B).comp hc.measurable).dist
        ((ComplexShiftLimits.measurableCentredSeries a).comp hc.measurable))
  have hU (B : ℕ) :
      {x : P × ProfiniteInt | ε ≤ dist
        (fun h : H => centredPrimeSum a B (translate h x.2))
        (fun h : H => centredSeries a (translate h x.2))} =
        ⋃ h : H, Prod.snd ⁻¹' U B h := by
    ext x
    simp [U, ← not_lt, dist_pi_lt_iff hε]
  have hlimit := tendsto_finsetSum Finset.univ (fun h (_ : h ∈ (Finset.univ : Finset H)) =>
    (tendstoInMeasure_iff_measureReal_dist.mp (ht h)) ε hε)
  simp only [sum_const_zero] at hlimit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimit
    (fun _ => measureReal_nonneg) (fun B => ?_)
  rw [hU]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  apply sum_le_sum
  intro h _
  change (μ : Measure (P × ProfiniteInt)).real (Prod.snd ⁻¹' U B h) ≤ residueHaar.real (U B h)
  rw [← hm, measureReal_def, measureReal_def, Measure.map_apply measurable_snd (hmeas B h)]

private theorem fixed_reading_window {P E : Type} [TopologicalSpace P] [PolishSpace P]
    [MeasurableSpace P] [BorelSpace P] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ShiftSpec.Positive) (X : ℕ → ℕ → P) (μ : ProbabilityMeasure (P × ProfiniteInt))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hX : Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map
      (fun n : ℕ => (X j n, (n : ProfiniteInt)))) atTop (𝓝 μ))
    (H : Finset ℤ) (g : ProfiniteInt → E) (y : ShiftSpec.Path E)
    (hg : Measurable g)
    (hc : ∀ z, (∀ p : Nat.Primes, extendedValuation p z ≠ ⊤) → ContinuousAt g z)
    (hy : ∀ n : ℕ, ∀ h : ℤ, 0 < (n : ℤ) + h →
      y ((n : ℤ) + h) = g (translate h (n : ProfiniteInt))) :
    Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map
      (fun n : ℕ => ((X j n, (n : ProfiniteInt)), fun h : H => y ((n : ℤ) + h))))
      atTop (𝓝 (μ.map fun x => (x, fun h : H => g (translate h x.2)))) := by
  let B := H.sup fun h => (-h).toNat
  have hcT (h : ℤ) : Continuous (translate h) := continuous_id.add continuous_const
  refine weak_map_with_boundary _ μ _ _ _
    (measurable_id.prodMk (Measurable.of_eval fun h =>
      hg.comp ((hcT h).measurable.comp measurable_snd)))
    (fun x hx => ?_) (full_valuations μ (residue_marginal N X μ hN hX))
    hX B (prefix_initial_tendsto N hN B) ?_
  · refine continuousAt_id.prodMk (continuousAt_pi.mpr fun h => ?_)
    have ht : ContinuousAt (fun x : P × ProfiniteInt => translate h x.2) x :=
      ((hcT h).comp continuous_snd).continuousAt
    exact ContinuousAt.comp' (g := g) (f := fun x : P × ProfiniteInt => translate h x.2)
      (hc (translate h x.2) (fun p => hx p h)) ht
  · intro j n hn
    congr 1
    funext h
    have hh : (-h.val).toNat ≤ B := Finset.le_sup (f := fun h : ℤ => (-h).toNat) h.property
    exact hy n h (by omega)

private theorem truncation_nat (a : Nat.Primes → ℝ) (B n : ℕ) (h : ℤ)
    (hn : 0 < (n : ℤ) + h) :
    integerTruncation a B ((n : ℤ) + h) = centredPrimeSum a B (translate h (n : ProfiniteInt)) := by
  rw [translate_nat n h hn]
  simp only [integerTruncation, ShiftSpec.extend, dite_eq_left hn, centredPrimeSum]
  refine sum_congr rfl fun p _ => ?_
  rw [ResidueSampling.valuationNatCast p ((n : ℤ) + h).toNat]
  rfl

private theorem continuousAt_centredPrimeSum (a : Nat.Primes → ℝ) (B : ℕ) (z : ProfiniteInt)
    (hz : ∀ p : Nat.Primes, extendedValuation p z ≠ ⊤) :
    ContinuousAt (centredPrimeSum a B) z := by
  have ht (p : Nat.Primes) :
      ContinuousAt (fun z' => a p * ((valuation p z' : ℝ) - valuationMean p)) z :=
    continuousAt_const.mul (((continuous_of_discreteTopology :
      Continuous (fun n : ℕ => (n : ℝ))).continuousAt.comp
        (valuation_continuousAt p z (hz p))).sub continuousAt_const)
  change ContinuousAt (fun z' => ∑ p ∈ primesThrough B,
    a p * ((valuation p z' : ℝ) - valuationMean p)) z
  induction primesThrough B using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ProfiniteInt => (0 : ℝ)) z)
  | insert p S hp ih =>
    have he : (fun z' => ∑ j ∈ insert p S,
        a j * ((valuation j z' : ℝ) - valuationMean j)) =
        (fun z' => a p * ((valuation p z' : ℝ) - valuationMean p)) +
        (fun z' => ∑ j ∈ S, a j * ((valuation j z' : ℝ) - valuationMean j)) := by
      funext z'
      rw [Pi.add_apply, sum_insert hp]
    rw [he]
    exact (ht p).add ih

private theorem measurable_centred_path (a : Nat.Primes → ℝ) :
    Measurable (centredSeriesPath a) :=
  Measurable.of_eval fun h => (ComplexShiftLimits.measurableCentredSeries a).comp
    (continuous_id.add continuous_const : Continuous (translate h)).measurable

theorem adjoinCentred : adjoinCentredStatement := by
  intro P _ _ _ _ N X μ a ha hN hX
  apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  let base (j n : ℕ) := (X j n, (n : ProfiniteInt))
  let Y (j n : ℕ) (h : H) := integerCentred a (N j).val ((n : ℤ) + h)
  let W (B _j n : ℕ) (h : H) := integerTruncation a B ((n : ℤ) + h)
  let Y₀ (x : P × ProfiniteInt) (h : H) := centredSeries a (translate h x.2)
  let W₀ (B : ℕ) (x : P × ProfiniteInt) (h : H) := centredPrimeSum a B (translate h x.2)
  have hproj : Continuous (fun x : (P × ProfiniteInt) × ShiftSpec.Path ℝ =>
      (x.1, ShiftLimits.ProcessSpec.finiteProjection H x.2)) :=
    continuous_fst.prodMk (continuous_pi fun h => (continuous_apply h.val).comp continuous_snd)
  simp_rw [probability_map_comp _ (measurable_of_countable _) hproj.measurable]
  have hm : Measurable (fun y : P × ProfiniteInt => (y, centredSeriesPath a y.2)) :=
    measurable_id.prodMk ((measurable_centred_path a).comp measurable_snd)
  rw [probability_map_comp _ hm hproj.measurable]
  change Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map (fun n => (base j n, Y j n)))
    atTop (𝓝 (μ.map fun x => (x, Y₀ x)))
  have hm := residue_marginal N X μ hN hX
  refine weak_of_truncations _ μ base Y Y₀ W W₀ ?_ (fun B => ?_) (fun B => ?_)
    (finite_series_in_measure μ hm H ha) ?_
  · exact Measurable.of_eval fun h => (ComplexShiftLimits.measurableCentredSeries a).comp
      ((continuous_id.add continuous_const : Continuous (translate h)).measurable.comp measurable_snd)
  · exact Measurable.of_eval fun h => (ComplexShiftLimits.measurableCentredPrimeSum a B).comp
      ((continuous_id.add continuous_const : Continuous (translate h)).measurable.comp measurable_snd)
  · exact fixed_reading_window N X μ hN hX H (centredPrimeSum a B) (integerTruncation a B)
      (ComplexShiftLimits.measurableCentredPrimeSum a B) (continuousAt_centredPrimeSum a B)
      (truncation_nat a B)
  · intro ε hε δ hδ
    have he (B j : ℕ) : {n | ε < dist (Y j n) (W B j n)} =
        {n : ℕ | ∃ h ∈ H, ε < |integerCentred a (N j).val ((n : ℤ) + h) -
          integerTruncation a B ((n : ℤ) + h)|} := by
      ext n
      rw [Set.mem_ofPred_eq, ← not_le, dist_pi_le_iff hε.le, not_forall]
      simp [Y, W, Real.dist_eq, Subtype.exists]
    simpa only [he] using window_eventually_small ha N hN H hε hδ

private def integerCharacter (χ : ModelCharacter) : ShiftSpec.Path Circle :=
  ShiftSpec.extend fun m => characterStar χ m.val

private theorem character_nat (χ : ModelCharacter) (n : ℕ) (h : ℤ)
    (hn : 0 < (n : ℤ) + h) :
    integerCharacter χ ((n : ℤ) + h) = localCharacter χ (translate h (n : ProfiniteInt)) := by
  rw [translate_nat n h hn]
  simp only [integerCharacter, ShiftSpec.extend, dite_eq_left hn]
  change characterStar χ ((n : ℤ) + h).toNat = _
  exact (ResidueSampling.characterNatCast χ (n := ((n : ℤ) + h).toNat) (by omega)).symm

private theorem adjoinCharacter {P : Type} [TopologicalSpace P] [PolishSpace P]
    [MeasurableSpace P] [BorelSpace P]
    (N : ℕ → ShiftSpec.Positive) (X : ℕ → ℕ → P) (μ : ProbabilityMeasure (P × ProfiniteInt))
    (χ : ModelCharacter)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hX : Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map
      (fun n : ℕ => (X j n, (n : ProfiniteInt)))) atTop (𝓝 μ)) :
    Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map (fun n : ℕ =>
      ((X j n, (n : ProfiniteInt)), fun h => integerCharacter χ ((n : ℤ) + h))))
      atTop (𝓝 (μ.map fun x => (x, fun h => localCharacter χ (translate h x.2)))) := by
  apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  have hproj : Continuous (fun x : (P × ProfiniteInt) × ShiftSpec.Path Circle =>
      (x.1, ShiftLimits.ProcessSpec.finiteProjection H x.2)) :=
    continuous_fst.prodMk (continuous_pi fun h => (continuous_apply h.val).comp continuous_snd)
  have hmeas : Measurable (fun x : P × ProfiniteInt =>
      (x, fun h : ℤ => localCharacter χ (translate h x.2))) :=
    measurable_id.prodMk (Measurable.of_eval fun h =>
      (ComplexShiftLimits.measurableLocalCharacter χ).comp
        ((continuous_id.add continuous_const : Continuous (translate h)).measurable.comp measurable_snd))
  simp_rw [probability_map_comp _ (measurable_of_countable _) hproj.measurable]
  rw [probability_map_comp _ hmeas hproj.measurable]
  exact fixed_reading_window N X μ hN hX H (localCharacter χ) (integerCharacter χ)
    (ComplexShiftLimits.measurableLocalCharacter χ)
    (fun z hz => character_continuousAt χ z fun _ => hz _) (character_nat χ)

private theorem exp_mul_nat (x : ℝ) (k : ℕ) :
    Circle.exp (x * (k : ℝ)) = Circle.exp x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, mul_add, mul_one, Circle.exp_add, ih, pow_succ]

private theorem phase_exp_sum (w : ShiftSpec.Phase) (m : ℕ) (hm₀ : 0 < m) :
    Circle.exp (∑ p ∈ primesThrough m, principalAngle w p *
      (m.factorization p.val : ℝ)) = w m := by
  rw [sum_primesThrough (principalAngle w) (fun p => (m.factorization p : ℝ)),
    circle_exp_sum]
  have hm : m ∈ Icc 1 m := mem_Icc.mpr ⟨hm₀, le_rfl⟩
  apply Circle.ext
  rw [phase_as_product w m m hm]
  change Circle.coeHom (∏ p ∈ ShiftLimits.ValuationCostSpec.primesUpTo m,
      Circle.exp (coeff (principalAngle w) p * (m.factorization p : ℝ))) = _
  rw [map_prod]
  apply prod_congr rfl
  intro p hp
  have hp' := (mem_primeSet.mp hp).1
  rw [exp_mul_nat, coeff, dite_eq_left hp']
  change (↑(Circle.exp (Complex.arg (w p : ℂ)) ^ m.factorization p) : ℂ) = _
  rw [Circle.exp_arg, Circle.coe_pow]

private theorem phase_centre_eq (χ : ModelCharacter) (w : ShiftSpec.Phase) (N : ℕ)
    (m : ℤ) (hm : 0 < m) :
    integerLocalFactor χ w N m =
      integerCharacter χ m * Circle.exp (integerCentred (principalAngle w) N m) := by
  simp only [integerLocalFactor, integerCharacter, integerCentred, ShiftSpec.extend,
    dite_eq_left hm]
  change characterStar χ m.toNat * w m.toNat /
    Circle.exp (∑ p ∈ primesThrough N, principalAngle w p * valuationMean p) =
    characterStar χ m.toNat * Circle.exp
      ((∑ p ∈ primesThrough m.toNat, principalAngle w p * (m.toNat.factorization p.val : ℝ)) -
        ∑ p ∈ primesThrough N, principalAngle w p * valuationMean p)
  rw [sub_eq_add_neg, Circle.exp_add, phase_exp_sum w m.toNat (by omega)]
  have he (x : ℝ) : Circle.exp (-x) = (Circle.exp x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← Circle.exp_add, neg_add_cancel, Circle.exp_zero]
  rw [he, div_eq_mul_inv, mul_assoc]

local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace

theorem adjoinLocalFactor : adjoinLocalFactorStatement := by
  intro P _ _ _ _ N X μ χ w hw hN hX
  let C (z : ProfiniteInt) (h : ℤ) := localCharacter χ (translate h z)
  let Xi (j n : ℕ) : P × ShiftSpec.Path Circle := (X j n, fun h => integerCharacter χ ((n : ℤ) + h))
  let lift (x : P × ProfiniteInt) : (P × ShiftSpec.Path Circle) × ProfiniteInt := ((x.1, C x.2), x.2)
  have hC : Measurable C := Measurable.of_eval fun h =>
    (ComplexShiftLimits.measurableLocalCharacter χ).comp
      (continuous_id.add continuous_const : Continuous (translate h)).measurable
  have hlift : Measurable lift :=
    (measurable_fst.prodMk (hC.comp measurable_snd)).prodMk measurable_snd
  let rearrange (x : (P × ProfiniteInt) × ShiftSpec.Path Circle) : (P × ShiftSpec.Path Circle) × ProfiniteInt :=
    ((x.1.1, x.2), x.1.2)
  have hr : Continuous rearrange :=
    (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  have hb := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (adjoinCharacter N X μ χ hN hX) hr
  simp_rw [probability_map_comp _ (measurable_of_countable _) hr.measurable] at hb
  have hmC : Measurable (fun x : P × ProfiniteInt => (x, C x.2)) :=
    measurable_id.prodMk (hC.comp measurable_snd)
  change Tendsto _ atTop (𝓝 ((μ.map (fun x => (x, C x.2))).map rearrange)) at hb
  rw [probability_map_comp _ hmC hr.measurable] at hb
  have hb' : Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map
      (fun n : ℕ => (Xi j n, (n : ProfiniteInt)))) atTop (𝓝 (μ.map lift)) := hb
  have hsum := adjoinCentred N Xi (μ.map lift) (principalAngle w) hw hN hb'
  let L (x : (P × ShiftSpec.Path Circle) × ProfiniteInt) : ((P × ShiftSpec.Path Circle) × ProfiniteInt) × ShiftSpec.Path ℝ :=
    (x, centredSeriesPath (principalAngle w) x.2)
  have hL : Measurable L :=
    measurable_id.prodMk ((measurable_centred_path _).comp measurable_snd)
  apply (WindowConvergence.weakConverges_markedPath_iff _ _).mpr
  intro H
  have hproj : Continuous (fun x : (P × ProfiniteInt) × ShiftSpec.Path Circle =>
      (x.1, ShiftLimits.ProcessSpec.finiteProjection H x.2)) :=
    continuous_fst.prodMk (continuous_pi fun h => (continuous_apply h.val).comp continuous_snd)
  have hloc : Measurable (fun x : P × ProfiniteInt => (x, localFactorPath χ w x.2)) :=
    measurable_id.prodMk ((ComplexShiftLimits.measurableLocalFactorPath χ w).comp measurable_snd)
  simp_rw [probability_map_comp _ (measurable_of_countable _) hproj.measurable]
  rw [probability_map_comp _ hloc hproj.measurable]
  let F (x : ((P × ShiftSpec.Path Circle) × ProfiniteInt) × ShiftSpec.Path ℝ) : (P × ProfiniteInt) × (H → Circle) :=
    ((x.1.1.1, x.1.2), fun h => x.1.1.2 h * Circle.exp (x.2 h))
  have hF : Continuous F := by
    apply Continuous.prodMk
    · exact continuous_fst.fst.fst.prodMk continuous_fst.snd
    · apply continuous_pi
      intro h
      exact ((continuous_apply h.val).comp continuous_fst.fst.snd).mul
        (Circle.exp.continuous.comp ((continuous_apply h.val).comp continuous_snd))
  let B := H.sup fun h => (-h).toNat
  have hweak := weak_map_with_boundary _ _ _ _ F hF.measurable
    (G := Set.univ) (fun _ _ => hF.continuousAt) (ae_of_all _ fun _ => Set.mem_univ _)
    hsum B (prefix_initial_tendsto N hN B) (fun j n hn => show
      ((X j n, (n : ProfiniteInt)), fun h : H =>
        integerLocalFactor χ w (N j).val ((n : ℤ) + h)) =
      F (( (Xi j n, (n : ProfiniteInt)), fun h : ℤ =>
        integerCentred (principalAngle w) (N j).val ((n : ℤ) + h))) from by
      congr 1
      funext h
      have hh : (-h.val).toNat ≤ B := Finset.le_sup (f := fun h : ℤ => (-h).toNat) h.property
      exact phase_centre_eq χ w _ _ (by omega))
  change Tendsto _ atTop (𝓝 (((μ.map lift).map L).map F)) at hweak
  rw [probability_map_comp _ hL hF.measurable,
    probability_map_comp _ hlift (hF.measurable.comp hL)] at hweak
  exact hweak

private theorem residue_prefix_unit (N : ℕ → ShiftSpec.Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map (fun n : ℕ => ((), (n : ProfiniteInt))))
      atTop (𝓝 (ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ :
        ProbabilityMeasure ProfiniteInt) (fun z => ((), z)))) := by
  let F (x : ProfiniteInt × ℝ) : Unit × ProfiniteInt := ((), x.1)
  have hf : Continuous (fun z : ProfiniteInt => ((), z)) := continuous_const.prodMk continuous_id
  have hF : Continuous F := continuous_const.prodMk continuous_fst
  have hbase := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (ResidueSampling.residuePosition N hN) hF
  simp_rw [ResidueSamplingSpec.residuePositionEmpirical,
    probability_map_comp _ (measurable_of_countable _) hF.measurable] at hbase
  have hprod : ResidueSamplingSpec.residuePositionLaw.map F = ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt) (fun z => ((), z)) := by
    change ResidueSamplingSpec.residuePositionLaw.map ((fun z : ProfiniteInt => ((), z)) ∘ Prod.fst) = ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt) (fun z => ((), z))
    rw [← probability_map_comp _ measurable_fst hf.measurable]
    congr 1
    apply Subtype.ext
    change ((ResidueSamplingSpec.residuePositionLaw.map Prod.fst : ProbabilityMeasure ProfiniteInt) :
      Measure ProfiniteInt) = residueHaar
    rw [ProbabilityMeasure.toMeasure_map]
    change (residueHaar.prod ResidueSamplingSpec.positionMeasure).map Prod.fst = residueHaar
    let : IsProbabilityMeasure ResidueSamplingSpec.positionMeasure :=
      ⟨by simp [ResidueSamplingSpec.positionMeasure]⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [hprod] at hbase
  exact hbase

private theorem remove_unit_observation {E : Type}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (N : ℕ → ShiftSpec.Positive) (Y : ℕ → ℕ → E) (Y₀ : ProfiniteInt → E)
    (hY₀ : Measurable Y₀)
    (h : Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map
      (fun n : ℕ => (((), (n : ProfiniteInt)), Y j n))) atTop
      (𝓝 (ProbabilityMeasure.map
        (ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt)
          (fun z => ((), z))) (fun x => (x, Y₀ x.2))))) :
    Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map (fun n : ℕ => ((n : ProfiniteInt), Y j n)))
      atTop (𝓝 (ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ :
        ProbabilityMeasure ProfiniteInt) (fun z => (z, Y₀ z)))) := by
  let G (x : (Unit × ProfiniteInt) × E) := (x.1.2, x.2)
  have hG : Continuous G := continuous_fst.snd.prodMk continuous_snd
  have hp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hG
  have hm : Measurable (fun x : Unit × ProfiniteInt => (x, Y₀ x.2)) :=
    measurable_id.prodMk (hY₀.comp measurable_snd)
  have hf : Continuous (fun z : ProfiniteInt => ((), z)) := continuous_const.prodMk continuous_id
  simp_rw [probability_map_comp _ (measurable_of_countable _) hG.measurable] at hp
  let μ : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  change Tendsto _ atTop (𝓝 (((μ.map (fun z => ((), z))).map
    (fun x => (x, Y₀ x.2))).map G)) at hp
  rw [probability_map_comp _ hm hG.measurable,
    probability_map_comp _ hf.measurable (hG.measurable.comp hm)] at hp
  exact hp

/-- The real centred prime sums converge jointly with the Haar residue coordinate. -/
theorem convergenceCentred (a : Nat.Primes → ℝ) (ha : SquareSummablePrimeWeights a)
    (N : ℕ → ShiftSpec.Positive) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map (fun n : ℕ =>
      ((n : ProfiniteInt), fun h : ℤ => integerCentred a (N j).val ((n : ℤ) + h))))
      atTop (𝓝 (ProbabilityMeasure.map (⟨residueHaar, inferInstance⟩ :
        ProbabilityMeasure ProfiniteInt) (fun z => (z, centredSeriesPath a z)))) := by
  exact remove_unit_observation N _ (centredSeriesPath a) (measurable_centred_path a)
    (adjoinCentred N (fun _ _ => ()) _ a ha hN (residue_prefix_unit N hN))

theorem convergence : convergenceStatement := by
  intro χ w hw
  let N (j : ℕ) : ShiftSpec.Positive := ⟨j + 1, Nat.succ_pos _⟩
  have hN : Tendsto (fun j => (N j : ℕ)) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  exact remove_unit_observation N _ (localFactorPath χ w)
    (ComplexShiftLimits.measurableLocalFactorPath χ w)
    (adjoinLocalFactor N (fun _ _ => ()) _ χ w hw hN (residue_prefix_unit N hN))

end
end ComplexShiftLimits.CentredLocal
