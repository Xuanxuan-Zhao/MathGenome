import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SquarefreeDensity
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimitiveForms
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSieve
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PositiveCutoff
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PartialLog
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.GCD.BigOperators

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89.SquarefreeDensity

open SquarefreeDensitySpec
open Classical

private theorem eval_sub (L : AffineForm) (m n : ℤ) :
    L.eval m - L.eval n = (L.a : ℤ) * (m - n) := by
  simp only [AffineForm.eval]
  ring

private theorem eval_modEq {q m n : ℕ} (h : m ≡ n [MOD q]) (L : AffineForm) :
    L.eval (m : ℤ) ≡ L.eval (n : ℤ) [ZMOD (q : ℤ)] := by
  rw [Int.modEq_iff_dvd, eval_sub]
  exact dvd_mul_of_dvd_right (Nat.modEq_iff_dvd.mp h) _

private theorem eval_dvd_congr {q m n : ℕ} (h : m ≡ n [MOD q]) (L : AffineForm) :
    (q : ℤ) ∣ L.eval (m : ℤ) ↔ (q : ℤ) ∣ L.eval (n : ℤ) := by
  rw [← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
  exact ⟨fun hn => (eval_modEq h L).symm.trans hn, (eval_modEq h L).trans⟩

private theorem roots_modEq {L : AffineForm} (hL : L.IsPrimitive)
    {p m n : ℕ} (hp : p.Prime) (hm : (p : ℤ) ^ 2 ∣ L.eval m)
    (hn : (p : ℤ) ^ 2 ∣ L.eval n) : m ≡ n [MOD p ^ 2] := by
  have hpa : ¬ p ∣ L.a := by
    intro h
    have ha : (p : ℤ) ∣ (L.a : ℤ) := by exact_mod_cast h
    have hpm : (p : ℤ) ∣ L.eval m :=
      dvd_trans (by rw [pow_two]; exact dvd_mul_right _ _) hm
    have hc : (p : ℤ) ∣ L.c := by
      have hh := dvd_sub hpm (dvd_mul_of_dvd_left ha (m : ℤ))
      convert hh using 1
      simp [AffineForm.eval]
    have hg := Int.dvd_coe_gcd ha hc
    change Int.gcd (L.a : ℤ) L.c = 1 at hL
    rw [hL, Int.natCast_one] at hg
    exact hp.not_dvd_one (by exact_mod_cast hg)
  have hcop : (p ^ 2).Coprime L.a := ((hp.coprime_iff_not_dvd).mpr hpa).pow_left _
  have hcop' : Int.gcd ((p : ℤ) ^ 2) (L.a : ℤ) = 1 := by
    exact_mod_cast hcop
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  apply ApCrt.coprimeCancellation _ _ _ hcop'
  rw [← eval_sub]
  exact dvd_sub hn hm

private def roots (L : AffineForm) (p : ℕ) : Finset ℕ :=
  (Finset.range (p ^ 2)).filter fun n => (p : ℤ) ^ 2 ∣ L.eval n

private theorem roots_card {L : AffineForm} (hL : L.IsPrimitive)
    {p : ℕ} (hp : p.Prime) : (roots L p).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro m hm n hn
  simp only [roots, Finset.mem_filter, Finset.mem_range] at hm hn
  have heq := roots_modEq hL hp hm.2 hn.2
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hm.1, Nat.mod_eq_of_lt hn.1] using heq

theorem badResiduesCard : badResiduesCardStatement := by
  intro J hJ p hp
  have h : badResidues J p = J.biUnion (fun L => roots L p) := by
    ext n
    simp only [badResidues, roots, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion]
    tauto
  rw [h]
  calc
    _ ≤ ∑ L ∈ J, (roots L p).card := Finset.card_biUnion_le
    _ ≤ ∑ _L ∈ J, 1 := Finset.sum_le_sum fun L hL => roots_card (hJ L hL) hp
    _ = _ := by simp

private theorem root_count_prefix {L : AffineForm} (hL : L.IsPrimitive)
    {p N : ℕ} (hp : p.Prime) :
    ((Finset.Icc 1 N).filter fun n : ℕ => (p : ℤ) ^ 2 ∣ L.eval n).card ≤ N / p ^ 2 + 1 := by
  rw [← Finset.card_range (N / p ^ 2 + 1)]
  apply Finset.card_le_card_of_injOn (fun n : ℕ => n / p ^ 2)
    (t := Finset.range (N / p ^ 2 + 1))
  · intro n hn
    have hnN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnN))
  · intro m hm n hn hdiv
    change m / p ^ 2 = n / p ^ 2 at hdiv
    have heq := roots_modEq hL hp (Finset.mem_filter.mp hm).2 (Finset.mem_filter.mp hn).2
    have hm' := Nat.mod_add_div m (p ^ 2)
    have hn' := Nat.mod_add_div n (p ^ 2)
    change m % (p ^ 2) = n % (p ^ 2) at heq
    rw [heq, hdiv, hn'] at hm'
    exact hm'.symm

private noncomputable def primeReciprocalSquare (P p : ℕ) : ℝ :=
  if p.Prime ∧ P < p then 1 / (p : ℝ) ^ 2 else 0

private theorem primeReciprocalSquare_nonneg (P p : ℕ) : 0 ≤ primeReciprocalSquare P p := by
  unfold primeReciprocalSquare
  split <;> positivity

private theorem primeReciprocalSquare_summable (P : ℕ) :
    Summable (primeReciprocalSquare P) := by
  apply Summable.of_nonneg_of_le (primeReciprocalSquare_nonneg P) _
    ((Real.summable_one_div_nat_pow).mpr (by decide : 1 < (2 : ℕ)))
  intro p
  unfold primeReciprocalSquare
  split
  · exact le_rfl
  · positivity

private theorem cutoff_for_prime_sq {L : AffineForm} {B n N p : ℕ}
    (hB : L.a + L.c.natAbs ≤ B) (hn : 0 < n) (hnN : n ≤ N)
    (hpos : 0 < L.eval n) (hdiv : (p : ℤ) ^ 2 ∣ L.eval n) :
    p ≤ (B * N).sqrt := by
  have hN : 1 ≤ N := hn.trans_le hnN
  have hh : (p : ℤ) ^ 2 ≤ L.eval n := Int.le_of_dvd hpos hdiv
  have hc : L.c ≤ (L.c.natAbs : ℤ) := Int.le_natAbs
  have heval : L.eval n ≤ ((B * N : ℕ) : ℤ) := by
    rw [AffineForm.eval]
    push_cast
    calc
      _ ≤ (L.a : ℤ) * (N : ℤ) + (L.c.natAbs : ℤ) :=
        add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hnN) (by positivity)) hc
      _ ≤ ((L.a : ℤ) + (L.c.natAbs : ℤ)) * N := by
        rw [add_mul]
        exact add_le_add_right (le_mul_of_one_le_right (by positivity : (0 : ℤ) ≤ L.c.natAbs) (by exact_mod_cast hN : (1 : ℤ) ≤ (N : ℤ))) _
      _ ≤ (B : ℤ) * N := by
        gcongr
        exact_mod_cast hB
  apply Nat.le_sqrt'.mpr
  exact_mod_cast hh.trans heval

theorem lateExclusionsBound : lateExclusionsBoundStatement := by
  intro J hJ
  let B := J.sup fun L => L.a + L.c.natAbs
  refine ⟨(J.card : ℝ) * Real.sqrt B, by positivity, ?_⟩
  intro N P
  let S := (Finset.Icc 1 (B * N).sqrt).filter fun p => p.Prime ∧ P < p
  let T := fun (p : ℕ) (L : AffineForm) =>
    (Finset.Icc 1 N).filter fun n : ℕ => (p : ℤ) ^ 2 ∣ L.eval n
  have hsub : lateExclusions J N P ⊆ S.biUnion (fun p => J.biUnion (T p)) := by
    intro n hn
    obtain ⟨hn, L, hL, hpos, p, hp, hP, hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn₁, hnN⟩ := Finset.mem_Icc.mp hn
    have hb := cutoff_for_prime_sq (Finset.le_sup (f := fun L : AffineForm =>
      L.a + L.c.natAbs) hL) hn₁ hnN hpos hd
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hb⟩, hp, hP⟩,
      Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_filter.mpr ⟨hn, hd⟩⟩⟩
  have hcard : (S.card : ℝ) ≤ Real.sqrt B * Real.sqrt N := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ B), ← Nat.cast_mul]
    apply le_trans (b := ((B * N).sqrt : ℝ))
    · exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (B * N).sqrt)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' (B * N))
  have hsum : (∑ p ∈ S, primeReciprocalSquare P p) ≤ primeTail P :=
    (primeReciprocalSquare_summable P).sum_le_tsum _ fun p _ => primeReciprocalSquare_nonneg P p
  calc
    _ ≤ ∑ p ∈ S, ((J.biUnion (T p)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ p ∈ S, (J.card : ℝ) * ((N : ℝ) * primeReciprocalSquare P p + 1) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      calc
        _ ≤ ∑ L ∈ J, ((T p L).card : ℝ) := by
          exact_mod_cast (Finset.card_biUnion_le : (J.biUnion (T p)).card ≤ _)
        _ ≤ ∑ _L ∈ J, ((N : ℝ) * primeReciprocalSquare P p + 1) := by
          apply Finset.sum_le_sum
          intro L hL
          have hc := root_count_prefix (hJ L hL) (N := N) hp'.1
          have hd := Nat.cast_div_le (α := ℝ) (m := N) (n := p ^ 2)
          simp only [primeReciprocalSquare, ite_eq_left hp', mul_one_div]
          push_cast at hd
          exact (by exact_mod_cast hc : ((T p L).card : ℝ) ≤ ↑(N / p ^ 2) + 1)
            |>.trans (add_le_add_left hd 1)
        _ = _ := by simp [nsmul_eq_mul, mul_add]
    _ = (J.card : ℝ) * N * (∑ p ∈ S, primeReciprocalSquare P p) +
        J.card * S.card := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.mul_sum, mul_assoc]
      ring
    _ ≤ _ := by
      rw [mul_assoc (J.card : ℝ) (Real.sqrt B) (Real.sqrt N)]
      exact add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
        (mul_le_mul_of_nonneg_left hcard (by positivity))

private theorem prefixIndices_nat (N : ℕ) : prefixIndices (N : ℝ) = Finset.Icc 1 N := by
  simp [prefixIndices, LocalUniformity.initialSegment]

private theorem prefixAverage_range (a : ArithmeticSequence) (N : ℕ) :
    prefixAverage (N : ℝ) a = (∑ i ∈ Finset.range N, a (i + 1)) / (N : ℂ) := by
  rw [prefixAverage, prefixIndices_nat, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem positive_period_shift {a : ArithmeticSequence} {q : ℕ}
    (h : ∀ n : ℕ, 0 < n → a (n + q) = a n) :
    Function.Periodic (fun n : ℕ => a (n + 1)) q := by
  intro n
  simpa only [Nat.add_right_comm] using h (n + 1) (Nat.succ_pos n)

private theorem period_of_dvd {a : ArithmeticSequence} {m q : ℕ}
    (h : ∀ n : ℕ, 0 < n → a (n + q) = a n) (hd : q ∣ m) :
    ∀ n : ℕ, 0 < n → a (n + m) = a n := by
  obtain ⟨k, rfl⟩ := hd
  intro n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [Nat.succ_eq_add_one, Nat.nsmul_eq_mul, Nat.mul_comm q k,
    Nat.add_right_comm i] using (positive_period_shift h).nsmul k i

private theorem periodic_sum_decompose (g : ℕ → ℂ) {q : ℕ}
    (h : Function.Periodic g q) (k r : ℕ) :
    (∑ i ∈ Finset.range (k * q + r), g i) =
      (k : ℂ) * (∑ i ∈ Finset.range q, g i) + ∑ i ∈ Finset.range r, g i := by
  have block : ∀ k : ℕ, (∑ i ∈ Finset.range (k * q), g i) =
      (k : ℂ) * (∑ i ∈ Finset.range q, g i) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simpa only [Nat.nsmul_eq_mul, Nat.add_comm i] using h.nsmul k i
  rw [Finset.sum_range_add, block]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Nat.nsmul_eq_mul, Nat.add_comm i] using h.nsmul k i

private theorem reciprocal_nat_tendsto : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem positive_period_mean {a : ArithmeticSequence} {q : ℕ} (hq : 0 < q)
    (h : ∀ n : ℕ, 0 < n → a (n + q) = a n) :
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) a) atTop (𝓝 (prefixAverage (q : ℝ) a)) := by
  let z := prefixAverage (q : ℝ) a
  let g := fun i : ℕ => a (i + 1) - z
  have hz : (∑ i ∈ Finset.range q, g i) = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      z, prefixAverage_range]
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp [hq']
    ring
  have hg : Function.Periodic g q := by
    intro n
    exact congrArg (· - z) (positive_period_shift h n)
  let C := ∑ i ∈ Finset.range q, ‖g i‖
  have hC (N : ℕ) (hN : 0 < N) : ‖prefixAverage (N : ℝ) a - z‖ ≤ C * (N : ℝ)⁻¹ := by
    have hh : prefixAverage (N : ℝ) a - z =
        (∑ i ∈ Finset.range N, g i) / (N : ℂ) := by
      rw [prefixAverage_range]
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp [hN']
    have hdiv : N / q * q + N % q = N := by simpa [add_comm, mul_comm] using Nat.mod_add_div N q
    have hsum := periodic_sum_decompose g hg (N / q) (N % q)
    rw [hdiv, hz, mul_zero, zero_add] at hsum
    rw [hh, hsum, norm_div, Complex.norm_natCast, div_eq_mul_inv]
    gcongr
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (Nat.mod_lt _ hq).le) fun i _ _ => norm_nonneg _)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  refine squeeze_zero' (g := fun N : ℕ => C * (N : ℝ)⁻¹) (Eventually.of_forall fun N => norm_nonneg (prefixAverage (N : ℝ) a - z)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    simpa [dist_eq_norm] using hC N hN
  · simpa using reciprocal_nat_tendsto.const_mul C

private def locallyBad (J : Finset AffineForm) (p n : ℕ) : Prop :=
  ∃ L ∈ J, (p : ℤ) ^ 2 ∣ L.eval n

private noncomputable def localIndicator (J : Finset AffineForm) (p : ℕ) :
    ArithmeticSequence := fun n => if locallyBad J p n then 0 else 1

private theorem locallyBad_period (J : Finset AffineForm) (p : ℕ) :
    Function.Periodic (locallyBad J p) (p ^ 2) := by
  intro n
  have hh := Nat.periodic_mod (p ^ 2) n
  change n + p ^ 2 ≡ n [MOD p ^ 2] at hh
  apply propext
  simp only [locallyBad]
  push_cast at *
  exact exists_congr fun L => and_congr_right fun _ => by
    simpa only [Nat.cast_pow, Nat.cast_add] using eval_dvd_congr hh L

private theorem localIndicator_period (J : Finset AffineForm) (p : ℕ) :
    Function.Periodic (localIndicator J p) (p ^ 2) := by
  intro n
  simp only [localIndicator, locallyBad_period J p n]

private theorem localIndicator_mean (J : Finset AffineForm) {p : ℕ} (hp : 0 < p) :
    prefixAverage (p ^ 2 : ℕ) (localIndicator J p) = (localFactor J p : ℂ) := by
  have hcount := Nat.filter_Ico_card_eq_of_periodic 1 (p ^ 2) (locallyBad J p)
    (locallyBad_period J p)
  rw [Nat.count_eq_card_filter_range, Nat.add_comm 1, Finset.Ico_add_one_right_eq_Icc] at hcount
  have hbad : (Finset.range (p ^ 2)).filter (locallyBad J p) = badResidues J p := by
    ext n
    simp [locallyBad, badResidues]
  rw [hbad] at hcount
  have hs : (∑ i ∈ Finset.Icc 1 (p ^ 2), localIndicator J p i) =
      ((p ^ 2 : ℕ) : ℂ) - ((badResidues J p).card : ℂ) := by
    simp only [localIndicator, Finset.sum_ite, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hh := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (p ^ 2)) (locallyBad J p)
    rw [hcount, Nat.card_Icc, Nat.add_sub_cancel] at hh
    have hh' : ((badResidues J p).card : ℂ) +
        (((Finset.Icc 1 (p ^ 2)).filter fun n => ¬ locallyBad J p n).card : ℂ) = (p ^ 2 : ℕ) := by
      exact_mod_cast hh
    exact eq_sub_of_add_eq (by simpa only [add_comm] using hh')
  rw [prefixAverage, prefixIndices_nat, hs, localFactor]
  push_cast
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

private theorem sum_zmod_val {q : ℕ} [NeZero q] (g : ℕ → ℂ) :
    (∑ x : ZMod q, g x.val) = ∑ n ∈ Finset.range q, g n := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (ZMod.finEquiv q).symm.toEquiv _ _ ?_
  intro x
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q => rfl

private theorem crt_mean {a b : ArithmeticSequence} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    (ha : ∀ j : ℕ, 0 < j → a (j + m) = a j)
    (hb : ∀ j : ℕ, 0 < j → b (j + n) = b j) :
    prefixAverage ((m * n : ℕ) : ℝ) (fun j => a j * b j) =
      prefixAverage (m : ℝ) a * prefixAverage (n : ℝ) b := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  let e := ZMod.chineseRemainder hcop
  have hsum :
      (∑ x : ZMod (m * n), a (x.val + 1) * b (x.val + 1)) =
        ∑ x : ZMod m × ZMod n, a (x.1.val + 1) * b (x.2.val + 1) := by
    refine Fintype.sum_equiv e.toEquiv _ _ ?_
    intro x
    change a (x.val + 1) * b (x.val + 1) =
      a ((e x).1.val + 1) * b ((e x).2.val + 1)
    have he : e x = ((x.val : ZMod m), (x.val : ZMod n)) := by
      have hh := map_natCast e x.val
      rwa [ZMod.natCast_zmod_val] at hh
    rw [he, ZMod.val_natCast, ZMod.val_natCast]
    exact congrArg₂ (· * ·) ((positive_period_shift ha).map_mod_nat x.val).symm
      ((positive_period_shift hb).map_mod_nat x.val).symm
  rw [Fintype.sum_prod_type] at hsum
  simp only [← Finset.mul_sum, ← Finset.sum_mul] at hsum
  rw [sum_zmod_val (fun j => a (j + 1) * b (j + 1)),
    sum_zmod_val (fun j => a (j + 1)), sum_zmod_val (fun j => b (j + 1))] at hsum
  simp only [prefixAverage_range]
  rw [hsum, Nat.cast_mul, mul_div_mul_comm]

private theorem sieveWeight_period {a : ArithmeticSequence} {D M : ℕ} {J : Finset AffineForm}
    {S : Finset ℕ} (ha : ∀ j : ℕ, 0 < j → a (j + D) = a j) (hD : D ∣ M)
    (hS : ∀ p ∈ S, p ^ 2 ∣ M) :
    ∀ j : ℕ, 0 < j → sieveWeight a J S (j + M) = sieveWeight a J S j := by
  intro j hj
  unfold sieveWeight
  rw [period_of_dvd ha hD j hj]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : j + M ≡ j [MOD p ^ 2] := by
    obtain ⟨k, hk⟩ := hS p hp
    rw [hk, Nat.mul_comm (p ^ 2)]
    simpa only [Nat.ModEq, Nat.nsmul_eq_mul] using (Nat.periodic_mod (p ^ 2)).nsmul k j
  have hprop : (∃ L ∈ J, (p : ℤ) ^ 2 ∣ L.eval (j + M : ℕ)) ↔
      ∃ L ∈ J, (p : ℤ) ^ 2 ∣ L.eval j := by
    exact exists_congr fun L => and_congr_right fun _ => by
      simpa only [Nat.cast_pow] using eval_dvd_congr he L
  by_cases h : ∃ L ∈ J, (p : ℤ) ^ 2 ∣ L.eval j
  · simp only [ite_eq_left h, ite_eq_left (hprop.mpr h)]
  · simp only [ite_eq_right h, ite_eq_right (mt hprop.mp h)]

private theorem sieve_modulus_dvd {D : ℕ} {S : Finset ℕ} {p : ℕ}
    (h : p ∈ D.primeFactors ∪ S) : p ^ 2 ∣ D ^ 2 * ∏ q ∈ S, q ^ 2 := by
  rcases Finset.mem_union.mp h with hp | hp
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) _) _
  · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q ^ 2) hp) _

private theorem sieve_modulus_pos {D : ℕ} {S : Finset ℕ} (hD : 0 < D)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ D) : 0 < D ^ 2 * ∏ p ∈ S, p ^ 2 :=
  Nat.mul_pos (pow_pos hD _) (Finset.prod_pos fun p hp => pow_pos (hS p hp).1.pos _)

private theorem sieve_crt {a : ArithmeticSequence} {J : Finset AffineForm} {D : ℕ}
    (hD : 0 < D) (ha : ∀ n : ℕ, 0 < n → a (n + D) = a n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ D) :
    prefixAverage ((D ^ 2 * ∏ p ∈ S, p ^ 2 : ℕ) : ℝ) (sieveWeight a J (D.primeFactors ∪ S)) =
      densityBase a J D * ((∏ p ∈ S, localFactor J p : ℝ) : ℂ) := by
  induction S using Finset.induction_on with
  | empty => simp [densityBase]
  | insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self ..)
    have hS' : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ D := fun q hq =>
      hS q (Finset.mem_insert_of_mem hq)
    have hcop : (D ^ 2 * ∏ q ∈ S, q ^ 2).Coprime (p ^ 2) := by
      apply Nat.Coprime.mul_left
      · exact ((hp.1.coprime_iff_not_dvd.mpr hp.2).symm.pow_left _).pow_right _
      · apply Nat.coprime_prod_left_iff.mpr
        intro q hq
        have hqp : q ≠ p := by rintro rfl; exact hpS hq
        exact ((Nat.coprime_primes (hS' q hq).1 hp.1).mpr hqp).pow_left _ |>.pow_right _
    have he : D.primeFactors ∪ insert p S = insert p (D.primeFactors ∪ S) := by
      ext q
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    have hnot : p ∉ D.primeFactors ∪ S := by
      simp only [Finset.mem_union, not_or]
      exact ⟨fun h => hp.2 (Nat.dvd_of_mem_primeFactors h), hpS⟩
    have hsplit : sieveWeight a J (insert p (D.primeFactors ∪ S)) =
        fun j => sieveWeight a J (D.primeFactors ∪ S) j * localIndicator J p j := by
      funext j
      simp only [sieveWeight, Finset.prod_insert hnot, localIndicator, locallyBad]
      ac_rfl
    have hper : ∀ j : ℕ, 0 < j →
        sieveWeight a J (D.primeFactors ∪ S) (j + (D ^ 2 * ∏ q ∈ S, q ^ 2)) =
          sieveWeight a J (D.primeFactors ∪ S) j :=
      sieveWeight_period ha (dvd_mul_of_dvd_left (dvd_pow_self D (by decide)) _) fun _ =>
        sieve_modulus_dvd
    rw [he, hsplit, Finset.prod_insert hpS, Finset.prod_insert hpS,
      ← mul_assoc, mul_right_comm (D ^ 2), crt_mean (sieve_modulus_pos hD hS')
        (pow_pos hp.1.pos _) hcop hper (fun j _ => localIndicator_period J p j),
      ih hS', localIndicator_mean J hp.1.pos]
    push_cast
    ring

theorem finiteSieveMean : finiteSieveMeanStatement := by
  intro a J D S hD ha hS
  dsimp only
  have hper : ∀ j : ℕ, 0 < j →
      sieveWeight a J (D.primeFactors ∪ S) (j + (D ^ 2 * ∏ q ∈ S, q ^ 2)) =
        sieveWeight a J (D.primeFactors ∪ S) j :=
    sieveWeight_period ha (dvd_mul_of_dvd_left (dvd_pow_self D (by decide)) _) fun _ =>
      sieve_modulus_dvd
  refine ⟨hper, sieve_crt hD ha S hS, ?_⟩
  rw [← sieve_crt hD ha S hS]
  exact positive_period_mean (sieve_modulus_pos hD hS) hper

private theorem localFactor_bounds (J : Finset AffineForm) (p : ℕ) :
    0 ≤ localFactor J p ∧ localFactor J p ≤ 1 := by
  have hc : (badResidues J p).card ≤ p ^ 2 := by
    simpa [badResidues] using
      (Finset.card_filter_le (Finset.range (p ^ 2))
        (fun r : ℕ => ∃ L ∈ J, (p : ℤ) ^ 2 ∣ L.eval r))
  constructor
  · unfold localFactor
    by_cases hp : p = 0
    · simp [hp]
    · have hp' : 0 < (p : ℝ) ^ 2 := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hp) _
      exact sub_nonneg.mpr ((div_le_one hp').mpr (by exact_mod_cast hc))
  · unfold localFactor
    exact sub_le_self _ (by positivity)

private theorem eulerFactor_multipliable (J : Finset AffineForm) (D : ℕ) :
    Multipliable (eulerFactor J D) := by
  have hn p : 0 ≤ eulerFactor J D p := by
    unfold eulerFactor
    split
    · exact (localFactor_bounds J p).1
    · norm_num
  have ho p : eulerFactor J D p ≤ 1 := by
    unfold eulerFactor
    split
    · exact (localFactor_bounds J p).2
    · rfl
  have hanti := Finset.prod_anti_set_of_le_one₀ hn ho
  have hbd : BddBelow (Set.range fun s : Finset ℕ => ∏ p ∈ s, eulerFactor J D p) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact Finset.prod_nonneg fun p _ => hn p⟩
  exact ⟨_, tendsto_atTop_isGLB hanti (isGLB_csInf (Set.range_nonempty _) hbd)⟩

private noncomputable def sievePrimes (D P : ℕ) : Finset ℕ :=
  (Finset.range (P + 1)).filter fun p => p.Prime ∧ ¬ p ∣ D

private theorem sieveProducts_tendsto (J : Finset AffineForm) (D : ℕ) :
    Tendsto (fun P : ℕ => ∏ p ∈ sievePrimes D P, localFactor J p) atTop
      (𝓝 (∏' p : ℕ, eulerFactor J D p)) := by
  have ht := (eulerFactor_multipliable J D).hasProd.tendsto_prod_nat
  refine (ht.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)).congr ?_
  intro P
  rw [sievePrimes, Finset.prod_filter]
  rfl

private theorem primeTail_tendsto : Tendsto primeTail atTop (𝓝 0) := by
  let g := primeReciprocalSquare 0
  have hg := primeReciprocalSquare_summable 0
  have he (P : ℕ) : primeTail P =
      (∑' p : ℕ, g p) - ∑ p ∈ Finset.range (P + 1), g p := by
    have h₁ := (primeReciprocalSquare_summable P).sum_add_tsum_nat_add (P + 1)
    have h₂ := hg.sum_add_tsum_nat_add (P + 1)
    have hz : ∑ p ∈ Finset.range (P + 1), primeReciprocalSquare P p = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hnot : ¬ P < p := by have := Finset.mem_range.mp hp; omega
      simp [primeReciprocalSquare, hnot]
    have heq : (∑' i : ℕ, primeReciprocalSquare P (i + (P + 1))) =
        ∑' i : ℕ, g (i + (P + 1)) := by
      congr 1
      funext i
      have hi : P < i + (P + 1) := by omega
      simp [g, primeReciprocalSquare, hi, Nat.zero_lt_of_lt hi]
    change _ + _ = primeTail P at h₁
    rw [hz, zero_add, heq] at h₁
    linarith
  have h := (tendsto_const_nhds (x := ∑' p : ℕ, g p)).sub
    (hg.hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id))
  rw [sub_self] at h
  exact h.congr fun P => (he P).symm

private theorem log_of_prefix {a : ArithmeticSequence} {z : ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ C)
    (h : Tendsto (fun N : ℕ => prefixAverage (N : ℝ) a) atTop (𝓝 z)) :
    UniformLogConvergence a z := by
  apply (uniformLogConvergence_iff a z).mpr
  intro ε hε
  obtain ⟨W₀, hW₀, hW⟩ := uniform_log_limit_of_prefix (fun _ : Unit => a) z C hC
    (fun _ => hb) (fun δ hδ => by
      simpa only [dist_eq_norm, eventually_atTop, forall_const] using (Metric.tendsto_atTop.mp h δ hδ))
    ε hε
  exact ⟨W₀, hW₀, fun X W h₁ h₂ => (hW X W h₁ h₂ ()).1⟩

private theorem affine_eval_bound {J : Finset AffineForm} {L : AffineForm} (hL : L ∈ J)
    {n : ℕ} (hn : J.sup (fun L => L.c.natAbs) < n) : 0 < L.eval n := by
  have hc : L.c.natAbs < n := (Finset.le_sup (f := fun L : AffineForm => L.c.natAbs) hL).trans_lt hn
  have hn' : (L.c.natAbs : ℤ) < (n : ℤ) := by exact_mod_cast hc
  have h₁ : (1 : ℤ) ≤ (L.a : ℤ) := by exact_mod_cast L.a_pos
  have h₂ : (n : ℤ) ≤ (L.a : ℤ) * n := le_mul_of_one_le_left (by positivity) h₁
  have habs : -L.c ≤ (L.c.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -L.c))
  unfold AffineForm.eval
  omega

private theorem moebius_sq_affine {L : AffineForm} {n : ℕ} (hn : 0 < L.eval n) :
    zeroExtend moebius (L.eval n) ^ 2 =
      if ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ 2 ∣ L.eval n then 0 else 1 := by
  rw [zeroExtend_positive _ _ hn, LocalUniformity.Arith.moebius_sq _
    (Int.pos_iff_toNat_pos.mp hn)]
  have hs : Squarefree (L.eval n).toNat ↔ ¬ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ 2 ∣ L.eval n := by
    rw [Nat.squarefree_iff_prime_squarefree, not_exists]
    refine forall_congr' fun p => ?_
    rw [not_and]
    have he : p * p ∣ (L.eval n).toNat ↔ (p : ℤ) ^ 2 ∣ L.eval n := by
      have he := Int.natCast_dvd_natCast (m := p * p) (n := (L.eval n).toNat)
      simpa only [Nat.cast_mul, Int.toNat_of_nonneg hn.le, pow_two] using he.symm
    simp only [he]
  by_cases h : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ 2 ∣ L.eval n
  · simp only [ite_eq_left h, ite_eq_right (fun hs' => hs.mp hs' h)]
  · simp only [ite_eq_right h, ite_eq_left (hs.mpr h)]

private theorem prod_indicators {ι : Type*} (S : Finset ι) (bad : ι → Prop) [DecidablePred bad] :
    (∏ x ∈ S, (if bad x then (0 : ℂ) else 1)) =
      if ∃ x ∈ S, bad x then 0 else 1 := by
  by_cases h : ∃ x ∈ S, bad x
  · obtain ⟨x, hx, hx'⟩ := h
    rw [ite_eq_left ⟨x, hx, hx'⟩]
    exact Finset.prod_eq_zero hx (ite_eq_left hx')
  · rw [ite_eq_right h]
    exact Finset.prod_eq_one fun x hx => ite_eq_right (fun h' => h ⟨x, hx, h'⟩)

private theorem squarefreeWeight_eq_sieve {a : ArithmeticSequence} {J : Finset AffineForm}
    {D P N n : ℕ} (hD : 0 < D) (hn : n ∈ Finset.Icc 1 N) (hpos : ∀ L ∈ J, 0 < L.eval n)
    (hlate : n ∉ lateExclusions J N P) :
    squarefreeWeight a J n = sieveWeight a J (D.primeFactors ∪ sievePrimes D P) n := by
  unfold squarefreeWeight sieveWeight
  congr 1
  calc
    _ = ∏ L ∈ J, (if ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ 2 ∣ L.eval n then 0 else 1) :=
      Finset.prod_congr rfl fun L hL => moebius_sq_affine (hpos L hL)
    _ = _ := by
      rw [prod_indicators, prod_indicators]
      have he :
          (∃ L ∈ J, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ 2 ∣ L.eval n) ↔
            ∃ p ∈ D.primeFactors ∪ sievePrimes D P, ∃ L ∈ J, (p : ℤ) ^ 2 ∣ L.eval n := by
        constructor
        · rintro ⟨L, hL, p, hp, hd⟩
          have hpP : p ≤ P := by
            by_contra! hg
            exact hlate (Finset.mem_filter.mpr ⟨hn, L, hL, hpos L hL, p, hp, hg, hd⟩)
          refine ⟨p, ?_, L, hL, hd⟩
          by_cases hpD : p ∣ D
          · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, hpD, hD.ne'⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpP), hp, hpD⟩)
        · rintro ⟨p, hp, L, hL, hd⟩
          refine ⟨L, hL, p, ?_, hd⟩
          rcases Finset.mem_union.mp hp with hp | hp
          · exact Nat.prime_of_mem_primeFactors hp
          · exact (Finset.mem_filter.mp hp).2.1
      by_cases h : ∃ L ∈ J, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ 2 ∣ L.eval n
      · simp only [ite_eq_left h, ite_eq_left (he.mp h)]
      · simp only [ite_eq_right h, ite_eq_right (mt he.mpr h)]

private theorem squarefreeWeight_norm_le (a : ArithmeticSequence) (J : Finset AffineForm)
    (n : ℕ) : ‖squarefreeWeight a J n‖ ≤ ‖a n‖ := by
  rw [squarefreeWeight, norm_mul, norm_prod]
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (a n))).trans_eq (mul_one _)
  apply Finset.prod_le_one₀
  · exact fun _ _ => norm_nonneg _
  · intro L _
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _)
      (zeroExtend_mem_K _ LocalUniformity.Arith.moebius_one_bounded _)

private theorem sieveWeight_norm_le (a : ArithmeticSequence) (J : Finset AffineForm)
    (S : Finset ℕ) (n : ℕ) : ‖sieveWeight a J S n‖ ≤ ‖a n‖ := by
  unfold sieveWeight
  rw [prod_indicators]
  split <;> simp

private theorem prefix_diff_on {a b : ArithmeticSequence} {S : Finset ℕ} {C : ℝ}
    {N : ℕ} (hN : 0 < N) (hC : 0 ≤ C)
    (hd : ∀ n ∈ Finset.Icc 1 N, n ∉ S → a n = b n)
    (hb : ∀ n ∈ Finset.Icc 1 N, ‖a n - b n‖ ≤ C) :
    ‖prefixAverage (N : ℝ) a - prefixAverage (N : ℝ) b‖ ≤ C * S.card / N := by
  simp only [prefixAverage, prefixIndices_nat, ← sub_div, ← Finset.sum_sub_distrib, norm_div,
    Complex.norm_real, Real.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n - b n‖ := norm_sum_le _ _
    _ = ∑ n ∈ (Finset.Icc 1 N).filter (· ∈ S), ‖a n - b n‖ := by
      symm
      apply Finset.sum_filter_of_ne (p := (· ∈ S))
      intro n hn hne
      by_contra hmem
      exact hne (by simp [hd n hn hmem])
    _ ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (· ∈ S), C :=
      Finset.sum_le_sum fun n hn => hb n (Finset.mem_filter.mp hn).1
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm C]
      have hc : ((Finset.Icc 1 N).filter (· ∈ S)).card ≤ S.card :=
        Finset.card_le_card fun n hn => (Finset.mem_filter.mp hn).2
      have hc' : (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) ≤ S.card := by exact_mod_cast hc
      exact mul_le_mul_of_nonneg_right hc' hC

private theorem sqrt_ratio_tendsto : Tendsto (fun N : ℕ => Real.sqrt N / (N : ℝ)) atTop (𝓝 0) := by
  apply (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  change (Real.sqrt N)⁻¹ = _
  rw [inv_eq_one_div, div_eq_div_iff (Real.sqrt_pos_of_pos hN').ne' hN'.ne',
    ← sq, Real.sq_sqrt hN'.le, one_mul]

private theorem positive_period_bounded {a : ArithmeticSequence} {D : ℕ} (hD : 0 < D)
    (h : ∀ n : ℕ, 0 < n → a (n + D) = a n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖a n‖ ≤ C := by
  refine ⟨∑ i ∈ Finset.range D, ‖a (i + 1)‖,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← (positive_period_shift h).map_mod_nat i]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (a (j + 1)))
    (Finset.mem_range.mpr (Nat.mod_lt i hD))

private theorem sieve_prefix_error {a : ArithmeticSequence} {J : Finset AffineForm}
    {D N P : ℕ} (hD : 0 < D) (hN : 0 < N)
    {C A : ℝ} (hC : 0 ≤ C) (ha : ∀ n : ℕ, 0 < n → ‖a n‖ ≤ C)
    (ht : (lateExclusions J N P).card ≤
      (J.card : ℝ) * N * primeTail P + A * Real.sqrt N) :
    ‖prefixAverage (N : ℝ) (squarefreeWeight a J) -
      prefixAverage (N : ℝ) (sieveWeight a J (D.primeFactors ∪ sievePrimes D P))‖ ≤
        2 * C * J.card * primeTail P +
          2 * C * (((J.sup (fun L => L.c.natAbs) : ℕ) : ℝ) * (N : ℝ)⁻¹ + A * (Real.sqrt N / N)) := by
  let K := J.sup (fun L => L.c.natAbs)
  let S := Finset.Icc 1 K ∪ lateExclusions J N P
  have hb : (S.card : ℝ) ≤ (K : ℝ) + (J.card : ℝ) * N * primeTail P + A * Real.sqrt N := by
    have hs : (S.card : ℝ) ≤ (K : ℝ) + (lateExclusions J N P).card := by
      exact_mod_cast (Finset.card_union_le _ _).trans_eq (by simp [Nat.card_Icc])
    linarith
  have h := prefix_diff_on (S := S) hN (C := 2 * C) (by positivity)
    (a := squarefreeWeight a J) (b := sieveWeight a J (D.primeFactors ∪ sievePrimes D P))
    (fun n hn hs => by
      have hn' := (Finset.mem_Icc.mp hn).1
      rw [Finset.mem_union, not_or] at hs
      have hKn : K < n := by
        exact lt_of_not_ge fun hh => hs.1 (Finset.mem_Icc.mpr ⟨hn', hh⟩)
      exact squarefreeWeight_eq_sieve hD hn (fun L hL => affine_eval_bound hL hKn) hs.2)
    (fun n hn => by
      have hn' := (Finset.mem_Icc.mp hn).1
      have h₁ := (squarefreeWeight_norm_le a J n).trans (ha n hn')
      have h₂ := (sieveWeight_norm_le a J (D.primeFactors ∪ sievePrimes D P) n).trans (ha n hn')
      exact (norm_sub_le _ _).trans (by linarith))
  change _ ≤ _ + 2 * C * ((K : ℝ) * (N : ℝ)⁻¹ + A * (Real.sqrt N / N))
  calc
    _ ≤ 2 * C * S.card / N := h
    _ ≤ 2 * C * ((K : ℝ) + J.card * N * primeTail P + A * Real.sqrt N) / N := by
      gcongr
    _ = _ := by
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      field_simp [hN']
      ring

theorem squarefreeMean : squarefreeMeanStatement := by
  intro a J D hD ha hJ
  obtain ⟨C, hC, hb⟩ := positive_period_bounded hD ha
  obtain ⟨A, hA, ht⟩ := lateExclusionsBound J hJ
  refine ⟨eulerFactor_multipliable J D, ?_⟩
  let mean := densityMean a J D
  let truncMean := fun P => densityBase a J D *
    ((∏ p ∈ sievePrimes D P, localFactor J p : ℝ) : ℂ)
  have htruncMean : Tendsto truncMean atTop (𝓝 mean) :=
    ((sieveProducts_tendsto J D).ofReal).const_mul (densityBase a J D)
  have htrunc (P : ℕ) : Tendsto
      (fun N : ℕ => prefixAverage (N : ℝ) (sieveWeight a J (D.primeFactors ∪ sievePrimes D P)))
      atTop (𝓝 (truncMean P)) :=
    (finiteSieveMean a J D _ hD ha fun p hp => (Finset.mem_filter.mp hp).2).2.2
  have hta : Tendsto (fun P => (2 * C * J.card) * primeTail P) atTop (𝓝 0) := by
    simpa using primeTail_tendsto.const_mul (2 * C * J.card)
  have hrem : Tendsto (fun N : ℕ => 2 * C * (((J.sup (fun L => L.c.natAbs) : ℕ) : ℝ) *
      (N : ℝ)⁻¹ + A * (Real.sqrt N / N))) atTop (𝓝 0) := by
    simpa using (((reciprocal_nat_tendsto.const_mul ((J.sup (fun L => L.c.natAbs) : ℕ) : ℝ)).add
      (sqrt_ratio_tendsto.const_mul A)).const_mul (2 * C))
  have hm : Tendsto (fun N : ℕ => prefixAverage (N : ℝ) (squarefreeWeight a J))
      atTop (𝓝 mean) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hδ : 0 < ε / 4 := by positivity
    obtain ⟨P, hP⟩ := ((Metric.tendsto_nhds.mp htruncMean (ε / 4) hδ).and
      ((tendsto_order.mp hta).2 (ε / 4) hδ)).exists
    have hclose : ∀ᶠ N : ℕ in atTop,
        dist (prefixAverage (N : ℝ) (squarefreeWeight a J)) mean < ε := by
      filter_upwards [eventually_gt_atTop (0 : ℕ), Metric.tendsto_nhds.mp (htrunc P) _ hδ,
        (tendsto_order.mp hrem).2 _ hδ] with N hN htr hE
      have happrox := sieve_prefix_error hD hN hC hb (ht N P)
      have h₁ := dist_triangle (prefixAverage (N : ℝ) (squarefreeWeight a J))
        (prefixAverage (N : ℝ) (sieveWeight a J (D.primeFactors ∪ sievePrimes D P))) mean
      have h₂ := dist_triangle
        (prefixAverage (N : ℝ) (sieveWeight a J (D.primeFactors ∪ sievePrimes D P))) (truncMean P) mean
      simp only [dist_eq_norm] at h₁ h₂ htr hP ⊢
      linarith [hP.1, hP.2]
    exact eventually_atTop.mp hclose
  exact ⟨hm, log_of_prefix hC (fun n hn => (squarefreeWeight_norm_le a J n).trans (hb n hn)) hm⟩

private theorem prefix_const_mul (a : ArithmeticSequence) (c : ℂ) (N : ℕ) :
    prefixAverage (N : ℝ) (fun n => c * a n) = c * prefixAverage (N : ℝ) a := by
  simp only [prefixAverage, ← Finset.mul_sum, mul_div_assoc]

private theorem prefix_congr_positive {a b : ArithmeticSequence}
    (h : ∀ n : ℕ, 0 < n → a n = b n) (N : ℕ) :
    prefixAverage (N : ℝ) a = prefixAverage (N : ℝ) b := by
  rw [prefixAverage_range, prefixAverage_range]
  congr 1
  exact Finset.sum_congr rfl fun i _ => h _ (Nat.succ_pos i)

private theorem prefix_difference_tendsto {a b : ArithmeticSequence} {K : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (he : ∀ n : ℕ, K < n → a n = b n)
    (hb : ∀ n : ℕ, 0 < n → ‖a n - b n‖ ≤ M) :
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) a - prefixAverage (N : ℝ) b) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (g := fun N : ℕ => (M * K) * (N : ℝ)⁻¹)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hh := prefix_diff_on (S := Finset.Icc 1 K) hN hM
      (fun n hn hs => he n (lt_of_not_ge fun hnK =>
        hs (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, hnK⟩)))
      (fun n hn => hb n (Finset.mem_Icc.mp hn).1)
    simpa [Nat.card_Icc, div_eq_mul_inv] using hh
  · simpa using reciprocal_nat_tendsto.const_mul (M * K)

theorem evenAffineMean : evenAffineMeanStatement := by
  intro k L f e a D ha hD hperiod hd he heven
  dsimp only
  let J := moebiusGroups L f
  let ψ : ArithmeticSequence := fun n => a n * contentWeight L f n
  let c := contentCoefficient L f e
  let b : ArithmeticSequence :=
    fun n => a n * ∏ i, zeroExtend (f i).sequence ((L i).eval n) ^ e i
  let b' : ArithmeticSequence := fun n => c * squarefreeWeight ψ J n
  have hψ : ∀ n : ℕ, 0 < n → ψ (n + D) = ψ n := by
    intro n hn
    simp only [ψ, hperiod n hn, Nat.cast_add, contentWeight_period L f D hd n]
  have hJ : ∀ P ∈ J, P.IsPrimitive := by
    intro P hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact ((primitiveGroups_properties L).2.1 _ ((primitiveGroups_properties L).1 i))
  have ht := (squarefreeMean ψ J D hD hψ hJ).2.1
  have ht' : Tendsto (fun N : ℕ => prefixAverage (N : ℝ) b') atTop
      (𝓝 (c * densityMean ψ J D)) :=
    (ht.const_mul c).congr fun N => (prefix_const_mul _ _ _).symm
  have hnone : (primitiveGroups L).filter (fun P => Odd (groupedExponent L e P)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro P hP
    obtain ⟨hpg, ho⟩ := Finset.mem_filter.mp hP
    exact (Nat.not_odd_iff_even.mpr (heven P hpg)) ho
  have hsame (n : ℕ) (hn : affineCutoff L ≤ n) : b n = b' n := by
    have hn' : (affineCutoff L : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hh := remove_content L f e n he (affine_eval_pos_of_cutoff L n hn')
    simp only [hnone, Finset.prod_empty, mul_one] at hh
    unfold b b' squarefreeWeight ψ c J
    rw [hh]
    ring
  obtain ⟨C, hC, hab⟩ := ha.1
  obtain ⟨W, hW, hwb⟩ := (contentWeight_boundedPeriodic L f).1
  have hbb (n : ℕ) (hn : 0 < n) : ‖b n‖ ≤ C := by
    unfold b
    rw [norm_mul, norm_prod]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans ((mul_one _).le.trans (hab n hn))
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i _
    have hf : OneBounded (f i).sequence := by
      cases hi : f i with
      | liouville => exact LocalUniformity.Arith.liouville_one_bounded
      | moebius => exact LocalUniformity.Arith.moebius_one_bounded
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (zeroExtend_mem_K _ hf _)
  have hb' (n : ℕ) (hn : 0 < n) : ‖b' n‖ ≤ ‖c‖ * (C * W) := by
    change ‖c * squarefreeWeight ψ J n‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (squarefreeWeight_norm_le ψ J n).trans (by
      change ‖a n * contentWeight L f n‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (hab n hn) (hwb n hn) (norm_nonneg _) hC)
  have hdiff := prefix_difference_tendsto (a := b) (b := b') (K := affineCutoff L)
    (M := C + ‖c‖ * (C * W)) (by positivity)
    (fun n hn => hsame n hn.le)
    (fun n hn => (norm_sub_le _ _).trans (add_le_add (hbb n hn) (hb' n hn)))
  have hm : Tendsto (fun N : ℕ => prefixAverage (N : ℝ) b) atTop
      (𝓝 (c * densityMean ψ J D)) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add ht'
  exact ⟨hm, log_of_prefix hC hbb hm⟩

theorem liouvilleDouble : liouvilleDoubleStatement := by
  have hb (n : ℕ) (hn : 0 < n) : liouville n * liouville (2 * n) = -1 := by
    change LocalUniformity.liouville n * LocalUniformity.liouville (2 * n) = -1
    rw [LocalUniformity.Arith.liouville_completely_multiplicative 2 n (by decide) hn,
      LocalUniformity.Arith.liouville_prime 2 Nat.prime_two, mul_comm (-1 : ℂ),
      ← mul_assoc, ← pow_two, LocalUniformity.Arith.liouville_sq n hn, one_mul]
  refine ⟨hb, ?_⟩
  let b : ArithmeticSequence := fun n => liouville n * liouville (2 * n)
  have hconst : ∀ N : ℕ, 0 < N → prefixAverage (N : ℝ) b = -1 := by
    intro N hN
    rw [prefix_congr_positive hb N, prefixAverage_range]
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp [nsmul_eq_mul, hN']
  have hm : Tendsto (fun N : ℕ => prefixAverage (N : ℝ) b) atTop (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      exact (hconst N hN).symm)
  exact ⟨hm, log_of_prefix (C := 1) zero_le_one (fun n hn => by simp [hb n hn]) hm⟩

private def identityForm : AffineForm := ⟨1, 0, Nat.one_pos⟩

private noncomputable def negativeOdd : ArithmeticSequence :=
  fun n => -(if 2 ∣ n then (0 : ℂ) else 1)

private theorem identityForm_eval (n : ℤ) : identityForm.eval n = n := by
  simp [identityForm, AffineForm.eval]

private theorem identity_badResidues {p : ℕ} (hp : p.Prime) :
    badResidues {identityForm} p = {0} := by
  ext n
  simp only [badResidues, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
    exists_eq_left, identityForm_eval, ← Nat.cast_pow, Int.natCast_dvd_natCast]
  constructor
  · exact fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1
  · rintro rfl
    exact ⟨pow_pos hp.pos _, dvd_zero _⟩

theorem moebiusDouble : moebiusDoubleStatement := by
  unfold moebiusDoubleStatement
  dsimp only
  let b : ArithmeticSequence := fun n => moebius n * moebius (2 * n)
  have hb (n : ℕ) (hn : 0 < n) : b n = negativeOdd n * moebius n ^ 2 := by
    unfold b negativeOdd
    rw [moebius_mul_indicator 2 n (by decide) hn]
    have h₂ : moebius 2 = -1 := LocalUniformity.Arith.moebius_prime 2 Nat.prime_two
    rw [h₂]
    by_cases h : 2 ∣ n
    · have hc : ¬ Nat.Coprime 2 n := fun hh => (Nat.prime_two.coprime_iff_not_dvd.mp hh) h
      simp [h, hc]
    · have hc := Nat.prime_two.coprime_iff_not_dvd.mpr h
      simp only [ite_eq_right h, ite_eq_left hc, mul_one]
      ring
  refine ⟨hb, ?_⟩
  have hψ : ∀ n : ℕ, 0 < n → negativeOdd (n + 2) = negativeOdd n := by
    intro n _
    have hh : 2 ∣ n + 2 ↔ 2 ∣ n := (Nat.dvd_add_iff_left (dvd_refl 2)).symm
    by_cases h : 2 ∣ n
    · simp only [negativeOdd, ite_eq_left h, ite_eq_left (hh.mpr h)]
    · simp only [negativeOdd, ite_eq_right h, ite_eq_right (mt hh.mp h)]
  have hprim : ∀ L ∈ ({identityForm} : Finset AffineForm), L.IsPrimitive := by
    intro L hL
    rw [Finset.mem_singleton.mp hL]
    simp [AffineForm.IsPrimitive, AffineForm.content, identityForm]
  have hs := (squarefreeMean negativeOdd {identityForm} 2 (by decide) hψ hprim).2.1
  have hsame (n : ℕ) (hn : 0 < n) :
      squarefreeWeight negativeOdd {identityForm} n = b n := by
    rw [hb n hn]
    simp only [squarefreeWeight, Finset.prod_singleton, identityForm_eval,
      zeroExtend_positive _ _ (by exact_mod_cast hn : (0 : ℤ) < n), Int.toNat_natCast]
  have hbase : densityBase negativeOdd {identityForm} 2 = ((-(1 : ℝ) / 2) : ℂ) := by
    have hp : (2 : ℕ).primeFactors = {2} := Nat.prime_two.primeFactors
    unfold densityBase
    rw [hp]
    change prefixAverage ((4 : ℕ) : ℝ) _ = _
    rw [prefixAverage_range]
    norm_num [sieveWeight, negativeOdd,
      Finset.sum_range_succ, identityForm_eval, Finset.prod_singleton]
  have heuler (p : ℕ) : eulerFactor {identityForm} 2 p =
      if p.Prime ∧ 2 < p then 1 - 1 / (p : ℝ) ^ 2 else 1 := by
    by_cases hp : p.Prime
    · have he : ¬ p ∣ 2 ↔ 2 < p := by
        constructor
        · intro h
          by_contra! h'
          have he : p = 2 := le_antisymm h' hp.two_le
          exact h (by simpa only [he] using (dvd_refl 2))
        · exact fun h hd => h.not_ge (Nat.le_of_dvd (by decide) hd)
      by_cases h : 2 < p
      · simp [eulerFactor, hp, he, h, localFactor, identity_badResidues hp]
      · simp [eulerFactor, hp, he, h]
    · simp [eulerFactor, hp]
  have ht := hs.congr (fun N => prefix_congr_positive hsame N)
  simp only [densityMean, hbase, heuler] at ht
  push_cast
  refine ⟨ht, log_of_prefix (C := 1) zero_le_one ?_ ht⟩
  intro n hn
  change ‖b n‖ ≤ 1
  rw [← hsame n hn]
  apply (squarefreeWeight_norm_le _ _ _).trans
  unfold negativeOdd
  split <;> simp

end OrdinaryV89.SquarefreeDensity
