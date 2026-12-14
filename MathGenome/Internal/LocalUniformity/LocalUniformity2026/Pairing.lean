import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Pairing
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace LocalUniformity.Pairing

noncomputable section

abbrev previousGridWeight := PairingSpec.previousGridWeight
abbrev gridComponent := PairingSpec.gridComponent
abbrev transport := PairingSpec.transport
abbrev oneGrid := PairingSpec.oneGrid
abbrev twoGridTerm := PairingSpec.twoGridTerm
abbrev twoGrid := PairingSpec.twoGrid

theorem previous_grid_weight_dilation : PairingSpec.previousGridWeightDilationStatement := by
  intro P primes ν old hprimes hold p hp m
  simp only [PairingSpec.previousGridWeight, Int.natAbs_mul, Int.natAbs_natCast]
  exact Quant.previous_weight_dilation P primes ν old hprimes hold p hp m.natAbs

private theorem average_dilation (I : ShortInterval) (d : ℕ) (hd : 0 < d)
    (W : ℤ → ℝ) (f g : IntegerSequence)
    (hW : ∀ m : ℤ, W ((d : ℤ) * m) = W m)
    (hg₀ : ∀ n : ℤ, ¬(d : ℤ) ∣ n → g n = 0)
    (hg : ∀ m : ℤ, g ((d : ℤ) * m) = (d : ℂ) * f m) :
    (I.divide d).average f W = I.average g W := by
  have hdℝ : (0 : ℝ) < d := by exact_mod_cast hd
  have hdℤ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmem (m : ℤ) : m ∈ (I.divide d).integers ↔ (d : ℤ) * m ∈ I.integers := by
    rw [mem_integers, mem_integers, mem_divide I _ _ hdℝ]
    push_cast
    rw [mul_comm]
  have hsum : (∑ m ∈ (I.divide d).integers, (W ((d : ℤ) * m) : ℂ) * g ((d : ℤ) * m)) =
      ∑ n ∈ I.integers.filter (fun n => (d : ℤ) ∣ n), (W n : ℂ) * g n := by
    apply Finset.sum_bij (fun m _ => (d : ℤ) * m)
    · intro m hm
      exact Finset.mem_filter.mpr ⟨(hmem m).mp hm, dvd_mul_right _ _⟩
    · intro m _ k _ heq
      exact mul_left_cancel₀ hdℤ heq
    · intro n hn
      obtain ⟨hn, m, rfl⟩ := Finset.mem_filter.mp hn
      exact ⟨m, (hmem m).mpr hn, rfl⟩
    · intros
      rfl
  simp only [ShortInterval.average, ShortInterval.divide, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [div_div_eq_mul_div]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not I.integers (fun n => (d : ℤ) ∣ n)]
  have hzero : (∑ n ∈ I.integers.filter (fun n => ¬(d : ℤ) ∣ n), (W n : ℂ) * g n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [hg₀ n (Finset.mem_filter.mp hn).2, mul_zero]
  rw [hzero, add_zero, ← hsum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [hW, hg]
  ring

private theorem gridComponent_mul (p : ℕ) (hp : (p : ℤ) ≠ 0)
    (a : IntegerSequence) (m : ℤ) :
    PairingSpec.gridComponent p a ((p : ℤ) * m) = (p : ℂ) * a m := by
  unfold PairingSpec.gridComponent
  rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hp]

private theorem two_grid_term_conjugate (I : ShortInterval) (W : ℤ → ℝ)
    (a b : PairingSpec.GridArray) (p q : ℕ) :
    conjugate (twoGridTerm I W a b p q) = twoGridTerm I W b a q p := by
  unfold twoGridTerm PairingSpec.twoGridTerm
  rw [mul_comm (p : ℝ) (q : ℝ)]
  simp only [ShortInterval.average, conjugate, ← starRingEnd_apply, map_div₀, map_sum,
    map_mul, Complex.conj_ofReal, Complex.conj_conj]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem two_grid_hermitian : PairingSpec.twoGridHermitianStatement := by
  intro I primes ν W a b
  unfold PairingSpec.twoGrid
  simp only [conjugate, ← starRingEnd_apply, weightedAverage, Complex.real_smul,
    map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [show (starRingEnd ℂ) (PairingSpec.twoGridTerm I W a b q p) =
    PairingSpec.twoGridTerm I W b a p q from two_grid_term_conjugate I W a b q p]
  ring

theorem one_grid_transport : PairingSpec.oneGridTransportStatement := by
  intro I primes ν W a C hprimes hW
  have hterm (p : ℕ) (hp : p ∈ primes) :
      (I.divide p).average (fun m => a p m * conjugate (C ((p : ℤ) * m))) W =
        I.average (fun n => PairingSpec.gridComponent p (a p) n * conjugate (C n)) W := by
    have hpℤ : (p : ℤ) ≠ 0 := by exact_mod_cast (hprimes p hp).ne_zero
    apply average_dilation I p (hprimes p hp).pos W _ _ (hW p hp)
    · intro n hn
      simp [PairingSpec.gridComponent, hn]
    · intro m
      rw [gridComponent_mul p hpℤ]
      ring
  unfold PairingSpec.oneGrid weightedAverage
  rw [Finset.sum_congr rfl (fun p hp => show ν p • _ = ν p • _ from congrArg (ν p • ·) (hterm p hp))]
  simp only [PairingSpec.transport, ShortInterval.average, weightedAverage, Complex.real_smul,
    ← mul_div_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem two_grid_off_diagonal : PairingSpec.twoGridOffDiagonalStatement := by
  intro I W a b p q hp hq hpq hWp hWq
  have hpℤ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hqℤ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hcop := (Nat.coprime_primes hp hq).mpr hpq
  unfold PairingSpec.twoGridTerm
  rw [← Nat.cast_mul]
  apply average_dilation I (p * q) (Nat.mul_pos hp.pos hq.pos) W _ _
  · intro m
    rw [Nat.cast_mul, mul_assoc, hWp, hWq]
  · intro n hn
    by_cases hpn : (p : ℤ) ∣ n
    · have hqn : ¬(q : ℤ) ∣ n := fun h =>
        hn (Int.natCast_dvd.mpr (hcop.mul_dvd_of_dvd_of_dvd
          (Int.natCast_dvd.mp hpn) (Int.natCast_dvd.mp h)))
      simp [PairingSpec.gridComponent, hqn, conjugate]
    · simp [PairingSpec.gridComponent, hpn]
  · intro m
    rw [Nat.cast_mul, mul_assoc]
    rw [gridComponent_mul p hpℤ, mul_left_comm (p : ℤ) (q : ℤ) m,
      gridComponent_mul q hqℤ]
    simp only [conjugate, star_mul, star_natCast, Nat.cast_mul]
    ring

theorem two_grid_split : PairingSpec.twoGridSplitStatement := by
  intro I primes ν W a b hprimes hW
  simp only [PairingSpec.twoGrid, weightedAverage, Complex.real_smul, Finset.mul_sum, ← mul_assoc]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.sum_erase_add _ _ hp]
  congr 1
  · apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hqp, hq⟩ := Finset.mem_erase.mp hq
    rw [two_grid_off_diagonal I W a b p q (hprimes p hp) (hprimes q hq)
      hqp.symm (hW p hp) (hW q hq)]
  · simp [PairingSpec.twoGridTerm, pow_two]

theorem transported_diagonal : PairingSpec.transportedDiagonalStatement := by
  intro I W a b p hp hW
  have hpℤ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h := average_dilation I p hp.pos W
    (fun m => (p : ℂ) * (a p m * conjugate (b p m)))
    (fun n => PairingSpec.gridComponent p (a p) n * conjugate (PairingSpec.gridComponent p (b p) n)) hW
    (fun n hn => by simp [PairingSpec.gridComponent, hn])
    (fun m => by
      simp only [gridComponent_mul p hpℤ, conjugate, star_mul, star_natCast]
      ring)
  rw [← h]
  simp only [ShortInterval.average, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  ring

end
end LocalUniformity.Pairing
