import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CommonSlope
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Decrement
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Laws
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeSteps
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeBand
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeForms
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Lognorm
import Mathlib.Topology.Order.LiminfLimsup

open Filter Finset
open scoped BigOperators Topology

namespace LocalUniformity.CommonSlope

open LawsSpec InfoSpec DecrementSpec LoglawSpec
open private sign_marginal residue_marginal from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Decrement
noncomputable section

private theorem liouville_bound (n : ℕ) : ‖liouville n‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | h
  · simp [liouville]
  · rw [liouville_eq_parity n h, norm_pow]
    simp

private theorem harmonic_eq_sum {X ω : ℝ}
    (u : ArithmeticSequence) :
    harmonicExpectation X ω u =
      ∑ n ∈ logWindow X ω, (((n : ℝ)⁻¹ / LoglawSpec.harmonicMass X ω : ℝ) : ℂ) * u n := by
  simp only [harmonicExpectation, div_eq_mul_inv, Finset.sum_mul,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  apply Finset.sum_congr rfl
  intro n _
  ring

private theorem harmonic_bound {X ω : ℝ} (h : LogAdmissible X ω)
    {u : ArithmeticSequence} (hu : OneBounded u) :
    ‖harmonicExpectation X ω u‖ ≤ 1 := by
  rw [harmonic_eq_sum]
  have hw := (LocalUniformity.Loglaw.probability X ω h).2
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ logWindow X ω, (n : ℝ)⁻¹ / LoglawSpec.harmonicMass X ω := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw.1 n hn)]
      exact mul_le_of_le_one_right (hw.1 n hn) (hu n (by have := (Finset.mem_Icc.mp hn).1; omega))
    _ = 1 := hw.2

private theorem expectation_sample (A : ℕ) (X ω : ℝ) (_h : LogAdmissible X ω)
    (S : Finset ℕ) (P : Finset Prime) (g : Pattern S P → ℂ) :
    expectation (atomMass A X ω S P) g =
      harmonicExpectation X ω (fun n => g (sample A S P n)) := by
  classical
  rw [harmonic_eq_sum]
  unfold expectation atomMass
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp [apply_ite Complex.ofReal, ite_mul, eq_comm]

private theorem expectation_limit {A : ℕ} {X ω : ℕ → ℝ} {μ : Family}
    (hadm : ∀ n, LogAdmissible (X n) (ω n))
    (hμ : ∀ S P a, Tendsto (fun n => atomMass A (X n) (ω n) S P a) atTop (𝓝 (μ S P a)))
    (S : Finset ℕ) (P : Finset Prime) (g : Pattern S P → ℂ) :
    Tendsto (fun n => harmonicExpectation (X n) (ω n) (fun m => g (sample A S P m)))
      atTop (𝓝 (expectation (μ S P) g)) := by
  simp_rw [← expectation_sample A _ _ (hadm _) S P g]
  exact tendsto_finsetSum _ fun a _ =>
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (hμ S P a)).mul_const (g a)

private theorem harmonic_mul (X ω : ℝ) (c : ℂ) (u : ArithmeticSequence) :
    harmonicExpectation X ω (fun n => c * u n) = c * harmonicExpectation X ω u := by
  simp only [harmonicExpectation, mul_div_assoc, ← Finset.mul_sum]

private theorem mass_tendsto {X ω : ℕ → ℝ} (hadm : ∀ n, LogAdmissible (X n) (ω n))
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => LoglawSpec.harmonicMass (X n) (ω n)) atTop atTop := by
  obtain ⟨C, _, hC⟩ := LocalUniformity.Loglaw.massEstimate
  refine Filter.tendsto_atTop.2 fun (b : ℝ) => ?_
  have hlog : Tendsto (fun n => Real.log (ω n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hω
  filter_upwards [hlog.eventually_ge_atTop (b + C)] with n hn
  change b + C ≤ Real.log (ω n) at hn
  linarith [(abs_le.mp (hC _ _ (hadm n))).1]

private theorem tendsto_of_error {a b : ℕ → ℂ} {c : ℂ} {M : ℕ → ℝ} {D : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) (hM : Tendsto M atTop atTop)
    (h : ∀ n, ‖b n - a n‖ ≤ D / M n) :
    Tendsto b atTop (𝓝 c) := by
  have he : Tendsto (fun n => b n - a n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) h
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hM).const_mul D
  simpa using he.add ha

private theorem interval_translate (r L m : ℕ) (f : IntegerSequence) :
    CubeSpec.intervalGowers r (PrimeWeightSpec.wordInterval L) (fun n => f (n + m)) =
      CubeSpec.intervalGowers r ⟨(m : ℝ), (L : ℝ)⟩ f := by
  classical
  have hmem (z : ℤ) : z ∈ (PrimeWeightSpec.wordInterval L).integers ↔
      z + (m : ℤ) ∈ (ShortInterval.mk (m : ℝ) (L : ℝ)).integers := by
    simp only [PrimeWeightSpec.wordInterval, ShortInterval.integers, mem_Ioc]
    change (⌊(0 : ℝ)⌋ < z ∧ z ≤ ⌊(0 : ℝ) + (L : ℝ)⌋) ↔
      (⌊(m : ℝ)⌋ < z + (m : ℤ) ∧ z + (m : ℤ) ≤ ⌊(m : ℝ) + (L : ℝ)⌋)
    rw [zero_add, ← Nat.cast_add m L]
    simp only [Int.floor_zero, Int.floor_natCast, Int.natCast_add]
    omega
  let e : (ℤ × (Fin r → ℤ)) ≃ (ℤ × (Fin r → ℤ)) :=
    (Equiv.addRight (m : ℤ)).prodCongr (Equiv.refl _)
  have he (c : ℤ × (Fin r → ℤ)) : c ∈ CubeSpec.intervalCubes r (PrimeWeightSpec.wordInterval L) ↔
      e c ∈ CubeSpec.intervalCubes r ⟨(m : ℝ), (L : ℝ)⟩ := by
    rw [Cube.mem_intervalCubes, Cube.mem_intervalCubes]
    apply forall_congr'
    intro v
    rw [hmem]
    simp [e, CubeSpec.position, add_right_comm]
  have hmap : (CubeSpec.intervalCubes r (PrimeWeightSpec.wordInterval L)).map e.toEmbedding =
      CubeSpec.intervalCubes r ⟨(m : ℝ), (L : ℝ)⟩ := by
    ext c
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact (he d).mp hd
    · intro hc
      exact ⟨e.symm c, (he _).mpr (by simpa), e.apply_symm_apply c⟩
  simp only [CubeSpec.intervalGowers, CubeSpec.intervalCubeMean]
  rw [← hmap]
  simp only [finiteAverage, Finset.expect, card_map, sum_map, Equiv.toEmbedding_apply]
  congr 4
  funext c
  simp [CubeSpec.cornerProduct, CubeSpec.position, e, add_right_comm]

private theorem localNorm_abs_le (r L m : ℕ) : |LognormSpec.localNorm r L m| ≤ 1 := by
  let I : ShortInterval := ⟨(m : ℝ), (L : ℝ)⟩
  let f := zeroExtend liouville
  have hf (n : ℤ) : ‖f n‖ ≤ 1 := by
    dsimp [f]
    unfold zeroExtend
    split
    · exact liouville_bound _
    · simp
  have hc (c : ℤ × (Fin r → ℤ)) :
      ‖CubeSpec.cornerProduct (fun _ => f) c.1 c.2‖ ≤ 1 := by
    rw [CubeSpec.cornerProduct, norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro v _
    unfold CubeSpec.conjugateAt
    split
    · exact hf _
    · rw [show conjugate (f (CubeSpec.position c.1 c.2 v)) =
          (starRingEnd ℂ) (f (CubeSpec.position c.1 c.2 v)) from rfl, Complex.norm_conj]
      exact hf _
  let S := CubeSpec.intervalCubes r I
  have hm : ‖CubeSpec.intervalCubeMean (j := r) I (fun _ => f)‖ ≤ 1 := by
    by_cases hs : S.Nonempty
    · have hcard : 0 < (S.card : ℝ) := by exact_mod_cast hs.card_pos
      change ‖finiteAverage S (fun c => CubeSpec.cornerProduct (fun _ => f) c.1 c.2)‖ ≤ 1
      rw [finiteAverage, Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
      apply (div_le_iff₀ hcard).mpr
      exact (norm_sum_le _ _).trans (by simpa using sum_le_sum (fun c (_ : c ∈ S) => hc c))
    · change ‖finiteAverage S (fun c => CubeSpec.cornerProduct (fun _ => f) c.1 c.2)‖ ≤ 1
      simp [finiteAverage, Finset.not_nonempty_iff_eq_empty.mp hs]
  apply (Real.abs_rpow_le_abs_rpow _ _).trans
  exact Real.rpow_le_one (abs_nonneg _) ((Complex.abs_re_le_norm _).trans hm) (by positivity)

private theorem localMean_le (r L A : ℕ) {x : ℝ × ℝ} (hx : LogAdmissible x.1 x.2) :
    LognormSpec.logLocalMean r L A x ≤ 1 := by
  exact (Complex.re_le_norm _).trans (harmonic_bound hx fun n _ => by
    simpa using localNorm_abs_le r L (A * n))

private def correlation {k : ℕ} (A : ℕ) (B : Fin (k + 1) → ℕ) (n : ℕ) : ℂ :=
  ∏ i, liouville (A * n + B i)

private theorem correlation_bound {k : ℕ} (A : ℕ) (B : Fin (k + 1) → ℕ) :
    OneBounded (correlation A B) := by
  intro n _
  rw [correlation, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => liouville_bound _)

private theorem dilation_identity {k A : ℕ} (B : Fin (k + 1) → ℕ) (p : Prime) (n : ℕ) :
    (p.val : ℂ) * (if p.val ∣ n then correlation A (fun i => B i * p.val) n else 0) =
      (-1 : ℂ) ^ (k + 1) * (if p.val ∣ n then (p.val : ℂ) * correlation A B (n / p.val) else 0) := by
  split_ifs with hn
  · have hl : liouville p.val = -1 := by
      rw [liouville_eq_parity _ p.property.pos, ArithmeticFunction.cardFactors_apply_prime p.property,
        pow_one]
    have hmul (i : Fin (k + 1)) :
        liouville (A * n + B i * p.val) = (-1 : ℂ) * liouville (A * (n / p.val) + B i) := by
      have he : A * n + B i * p.val = p.val * (A * (n / p.val) + B i) := by
        conv_lhs => rw [← Nat.div_mul_cancel hn]
        ring
      rw [he]
      change ((ArithmeticFunction.liouville (p.val * _) : ℤ) : ℂ) = _
      rw [ArithmeticFunction.liouville_apply_mul, Int.cast_mul]
      exact congrArg (fun z : ℂ => z * liouville (A * (n / p.val) + B i)) hl
    simp only [correlation, hmul, Finset.prod_mul_distrib, Finset.prod_const, card_univ,
      Fintype.card_fin]
    ring
  · simp

private def residueSequence {k A : ℕ} (B : Fin (k + 1) → ℕ) (p : Prime) (j n : ℕ) : ℂ :=
  (p.val : ℂ) *
    (if p.val ∣ n + j then correlation A (fun i => B i * p.val) (n + j) else 0)

/-- Fixed-prime dilation and fixed shifts are applied before taking the window limit. -/
private theorem residue_limit {k A : ℕ} (B : Fin (k + 1) → ℕ) (p : Prime) (j : ℕ)
    {X ω : ℕ → ℝ} (hadm : ∀ n, LogAdmissible (X n) (ω n))
    (hω : Tendsto ω atTop atTop) {γ : ℂ}
    (hγ : Tendsto (fun n => harmonicExpectation (X n) (ω n) (correlation A B)) atTop (𝓝 γ)) :
    Tendsto (fun n => harmonicExpectation (X n) (ω n) (residueSequence (A := A) B p j))
      atTop (𝓝 ((-1 : ℂ) ^ (k + 1) * γ)) := by
  have hmass := mass_tendsto hadm hω
  obtain ⟨D, _, hD⟩ := LocalUniformity.Loglaw.dilation p.val p.property.pos
  let dilated : ArithmeticSequence := fun m =>
    if p.val ∣ m then (p.val : ℂ) * correlation A B (m / p.val) else 0
  have hd : Tendsto (fun n => harmonicExpectation (X n) (ω n) dilated) atTop (𝓝 γ) :=
    tendsto_of_error hγ hmass (fun n =>
      hD (X n) (ω n) (correlation A B) (hadm n) (correlation_bound A B))
  have hzero : Tendsto (fun n => harmonicExpectation (X n) (ω n) (residueSequence (A := A) B p 0))
      atTop (𝓝 ((-1 : ℂ) ^ (k + 1) * γ)) := by
    have he (m : ℕ) : residueSequence (A := A) B p 0 m = (-1 : ℂ) ^ (k + 1) * dilated m := by
      simpa only [residueSequence, Nat.add_zero, dilated] using dilation_identity (A := A) B p m
    have hw (n : ℕ) : harmonicExpectation (X n) (ω n) (residueSequence (A := A) B p 0) =
        (-1 : ℂ) ^ (k + 1) * harmonicExpectation (X n) (ω n) dilated :=
      (congrArg (harmonicExpectation (X n) (ω n)) (funext he)).trans
        (harmonic_mul (X n) (ω n) _ dilated)
    simpa only [hw] using hd.const_mul ((-1 : ℂ) ^ (k + 1))
  obtain ⟨E, _, hE⟩ := LocalUniformity.Loglaw.shift j
  let u : ArithmeticSequence := fun n =>
    if p.val ∣ n then correlation A (fun i => B i * p.val) n else 0
  have hu : OneBounded u := fun n hn => by
    dsimp [u]
    split_ifs
    · exact correlation_bound A _ n hn
    · simp
  refine tendsto_of_error hzero hmass (D := (p.val : ℝ) * E) fun n => ?_
  change ‖harmonicExpectation (X n) (ω n) (fun m => (p.val : ℂ) * u (m + j)) -
    harmonicExpectation (X n) (ω n) (fun m => (p.val : ℂ) * u m)‖ ≤ _
  rw [harmonic_mul, harmonic_mul, ← mul_sub, norm_mul, Complex.norm_natCast, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hE _ _ u (hadm n) hu) (by positivity)

private def wordValue (S : Finset ℕ) (u : S → Bool) (d : ℕ) : ℂ :=
  if hd : d - 1 ∈ S then (if u ⟨d - 1, hd⟩ then 1 else -1) else 0

private theorem wordValue_bound (S : Finset ℕ) (u : S → Bool) (d : ℕ) :
    ‖wordValue S u d‖ ≤ 1 := by
  unfold wordValue
  split <;> simp [apply_ite norm]

private theorem wordValue_sample {A d n : ℕ} {S : Finset ℕ} {P : Finset Prime}
    (hd : d - 1 ∈ S) (hpos : 0 < d) :
    wordValue S (sample A S P n).1 d = liouville (A * n + d) := by
  rw [wordValue, dite_eq_left hd, Laws.sample_sign A S P n ⟨d - 1, hd⟩]
  congr 1
  change A * n + (d - 1 + 1) = A * n + d
  omega

private def evalWord {k : ℕ} (A : ℕ) (B : Fin (k + 1) → ℕ) (S : Finset ℕ)
    (p j : ℕ) (u : S → Bool) : ℂ :=
  ∏ i, wordValue S u (A * j + B i * p)

private theorem evalWord_bound {k : ℕ} (A : ℕ) (B : Fin (k + 1) → ℕ) (S : Finset ℕ)
    (p j : ℕ) (u : S → Bool) : ‖evalWord A B S p j u‖ ≤ 1 := by
  rw [evalWord, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => wordValue_bound _ _ _)

private theorem evalWord_sample {k A C t p j n : ℕ} {B : Fin (k + 1) → ℕ}
    {P : Finset Prime} (hcoeff : PrimeWordCoefficients A B C) (hH : 2 ≤ 2 ^ t)
    (hp : p ∈ primeBand (2 ^ t)) (hj : j ∈ initialSegment (2 ^ t)) :
    evalWord A B (wordOffsets C t) p j (sample A (wordOffsets C t) P n).1 =
      correlation A (fun i => B i * p) (n + j) := by
  unfold evalWord correlation
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨hi, hi'⟩ := mem_Icc.mp (PrimeBand.wordIndex_mem hcoeff hH i j p hj hp)
  have hidx : A * j + B i * p - 1 ∈ wordOffsets C t := mem_range.mpr (by omega)
  rw [wordValue_sample hidx (by omega)]
  congr 1
  dsimp
  ring

private abbrev Slot (p : Prime) := {q : Prime // q ∈ ({p} : Finset Prime)}

private abbrev slot (p : Prime) : Slot p := ⟨p, mem_singleton_self p⟩

private def primeTerm {k : ℕ} (A : ℕ) (B : Fin (k + 1) → ℕ) (S : Finset ℕ)
    (p : Prime) (j : ℕ) (a : Pattern S {p}) : ℂ :=
  if a.2 (slot p) + (j : ZMod p.val) = 0 then
    (p.val : ℂ) * evalWord A B S p.val j a.1 else 0

private def primeTest {k : ℕ} (A : ℕ) (B : Fin (k + 1) → ℕ) (S : Finset ℕ)
    (H : ℕ) (p : Prime) (a : Pattern S {p}) : ℂ :=
  finiteAverage (initialSegment H) (fun j => primeTerm A B S p j a)

private theorem primeTerm_sample {k A C t j n : ℕ} {B : Fin (k + 1) → ℕ}
    (p : Prime) (hcoeff : PrimeWordCoefficients A B C) (hH : 2 ≤ 2 ^ t)
    (hp : p.val ∈ primeBand (2 ^ t)) (hj : j ∈ initialSegment (2 ^ t)) :
    primeTerm A B (wordOffsets C t) p j (sample A (wordOffsets C t) {p} n) =
      residueSequence (A := A) B p j n := by
  classical
  have hres : (sample A (wordOffsets C t) {p} n).2 (slot p) = (n : ZMod p.val) := rfl
  simp only [primeTerm, hres, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
    evalWord_sample hcoeff hH hp hj, residueSequence]
  split_ifs <;> simp

private theorem initialSegment_card (H : ℕ) : (initialSegment H).card = H := by
  simp [initialSegment, Nat.card_Icc]

private theorem primeTest_bound {k : ℕ} (A : ℕ) (B : Fin (k + 1) → ℕ) (S : Finset ℕ)
    {H : ℕ} (p : Prime) (hp : p.val ∈ primeBand H) (a : Pattern S {p}) :
    ‖primeTest A B S H p a‖ ≤ 2 := by
  classical
  obtain ⟨_, hlt, hle⟩ := (PrimeBand.mem_primes H p.val).mp hp
  by_cases hex : ∃ j ∈ initialSegment H, a.2 (slot p) + (j : ZMod p.val) = 0
  · obtain ⟨j, hj, ha⟩ := hex
    have huv : ∀ d ∈ initialSegment H, d ≠ j → primeTerm A B S p d a = 0 := by
      intro d hd hne
      apply ite_eq_right
      intro he
      have heq : (d : ZMod p.val) = (j : ZMod p.val) := add_left_cancel (he.trans ha.symm)
      apply hne
      simpa only [ZMod.val_natCast_of_lt ((mem_Icc.mp hd).2.trans_lt hlt),
        ZMod.val_natCast_of_lt ((mem_Icc.mp hj).2.trans_lt hlt)] using congrArg ZMod.val heq
    rw [primeTest, finiteAverage, Finset.expect_eq_sum_div_card,
      Finset.sum_eq_single_of_mem j hj huv, initialSegment_card, primeTerm, ite_eq_left ha,
      norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    apply (div_le_iff₀ (by exact_mod_cast (mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2 :
      (0 : ℝ) < H)).mpr
    exact (mul_le_of_le_one_right (by positivity) (evalWord_bound A B S p.val j a.1)).trans
      (by exact_mod_cast hle)
  · have hz : primeTest A B S H p a = 0 := by
      apply Finset.expect_eq_zero
      exact fun j hj => ite_eq_right (fun h => hex ⟨j, hj, h⟩)
    simp [hz]

private theorem expectation_avg {α ι : Type} [Fintype α] (q : α → ℝ)
    (S : Finset ι) (g : ι → α → ℂ) :
    expectation q (fun a => finiteAverage S (fun j => g j a)) =
      finiteAverage S (fun j => expectation q (g j)) := by
  simp only [expectation, finiteAverage, Finset.expect_eq_sum_div_card, ← mul_div_assoc,
    ← sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem joint_prime_expectation {k A C t : ℕ} {B : Fin (k + 1) → ℕ}
    (p : Prime) (hcoeff : PrimeWordCoefficients A B C) (hH : 2 ≤ 2 ^ t)
    (hp : p.val ∈ primeBand (2 ^ t))
    {X ω : ℕ → ℝ} {μ : Family} (hadm : ∀ n, LogAdmissible (X n) (ω n))
    (hω : Tendsto ω atTop atTop)
    (hμ : ∀ S P a, Tendsto (fun n => atomMass A (X n) (ω n) S P a) atTop (𝓝 (μ S P a)))
    {γ : ℂ} (hγ : Tendsto (fun n => harmonicExpectation (X n) (ω n) (correlation A B)) atTop (𝓝 γ)) :
    expectation (μ (wordOffsets C t) {p}) (primeTest A B (wordOffsets C t) (2 ^ t) p) =
      (-1 : ℂ) ^ (k + 1) * γ := by
  unfold primeTest
  rw [expectation_avg]
  have hj (j : ℕ) (hjm : j ∈ initialSegment (2 ^ t)) :
      expectation (μ (wordOffsets C t) {p}) (primeTerm A B (wordOffsets C t) p j) =
        (-1 : ℂ) ^ (k + 1) * γ := by
    have ht := expectation_limit hadm hμ _ _ (primeTerm A B (wordOffsets C t) p j)
    simp_rw [primeTerm_sample p hcoeff hH hp hjm] at ht
    exact tendsto_nhds_unique ht (residue_limit B p j hadm hω hγ)
  rw [show finiteAverage (initialSegment (2 ^ t)) (fun j =>
      expectation (μ (wordOffsets C t) {p}) (primeTerm A B (wordOffsets C t) p j)) =
      finiteAverage (initialSegment (2 ^ t)) (fun _ => (-1 : ℂ) ^ (k + 1) * γ)
      from Finset.expect_congr rfl hj]
  exact Finset.expect_const ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ _

private local instance (p : Prime) : Unique (Slot p) where
  default := slot p
  uniq q := Subtype.ext (mem_singleton.mp q.property)

private theorem expectation_left {α β : Type} [Fintype α] [Fintype β]
    (q : α × β → ℝ) (g : α → ℂ) :
    expectation q (fun a => g a.1) = expectation (leftMarginal q) g := by
  simp only [expectation, Fintype.sum_prod_type, leftMarginal, Complex.ofReal_sum, sum_mul]

/-- The independent uniform residue contributes exactly the reciprocal of the prime. -/
private theorem independent_prime_term {k : ℕ} (A : ℕ) (B : Fin (k + 1) → ℕ)
    (S : Finset ℕ) (p : Prime) (j : ℕ) (μ : Family) (hc : consistent μ)
    (hu : uniformResidues μ) :
    expectation (productLaw (leftMarginal (μ S {p})) (rightMarginal (μ S {p})))
      (primeTerm A B S p j) =
        expectation (μ S ∅) (fun a => evalWord A B S p.val j a.1) := by
  classical
  rw [expectation_left, sign_marginal μ hc S {p}]
  have hr (b : (q : Slot p) → ZMod q.val.val) :
      rightMarginal (μ S {p}) b = (p.val : ℝ)⁻¹ := by
    rw [residue_marginal μ hc hu, Fintype.prod_unique]
    rfl
  unfold expectation
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  let e := Equiv.piUnique (fun q : Slot p => ZMod q.val.val)
  have he (b : (q : Slot p) → ZMod q.val.val) : e b = b (slot p) := rfl
  let z : ZMod p.val := -(j : ZMod p.val)
  let b₀ := e.symm z
  have hs (b : (q : Slot p) → ZMod q.val.val) :
      b (slot p) + (j : ZMod p.val) = 0 ↔ b = b₀ := by
    rw [← he b, ← eq_neg_iff_add_eq_zero]
    exact e.eq_symm_apply.symm
  rw [Fintype.sum_eq_single b₀]
  · have hb := (hs b₀).2 rfl
    simp only [primeTerm, hb, ite_true, productLaw, hr, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    have hp : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
    field_simp
  · intro b hb
    simp [primeTerm, (hs b).not.mpr hb]

private theorem independent_prime_expectation {k : ℕ} (A : ℕ) (B : Fin (k + 1) → ℕ)
    (S : Finset ℕ) (H : ℕ) (p : Prime) (μ : Family) (hc : consistent μ)
    (hu : uniformResidues μ) :
    expectation (productLaw (leftMarginal (μ S {p})) (rightMarginal (μ S {p})))
      (primeTest A B S H p) =
        expectation (μ S ∅) (fun a => finiteAverage (initialSegment H)
          (fun j => evalWord A B S p.val j a.1)) := by
  unfold primeTest
  rw [expectation_avg, expectation_avg]
  exact Finset.expect_congr rfl fun j _ => independent_prime_term A B S p j μ hc hu

private theorem prime_comparison {k A C t : ℕ} {B : Fin (k + 1) → ℕ}
    (p : Prime) (hp : p ∈ band t) {μ : Family}
    (hprob : probability μ) (hn : normalized μ) (hc : consistent μ) (hu : uniformResidues μ)
    {z : ℂ}
    (hz : expectation (μ (wordOffsets C t) {p})
      (primeTest A B (wordOffsets C t) (2 ^ t) p) = z) :
    ‖z - expectation (μ (wordOffsets C t) ∅) (fun a =>
      finiteAverage (initialSegment (2 ^ t))
        (fun j => evalWord A B (wordOffsets C t) p.val j a.1))‖ ≤
      4 * Real.sqrt (primeInformation μ C t p) := by
  let g := primeTest A B (wordOffsets C t) (2 ^ t) p
  have he := LocalUniformity.Info.expectation_comparison (μ (wordOffsets C t) {p}) g
    ⟨hprob _ _, hn _ _⟩
  rw [show expectation (μ (wordOffsets C t) {p}) g = z from hz,
    independent_prime_expectation A B _ _ p μ hc hu] at he
  refine he.trans ?_
  have hg : testNorm g ≤ 2 := by
    change ↑(Finset.univ.sup (fun a => ‖g a‖₊)) ≤ (2 : ℝ)
    exact_mod_cast Finset.sup_le (fun a _ => show ‖g a‖₊ ≤ 2 from
      primeTest_bound A B _ p ((PrimeBand.mem_primes _ _).mpr
        ⟨p.property, (Decrement.mem_band.mp hp).1, (by simpa [pow_succ, mul_comm] using (Decrement.mem_band.mp hp).2)⟩) a)
  change 2 * testNorm g * Real.sqrt (primeInformation μ C t p) ≤ _
  gcongr
  linarith

private theorem norm_expect_le_expect_norm {ι : Type} (S : Finset ι) (f : ι → ℂ) :
    ‖finiteAverage S f‖ ≤ finiteAverage S (fun i => ‖f i‖) := by
  simp only [finiteAverage, Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

private theorem average_sqrt_le {ι : Type} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    finiteAverage S (fun i => Real.sqrt (f i)) ≤ Real.sqrt (finiteAverage S f) := by
  apply Real.le_sqrt_of_sq_le
  have h := Finset.expect_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (f i)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.expect_const hS] at h
  exact h.trans_eq (Finset.expect_congr rfl fun i hi => Real.sq_sqrt (hf i hi))

private theorem prime_band_average (t : ℕ) (f : ℕ → ℂ) :
    finiteAverage (band t) (fun p => f p.val) = finiteAverage (primeBand (2 ^ t)) f := by
  let e : Prime ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hm : (band t).map e = primeBand (2 ^ t) := by
    ext p
    rw [Finset.mem_map, PrimeBand.mem_primes]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.property, by simpa [e, pow_succ, mul_comm] using Decrement.mem_band.mp hq⟩
    · rintro ⟨hp, hl, hu⟩
      exact ⟨⟨p, hp⟩, Decrement.mem_band.mpr ⟨hl, by simpa [pow_succ, mul_comm] using hu⟩, rfl⟩
  rw [← hm]
  simp [finiteAverage, Finset.expect_eq_sum_div_card, e]

private theorem band_nonempty {t : ℕ} (hH : PrimeBandAdmissible (2 ^ t)) :
    (band t).Nonempty := by
  have hlog : 0 < Real.log ((2 ^ t : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < (2 : ℕ) ^ t from hH.1))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < (primeBandCount (2 ^ t) : ℝ) :=
    (div_pos (mul_pos hlog2 (by positivity)) (mul_pos (by norm_num) hlog)).trans_le hH.2
  exact card_pos.mp (by rw [Decrement.band_card]; exact_mod_cast ht)

private def wordStatistic {k : ℕ} (A : ℕ) (B : Fin (k + 1) → ℕ) (C t : ℕ)
    (a : Pattern (wordOffsets C t) ∅) : ℂ :=
  finiteAverage (primeBand (2 ^ t)) (fun p => finiteAverage (initialSegment (2 ^ t))
    (fun j => evalWord A B (wordOffsets C t) p j a.1))

private def wordArithmetic {k : ℕ} (A : ℕ) (B : Fin (k + 1) → ℕ) (H n : ℕ) : ℂ :=
  finiteAverage (primeBand H) (fun p => finiteAverage (initialSegment H)
    (fun j => correlation A (fun i => B i * p) (n + j)))

private theorem wordStatistic_sample {k A C t : ℕ} {B : Fin (k + 1) → ℕ}
    (hcoeff : PrimeWordCoefficients A B C) (hH : 2 ≤ 2 ^ t) (n : ℕ) :
    wordStatistic A B C t (sample A (wordOffsets C t) ∅ n) = wordArithmetic A B (2 ^ t) n := by
  unfold wordStatistic wordArithmetic
  exact Finset.expect_congr rfl fun p hp => Finset.expect_congr rfl fun j hj =>
    evalWord_sample hcoeff hH hp hj

private theorem word_norm_bound {k A C H : ℕ} {B : Fin (k + 1) → ℕ} {D : ℝ}
    (hstep : let I := PrimeWeightSpec.wordInterval (primeWordLength C H)
      ∀ b : IntegerSequence, (∀ n ∈ I.integers, ‖b n‖ ≤ 1) →
        ‖finiteAverage (primeBand H) (fun p =>
          finiteAverage (initialSegment H) (fun j =>
            ∏ i, b (↑(A * j + B i * p) : ℤ)))‖ ≤
          D * CubeSpec.intervalGowers (k + 2) I b)
    (n : ℕ) :
    ‖wordArithmetic A B H n‖ ≤ D * LognormSpec.localNorm (k + 2) (primeWordLength C H) (A * n) := by
  let b : IntegerSequence := fun z => zeroExtend liouville (z + (A * n : ℕ))
  have hb (z : ℤ) : ‖b z‖ ≤ 1 := by
    dsimp [b, zeroExtend]
    split
    · exact liouville_bound _
    · simp
  have he (p j : ℕ) (i : Fin (k + 1)) :
      b (↑(A * j + B i * p) : ℤ) = liouville (A * (n + j) + B i * p) := by
    have h : ((A * j + B i * p : ℕ) : ℤ) + ((A * n : ℕ) : ℤ) =
        ((A * (n + j) + B i * p : ℕ) : ℤ) := by
      push_cast
      ring
    change zeroExtend liouville (((A * j + B i * p : ℕ) : ℤ) + ((A * n : ℕ) : ℤ)) = _
    rw [h]
    generalize A * (n + j) + B i * p = d
    cases d with
    | zero => simp [zeroExtend, liouville]
    | succ d => simp [zeroExtend]
  have h := hstep b (fun z _ => hb z)
  simp_rw [he] at h
  rw [show CubeSpec.intervalGowers (k + 2) (PrimeWeightSpec.wordInterval (primeWordLength C H)) b =
    LognormSpec.localNorm (k + 2) (primeWordLength C H) (A * n) from
      interval_translate _ _ _ _] at h
  exact h

private theorem word_window_bound {k A H C : ℕ} {B : Fin (k + 1) → ℕ} {D X ω : ℝ}
    (hadm : LogAdmissible X ω)
    (h : ∀ n, ‖wordArithmetic A B H n‖ ≤
      D * LognormSpec.localNorm (k + 2) (primeWordLength C H) (A * n)) :
    ‖harmonicExpectation X ω (wordArithmetic A B H)‖ ≤
      D * LognormSpec.logLocalMean (k + 2) (primeWordLength C H) A (X, ω) := by
  let w (n : ℕ) : ℝ := (n : ℝ)⁻¹ / LoglawSpec.harmonicMass X ω
  let v (n : ℕ) : ℝ := LognormSpec.localNorm (k + 2) (primeWordLength C H) (A * n)
  have hw (n : ℕ) (hn : n ∈ logWindow X ω) : 0 ≤ w n :=
    (LocalUniformity.Loglaw.probability X ω hadm).2.1 n hn
  have hmean : LognormSpec.logLocalMean (k + 2) (primeWordLength C H) A (X, ω) =
      ∑ n ∈ logWindow X ω, w n * v n := by
    change (harmonicExpectation X ω (fun n => (v n : ℂ))).re = _
    rw [harmonic_eq_sum, Complex.re_sum]
    apply sum_congr rfl
    intro n _
    change ((w n : ℂ) * (v n : ℂ)).re = w n * v n
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [harmonic_eq_sum, hmean, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  change ‖(w n : ℂ) * wordArithmetic A B H n‖ ≤ D * (w n * v n)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw n hn)]
  simpa only [mul_left_comm D] using mul_le_mul_of_nonneg_left (h n) (hw n hn)

private theorem logWindows_tendsto {X ω : ℕ → ℝ} (hadm : ∀ n, LogAdmissible (X n) (ω n))
    (hω : Tendsto ω atTop atTop) :
    Tendsto (fun n => (X n, ω n)) atTop LognormSpec.logWindows := by
  rw [LognormSpec.logWindows, tendsto_inf, tendsto_comap_iff, tendsto_principal]
  exact ⟨hω, Eventually.of_forall hadm⟩

private theorem localMean_bounded (r L A : ℕ) :
    IsBoundedUnder (· ≤ ·) LognormSpec.logWindows (LognormSpec.logLocalMean r L A) := by
  apply isBoundedUnder_of_eventually_le (a := 1)
  exact (show ∀ᶠ x in LognormSpec.logWindows, LogAdmissible x.1 x.2 from
    mem_inf_of_right (by simp)).mono (fun _ => localMean_le r L A)

set_option maxHeartbeats 800000 in
/-- The fixed-scale word statistic is bounded by the limsup over all admissible windows. -/
private theorem word_limit_bound {k A C t : ℕ} {B : Fin (k + 1) → ℕ} {D : ℝ}
    (hD : 0 ≤ D) {X ω : ℕ → ℝ} {μ : Family}
    (hadm : ∀ n, LogAdmissible (X n) (ω n)) (hω : Tendsto ω atTop atTop)
    (hμ : ∀ S P a, Tendsto (fun n => atomMass A (X n) (ω n) S P a) atTop (𝓝 (μ S P a)))
    (hcoeff : PrimeWordCoefficients A B C) (hH : 2 ≤ 2 ^ t)
    (h : ∀ n, ‖wordArithmetic A B (2 ^ t) n‖ ≤
      D * LognormSpec.localNorm (k + 2) (primeWordLength C (2 ^ t)) (A * n)) :
    ‖expectation (μ (wordOffsets C t) ∅) (wordStatistic A B C t)‖ ≤
      D * limsup (LognormSpec.logLocalMean (k + 2) (primeWordLength C (2 ^ t)) A)
          LognormSpec.logWindows := by
  have hlim := expectation_limit hadm hμ _ _ (wordStatistic A B C t)
  simp_rw [wordStatistic_sample hcoeff hH] at hlim
  set v := LognormSpec.logLocalMean (k + 2) (primeWordLength C (2 ^ t)) A
  have hv : IsBoundedUnder (· ≤ ·) LognormSpec.logWindows v := localMean_bounded _ _ _
  apply le_of_forall_pos_le_add
  intro ε hε
  have hδ : 0 < ε / (D + 1) := by positivity
  have hb : ∀ᶠ x in LognormSpec.logWindows, v x < limsup v LognormSpec.logWindows + ε / (D + 1) :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hδ) hv
  have hs := (logWindows_tendsto hadm hω).eventually hb
  have hest : ∀ᶠ n in atTop, ‖harmonicExpectation (X n) (ω n) (wordArithmetic A B (2 ^ t))‖ ≤
      D * (limsup v LognormSpec.logWindows + ε / (D + 1)) :=
    hs.mono fun n hn => (word_window_bound (C := C) (hadm n) h).trans
      (mul_le_mul_of_nonneg_left hn.le hD)
  have hl := le_of_tendsto hlim.norm hest
  have hsmall : D * (ε / (D + 1)) ≤ ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_add, mul_one, mul_comm D ε]
    exact le_add_of_nonneg_right hε.le
  exact hl.trans (by rw [mul_add]; gcongr)

/-- Replace each residue separately and apply Cauchy–Schwarz across the prime band. -/
private theorem scale_comparison {k A C t : ℕ} {B : Fin (k + 1) → ℕ}
    {μ : Family} (hprob : probability μ) (hn : normalized μ) (hc : consistent μ) (hu : uniformResidues μ)
    (hH : PrimeBandAdmissible (2 ^ t))
    (hcost : (∑ p ∈ band t, primeInformation μ C t p) ≤ informationCost μ C t)
    {z : ℂ} (hz : ∀ p ∈ band t, expectation (μ (wordOffsets C t) {p})
      (primeTest A B (wordOffsets C t) (2 ^ t) p) = z) :
    ‖z - expectation (μ (wordOffsets C t) ∅) (wordStatistic A B C t)‖ ≤
      4 * Real.sqrt (informationCost μ C t / (primeBandCount (2 ^ t) : ℝ)) := by
  let f : ℕ → ℂ := fun p => expectation (μ (wordOffsets C t) ∅) (fun a =>
    finiteAverage (initialSegment (2 ^ t)) (fun j => evalWord A B (wordOffsets C t) p j a.1))
  have hband := band_nonempty hH
  have hword : expectation (μ (wordOffsets C t) ∅) (wordStatistic A B C t) =
      finiteAverage (band t) (fun p => f p.val) := by
    rw [prime_band_average t f]
    exact expectation_avg _ _ _
  have hdiff : z - expectation (μ (wordOffsets C t) ∅) (wordStatistic A B C t) =
      finiteAverage (band t) (fun p => z - f p.val) := by
    rw [hword]
    change z - (band t).expect (fun p => f p.val) = (band t).expect (fun p => z - f p.val)
    rw [Finset.expect_sub_distrib, Finset.expect_const hband]
  have hinfo (p : Prime) : 0 ≤ primeInformation μ C t p :=
    LocalUniformity.Info.mutual_information_nonneg ⟨hprob _ _, hn _ _⟩
  calc
    _ = ‖finiteAverage (band t) (fun p => z - f p.val)‖ := congrArg norm hdiff
    _ ≤ finiteAverage (band t) (fun p => ‖z - f p.val‖) := norm_expect_le_expect_norm _ _
    _ ≤ finiteAverage (band t) (fun p => 4 * Real.sqrt (primeInformation μ C t p)) :=
      Finset.expect_le_expect fun p hp => prime_comparison p hp hprob hn hc hu (hz p hp)
    _ = 4 * finiteAverage (band t) (fun p => Real.sqrt (primeInformation μ C t p)) :=
      (Finset.mul_expect _ _ _).symm
    _ ≤ 4 * Real.sqrt (finiteAverage (band t) (primeInformation μ C t)) := by
      gcongr
      exact average_sqrt_le _ hband _ (fun p _ => hinfo p)
    _ ≤ _ := by
      gcongr
      rw [finiteAverage, Finset.expect_eq_sum_div_card, Decrement.band_card]
      exact div_le_div_of_nonneg_right hcost (by positivity)

private theorem correlation_limit {k A : ℕ} (B : Fin (k + 1) → ℕ) (hB : ∀ i, 0 < B i)
    {X ω : ℕ → ℝ} {μ : Family} (hadm : ∀ n, LogAdmissible (X n) (ω n))
    (hμ : ∀ S P a, Tendsto (fun n => atomMass A (X n) (ω n) S P a) atTop (𝓝 (μ S P a))) :
    ∃ γ, Tendsto (fun n => harmonicExpectation (X n) (ω n) (correlation A B)) atTop (𝓝 γ) := by
  classical
  let S : Finset ℕ := Finset.univ.image (fun i : Fin (k + 1) => B i - 1)
  let g : Pattern S ∅ → ℂ := fun a => ∏ i, wordValue S a.1 (B i)
  have he (n : ℕ) : g (sample A S ∅ n) = correlation A B n := by
    unfold g correlation
    exact Finset.prod_congr rfl fun i _ => wordValue_sample
      (mem_image_of_mem _ (mem_univ i)) (hB i)
  exact ⟨expectation (μ S ∅) g, by simpa only [he] using expectation_limit hadm hμ S ∅ g⟩

/-- The common-slope correlation vanishes given the logarithmic local-norm estimate. -/
theorem commonSlope_conditional (hlocal : LognormSpec.logarithmicVanishesStatement) :
    CommonSlopeSpec.commonSlopeStatement := by
  classical
  intro k A B hA hB hBi
  let M := Finset.univ.sup B
  let C := A * (1 + 2 * M)
  have hC : 0 < C := by dsimp [C]; positivity
  have hAC : A ∣ C := ⟨_, rfl⟩
  have hcoeff : PrimeWordCoefficients A B C := by
    refine ⟨by omega, hA, hB, hBi, hAC, ?_⟩
    change A + 2 * M ≤ A * (1 + 2 * M)
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hA) _
  obtain ⟨D, hD, hstep⟩ := PrimeSteps.primeSteps k A B C hcoeff
  by_contra! hbad
  unfold UniformlyVanishesOn at hbad
  push Not at hbad
  obtain ⟨ε, hε, hbad⟩ := hbad
  choose w hw hωw hεw using fun n : ℕ => hbad (n : ℝ)
  have hω₀ : Tendsto (fun n => (w n).2) atTop atTop :=
    tendsto_atTop_mono hωw tendsto_natCast_atTop_atTop
  obtain ⟨φ, μ, hφ, hμ, hprob, hn, hc, hi, hu⟩ :=
    Laws.exists_finite_law_subsequence A (fun n => (w n).1) (fun n => (w n).2) hA hw hω₀
  let X : ℕ → ℝ := fun n => (w (φ n)).1
  let ω : ℕ → ℝ := fun n => (w (φ n)).2
  have hadm (n : ℕ) : LogAdmissible (X n) (ω n) := hw (φ n)
  have hω : Tendsto ω atTop atTop := hω₀.comp hφ.tendsto_atTop
  obtain ⟨γ, hγ⟩ := correlation_limit B hB hadm hμ
  have hγε : ε ≤ ‖γ‖ := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hγ.norm
    exact Eventually.of_forall fun n => by
      change ε ≤ ‖harmonicExpectation (X n) (ω n) (correlation A B)‖
      rw [← abs_of_nonneg (norm_nonneg (harmonicExpectation (X n) (ω n) (correlation A B)))]
      exact hεw (φ n)
  obtain ⟨hscale, _, _, s, hs, hsH, hsinfo⟩ :=
    Decrement.entropy_decrement A C μ hA hC hAC hprob hn hc hi hu
  have hfin (i : ℕ) : ‖γ‖ ≤
      4 * Real.sqrt (informationCost μ C (s i) / (primeBandCount (2 ^ s i) : ℝ)) +
      D * limsup (LognormSpec.logLocalMean (k + 2) (primeWordLength C (2 ^ s i)) A)
        LognormSpec.logWindows := by
    obtain ⟨hst, hH⟩ := hsH i
    have hprime (p : Prime) (hp : p ∈ band (s i)) :
        p.val ∈ primeBand (2 ^ s i) := (PrimeBand.mem_primes _ _).mpr
      ⟨p.property, by simpa [pow_succ, mul_comm] using Decrement.mem_band.mp hp⟩
    have hz := scale_comparison (A := A) (B := B) hprob hn hc hu hH (hscale (s i) hst).2.2
      (fun p hp => joint_prime_expectation p hcoeff hH.1 (hprime p hp) hadm hω hμ hγ)
    have hword := word_limit_bound hD.le hadm hω hμ hcoeff hH.1 (word_norm_bound (hstep _ hH))
    let z := (-1 : ℂ) ^ (k + 1) * γ
    let u := expectation (μ (wordOffsets C (s i)) ∅) (wordStatistic A B C (s i))
    calc
      ‖γ‖ = ‖z‖ := by simp [z, norm_pow]
      _ ≤ ‖z - u‖ + ‖u‖ := by
        simpa using norm_add_le (z - u) u
      _ ≤ _ := add_le_add hz hword
  have hl : Tendsto (fun i => primeWordLength C (2 ^ s i)) atTop atTop := by
    have hp : Tendsto (fun j : ℕ => (2 : ℕ) ^ j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide)
    exact tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ hC) (hp.comp hs.tendsto_atTop)
  have hvan := (hlocal (k + 2) (by omega) A hA).comp hl
  have hdec := ((Real.continuous_sqrt.continuousAt.tendsto.comp hsinfo).const_mul 4).add
    (hvan.const_mul D)
  have hzero : Tendsto (fun i => 4 * Real.sqrt
      (informationCost μ C (s i) / (primeBandCount (2 ^ s i) : ℝ)) +
      D * limsup (LognormSpec.logLocalMean (k + 2) (primeWordLength C (2 ^ s i)) A)
        LognormSpec.logWindows) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, add_zero] using hdec
  have hz : ‖γ‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hzero (Eventually.of_forall hfin)
  linarith

theorem commonSlope : CommonSlopeSpec.commonSlopeStatement :=
  commonSlope_conditional Lognorm.logarithmicVanishes

end
end LocalUniformity.CommonSlope
