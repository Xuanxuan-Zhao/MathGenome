import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.NormalizeData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MaxDetScale
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SwitchDomination
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AdditiveMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open scoped BigOperators ENNReal InnerProductSpace
open Finset

namespace ArithmeticShiftLaws.NormalizeData

open Classical CoreSpec MaxDetScaleSpec NormalizeDataSpec BalancedColour.Specs
  BandDetectionSpec BinExperimentSpec SwitchLawSpec

noncomputable section

private theorem mass_nonneg (P : Finset ℕ) : 0 ≤ bandMass P :=
  sum_nonneg fun p _ => by positivity

private theorem mass_union_le (P Q : Finset ℕ) :
    bandMass (P ∪ Q) ≤ bandMass P + bandMass Q := by
  have h := sum_union_inter (s₁ := P) (s₂ := Q) (f := fun p : ℕ => 1 / (p : ℝ))
  change bandMass (P ∪ Q) + bandMass (P ∩ Q) = bandMass P + bandMass Q at h
  linarith [mass_nonneg (P ∩ Q)]

theorem primePool_eq_primesLE_sdiff {N : ℕ} {α : ℝ} {E : Finset ℕ} (hN : 1 ≤ N) (hα : α ≤ 1)
    (hE : ∀ p ∈ N.primesLE, (N : ℝ) ^ α < p → p ∈ E) :
    primePool N α E = N.primesLE \ E := by
  have hpow : (N : ℝ) ^ α ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hα
  ext p
  rw [BalancedColour.mem_primePool, mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hcut, he⟩
    exact ⟨⟨by exact_mod_cast hcut.trans hpow, hp⟩, he⟩
  · rintro ⟨⟨hle, hp⟩, he⟩
    exact ⟨hp, le_of_not_gt fun h => he (hE p (Nat.mem_primesLE.mpr ⟨hle, hp⟩) h), he⟩

private theorem splitOfColour {P : Finset ℕ} {k : ℕ} (hP : IsPrimeSet P)
    (colour : P → Fin k) : IsPrimeSplit P (colourPrimes colour) := by
  have mem_colour {p i} : p ∈ colourPrimes colour i ↔ ∃ hp : p ∈ P, colour ⟨p, hp⟩ = i := by
    simp [colourPrimes, Finset.mem_map, and_comm]
  refine ⟨hP, ?_, ?_⟩
  · intro p
    constructor
    · exact fun hp => ⟨_, mem_colour.mpr ⟨hp, rfl⟩⟩
    · rintro ⟨i, hi⟩
      exact (mem_colour.mp hi).choose
  · intro i j hij
    rw [Finset.disjoint_left]
    intro p hi hj
    obtain ⟨hp, hi⟩ := mem_colour.mp hi
    obtain ⟨_, hj⟩ := mem_colour.mp hj
    exact hij (hi.symm.trans hj)

private theorem log_eq_sum_primesLE {N n : ℕ} (hn : 0 < n) (hle : n ≤ N) :
    Real.log n = ∑ p ∈ N.primesLE, (primeExponent p n : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  change (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p) = _
  apply sum_subset
  · intro p hp
    obtain ⟨hprime, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn hdvd).trans hle, hprime⟩
  · intro p _ hp
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    simp [hp]

private theorem row_decomposition {d : ℕ} {P : Finset ℕ} {a : ℕ → Row d}
    {B : Matrix (Fin d) (Fin d) ℝ} {H : ℝ} (s : RowChoices P a B H)
    {N n : ℕ} (hP : P ⊆ N.primesLE) (hn : 0 < n) (hle : n ≤ N) :
    matrixMul B (primeContribution P a n) =
      s.center N + (∑ p ∈ N.primesLE, (primeExponent p n : ℝ) • s.mark N p) +
        s.remainder N n := by
  have hN : 0 < N := hn.trans_le hle
  ext i
  have hlin : matrixMul B (primeContribution P a n) i =
      ∑ p ∈ P, (primeExponent p n : ℝ) * ⟪rowOf B i, a p⟫_ℝ := by
    simp only [matrixMul, BinExperimentSpec.primeContribution, rowOf, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply, ← Nat.cast_smul_eq_nsmul ℝ, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    exact Finset.sum_congr rfl fun _ _ => by ring
  change matrixMul B (primeContribution P a n) i = _
  rw [hlin]
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    RowChoices.center, RowChoices.remainder]
  rw [Real.log_div (by exact_mod_cast hn.ne') (by exact_mod_cast hN.ne')]
  have hd := log_eq_sum_primesLE hn hle
  rw [hd, mul_sub, Finset.mul_sum]
  have hspread : (∑ p ∈ P, (primeExponent p n : ℝ) * ⟪rowOf B i, a p⟫_ℝ) =
      ∑ p ∈ N.primesLE, if p ∈ P then
        (primeExponent p n : ℝ) * ⟪rowOf B i, a p⟫_ℝ else 0 := by
    rw [← sum_filter]
    congr 1
    ext p
    simp only [mem_filter]
    exact ⟨fun hp => ⟨hP hp, hp⟩, And.right⟩
  rw [hspread]
  suffices heq :
      (∑ p ∈ N.primesLE, if p ∈ P then
        (primeExponent p n : ℝ) * ⟪rowOf B i, a p⟫_ℝ else 0) =
        (∑ p ∈ N.primesLE, s.residual i p / ((p : ℝ) - 1)) +
        (∑ p ∈ N.primesLE, (primeExponent p n : ℝ) * s.mark N p i) +
        ((∑ p ∈ N.primesLE, s.slope i * ((primeExponent p n : ℝ) * Real.log p)) +
        (∑ p ∈ N.primesLE, s.residual i p * ((primeExponent p n : ℝ) - 1 / ((p : ℝ) - 1)))) by
    linarith only [heq]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases hpP : p ∈ P
  · by_cases hpJ : p ∈ s.deletion i
    · simp [RowChoices.mark, RowChoices.residual, hpP, hpJ]
      ring
    · simp [RowChoices.mark, RowChoices.residual, hpP, hpJ]
      ring
  · have hpJ : p ∉ s.deletion i := fun h => hpP (s.deletion_subset i h)
    simp [RowChoices.mark, RowChoices.residual, hpP, hpJ, hp]
    ring

private theorem remainder_translated {d N : ℕ} {P : Finset ℕ} {a : ℕ → Row d}
    {B : Matrix (Fin d) (Fin d) ℝ} {H : ℝ} (s : RowChoices P a B H)
    (hN : 0 < N) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    s.remainder N (m * n) + s.remainder N 1 = s.remainder N m + s.remainder N n := by
  ext i
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog :
      Real.log ((↑(m * n) : ℝ) / N) + Real.log (1 / (N : ℝ)) =
        Real.log ((m : ℝ) / N) + Real.log ((n : ℝ) / N) := by
    rw [Nat.cast_mul, Real.log_div (mul_ne_zero hm' hn') hN', Real.log_mul hm' hn',
      Real.log_div one_ne_zero hN', Real.log_div hm' hN', Real.log_div hn' hN', Real.log_one]
    ring
  change (s.remainder N (m * n)) i + (s.remainder N 1) i =
    (s.remainder N m) i + (s.remainder N n) i
  simp only [RowChoices.remainder, WithLp.ofLp_toLp, Nat.cast_one]
  have hsum :
      (∑ p ∈ N.primesLE, s.residual i p * ((primeExponent p (m * n) : ℝ) - 1 / ((p : ℝ) - 1))) +
      (∑ p ∈ N.primesLE, s.residual i p * ((primeExponent p 1 : ℝ) - 1 / ((p : ℝ) - 1))) =
      (∑ p ∈ N.primesLE, s.residual i p * ((primeExponent p m : ℝ) - 1 / ((p : ℝ) - 1))) +
      (∑ p ∈ N.primesLE, s.residual i p * ((primeExponent p n : ℝ) - 1 / ((p : ℝ) - 1))) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    simp only [CoreSpec.primeExponent, Nat.factorization_mul hm.ne' hn.ne',
      Finsupp.add_apply, Nat.cast_add, Nat.factorization_one, Finsupp.zero_apply, Nat.cast_zero]
    ring
  linear_combination s.slope i * hlog + hsum

private theorem row_moment :
    ∃ V : ℝ, 0 < V ∧
      ∀ {d N : ℕ} {P : Finset ℕ} {a : ℕ → Row d} {B : Matrix (Fin d) (Fin d) ℝ}
        {H : ℝ} (s : RowChoices P a B H), 0 < N → P ⊆ N.primesLE →
          prefixAverage N (fun n => ‖s.remainder N n‖ ^ 2) ≤ (d : ℝ) * V := by
  obtain ⟨C₁, hC₁, hlog⟩ := AdditiveMoment.logSecondMoment
  obtain ⟨C₂, hC₂, hcenter⟩ := AdditiveMoment.centeredValuationSecondMoment
  refine ⟨2 * (C₁ + C₂), by positivity, ?_⟩
  intro d N P a B H s hN hP
  have henergy (i : Fin d) : (∑ p ∈ N.primesLE, s.residual i p ^ 2 / (p : ℝ)) ≤ 1 := by
    convert s.residual_bound i using 1
    rw [← sum_subset (s₁ := P \ s.deletion i) (s₂ := N.primesLE)]
    · exact sum_congr rfl fun p hp => by simp [RowChoices.residual, hp, sq_abs]
    · exact fun _ hp => hP (mem_sdiff.mp hp).1
    · exact fun p _ hp => by simp [RowChoices.residual, hp]
  have pointwise (i : Fin d) (n : ℕ) :
      (s.remainder N n i) ^ 2 ≤ 2 * (Real.log ((n : ℝ) / N) ^ 2 +
        (∑ p ∈ N.primesLE, s.residual i p * ((primeExponent p n : ℝ) - 1 / ((p : ℝ) - 1))) ^ 2) := by
    rw [RowChoices.remainder, WithLp.ofLp_toLp]
    let x := Real.log ((n : ℝ) / N)
    let y := ∑ p ∈ N.primesLE, s.residual i p * ((primeExponent p n : ℝ) - 1 / ((p : ℝ) - 1))
    change (s.slope i * x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)
    have hs := (abs_le.mp (s.slope_bound i))
    have hs' : s.slope i ^ 2 ≤ 1 := by
      have h := mul_nonneg (sub_nonneg.mpr hs.2) (by linarith only [hs.1] : 0 ≤ 1 + s.slope i)
      nlinarith only [h]
    nlinarith [sq_nonneg (s.slope i * x - y), mul_le_mul_of_nonneg_right hs' (sq_nonneg x)]
  have coord (i : Fin d) : prefixAverage N (fun n => (s.remainder N n i) ^ 2) ≤
      2 * (C₁ + C₂) := by
    have hsum := sum_le_sum fun n (_ : n ∈ Icc 1 N) => pointwise i n
    have hlog' := hlog N hN
    have hcenter' := hcenter N hN (s.residual i) (henergy i)
    simp only [CoreSpec.prefixAverage] at hlog' hcenter' ⊢
    -- Use the same normalization on the pointwise inequality and each moment.
    have hcast : 0 ≤ (N : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right hsum hcast
    rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_div_assoc, add_div] at hdiv
    linarith only [hdiv, hlog', hcenter']
  simp only [EuclideanSpace.real_norm_sq_eq, CoreSpec.prefixAverage]
  rw [Finset.sum_comm (s := Icc 1 N), Finset.sum_div]
  change (∑ i : Fin d, prefixAverage N (fun n => (s.remainder N n i) ^ 2)) ≤ _
  calc
    _ ≤ ∑ i : Fin d, 2 * (C₁ + C₂) := sum_le_sum fun i _ => coord i
    _ = _ := by simp

private def retainedSpan {m : ℕ} (P : Finset ℕ) (a : ℕ → Row m) :=
  Submodule.span ℝ (Set.range fun p : P => a p.val)

private def spanCoordinates {m : ℕ} (P : Finset ℕ) (a : ℕ → Row m) :
    Coordinates P a (Module.finrank ℝ (retainedSpan P a)) := by
  let S := retainedSpan P a
  let e : Row (Module.finrank ℝ S) ≃ₗ[ℝ] S :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Row])
  refine ⟨fun p => if hp : p ∈ P then e.symm ⟨a p, Submodule.subset_span
    ⟨⟨p, hp⟩, rfl⟩⟩ else 0, S.subtype.comp e.toLinearMap,
    Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
    rfl
  · intro p hp
    simp [hp]

private def composeCoordinates {m d e : ℕ} {P Q : Finset ℕ} {a : ℕ → Row m}
    (outer : Coordinates P a d) (hQP : Q ⊆ P)
    (inner : Coordinates Q outer.labels e) : Coordinates Q a e where
  labels := inner.labels
  inclusion := outer.inclusion.comp inner.inclusion
  injective := outer.injective.comp inner.injective
  range_eq := by
    rw [LinearMap.range_comp, inner.range_eq, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, (outer.label_eq p.val (hQP p.property)).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨outer.labels p.val, ⟨p, rfl⟩, outer.label_eq p.val (hQP p.property)⟩
  label_eq p hp := by
    change outer.inclusion (inner.inclusion (inner.labels p)) = a p
    rw [inner.label_eq p hp, outer.label_eq p (hQP hp)]

private structure SelectedStage (N D m : ℕ) (ε α β ηmin M : ℝ) (w : ℝ → ℝ)
    (initial : Finset ℕ) (a : ℕ → Row m) where
  exceptions : Finset ℕ
  initial_subset : initial ⊆ exceptions
  exceptions_subset : exceptions ⊆ N.primesLE
  d : ℕ
  dim_le : d ≤ m
  coordinates : Coordinates (primePool N α exceptions) a d
  B : Matrix (Fin d) (Fin d) ℝ
  det_ne_zero : B.det ≠ 0
  H : ℝ
  rows : RowChoices (primePool N α exceptions) coordinates.labels B H
  mass : bandMass exceptions + (d : ℝ) * H ≤ M
  H_nonneg : 0 ≤ H
  positive : 0 < d → Nonempty
    (PositiveScale N D ε β ηmin w (primePool N α exceptions) coordinates.labels B H)

private theorem pool_union {N : ℕ} {α : ℝ} {E J : Finset ℕ} :
    primePool N α (E ∪ J) = primePool N α E \ J := by
  ext p
  simp only [BalancedColour.mem_primePool, mem_sdiff, mem_union]
  tauto

private theorem rowsOfMaxDet {d : ℕ} {P : Finset ℕ} {a : ℕ → Row d}
    {B : Matrix (Fin d) (Fin d) ℝ} {H : ℝ}
    (hB : IsMaxDet (rowSet P a H) B) : Nonempty (RowChoices P a B H) := by
  have h i := hB.1 i
  simp only [rowSet, Set.mem_ofPred_eq] at h
  choose c J hc hJ hmass hnorm using h
  exact ⟨⟨c, J, hc, hJ, hmass, hnorm⟩⟩

-- In dimension b + 1, choose the deletion budget before looking at the labels.
-- Every strict dimension drop can then use the constants for dimensions at most b
-- with the larger omission bound.
private theorem selectStages (D : ℕ) {ε α β : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hα : 0 < α) (hαβ : α < β) (hβ : β < 1 / 4) {w : ℝ → ℝ} (hw : IsBinWindow w) :
    ∀ (b : ℕ) (R : ℝ), ∃ (ηmin M : ℝ) (N₀ : ℕ),
      0 < ηmin ∧ 0 < M ∧ 3 ≤ N₀ ∧
      ∀ N ≥ N₀,
        (((Finset.Icc 1 N).filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n).card : ℝ)
          ≤ ε * N / 2 →
        ∀ (E : Finset ℕ), E ⊆ N.primesLE → bandMass E ≤ R →
          (∀ p ∈ N.primesLE, (N : ℝ) ^ α < p → p ∈ E) →
          ∀ m ≤ b, ∀ a : ℕ → Row m,
            Nonempty (SelectedStage N D m ε α β ηmin M w E a) := by
  have ha1 : α ≤ 1 := by linarith
  intro b
  induction b with
  | zero =>
    intro R
    refine ⟨1, max 1 R, 3, zero_lt_one, lt_of_lt_of_le zero_lt_one (le_max_left ..),
      le_rfl, ?_⟩
    intro N _ _ E hE hmass _ m hm a
    have hm0 : m = 0 := by omega
    subst m
    let P := primePool N α E
    let coords : Coordinates P a 0 :=
      ⟨a, LinearMap.id, fun _ _ h => h, Subsingleton.elim _ _, fun _ _ => rfl⟩
    let B : Matrix (Fin 0) (Fin 0) ℝ := 1
    let rows : RowChoices P a B 0 := ⟨Fin.elim0, Fin.elim0, (fun i => i.elim0),
      (fun i => i.elim0), (fun i => i.elim0), (fun i => i.elim0)⟩
    refine ⟨⟨E, Subset.rfl, hE, 0, le_rfl, coords, B, by simp [B], 0, rows, ?_,
      le_rfl, fun h => (Nat.lt_irrefl 0 h).elim⟩⟩
    simpa using hmass.trans (le_max_right 1 R)
  | succ b ih =>
    intro R
    let d := b + 1
    let k := d * (D + 1)
    have hd : 0 < d := by omega
    have hk : 0 < k := Nat.mul_pos hd (by omega)
    obtain ⟨C₀, hC₀, hdom⟩ := SwitchDomination.switchDomination ε β k hε hε'
      (hα.trans hαβ) hβ hk
    let γ := Real.exp (-4 * (k : ℝ)) * ε / 2
    have hγ : 0 < γ := by dsimp [γ]; positivity
    let t := C₀ * ((d * k.choose d + k : ℕ) : ℝ)
    have ht : 0 < t := mul_pos hC₀ (by exact_mod_cast (by omega : 0 < d * k.choose d + k))
    let δ := γ ^ (2 ^ k) / (2 * t)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hsmall : t * δ < γ ^ (2 ^ k) := by
      have h : t * δ = γ ^ (2 ^ k) / 2 := by dsimp [δ]; field_simp
      rw [h]
      exact half_lt_self (pow_pos hγ _)
    obtain ⟨A, K, hA, hK, hspread⟩ := MaxDetScale.spread d k hd hk
    obtain ⟨C, hC, Ns, hNs, η, hηeq, hη, hspread⟩ :=
      hspread α R δ hα (hαβ.trans hβ) hδ w hw
    let H := C + 1
    have hCH : C < H := by dsimp [H]; linarith
    have hH : 0 ≤ H := by linarith
    obtain ⟨η', M', Nr, hη', hM', hNr, hrecur⟩ := ih (R + H)
    let ηmin := min η η'
    let M := max M' (R + (d : ℝ) * H)
    refine ⟨ηmin, M, max Ns Nr, lt_min hη hη', hM'.trans_le (le_max_left ..),
      hNs.trans (le_max_left ..), ?_⟩
    intro N hN hsmooth E hE hmass hlarge m hm a
    have hrecN : Nr ≤ N := (le_max_right ..).trans hN
    have hscaleN : Ns ≤ N := (le_max_left ..).trans hN
    have hN3 : 3 ≤ N := hNs.trans hscaleN
    by_cases hmd : m = d
    · subst m
      let P := primePool N α E
      have hpool : P = N.primesLE \ E := primePool_eq_primesLE_sdiff (by omega) ha1 hlarge
      have hPLE : P ⊆ N.primesLE := fun p hp => (mem_sdiff.mp (hpool ▸ hp)).1
      have hPprime : IsPrimeSet P := fun p hp => (Nat.mem_primesLE.mp (hPLE hp)).2
      by_cases hspan : SpansAfterDeletion P a H
      · have hwhole := hspan ∅ (empty_subset _) (by simpa [bandMass] using hH)
        rw [sdiff_empty] at hwhole
        let coords : Coordinates P a d := ⟨a, LinearMap.id, fun _ _ h => h,
          (by rw [LinearMap.range_id, ← hwhole]), fun _ _ => rfl⟩
        have hE' : ∀ p ∈ E, p.Prime ∧ p ≤ N := fun p hp =>
          let q := Nat.mem_primesLE.mp (hE hp)
          ⟨q.2, q.1⟩
        obtain ⟨⟨colour, hcolour⟩, ⟨B, hB⟩, hBdata⟩ :=
          hspread N hscaleN E hE' hmass a H hCH hspan
        obtain ⟨hdet, hexcl, hspread'⟩ := hBdata B hB
        let Q := colourPrimes colour
        have hsplit : IsPrimeSplit P Q := splitOfColour hPprime colour
        have hcut : ∀ p ∈ P, (p : ℝ) ≤ (N : ℝ) ^ α := fun p hp =>
          (BalancedColour.mem_primePool.mp hp).2.1
        obtain ⟨rows⟩ := rowsOfMaxDet hB
        refine ⟨⟨E, Subset.rfl, hE, d, le_rfl, coords, B, hdet, H, rows,
          (add_le_add hmass le_rfl).trans (le_max_right ..), hH, ?_⟩⟩
        intro _
        exact ⟨⟨k, rfl, A, K, hA, hK, colour, hcolour, hsplit, C₀, hC₀,
          hdom N α P Q w hN3 hα hαβ hcut hsplit hw hsmooth, δ, hδ,
          hsmall, C, hC, hCH, η, hηeq, min_le_left .., hspan, hB, hexcl,
          hspread' colour hcolour⟩⟩
      · unfold SpansAfterDeletion at hspan
        push Not at hspan
        obtain ⟨J, hJP, hJmass, hproper⟩ := hspan
        let E' := E ∪ J
        let Q := primePool N α E'
        have hQ : Q = P \ J := pool_union
        have hJ : J ⊆ N.primesLE := hJP.trans hPLE
        have hE' : E' ⊆ N.primesLE := union_subset hE hJ
        have hbudget : bandMass E' ≤ R + H :=
          (mass_union_le E J).trans (add_le_add hmass hJmass)
        have hlarge' p hp hl : p ∈ E' := mem_union_left _ (hlarge p hp hl)
        let e := Module.finrank ℝ (retainedSpan Q a)
        have hdrop : e < d := by
          have hlt : retainedSpan Q a < ⊤ := by
            rw [hQ]
            exact lt_top_iff_ne_top.mpr hproper
          have hh := Submodule.finrank_lt_finrank_of_lt hlt
          simpa [e, Row] using hh
        let coords := spanCoordinates Q a
        obtain ⟨s⟩ := hrecur N hrecN hsmooth E' hE' hbudget hlarge' e (by omega) coords.labels
        have hsmallP : primePool N α s.exceptions ⊆ Q := by
          intro p hp
          obtain ⟨hprime, hcut, hout⟩ := BalancedColour.mem_primePool.mp hp
          exact BalancedColour.mem_primePool.mpr ⟨hprime, hcut, fun hin => hout (s.initial_subset hin)⟩
        refine ⟨⟨s.exceptions, (subset_union_left : E ⊆ E').trans s.initial_subset,
          s.exceptions_subset, s.d, s.dim_le.trans hdrop.le,
          composeCoordinates coords hsmallP s.coordinates, s.B, s.det_ne_zero, s.H, s.rows,
          s.mass.trans (le_max_left ..), s.H_nonneg, ?_⟩⟩
        intro hp
        obtain ⟨posData⟩ := s.positive hp
        exact ⟨{posData with η_ge := (min_le_right ..).trans posData.η_ge}⟩
    · have hmb : m ≤ b := by omega
      obtain ⟨s⟩ := hrecur N hrecN hsmooth E hE (by linarith) hlarge m hmb a
      refine ⟨{s with mass := s.mass.trans (le_max_left ..), positive := ?_}⟩
      intro hp
      obtain ⟨posData⟩ := s.positive hp
      exact ⟨{posData with η_ge := (min_le_right ..).trans posData.η_ge}⟩

private theorem mass_biUnion_le {ι : Type*} (S : Finset ι) (J : ι → Finset ℕ) :
    bandMass (S.biUnion J) ≤ ∑ i ∈ S, bandMass (J i) := by
  induction S using Finset.induction_on with
  | empty => simp [bandMass]
  | insert i S hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (mass_union_le _ _).trans (add_le_add le_rfl ih)

private def largePrimes (N : ℕ) (α : ℝ) : Finset ℕ :=
  N.primesLE.filter fun p => (N : ℝ) ^ α < (p : ℝ)

private theorem largePrimes_mass {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ (L : ℝ) (N₀ : ℕ), 0 < L ∧ 3 ≤ N₀ ∧
      ∀ N ≥ N₀, bandMass (largePrimes N α) ≤ L := by
  open Filter in
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨Ns, hNs⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop 3)
  obtain ⟨C, hC, hinterval⟩ := PrimeEstimates.reciprocalInterval
  let L := |Real.log (1 / α)| + C / Real.log 3 + 1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨L, max 3 Ns, by dsimp [L]; positivity, le_max_left .., ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := (le_max_left ..).trans hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hx : 3 ≤ (N : ℝ) ^ α := hNs N ((le_max_right ..).trans hN)
  have hxy : (N : ℝ) ^ α ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN1.le hα'
  have hEq : largePrimes N α =
      LocalUniformity.primesUpTo (N : ℝ) \ LocalUniformity.primesUpTo ((N : ℝ) ^ α) := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff, LocalUniformity.mem_primesUpTo (N : ℝ) p,
      LocalUniformity.mem_primesUpTo ((N : ℝ) ^ α) p]
    simp only [largePrimes, mem_filter, Nat.mem_primesLE, Nat.cast_le, lt_iff_not_ge]
    tauto
  have hratio : Real.log (N : ℝ) / Real.log ((N : ℝ) ^ α) = 1 / α := by
    rw [Real.log_rpow (zero_lt_one.trans hN1)]
    field_simp [(Real.log_pos hN1).ne']
  have h := hinterval ((N : ℝ) ^ α) N hx hxy
  rw [← hEq, hratio] at h
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
  have hdiv := div_le_div_of_nonneg_left hC hlog3 hlog
  dsimp [L]
  change |bandMass (largePrimes N α) - Real.log (1 / α)| ≤ _ at h
  linarith [(abs_le.mp h).2, le_abs_self (Real.log (1 / α))]

theorem normalize : normalizeStatement := by
  intro m D _hm _hD R ε hε hε'
  obtain ⟨α, β, hα, hαβ, hβ, Nsmooth, hsmooth⟩ := SwitchLaw.fewSmooth ε hε hε'
  have ha1 : α ≤ 1 := by linarith
  obtain ⟨w, hw⟩ := ArithmeticShiftLaws.exists_binWindow
  obtain ⟨L, Nlarge, hL, _, htail⟩ := largePrimes_mass hα ha1
  obtain ⟨ηmin, M, Nscale, hηmin, hM, hNscale, hselect⟩ :=
    selectStages D hε hε' hα hαβ hβ hw m (R + L)
  obtain ⟨V, hV, hmoment⟩ := row_moment
  let N₀ := max Nscale (max Nsmooth Nlarge)
  refine ⟨α, β, ηmin, M, (m : ℝ) * V + 1, N₀, w, hα, hαβ, hβ, hηmin, hM,
    by positivity, hNscale.trans (le_max_left ..), hw, ?_⟩
  intro N hN
  have hNscale' : Nscale ≤ N := (le_max_left ..).trans hN
  have hNpos : 0 < N := by omega
  have hNother : max Nsmooth Nlarge ≤ N := (le_max_right ..).trans hN
  have hsmooth' := hsmooth N ((le_max_left ..).trans hNother)
  refine ⟨hsmooth', ?_⟩
  intro initial hinit hmass a
  let E := initial ∪ largePrimes N α
  have hinitE : initial ⊆ E := subset_union_left
  have hE : E ⊆ N.primesLE := union_subset hinit (filter_subset _ _)
  have hbudget : bandMass E ≤ R + L :=
    (mass_union_le _ _).trans (add_le_add hmass (htail N ((le_max_right ..).trans hNother)))
  have hlarge p hp hl : p ∈ E := mem_union_right _ (mem_filter.mpr ⟨hp, hl⟩)
  obtain ⟨s⟩ := hselect N hNscale' hsmooth' E hE hbudget hlarge m le_rfl a
  have hlarge' p hp hl : p ∈ s.exceptions := s.initial_subset (hlarge p hp hl)
  let P := primePool N α s.exceptions
  have hpool : P = N.primesLE \ s.exceptions := primePool_eq_primesLE_sdiff hNpos ha1 hlarge'
  have hPLE : P ⊆ N.primesLE := fun p hp => (mem_sdiff.mp (hpool ▸ hp)).1
  let J := (univ : Finset (Fin s.d)).biUnion s.rows.deletion
  have hJ : J ⊆ N.primesLE := by
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact hPLE (s.rows.deletion_subset i hi)
  have hJmass : bandMass J ≤ (s.d : ℝ) * s.H := calc
    _ ≤ ∑ i : Fin s.d, bandMass (s.rows.deletion i) := mass_biUnion_le _ _
    _ ≤ ∑ _ : Fin s.d, s.H := sum_le_sum fun i _ => s.rows.deletion_mass i
    _ = _ := by simp
  refine ⟨⟨s.exceptions, hinitE.trans s.initial_subset, s.exceptions_subset, hlarge',
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) s.H_nonneg)).trans s.mass,
    s.d, s.dim_le, s.coordinates, s.B, s.det_ne_zero, s.H, s.rows, s.positive,
    s.exceptions ∪ J, union_subset s.exceptions_subset hJ,
    (mass_union_le _ _).trans ((add_le_add le_rfl hJmass).trans s.mass), ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    by_contra hout
    have hpE : p ∉ s.exceptions := fun h => hout (mem_union_left _ h)
    have hpJ (i : Fin s.d) : p ∉ s.rows.deletion i := fun h =>
      hout (mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, h⟩))
    have hnot : p ∉ N.primesLE \ P := by simp [hpool, hpE]
    apply hp
    ext i
    change (if p ∈ s.rows.deletion i then _ else if p ∈ N.primesLE \ P then _ else 0) = (0 : ℝ)
    rw [ite_eq_right (hpJ i), ite_eq_right hnot]
  · intro n hn
    exact row_decomposition s.rows hPLE (mem_Icc.mp hn).1 (mem_Icc.mp hn).2
  · exact fun _ _ hm hn => remainder_translated s.rows hNpos hm hn
  · have hdim : (s.d : ℝ) ≤ (m : ℝ) := by exact_mod_cast s.dim_le
    exact (hmoment s.rows hNpos hPLE).trans
      ((mul_le_mul_of_nonneg_right hdim hV.le).trans (le_add_of_nonneg_right zero_le_one))

end
end ArithmeticShiftLaws.NormalizeData
