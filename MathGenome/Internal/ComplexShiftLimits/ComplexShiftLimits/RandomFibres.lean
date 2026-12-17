import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RandomFibres
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExceptionalPairs
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology BigOperators ENNReal

namespace ComplexShiftLimits.RandomFibres

open ShiftSpec (Positive Path MarkedLaw IsCompletelyMultiplicative extend)
open NoiseSpec (Torus)
open LatticeSpec (ExponentVector)
open RandomFibresSpec (PrimeTags weightedAverage residuePositionWeight)

noncomputable section

abbrev primeTagMeasure := @RandomFibresSpec.primeTagMeasure
abbrev primeLift := @RandomFibresSpec.primeLift
abbrev markedLift := @RandomFibresSpec.markedLift

variable {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
variable (b : Module.Basis (Fin m) ℤ Λ)

private def primeValue (F : Positive → Torus m) (e : PrimeTags b) (q : ℕ) : Torus s :=
  if hq : q.Prime then torusSection b (F ⟨q, hq.pos⟩) * (e ⟨q, hq⟩ : Torus s) else 1

theorem primeLiftProjection : RandomFibresSpec.primeLiftProjectionStatement := by
  intro s m Λ b F hF e
  have hmul : IsCompletelyMultiplicative (primeLift b F e) := by
    intro n k
    funext i
    exact ShiftLimits.Phase.map_mul _ n.pos k.pos
  refine ⟨hmul, ?_⟩
  have hproj : IsCompletelyMultiplicative (fun n => torusProjection b (primeLift b F e n)) :=
    fun n k => by dsimp only; rw [hmul, map_mul]
  let phaseOf (f : Positive → Torus m) (hf : IsCompletelyMultiplicative f) (i : Fin m) :
      ShiftLimits.Phase :=
    ShiftLimits.Phase.ofFun (fun n => if h : 0 < n then f ⟨n, h⟩ i else 1)
      (by simp) (by
        have h := congrFun (hf 1 1) i
        have he : f 1 i = f 1 i * f 1 i := by simpa using h
        simpa using (mul_left_cancel ((mul_one (f 1 i)).trans he)).symm)
      (by
        intro n k hn hk
        rw [dite_eq_left hn, dite_eq_left hk, dite_eq_left (Nat.mul_pos hn hk)]
        exact congrFun (hf ⟨n, hn⟩ ⟨k, hk⟩) i)
  intro n
  funext i
  have heq := ShiftLimits.Phase.ext_on_primes
    (f := phaseOf (fun k => torusProjection b (primeLift b F e k)) hproj i)
    (g := phaseOf F hF i) (fun p hp => by
      change (if h : 0 < p then torusProjection b (primeLift b F e ⟨p, h⟩) i else 1) =
        (if h : 0 < p then F ⟨p, h⟩ i else 1)
      rw [dite_eq_left hp.pos, dite_eq_left hp.pos]
      have hprime : primeLift b F e ⟨p, hp.pos⟩ =
          torusSection b (F ⟨p, hp.pos⟩) * (e ⟨p, hp⟩ : Torus s) := by
        funext j
        unfold primeLift RandomFibresSpec.primeLift
        rw [PNat.mk_coe, ShiftLimits.Phase.ofPrimeValues_apply_prime _ p hp, dite_eq_left hp]
      rw [hprime, map_mul, (canonicalTorusSection b).2,
        (show torusProjection b (e ⟨p, hp⟩ : Torus s) = 1 from (e ⟨p, hp⟩).property),
        mul_one])
  have h := congrArg (fun f : ShiftLimits.Phase => f (n : ℕ)) heq
  change (if hn : 0 < (n : ℕ) then torusProjection b (primeLift b F e ⟨n, hn⟩) i else 1) =
    (if hn : 0 < (n : ℕ) then F ⟨n, hn⟩ i else 1) at h
  rw [dite_eq_left n.pos, dite_eq_left n.pos] at h
  exact h

private def shiftedValuation (p n : ℕ) (h : ℤ) : ℕ :=
  ((n : ℤ) + h).toNat.factorization p

private def pairExponent (H : Finset ℤ) (v : ℤ → ExponentVector s) (p n k : ℕ) :
    ExponentVector s :=
  (∑ h ∈ H, shiftedValuation p n h • v h) -
    ∑ h ∈ H, shiftedValuation p k h • v h

private theorem exceptionalValuations (H : Finset ℤ) {j : ℤ} (hj : j ∈ H)
    {n k p : ℕ} (hk : ∀ h ∈ H, 0 < (k : ℤ) + h)
    (hL : ¬ p ∣ exceptionalProduct H j n) (hd : p ∣ ((k : ℤ) + j).toNat) :
    ∀ (v : ℤ → ExponentVector s), pairExponent H v p n k =
      -(shiftedValuation p k j • v j) := by
  classical
  intro v
  have hn' (h : ℤ) (hh : h ∈ H) : shiftedValuation p n h = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hL (dvd_mul_of_dvd_left
      (hd.trans (Finset.dvd_prod_of_mem (fun i => ((n : ℤ) + i).toNat) hh)) _)
  have hk' (h : ℤ) (hh : h ∈ H.erase j) (hd : p ∣ ((k : ℤ) + j).toNat) :
      shiftedValuation p k h = 0 := by
    have hhH := Finset.mem_of_mem_erase hh
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hhdiv
    have hjd : (p : ℤ) ∣ (k : ℤ) + j := by
      rw [← Int.toNat_of_nonneg (hk j hj).le]
      exact_mod_cast hd
    have hhd : (p : ℤ) ∣ (k : ℤ) + h := by
      rw [← Int.toNat_of_nonneg (hk h hhH).le]
      exact_mod_cast hhdiv
    have hdif : (p : ℤ) ∣ h - j := by
      convert Int.dvd_sub hhd hjd using 1
      ring
    exact hL (dvd_mul_of_dvd_right
      ((Int.natCast_dvd.mp hdif).trans
        (Finset.dvd_prod_of_mem (fun i => (i - j).natAbs) hh)) _)
  unfold pairExponent
  rw [Finset.sum_eq_zero (fun h hh => by rw [hn' h hh, zero_smul]), zero_sub,
    ← Finset.sum_erase_add _ _ hj,
    Finset.sum_eq_zero (fun h hh => by rw [hk' h hh hd, zero_smul]), zero_add]

private def contributingPoints (H : Finset ℤ) (j : ℤ) (N n : ℕ)
    (v : ℤ → ExponentVector s) (Λ : Submodule ℤ (ExponentVector s)) : Finset ℕ := by
  classical
  exact (exceptionalPoints H j N (fun _ => True)).filter
    (fun k => ∀ p : Nat.Primes, pairExponent H v p.val n k ∈ Λ)

private theorem contributingPairsBound (H : Finset ℤ) (v : ℤ → ExponentVector s)
    {j : ℤ} (hj : j ∈ H) (hv : v j ∉ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N n : ℕ, 1 ≤ n → n ≤ N → (∀ h ∈ H, 0 < (n : ℤ) + h) →
      (contributingPoints H j N n v Λ).card ≤
        C * (N : ℝ) ^ (1 / 2 + (1 / 8 : ℝ)) := by
  classical
  let x := Λ.mkQ (v j)
  let d := addOrderOf x
  have hx : x ≠ 0 := by simpa [x] using hv
  have hd1 : d ≠ 1 := fun hd => hx (AddMonoid.addOrderOf_eq_one_iff.mp hd)
  have hdiv {n k : ℕ} (hk : ∀ h ∈ H, 0 < (k : ℤ) + h)
      (hpair : ∀ p : Nat.Primes, pairExponent H v p.val n k ∈ Λ) :
      ∀ p : ℕ, p.Prime → ¬p ∣ exceptionalProduct H j n →
        d ∣ (((k : ℤ) + j).toNat).factorization p := by
    intro p hp hL
    by_cases h : p ∣ ((k : ℤ) + j).toNat
    · have hp' := hpair ⟨p, hp⟩
      rw [exceptionalValuations H hj hk hL h v, neg_mem_iff] at hp'
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      change shiftedValuation p k j • x = 0
      rw [← map_nsmul]
      simpa using hp'
    · rw [Nat.factorization_eq_zero_of_not_dvd h]
      exact dvd_zero _
  by_cases hd0 : d = 0
  · obtain ⟨C, hC, hbound⟩ := exceptionalPairsZeroBound H j hj (1 / 8) (by norm_num)
    refine ⟨C, hC, fun N n hn hN hpos => ?_⟩
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hbound N n hn hN hpos)
    intro k hk
    rw [contributingPoints, Finset.mem_filter] at hk
    simp only [exceptionalPoints, ExceptionalPairsSpec.exceptionalPoints, Finset.mem_filter,
      and_true] at hk ⊢
    exact ⟨hk.1.1, hk.1.2, fun p hp hL => by
      simpa [hd0] using hdiv hk.1.2 hk.2 p hp hL⟩
  · obtain ⟨C, hC, hbound⟩ :=
      exceptionalPairsBound H j hj d (by omega) (1 / 8) (by norm_num)
    refine ⟨C, hC, fun N n hn hN hpos => ?_⟩
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hbound N n hn hN hpos)
    intro k hk
    rw [contributingPoints, Finset.mem_filter] at hk
    simp only [exceptionalPoints, ExceptionalPairsSpec.exceptionalPoints, Finset.mem_filter,
      and_true] at hk ⊢
    exact ⟨hk.1.1, hk.1.2, hdiv hk.1.2 hk.2⟩

private def translatePrime (p : Nat.Primes) (a : torusKernel b) (e : PrimeTags b) :
    PrimeTags b :=
  fun q => (if q = p then a else 1) * e q

private theorem measurable_translatePrime (p : Nat.Primes) (a : torusKernel b) :
    Measurable (translatePrime b p a) :=
  Measurable.of_eval fun _ => measurable_const.mul (measurable_pi_apply _)

private theorem map_translatePrime (p : Nat.Primes) (a : torusKernel b) :
    (primeTagMeasure b).map (translatePrime b p a) = primeTagMeasure b := by
  unfold primeTagMeasure RandomFibresSpec.primeTagMeasure translatePrime
  rw [Measure.infinitePi_map_pi _
    (f := fun (q : Nat.Primes) (k : torusKernel b) => (if q = p then a else 1) * k)
    (fun _ => measurable_const.mul measurable_id)]
  congr 1
  funext q
  exact (measurePreserving_mul_left (torusKernelHaar b : Measure (torusKernel b))
    (if q = p then a else 1)).map_eq

private theorem primeLift_eq_prod (F : Positive → Torus m) (e : PrimeTags b) (n : Positive) :
    primeLift b F e n = ∏ q ∈ (n : ℕ).primeFactors,
      primeValue b F e q ^ (n : ℕ).factorization q := by
  funext i
  rw [Finset.prod_apply]
  unfold primeLift RandomFibresSpec.primeLift
  unfold ShiftSpec.ofPrimeValues ShiftLimits.Phase.ofPrimeValues
  change (n : ℕ).factorization.prod (fun q k =>
    (if hq : q.Prime then (torusSection b (F ⟨q, hq.pos⟩) * (e ⟨q, hq⟩ : Torus s)) i else 1) ^ k) = _
  apply Finset.prod_congr rfl
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  simp only [primeValue, dite_eq_left hqp, Pi.pow_apply]

private theorem measurable_primeLift (F : Positive → Torus m) (n : Positive) :
    Measurable (fun e : PrimeTags b => primeLift b F e n) := by
  simp_rw [primeLift_eq_prod]
  apply Finset.measurable_prod
  intro q hq
  simp only [primeValue, dite_eq_left (Nat.prime_of_mem_primeFactors hq)]
  exact (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply _))).pow_const _

private theorem primeValue_translatePrime (F : Positive → Torus m) (e : PrimeTags b)
    (p : Nat.Primes) (a : torusKernel b) (q : ℕ) :
    primeValue b F (translatePrime b p a e) q =
      (if q = p.val then (a : Torus s) else 1) * primeValue b F e q := by
  by_cases hq : q.Prime
  · simp only [primeValue, dite_eq_left hq, translatePrime, Subgroup.coe_mul]
    have he : ((⟨q, hq⟩ : Nat.Primes) = p) ↔ q = p.val :=
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    split
    · rename_i h
      split
      · exact mul_left_comm _ _ _
      · rename_i h'
        exact (h' (he.mp h)).elim
    · rename_i h
      split
      · rename_i h'
        exact (h (he.mpr h')).elim
      · simp
  · have hne : q ≠ p.val := fun h => hq (h ▸ p.property)
    simp [primeValue, hq, hne]

private theorem primeLift_translatePrime (F : Positive → Torus m) (e : PrimeTags b)
    (p : Nat.Primes) (a : torusKernel b) (n : Positive) :
    primeLift b F (translatePrime b p a e) n =
      (a : Torus s) ^ (n : ℕ).factorization p.val * primeLift b F e n := by
  simp_rw [primeLift_eq_prod, primeValue_translatePrime, mul_pow, Finset.prod_mul_distrib]
  congr 1
  classical
  calc
    _ = (if p.val = p.val then (a : Torus s) else 1) ^ (n : ℕ).factorization p.val := by
      refine Finset.prod_eq_single p.val (fun q _ hq => by simp [hq]) ?_
      intro hp
      have he : (n : ℕ).factorization p.val = 0 := Finsupp.notMem_support_iff.mp hp
      simp [he]
    _ = _ := by rw [ite_eq_left rfl]

private theorem extend_primeLift_translatePrime (F : Positive → Torus m) (e : PrimeTags b)
    (p : Nat.Primes) (a : torusKernel b) (h : ℤ) :
    extend (primeLift b F (translatePrime b p a e)) h =
      (a : Torus s) ^ h.toNat.factorization p.val * extend (primeLift b F e) h := by
  by_cases hh : 0 < h
  · simp only [ShiftSpec.extend, dite_eq_left hh]
    exact primeLift_translatePrime b F e p a (⟨h.toNat, by omega⟩ : Positive)
  · simp [ShiftSpec.extend, hh, Int.toNat_eq_zero.mpr (le_of_not_gt hh)]

private def circleMoment (F : Positive → Torus m) (H : Finset ℤ)
    (v : ℤ → ExponentVector s) (n : ℕ) (e : PrimeTags b) : Circle :=
  ∏ h ∈ H, torusCharacter (v h) (extend (primeLift b F e) ((n : ℤ) + h))

private theorem measurable_circleMoment (F : Positive → Torus m) (H : Finset ℤ)
    (v : ℤ → ExponentVector s) (n : ℕ) : Measurable (circleMoment b F H v n) := by
  unfold circleMoment
  apply Finset.measurable_prod
  intro h _
  have hc : Continuous (NoiseSpec.torusCharacter (v h)) :=
    continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _
  refine hc.measurable.comp ?_
  by_cases hh : 0 < (n : ℤ) + h
  · simpa only [ShiftSpec.extend, dite_eq_left hh] using measurable_primeLift b F _
  · simp only [ShiftSpec.extend, dite_eq_right hh, measurable_const]

private theorem coe_circleMoment (F : Positive → Torus m) (H : Finset ℤ)
    (v : ℤ → ExponentVector s) (n : ℕ) (e : PrimeTags b) :
    (circleMoment b F H v n e : ℂ) = LatticeLiftSpec.wordCharacter H v
      (ShiftLimits.ProcessSpec.shiftedRow (extend (primeLift b F e)) n) := by
  change Circle.coeHom (∏ h ∈ H, torusCharacter (v h)
    (extend (primeLift b F e) ((n : ℤ) + h))) = _
  rw [map_prod]
  simp only [LatticeLiftSpec.wordCharacter, ShiftLimits.ProcessSpec.shiftedRow, add_comm]
  rfl

private def characterHom (z : Torus s) : ExponentVector s →+ Additive Circle where
  toFun v := Additive.ofMul (torusCharacter v z)
  map_zero' := by
    change torusCharacter 0 z = 1
    simp [torusCharacter, NoiseSpec.torusCharacter]
  map_add' u v := by
    change torusCharacter (u + v) z = torusCharacter u z * torusCharacter v z
    simp [torusCharacter, NoiseSpec.torusCharacter, zpow_add, Finset.prod_mul_distrib]

open private character_mul continuous_wordCharacter from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeLift

private theorem circleMoment_translatePrime (F : Positive → Torus m) (H : Finset ℤ)
    (v : ℤ → ExponentVector s) (n : ℕ) (e : PrimeTags b) (p : Nat.Primes) (a : torusKernel b) :
    circleMoment b F H v n (translatePrime b p a e) =
      torusCharacter (∑ h ∈ H, shiftedValuation p.val n h • v h) (a : Torus s) *
        circleMoment b F H v n e := by
  unfold circleMoment
  simp_rw [extend_primeLift_translatePrime, character_mul, Finset.prod_mul_distrib]
  congr 1
  change _ = Additive.toMul (characterHom (a : Torus s) _)
  rw [map_sum, toMul_sum]
  apply Finset.prod_congr rfl
  intro h _
  change torusCharacter (v h) ((a : Torus s) ^ ((n : ℤ) + h).toNat.factorization p.val) =
    torusCharacter (shiftedValuation p.val n h • v h) (a : Torus s)
  simp [torusCharacter, NoiseSpec.torusCharacter, shiftedValuation, mul_comm,
    ← zpow_natCast, ← zpow_mul]

/-- Translation in a single prime coordinate annihilates a pair whose valuation
difference is outside the lattice at that prime. -/
private theorem integral_pair_zero (F : Positive → Torus m) (H : Finset ℤ)
    (v : ℤ → ExponentVector s) (n k : ℕ) (p : Nat.Primes)
    (hp : pairExponent H v p.val n k ∉ Λ) :
    (∫ e, ((circleMoment b F H v n e * (circleMoment b F H v k e)⁻¹ : Circle) : ℂ)
      ∂primeTagMeasure b) = 0 := by
  classical
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ torusKernel b, torusCharacter (pairExponent H v p.val n k) a ≠ 1 := by
    by_contra! h
    exact hp ((torusKernelAnnihilator b _).mp h)
  let K (e : PrimeTags b) : ℂ :=
    ((circleMoment b F H v n e * (circleMoment b F H v k e)⁻¹ : Circle) : ℂ)
  have hK : Measurable K := measurable_subtype_coe.comp
    ((measurable_circleMoment b F H v n).mul (measurable_circleMoment b F H v k).inv)
  let c := torusCharacter (pairExponent H v p.val n k) a
  have htrans (e) : K (translatePrime b p ⟨a, ha⟩ e) = (c : ℂ) * K e := by
    have hc : c = torusCharacter (∑ h ∈ H, shiftedValuation p.val n h • v h) a *
        (torusCharacter (∑ h ∈ H, shiftedValuation p.val k h • v h) a)⁻¹ :=
      congrArg Additive.toMul (map_sub (characterHom a) _ _)
    simp only [K, circleMoment_translatePrime, mul_inv_rev, hc, Circle.coe_mul]
    ac_rfl
  have hinv : (∫ e, K (translatePrime b p ⟨a, ha⟩ e) ∂primeTagMeasure b) =
      ∫ e, K e ∂primeTagMeasure b := by
    rw [← integral_map (measurable_translatePrime b p ⟨a, ha⟩).aemeasurable
      hK.aestronglyMeasurable, map_translatePrime]
  simp_rw [htrans, integral_const_mul] at hinv
  change (∫ e, K e ∂primeTagMeasure b) = 0
  by_contra hz
  exact hne (Subtype.ext (mul_right_cancel₀ hz (hinv.trans (one_mul _).symm)))

private def goodPrefix (H : Finset ℤ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => ∀ h ∈ H, 0 < (n : ℤ) + h

private theorem mem_goodPrefix {H : Finset ℤ} {N n : ℕ} :
    n ∈ goodPrefix H N ↔ 1 ≤ n ∧ n ≤ N ∧ ∀ h ∈ H, 0 < (n : ℤ) + h := by
  simp [goodPrefix, and_assoc]

private instance : IsProbabilityMeasure (primeTagMeasure b) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

/-- The two quotient-order cases give the same square-moment bound. The finitely
many starting points with a nonpositive shifted argument are omitted here. -/
private theorem weightedSecondMoment (F : Positive → Torus m) (H : Finset ℤ)
    (v : ℤ → ExponentVector s) (hv : ∃ h ∈ H, v h ∉ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (w : ℕ → ℂ), (∀ n, ‖w n‖ ≤ 1) → 0 < N →
      (∫ e, ‖(∑ n ∈ goodPrefix H N, (circleMoment b F H v n e : ℂ) * w n) / (N : ℂ)‖ ^ 2
        ∂primeTagMeasure b) ≤ C * (N : ℝ) ^ (-(3 / 8 : ℝ)) := by
  classical
  obtain ⟨j, hj, hvj⟩ := hv
  obtain ⟨C, hC, hbound⟩ := contributingPairsBound H v hj hvj
  refine ⟨C, hC, fun N w hw hN => ?_⟩
  let G := goodPrefix H N
  let X (n : ℕ) (e : PrimeTags b) : ℂ := (circleMoment b F H v n e : ℂ) * w n
  let A (n k : ℕ) : ℂ := ∫ e, X n e * (starRingEnd ℂ) (X k e) ∂primeTagMeasure b
  have hXm (n) : Measurable (X n) :=
    (measurable_subtype_coe.comp (measurable_circleMoment b F H v n)).mul_const _
  have hX (n e) : ‖X n e‖ ≤ 1 := by simpa [X, norm_mul] using hw n
  have hi (n k) : Integrable (fun e => X n e * (starRingEnd ℂ) (X k e)) (primeTagMeasure b) := by
    apply Integrable.of_bound ((hXm n).mul (Complex.continuous_conj.measurable.comp (hXm k))).aestronglyMeasurable 1
    exact Eventually.of_forall fun e => by
      change ‖X n e * (starRingEnd ℂ) (X k e)‖ ≤ 1
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul_of_nonneg_left (hX k e) (norm_nonneg _)).trans (by simpa using hX n e)
  have hA (n k) : ‖A n k‖ ≤ 1 := by
    simpa [A] using norm_integral_le_of_norm_le_const (μ := primeTagMeasure b)
      (Eventually.of_forall fun e => show ‖X n e * (starRingEnd ℂ) (X k e)‖ ≤ 1 by
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_mul_of_nonneg_left (hX k e) (norm_nonneg _)).trans (by simpa using hX n e))
  have hz (n k : ℕ) (h : ∃ p : Nat.Primes, pairExponent H v p.val n k ∉ Λ) : A n k = 0 := by
    obtain ⟨p, hp⟩ := h
    have he (e) : X n e * (starRingEnd ℂ) (X k e) =
        (w n * (starRingEnd ℂ) (w k)) *
          ((circleMoment b F H v n e * (circleMoment b F H v k e)⁻¹ : Circle) : ℂ) := by
      simp only [X, map_mul, Circle.coe_mul, Circle.coe_inv_eq_conj]
      ac_rfl
    simp_rw [A, he, integral_const_mul, integral_pair_zero b F H v n k p hp, mul_zero]
  have heq : Complex.ofReal (∫ e, ‖∑ n ∈ G, X n e‖ ^ 2 ∂primeTagMeasure b) =
      ∑ n ∈ G, ∑ k ∈ G, A n k := by
    rw [← integral_complex_ofReal]
    have hprod (e : PrimeTags b) : Complex.ofReal (‖∑ n ∈ G, X n e‖ ^ 2) =
        ∑ n ∈ G, ∑ k ∈ G, X n e * (starRingEnd ℂ) (X k e) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum]
    simp_rw [hprod]
    rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ fun k _ => hi n k)]
    exact Finset.sum_congr rfl fun n _ => integral_finsetSum _ (fun k _ => hi n k)
  have hsum (n : ℕ) (hn : n ∈ G) : ‖∑ k ∈ G, A n k‖ ≤ C * (N : ℝ) ^ (1 / 2 + (1/8 : ℝ)) := by
    have hfilter : ∑ k ∈ G, A n k = ∑ k ∈ contributingPoints H j N n v Λ, A n k := by
      unfold contributingPoints
      rw [show exceptionalPoints H j N (fun _ => True) = G by
        ext k; simp [exceptionalPoints, ExceptionalPairsSpec.exceptionalPoints, G, goodPrefix]]
      symm
      apply Finset.sum_filter_of_ne
      intro k hk hAk
      by_contra! hh
      exact hAk (hz n k hh)
    rw [hfilter]
    refine (norm_sum_le_of_le _ (fun k _ => hA n k)).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨hn1, hnN, hnpos⟩ := mem_goodPrefix.mp hn
    exact hbound N n hn1 hnN hnpos
  have hcard : (G.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show G.card ≤ N by
      simpa [G, goodPrefix] using Finset.card_le_card (Finset.filter_subset _ (Finset.Icc 1 N)))
  have hInt : (∫ e, ‖∑ n ∈ G, X n e‖ ^ 2 ∂primeTagMeasure b) ≤
      (N : ℝ) * (C * (N : ℝ) ^ (1 / 2 + (1/8 : ℝ))) := by
    calc
      _ ≤ ‖Complex.ofReal (∫ e, ‖∑ n ∈ G, X n e‖ ^ 2 ∂primeTagMeasure b)‖ := by
        rw [Complex.norm_real]; exact le_abs_self _
      _ ≤ _ := by
        rw [heq]
        refine (norm_sum_le_of_le _ hsum).trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  change (∫ e, ‖(∑ n ∈ G, X n e) / (N : ℂ)‖ ^ 2 ∂primeTagMeasure b) ≤ _
  simp_rw [norm_div, Complex.norm_natCast, div_pow, integral_div]
  refine (div_le_div_of_nonneg_right hInt (by positivity)).trans_eq ?_
  have hpow : (N : ℝ) * (N : ℝ) ^ (1 / 2 + (1/8 : ℝ)) / (N : ℝ)^2 =
      (N : ℝ) ^ (-(3/8 : ℝ)) := by
    conv_lhs => enter [1, 1]; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN', ← Real.rpow_natCast, ← Real.rpow_sub hN']
    congr 1
    norm_num
  rw [mul_left_comm, mul_div_assoc, hpow]

private theorem prefix_interpolation (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1)
    (h : Tendsto (fun j : ℕ => (∑ n ∈ Finset.Icc 1 (j ^ 4), u n) / (j : ℂ)^4)
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, u n) / (N : ℂ)) atTop (𝓝 0) := by
  let S (N : ℕ) := ∑ n ∈ Finset.Icc 1 N, u n
  let k := Nat.nthRoot 4
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop (j ^ 4)] with N hN
    exact (Nat.le_nthRoot_iff (by decide)).mpr hN
  have hkR : Tendsto (fun N => (k N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have h0 : Tendsto (fun N => ‖S (k N ^ 4) / (k N : ℂ)^4‖) atTop (𝓝 0) := by
    simpa using (h.comp hk).norm
  have hgap : Tendsto (fun N => (15 : ℝ) / (k N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hkR.inv_tendsto_atTop.const_mul (15 : ℝ)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using h0.add hgap)
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with N hk1
  let j := k N
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hk1
  have hlo : j ^ 4 ≤ N := Nat.pow_nthRoot_le (.inl (by decide))
  have hhi : N < (j + 1) ^ 4 := Nat.lt_pow_nthRoot_add_one (by decide) N
  have hj : 0 < (j : ℝ) := by linarith
  have hloR : (j : ℝ)^4 ≤ N := by exact_mod_cast hlo
  have hhiR : (N : ℝ) < ((j : ℝ) + 1)^4 := by exact_mod_cast hhi
  have hN : 0 < (N : ℝ) := (by positivity : 0 < (j : ℝ)^4).trans_le hloR
  have hsub : Finset.Icc 1 (j ^ 4) ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans hlo⟩
  have htail : ‖S N - S (j ^ 4)‖ ≤ (N : ℝ) - (j : ℝ)^4 := by
    rw [show S N - S (j ^ 4) = ∑ n ∈ Finset.Icc 1 N \ Finset.Icc 1 (j ^ 4), u n by
      dsimp [S]; rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]]
    refine (norm_sum_le_of_le _ (fun n _ => hu n)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset hsub]
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    norm_cast
  have hgap' : ((N : ℝ) - (j : ℝ)^4) / N ≤ (15 : ℝ) / j := by
    rw [div_le_div_iff₀ hN hj]
    have hj2 : (j : ℝ) ≤ (j : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hj1) hj.le]
    have hj3 : (j : ℝ)^2 ≤ (j : ℝ)^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hj1) (sq_nonneg (j : ℝ))]
    have ht : (N : ℝ) - (j : ℝ)^4 ≤ 15 * (j : ℝ)^3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ht hj.le]
  have htri := norm_add_le (S (j ^ 4)) (S N - S (j ^ 4))
  rw [add_sub_cancel] at htri
  change ‖S N / (N : ℂ)‖ ≤ ‖S (j ^ 4)‖ / (j : ℝ)^4 + (15 : ℝ) / j
  simp only [norm_div, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right htri hN.le).trans ?_
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hloR)
    ((div_le_div_of_nonneg_right htail hN.le).trans hgap')

private theorem weightedCancellation (F : Positive → Torus m) (H : Finset ℤ)
    (v : ℤ → ExponentVector s) (hv : ∃ h ∈ H, v h ∉ Λ)
    (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ∀ᵐ e ∂primeTagMeasure b, Tendsto (weightedAverage (primeLift b F e) H v w) atTop (𝓝 0) := by
  classical
  let X (e : PrimeTags b) (n : ℕ) : ℂ := (circleMoment b F H v n e : ℂ) * w n
  have hX (e n) : ‖X e n‖ ≤ 1 := by simpa [X, norm_mul] using hw n
  let A (j : ℕ) (e : PrimeTags b) :=
    (∑ n ∈ goodPrefix H (j ^ 4), X e n) / ((j ^ 4 : ℕ) : ℂ)
  have hAm (j) : Measurable (A j) := by
    apply Measurable.div_const
    exact Finset.measurable_sum _ fun n _ =>
      (measurable_subtype_coe.comp (measurable_circleMoment b F H v n)).mul_const _
  have hAi (j) : Integrable (fun e => ‖A j e‖ ^ 2) (primeTagMeasure b) := by
    apply Integrable.of_bound ((hAm j).norm.pow_const _).aestronglyMeasurable
      (((goodPrefix H (j ^ 4)).card / ((j ^ 4 : ℕ) : ℝ)) ^ 2)
    filter_upwards with e
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have he := norm_sum_le_of_le (goodPrefix H (j ^ 4)) (fun n _ => hX e n)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at he
    rw [show ‖A j e‖ = ‖∑ n ∈ goodPrefix H (j ^ 4), X e n‖ / ((j ^ 4 : ℕ) : ℝ) by
      simp [A]]
    gcongr
  obtain ⟨C, hC, hbound⟩ := weightedSecondMoment b F H v hv
  have hB (j : ℕ) : (∫ e, ‖A j e‖ ^ 2 ∂primeTagMeasure b) ≤ C * (j : ℝ) ^ (-(3/2 : ℝ)) := by
    rcases j.eq_zero_or_pos with rfl | hj
    · simp [A]
    · have h := hbound (j ^ 4) w hw (pow_pos hj _)
      convert h using 1
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
      congr 1
      norm_num
  let U (j : ℕ) (e : PrimeTags b) := ENNReal.ofReal (‖A j e‖ ^ 2)
  have hu (j) : AEMeasurable (U j) (primeTagMeasure b) :=
    (((hAm j).norm.pow_const _).ennreal_ofReal).aemeasurable
  have hfinite : (∫⁻ e, ∑' j, U j e ∂primeTagMeasure b) < ∞ := by
    rw [lintegral_tsum hu]
    refine (ENNReal.tsum_le_tsum fun j => ?_).trans_lt
      (((Real.summable_nat_rpow.mpr (by norm_num : -(3/2 : ℝ) < -1)).mul_left C).tsum_ofReal_lt_top)
    rw [← ofReal_integral_eq_lintegral_ofReal (hAi j) (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hB j)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hu) hfinite.ne] with e he
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top he.ne
  have hA0 : Tendsto (fun j => A j e) atTop (𝓝 0) := by
    have hsq : Tendsto (fun j => ‖A j e‖ ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, U, ENNReal.toReal_zero, ENNReal.toReal_ofReal (sq_nonneg _)] using
        (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp h0
    rw [tendsto_zero_iff_norm_tendsto_zero]
    convert (Real.continuous_sqrt.tendsto 0).comp hsq using 1
    · ext j; simp
    · simp
  let Y (n : ℕ) := if ∀ h ∈ H, 0 < (n : ℤ) + h then X e n else 0
  have hY (n) : ‖Y n‖ ≤ 1 := by
    unfold Y
    split
    · exact hX e n
    · simp
  have hsum (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, Y n = ∑ n ∈ goodPrefix H N, X e n := by
    rw [goodPrefix, Finset.sum_filter]
  have hY0 := prefix_interpolation Y hY (by simpa only [A, hsum, Nat.cast_pow] using hA0)
  rw [tendsto_zero_iff_norm_tendsto_zero] at hY0 ⊢
  let B := H.sup Int.natAbs
  have hB' : Tendsto (fun N : ℕ => (B : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul (B : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using hY0.add hB')
  filter_upwards with N
  have htail : ‖∑ n ∈ Finset.Icc 1 N, (X e n - Y n)‖ ≤ B := by
    rw [← Finset.sum_filter_of_ne (p := fun n => n ≤ B)]
    · refine (norm_sum_le_of_le _ (n := fun _ => (1 : ℝ)) (fun n _ => ?_)).trans ?_
      · unfold Y
        split
        · rw [sub_self, norm_zero]; norm_num
        · rw [sub_zero]; exact hX e n
      · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (show ((Finset.Icc 1 N).filter (fun n => n ≤ B)).card ≤ B by
          refine (Finset.card_le_card (t := Finset.Icc 1 B) ?_).trans (by simp)
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          exact ⟨hn.1.1, hn.2⟩)
    · intro n _ hn
      by_contra! hnB
      apply hn
      have hn' (h : ℤ) (hh : h ∈ H) : Int.natAbs h ≤ B := Finset.le_sup (f := Int.natAbs) hh
      have Hpos (h : ℤ) (hh : h ∈ H) : 0 < (n : ℤ) + h := by have := hn' h hh; omega
      unfold Y
      rw [ite_eq_left Hpos, sub_self]
  have htri := norm_add_le (∑ n ∈ Finset.Icc 1 N, Y n)
    (∑ n ∈ Finset.Icc 1 N, (X e n - Y n))
  rw [Finset.sum_sub_distrib, add_sub_cancel] at htri
  simp only [RandomFibresSpec.weightedAverage, ← coe_circleMoment, norm_div, Complex.norm_natCast]
  change ‖∑ n ∈ Finset.Icc 1 N, X e n‖ / (N : ℝ) ≤ _
  refine (div_le_div_of_nonneg_right htri (by positivity)).trans ?_
  rw [add_div]
  rw [Finset.sum_sub_distrib] at htail
  exact add_le_add_right (div_le_div_of_nonneg_right htail (Nat.cast_nonneg N)) _

private def residueWeight (q : Positive) (a : ZMod q.val) (n : ℕ) : ℂ :=
  if (n : ZMod q.val) = a then 1 else 0

open private clip from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

/-- A rescaled position cut is a prefix with cutoff given by a floor. -/
private theorem tendsto_residuePositionWeight (f : Positive → Torus s) (H : Finset ℤ)
    (v : ℤ → ExponentVector s) (q : Positive) (a : ZMod q.val) (t : ℚ)
    (h : Tendsto (weightedAverage f H v (residueWeight q a)) atTop (𝓝 0)) :
    Tendsto (fun N => weightedAverage f H v (residuePositionWeight q a t N) N) atTop (𝓝 0) := by
  classical
  let T (N : ℕ) := ⌊(N : ℝ) * clip (t : ℝ)⌋₊
  have hT0 : 0 ≤ clip (t : ℝ) := le_max_left _ _
  have hT1 : clip (t : ℝ) ≤ 1 := max_le (by norm_num) (min_le_right _ _)
  have hTle (N : ℕ) : T N ≤ N := by
    exact_mod_cast (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) hT0)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg N) hT1)
  have hsum (N : ℕ) (hN : 0 < N) :
      weightedAverage f H v (residuePositionWeight q a t N) N =
        weightedAverage f H v (residueWeight q a) (T N) * ((T N : ℂ) / (N : ℂ)) := by
    have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
    have hcondition {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) :
        (n : ℝ) / (N : ℝ) ≤ (t : ℝ) ↔ n ≤ T N := by
      have h1 : (n : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN').mpr (by exact_mod_cast hnN)
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [show n ≤ T N ↔ (n : ℝ) / (N : ℝ) ≤ clip (t : ℝ) by
        dsimp only [T]
        rw [Nat.le_floor_iff (mul_nonneg hN'.le hT0), div_le_iff₀ hN', mul_comm]]
      constructor
      · exact fun ht => (le_min ht h1).trans (le_max_right _ _)
      · intro ht
        have hc := (div_pos hn0 hN').trans_le ht
        have hc' : 0 < min (t : ℝ) 1 := by simpa only [clip, lt_max_iff, lt_irrefl, false_or] using hc
        exact ht.trans ((max_eq_right hc'.le).le.trans (min_le_left _ _))
    unfold RandomFibresSpec.weightedAverage
    have heq : (∑ n ∈ Finset.Icc 1 N, wordCharacter H v
        (ShiftLimits.ProcessSpec.shiftedRow (extend f) n) * residuePositionWeight q a t N n) =
        ∑ n ∈ Finset.Icc 1 (T N), wordCharacter H v
          (ShiftLimits.ProcessSpec.shiftedRow (extend f) n) * residueWeight q a n := by
      have hfilter : Finset.Icc 1 (T N) = (Finset.Icc 1 N).filter (fun n => n ≤ T N) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_filter]
        exact ⟨fun h => ⟨⟨h.1, h.2.trans (hTle N)⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      rw [hfilter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hn, hnN⟩ := Finset.mem_Icc.mp hn
      unfold RandomFibresSpec.residuePositionWeight residueWeight
      simp only [hcondition hn hnN]
      split_ifs <;> simp_all
    rw [heq]
    by_cases ht : T N = 0
    · simp [ht]
    · field_simp
  by_cases ht : 0 < clip (t : ℝ)
  · have hT : Tendsto T atTop atTop := by
      apply tendsto_nat_floor_atTop.comp
      simpa [mul_comm] using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ht
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using (h.comp hT).norm)
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [hsum N hN, norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    simpa [norm_div, div_le_one (show 0 < (N : ℝ) by exact_mod_cast hN)] using
      (show (T N : ℝ) ≤ N by exact_mod_cast hTle N)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hc : clip (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) hT0
    simp [hsum N hN, T, hc]

theorem primeLiftCancellation : RandomFibresSpec.primeLiftCancellationStatement := by
  intro s m Λ b F weights hcount hw
  let residues : Set (ℕ → ℂ) :=
    Set.range fun x : (q : Positive) × ZMod q.val => residueWeight x.1 x.2
  have hr : residues.Countable := Set.countable_range _
  have hall : ∀ᵐ e ∂primeTagMeasure b, ∀ (H : Finset ℤ) (v : ℤ →₀ ExponentVector s),
      (∃ h ∈ H, v h ∉ Λ) → ∀ w ∈ weights ∪ residues,
        Tendsto (weightedAverage (primeLift b F e) H v w) atTop (𝓝 0) := by
    refine ae_all_iff.mpr fun H => ae_all_iff.mpr fun v => ?_
    by_cases hv : ∃ h ∈ H, v h ∉ Λ
    · simp only [hv, true_implies]
      refine (ae_ball_iff (hcount.union hr)).mpr fun w hw' => weightedCancellation b F H v hv w ?_
      rcases hw' with hw' | ⟨⟨q, a⟩, rfl⟩
      · exact hw w hw'
      · intro n
        change ‖residueWeight q a n‖ ≤ 1
        unfold residueWeight
        split <;> simp
    · simp [hv]
  filter_upwards [hall] with e he
  intro H v hv
  let v' : ℤ →₀ ExponentVector s := Finsupp.onFinset H (fun j => if j ∈ H then v j else 0)
    (fun j hj => by by_contra h; exact hj (ite_eq_right h))
  have eqv (j : ℤ) (hj : j ∈ H) : v' j = v j := by simp [v', Finsupp.onFinset_apply, hj]
  have hv' : ∃ j ∈ H, v' j ∉ Λ := by
    obtain ⟨j, hj, hvj⟩ := hv
    exact ⟨j, hj, by rwa [eqv j hj]⟩
  have heq (w : ℕ → ℂ) : weightedAverage (primeLift b F e) H v w =
      weightedAverage (primeLift b F e) H v' w := by
    funext N
    unfold RandomFibresSpec.weightedAverage
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    unfold LatticeLiftSpec.wordCharacter
    apply Finset.prod_congr rfl
    intro j hj
    rw [eqv j hj]
  exact ⟨fun w hw' => by rw [heq]; exact he H v' hv' w (Or.inl hw'),
    fun q a t => tendsto_residuePositionWeight _ H v q a t
      (by rw [heq]; exact he H v' hv' _ (Or.inr ⟨⟨q, a⟩, rfl⟩))⟩

open Set
open scoped NNReal

private theorem finiteMeasure_continuitySet {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E] [Nonempty E]
    {l : Filter ℕ} {μ : FiniteMeasure E} {μs : ℕ → FiniteMeasure E} (h : Tendsto μs l (𝓝 μ))
    {U : Set E} (hU : (μ : Measure E) (frontier U) = 0) :
    Tendsto (fun j => μs j U) l (𝓝 (μ U)) := by
  by_cases h0 : μ = 0
  · subst μ
    have hm : Tendsto (fun j => (μs j).mass) l (𝓝 0) := by simpa using h.mass
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    · intro j; exact zero_le
    · intro j; exact FiniteMeasure.apply_le_mass _ _
  · have hnormal : (μ.normalize : Measure E) (frontier U) = 0 := by
      have he : μ (frontier U) = 0 := by
        change ((μ : Measure E) (frontier U)).toNNReal = 0
        rw [hU, ENNReal.toNNReal_zero]
      simp [μ.normalize_eq_of_nonzero h0, he, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using h.mass.mul
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
        (FiniteMeasure.tendsto_normalize_of_tendsto h h0) (by
          rw [← ENNReal.coe_eq_zero, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
          exact hnormal))

private theorem tendsto_nonnegative_setIntegral {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E] [Nonempty E]
    {l : Filter ℕ} {μ : ProbabilityMeasure E} {μs : ℕ → ProbabilityMeasure E} (h : Tendsto μs l (𝓝 μ))
    {U : Set E} (hU : MeasurableSet U) (hbd : (μ : Measure E) (frontier U) = 0)
    (g : BoundedContinuousFunction E ℝ≥0) :
    Tendsto (fun j => ∫ x in U, (g x : ℝ) ∂(μs j : Measure E)) l
      (𝓝 (∫ x in U, (g x : ℝ) ∂(μ : Measure E))) := by
  let tilt (ν : ProbabilityMeasure E) : FiniteMeasure E :=
    ⟨(ν : Measure E).withDensity (fun x => (g x : ℝ≥0∞)),
      isFiniteMeasure_withDensity (g.lintegral_lt_top_of_nnreal _).ne⟩
  have ht : Tendsto (fun j => tilt (μs j)) l (𝓝 (tilt μ)) := by
    apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
    intro f
    simp only [tilt, FiniteMeasure.toMeasure_mk, lintegral_withDensity_eq_lintegral_mul _
      g.continuous.measurable.coe_nnreal_ennreal f.continuous.measurable.coe_nnreal_ennreal]
    simpa only [BoundedContinuousFunction.mul_apply, ENNReal.coe_mul, Pi.mul_apply] using
      ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp h (g * f)
  have hb : (tilt μ : Measure E) (frontier U) = 0 :=
    withDensity_absolutelyContinuous _ _ hbd
  have eqint (ν : ProbabilityMeasure E) :
      ∫ x in U, (g x : ℝ) ∂(ν : Measure E) = (tilt ν U : ℝ) := by
    let gR := BoundedContinuousFunction.comp _ NNReal.isometry_coe.lipschitzWith g
    have hi : Integrable (fun x => (g x : ℝ)) ((ν : Measure E).restrict U) :=
      gR.integrable _
    have hn : 0 ≤ᵐ[((ν : Measure E).restrict U)] (fun x => (g x : ℝ)) :=
      Eventually.of_forall fun _ => NNReal.zero_le_coe
    have he := ofReal_integral_eq_lintegral_ofReal hi hn
    change _ = (((ν : Measure E).withDensity (fun x => (g x : ℝ≥0∞))) U).toReal
    rw [withDensity_apply _ hU, ← show ENNReal.ofReal (∫ x in U, (g x : ℝ) ∂(ν : Measure E)) =
      ∫⁻ x in U, (g x : ℝ≥0∞) ∂(ν : Measure E) by simpa using he]
    exact (ENNReal.toReal_ofReal (integral_nonneg fun _ => NNReal.zero_le_coe)).symm
  simpa only [eqint, Function.comp_def] using (NNReal.continuous_coe.tendsto _).comp (finiteMeasure_continuitySet ht hb)

private theorem tendsto_real_setIntegral {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E] [Nonempty E]
    {l : Filter ℕ} {μ : ProbabilityMeasure E} {μs : ℕ → ProbabilityMeasure E} (h : Tendsto μs l (𝓝 μ))
    {U : Set E} (hU : MeasurableSet U) (hbd : (μ : Measure E) (frontier U) = 0)
    (g : BoundedContinuousFunction E ℝ) :
    Tendsto (fun j => ∫ x in U, g x ∂(μs j : Measure E)) l
      (𝓝 (∫ x in U, g x ∂(μ : Measure E))) := by
  have eqint (ν : ProbabilityMeasure E) : ∫ x in U, g x ∂(ν : Measure E) =
      (∫ x in U, (g.nnrealPart x : ℝ) ∂(ν : Measure E)) -
      ∫ x in U, ((-g).nnrealPart x : ℝ) ∂(ν : Measure E) := by
    have hi (f : BoundedContinuousFunction E ℝ≥0) : Integrable (fun x => (f x : ℝ)) ((ν : Measure E).restrict U) :=
      (BoundedContinuousFunction.comp _ NNReal.isometry_coe.lipschitzWith f).integrable _
    rw [← integral_sub (hi _) (hi _)]
    congr 1
    exact g.self_eq_nnrealPart_sub_nnrealPart_neg
  simp_rw [eqint]
  exact (tendsto_nonnegative_setIntegral h hU hbd _).sub (tendsto_nonnegative_setIntegral h hU hbd _)

private theorem tendsto_complex_setIntegral {E : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E] [Nonempty E]
    {l : Filter ℕ} {μ : ProbabilityMeasure E} {μs : ℕ → ProbabilityMeasure E} (h : Tendsto μs l (𝓝 μ))
    {U : Set E} (hU : MeasurableSet U) (hbd : (μ : Measure E) (frontier U) = 0)
    (g : E → ℂ) (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    Tendsto (fun j => ∫ x in U, g x ∂(μs j : Measure E)) l
      (𝓝 (∫ x in U, g x ∂(μ : Measure E))) := by
  let re := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (g x).re)
    (Complex.continuous_re.comp hg) 1 (fun x => (Complex.abs_re_le_norm _).trans (hb x))
  let im := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (g x).im)
    (Complex.continuous_im.comp hg) 1 (fun x => (Complex.abs_im_le_norm _).trans (hb x))
  have eqint (ν : ProbabilityMeasure E) : (∫ x in U, g x ∂(ν : Measure E)) =
      Complex.ofReal (∫ x in U, re x ∂(ν : Measure E)) +
        Complex.ofReal (∫ x in U, im x ∂(ν : Measure E)) * Complex.I := by
    have hi : Integrable g ((ν : Measure E).restrict U) :=
      Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall hb)
    rw [show (fun x => re x) = fun x => (g x).re by rfl,
      show (fun x => im x) = fun x => (g x).im by rfl]
    have hr : (∫ x in U, (g x).re ∂(ν : Measure E)) =
        (∫ x in U, g x ∂(ν : Measure E)).re := integral_re hi
    have hm : (∫ x in U, (g x).im ∂(ν : Measure E)) =
        (∫ x in U, g x ∂(ν : Measure E)).im := integral_im hi
    rw [hr, hm]
    exact (Complex.re_add_im _).symm
  simp_rw [eqint]
  exact ((Complex.continuous_ofReal.tendsto _).comp (tendsto_real_setIntegral h hU hbd re)).add
    (((Complex.continuous_ofReal.tendsto _).comp (tendsto_real_setIntegral h hU hbd im)).mul_const _)

open ResidueSpec (ProfiniteInt residue)
open OrdinaryV89.ProfiniteInt (continuous_residue residue_compatible)
open private fiber_subset_of_mem_nhds from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
open private fiber fiber_open from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private def factorialModulus (k : ℕ) : Positive := ⟨k.factorial, Nat.factorial_pos _⟩

private instance (n : ℕ) : NeZero n.factorial := ⟨(Nat.factorial_pos n).ne'⟩

private def residueCylinders : Set (Set ProfiniteInt) :=
  {U | ∃ (k : ℕ) (a : ZMod (factorialModulus k).val), U = fiber (factorialModulus k).val a}

private theorem fiber_subset_of_dvd {q r : ℕ} [NeZero q] [NeZero r] (hqr : q ∣ r)
    (z : ProfiniteInt) : fiber r (residue r z) ⊆ fiber q (residue q z) := by
  intro x hx
  change residue r x = residue r z at hx
  change residue q x = residue q z
  rw [← residue_compatible _ _ hqr x, hx, residue_compatible]

private theorem residueCylinders_basis : TopologicalSpace.IsTopologicalBasis residueCylinders := by
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨k, a, rfl⟩
    exact fiber_open (factorialModulus k).val a
  · intro z U hz hU
    obtain ⟨q, hq⟩ := fiber_subset_of_mem_nhds (hU.mem_nhds hz)
    letI : NeZero q.val := ⟨q.property⟩
    let k := q.val
    refine ⟨_, ⟨k, residue (factorialModulus k).val z, rfl⟩, rfl, ?_⟩
    exact (fiber_subset_of_dvd (Nat.dvd_factorial q.property.bot_lt le_rfl) z).trans hq

private theorem residueCylinders_pi : IsPiSystem residueCylinders := by
  rintro _ ⟨k, a, rfl⟩ _ ⟨l, c, rfl⟩ ⟨z, hz⟩
  have hz1 : residue (factorialModulus k).val z = a := hz.1
  have hz2 : residue (factorialModulus l).val z = c := hz.2
  by_cases hkl : k ≤ l
  · refine ⟨l, c, inter_eq_right.mpr ?_⟩
    rw [← hz1, ← hz2]
    exact fiber_subset_of_dvd (Nat.factorial_dvd_factorial hkl) z
  · refine ⟨k, a, inter_eq_left.mpr ?_⟩
    rw [← hz1, ← hz2]
    exact fiber_subset_of_dvd (Nat.factorial_dvd_factorial (by omega)) z

private theorem residueCylinders_univ : univ ∈ residueCylinders := by
  refine ⟨0, 0, ?_⟩
  ext z
  change z ∈ univ ↔ residue (factorialModulus 0).val z = 0
  have h : Subsingleton (ZMod (factorialModulus 0).val) :=
    inferInstanceAs (Subsingleton (ZMod 1))
  simp [Subsingleton.elim (residue (factorialModulus 0).val z) 0]

private def positionCuts : Set (Set ℝ) := ⋃ t : ℚ, {Iic (t : ℝ)}

private def markEvents : Set (Set (ProfiniteInt × ℝ)) :=
  insert univ (image2 (· ×ˢ ·) residueCylinders positionCuts)

private theorem markEvents_pi : IsPiSystem markEvents := by
  exact (residueCylinders_pi.prod Real.isPiSystem_Iic_rat).insert_univ

private theorem markEvents_generates :
    (inferInstance : MeasurableSpace (ProfiniteInt × ℝ)) = MeasurableSpace.generateFrom markEvents := by
  have hr : (inferInstance : MeasurableSpace ProfiniteInt) =
      MeasurableSpace.generateFrom residueCylinders :=
    BorelSpace.measurable_eq.trans residueCylinders_basis.borel_eq_generateFrom
  have ht : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom positionCuts :=
    BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat
  have hsp : IsCountablySpanning positionCuts := by
    refine ⟨fun j => Iic (j : ℝ), fun j => ?_, ?_⟩
    · exact mem_iUnion.mpr ⟨(j : ℚ), by simp⟩
    · ext x
      simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      obtain ⟨j, hj⟩ := exists_nat_ge x
      exact ⟨j, hj⟩
  have hs : IsCountablySpanning residueCylinders := ⟨fun _ => univ, fun _ => residueCylinders_univ, by rw [iUnion_const]⟩
  rw [show (inferInstance : MeasurableSpace (ProfiniteInt × ℝ)) =
    @Prod.instMeasurableSpace _ _ (inferInstance : MeasurableSpace ProfiniteInt)
      (inferInstance : MeasurableSpace ℝ) by rfl, hr, ht,
    generateFrom_prod_eq hs hsp]
  exact le_antisymm (MeasurableSpace.generateFrom_mono (subset_insert _ _))
    (MeasurableSpace.generateFrom_le fun U hU => by
      rcases hU with rfl | hU
      · exact MeasurableSet.univ
      · exact MeasurableSpace.measurableSet_generateFrom hU)

private abbrev Marks := ProfiniteInt × ℝ
private abbrev WordMarked (s : ℕ) := Path (Torus s) × Marks

private def wordFirst {s : ℕ} (p : ProfiniteInt × ℝ × Path (Torus s)) : WordMarked s :=
  (p.2.2, p.1, p.2.1)

private def wordLast {s : ℕ} (p : WordMarked s) : ProfiniteInt × ℝ × Path (Torus s) :=
  (p.2.1, p.2.2, p.1)

private theorem continuous_wordFirst {s : ℕ} : Continuous (wordFirst (s := s)) :=
  continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst)

private theorem continuous_wordLast {s : ℕ} : Continuous (wordLast (s := s)) :=
  continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_fst)

private theorem map_map_prob {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) : (μ.map f).map g = μ.map (g ∘ f) := by
  apply Subtype.ext
  exact Measure.map_map hg hf

private def markSample {s : ℕ} (f : Positive → Torus s) (N : Positive) (n : ℕ) : WordMarked s :=
  (ShiftLimits.ProcessSpec.shiftedRow (extend f) n, (n : ProfiniteInt), (n : ℝ) / (N : ℕ))

private def markEmpirical {s : ℕ} (f : Positive → Torus s) (N : Positive) :
    ProbabilityMeasure (WordMarked s) :=
  (ShiftSpec.uniformPrefix N).map (markSample f N)

private theorem markEmpirical_last {s : ℕ} (f : Positive → Torus s) (N : Positive) :
    (markEmpirical f N).map wordLast = ShiftSpec.markedEmpiricalLaw (extend f) N :=
  map_map_prob _ (measurable_of_countable _) continuous_wordLast.measurable

private theorem markEmpirical_project (F : Positive → Torus m) (f : Positive → Torus s)
    (hf : ∀ n, torusProjection b (f n) = F n) (N : Positive) :
    (markEmpirical f N).map (fun p => (projectWord b p.1, p.2)) = markEmpirical F N := by
  unfold markEmpirical
  have hm : Measurable (fun p : WordMarked s => (projectWord b p.1, p.2)) :=
    ((LatticeLiftSpec.measurable_projectWord b).comp measurable_fst).prodMk measurable_snd
  rw [map_map_prob _ (measurable_of_countable _) hm]
  apply congrArg (ProbabilityMeasure.map (ShiftSpec.uniformPrefix N))
  funext n
  change (projectWord b (markSample f N n).1, (markSample f N n).2) =
    ((markSample F N n).1, (markSample F N n).2)
  refine Prod.ext ?_ ?_
  swap
  · rfl
  change projectWord b (ShiftLimits.ProcessSpec.shiftedRow (extend f) n) =
    ShiftLimits.ProcessSpec.shiftedRow (extend F) n
  funext h
  change torusProjection b (ShiftSpec.extend f ((n : ℤ) + h)) =
    ShiftSpec.extend F ((n : ℤ) + h)
  by_cases hh : 0 < (n : ℤ) + h
  · simp only [ShiftSpec.extend, dite_eq_left hh]
    exact hf (⟨((n : ℤ) + h).toNat, by omega⟩ : Positive)
  · simp only [ShiftSpec.extend, dite_eq_right hh, map_one]

private theorem markEmpirical_marks (f : Positive → Torus s) (N : Positive) :
    (markEmpirical f N).map Prod.snd = ResidueSamplingSpec.residuePositionEmpirical N :=
  map_map_prob _ (measurable_of_countable _) measurable_snd

open private integral_uniformPrefix from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

private theorem markEmpirical_test (f : Positive → Torus s) (N : Positive) (H : Finset ℤ)
    (v : ℤ → ExponentVector s) (q : Positive) (a : ZMod q.val) (t : ℚ) :
    (∫ p in Prod.snd ⁻¹' (fiber q.val a ×ˢ Iic (t : ℝ)), wordCharacter H v p.1
      ∂(markEmpirical f N : Measure (WordMarked s))) =
      weightedAverage f H v (residuePositionWeight q a t N.val) N.val := by
  classical
  let U : Set (WordMarked s) := Prod.snd ⁻¹' (fiber q.val a ×ˢ Iic (t : ℝ))
  have hm : MeasurableSet U :=
    measurable_snd ((fiber_open _ _).measurableSet.prod measurableSet_Iic)
  have hc : Continuous (fun p : WordMarked s => wordCharacter H v p.1) :=
    (continuous_wordCharacter H v).comp continuous_fst
  rw [← integral_indicator hm]
  change (∫ p, U.indicator (fun p => wordCharacter H v p.1) p
    ∂((ShiftSpec.uniformPrefix N : Measure ℕ).map (markSample f N))) = _
  rw [integral_map (measurable_of_countable _).aemeasurable
    ((hc.measurable.indicator hm).aestronglyMeasurable), integral_uniformPrefix]
  unfold RandomFibresSpec.weightedAverage
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  have he : markSample f N n ∈ U ↔ (n : ZMod q.val) = a ∧ (n : ℝ) / (N : ℝ) ≤ t := by
    change residue q.val (n : ProfiniteInt) = a ∧ _ ↔ _
    rw [map_natCast]
    rfl
  by_cases hn : markSample f N n ∈ U
  · rw [indicator_of_mem hn, RandomFibresSpec.residuePositionWeight, ite_eq_left (he.mp hn), mul_one]
    rfl
  · rw [indicator_of_notMem hn, RandomFibresSpec.residuePositionWeight, ite_eq_right (he.not.mp hn), mul_zero]

private theorem markEmpirical_compact (f : Positive → Torus s) (N : ℕ → Positive) :
    ∃ K : Set (ProbabilityMeasure (WordMarked s)), IsCompact K ∧
      ∀ j, markEmpirical f (N j) ∈ K := by
  let L : Set (WordMarked s) := univ ×ˢ (univ ×ˢ Icc 0 1)
  have hL : IsCompact L := isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)
  refine ⟨{μ | ∀ j : ℕ, μ Lᶜ ≤ (0 : ℝ≥0)},
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le tendsto_const_nhds
      (fun _ => hL) (Or.inr monotone_const), ?_⟩
  intro j k
  rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_zero]
  change ((ShiftSpec.uniformPrefix (N j) : Measure ℕ).map (markSample f (N j))) Lᶜ ≤ 0
  rw [Measure.map_apply (measurable_of_countable _) hL.isClosed.measurableSet.compl]
  change ProbabilityTheory.uniformOn (Icc 1 (N j).val) _ ≤ _
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply measurableSet_Icc]
  have he : (markSample f (N j) ⁻¹' Lᶜ) ∩ Icc 1 (N j).val = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro n ⟨hn, hN⟩
    have hpos : 0 < ((N j).val : ℝ) := by exact_mod_cast (N j).pos
    exact hn ⟨mem_univ _, mem_univ _, by
      exact ⟨div_nonneg (Nat.cast_nonneg n) hpos.le, (div_le_one hpos).mpr (by exact_mod_cast hN.2)⟩⟩
  rw [inter_comm, he, measure_empty, mul_zero]

private theorem markEmpirical_total (f : Positive → Torus s) (N : Positive) (H : Finset ℤ)
    (v : ℤ → ExponentVector s) :
    (∫ p, wordCharacter H v p.1 ∂(markEmpirical f N : Measure (WordMarked s))) =
      weightedAverage f H v (fun _ => 1) N.val := by
  have hc : Continuous (fun p : WordMarked s => wordCharacter H v p.1) :=
    (continuous_wordCharacter H v).comp continuous_fst
  change (∫ p, wordCharacter H v p.1
    ∂((ShiftSpec.uniformPrefix N : Measure ℕ).map (markSample f N))) = _
  rw [integral_map (measurable_of_countable _).aemeasurable hc.aestronglyMeasurable,
    integral_uniformPrefix]
  simp [RandomFibresSpec.weightedAverage, markSample, Complex.real_smul, div_eq_mul_inv, mul_comm]

private theorem mark_cut_frontier (V : ProbabilityMeasure (WordMarked s))
    (hV : V.map Prod.snd = ResidueSamplingSpec.residuePositionLaw)
    (q : Positive) (a : ZMod q.val) (t : ℚ) :
    V.toMeasure (frontier ((Prod.snd : WordMarked s → Marks) ⁻¹' (fiber q.val a ×ˢ Iic (t : ℝ)))) = 0 := by
  have hc : IsClosed (fiber q.val a) :=
    isClosed_singleton.preimage (continuous_residue q.val)
  have hcl : IsClopen (fiber q.val a) := ⟨hc, fiber_open _ _⟩
  have hsub : frontier (fiber q.val a ×ˢ Iic (t : ℝ)) ⊆ (univ : Set ProfiniteInt) ×ˢ {(t : ℝ)} := by
    rw [frontier_prod_eq, hcl.frontier_eq, empty_prod, union_empty]
    exact prod_mono (subset_univ _) (frontier_Iic_subset _)
  apply measure_mono_null ((continuous_snd.frontier_preimage_subset _).trans (preimage_mono hsub))
  rw [← Measure.map_apply measurable_snd (MeasurableSet.univ.prod (measurableSet_singleton _))]
  change (V.map Prod.snd : Measure Marks) (univ ×ˢ {(t : ℝ)}) = 0
  rw [hV]
  change (ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure) _ = 0
  simp [Measure.prod_prod, ResidueSamplingSpec.positionMeasure,
    Measure.restrict_apply (measurableSet_singleton (t : ℝ))]
  exact measure_mono_null inter_subset_left (measure_singleton _)

private theorem continuous_projectWord {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) : Continuous (projectWord b) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  change Continuous (fun x : Path (Torus s) => ∏ k : Fin s, x j k ^ (b i : ExponentVector s) k)
  apply continuous_finsetProd
  intro k _
  exact ((continuous_apply k).comp (continuous_apply (A := fun _ : ℤ => Torus s) j)).zpow _

private def markedSampleLift (p : WordMarked m × Path (torusKernel b)) : WordMarked s :=
  (fun h => torusSection b (p.1.1 h) * (p.2 h : Torus s), p.1.2)

private theorem measurable_markedSampleLift : Measurable (markedSampleLift b) := by
  unfold markedSampleLift
  apply Measurable.prodMk _ (measurable_snd.comp measurable_fst)
  apply Measurable.of_eval
  intro h
  exact ((LatticeKernelSpec.measurable_torusSection b).comp
    ((measurable_pi_apply h).comp (measurable_fst.comp measurable_fst))).mul
    (measurable_subtype_coe.comp ((measurable_pi_apply h).comp measurable_snd))

private theorem markedLift_first (W : MarkedLaw (Torus m)) :
    (((markedLift b W).map wordFirst) : Measure (WordMarked s)) =
      (((W.map wordFirst : ProbabilityMeasure (WordMarked m)) : Measure _).prod
        (ShiftLimits.ProcessSpec.iid (torusKernelHaar b) : Measure (Path (torusKernel b)))).map
        (markedSampleLift b) := by
  unfold markedLift RandomFibresSpec.markedLift
  let ν := (ShiftLimits.ProcessSpec.iid (torusKernelHaar b) : Measure (Path (torusKernel b)))
  let forward (x : (ProfiniteInt × ℝ × Path (Torus m)) × Path (torusKernel b)) :=
    (wordFirst x.1, x.2)
  have hf : Measurable forward :=
    (continuous_wordFirst.measurable.comp measurable_fst).prodMk measurable_snd
  have hprod : (W.toMeasure.prod ν).map forward = ((W.map wordFirst : ProbabilityMeasure
      (WordMarked m)) : Measure _).prod ν := by
    change ((W.toMeasure).prod ν).map (Prod.map wordFirst id) =
        (W.toMeasure.map wordFirst).prod ν
    simpa only [Measure.map_id] using
      (Measure.map_prod_map W.toMeasure ν continuous_wordFirst.measurable measurable_id).symm

  let g (p : (ProfiniteInt × ℝ × Path (Torus m)) × Path (torusKernel b)) :=
    (p.1.1, p.1.2.1, fun h => torusSection b (p.1.2.2 h) * (p.2 h : Torus s))
  have hg : Measurable g :=
    continuous_wordLast.measurable.comp ((measurable_markedSampleLift b).comp hf)
  change ((W.toMeasure.prod ν).map g).map wordFirst = _
  rw [Measure.map_map continuous_wordFirst.measurable hg, ← hprod,
    Measure.map_map (measurable_markedSampleLift b) hf]
  rfl

theorem primeLiftMarkedConvergence : RandomFibresSpec.primeLiftMarkedConvergenceStatement := by
  classical
  intro s m Λ b F N W hF hW
  filter_upwards [primeLiftCancellation b F {fun _ => 1} (Set.countable_singleton _)
    (by rintro w rfl n; simp)] with e he
  let f := primeLift b F e
  let μ (j : ℕ) := markEmpirical f (N j)
  let proj (p : WordMarked s) : WordMarked m := (projectWord b p.1, p.2)
  have hproj : Continuous proj := ((continuous_projectWord b).comp continuous_fst).prodMk continuous_snd
  let W' : ProbabilityMeasure (WordMarked m) := W.map wordFirst
  have hW' : Tendsto (fun j => (μ j).map proj) atTop (𝓝 W') := by
    have ht := (ProbabilityMeasure.continuous_map continuous_wordFirst).tendsto W |>.comp hW.2
    have heq (j : ℕ) : (ShiftSpec.markedEmpiricalLaw (extend F) (N j)).map wordFirst = markEmpirical F (N j) := by
      exact map_map_prob _ (measurable_of_countable _) continuous_wordFirst.measurable
    simpa only [Function.comp_def, heq, μ, proj,
      markEmpirical_project b F f (primeLiftProjection b F hF e).2] using ht
  have hmarks : Tendsto (fun j => (μ j).map Prod.snd) atTop
      (𝓝 ResidueSamplingSpec.residuePositionLaw) := by
    simpa only [μ, markEmpirical_marks] using ResidueSampling.residuePosition N hW.1
  obtain ⟨K, hK, hmem⟩ := markEmpirical_compact f N
  -- Compactness gives cluster laws. Their marked projections and off-lattice
  -- moments identify each of them as the same independent lift.
  have hlim : Tendsto μ atTop (𝓝 ((markedLift b W).map wordFirst)) := by
    apply hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem)
    intro V _ hV
    let l := atTop ⊓ Filter.comap μ (𝓝 V)
    letI : l.NeBot := neBot_inf_comap_iff_map.mpr (by
      rw [inf_comm]
      exact hV)
    have hl : l ≤ atTop := inf_le_left
    have hμ : Tendsto μ l (𝓝 V) := tendsto_iff_comap.mpr inf_le_right
    have hVmarks : V.map Prod.snd = ResidueSamplingSpec.residuePositionLaw :=
      tendsto_nhds_unique ((ProbabilityMeasure.continuous_map continuous_snd).tendsto V |>.comp hμ)
        (hmarks.mono_left hl)
    have hVproj : V.map proj = W' :=
      tendsto_nhds_unique ((ProbabilityMeasure.continuous_map hproj).tendsto V |>.comp hμ)
        (hW'.mono_left hl)
    let weights : Set (Marks → ℂ) := (fun U : Set Marks => U.indicator (fun _ => (1 : ℂ))) '' markEvents
    have hmeas (U : Set Marks) (hU : U ∈ markEvents) : MeasurableSet U :=
      @MeasurableSpace.measurableSet_generateFrom _ _ U hU |> fun hh => by
        rw [← markEvents_generates] at hh
        exact hh
    have hd : DeterminesWeightedMoments V.toMeasure weights := by
      refine determiningWeightsOfGeneratingEvents V.toMeasure weights markEvents
        markEvents_generates markEvents_pi ?_ ?_
      · exact ⟨univ, mem_insert _ _, by simp⟩
      · intro U hU
        refine ⟨fun _ => U.indicator (fun _ => 1), fun _ => ⟨⟨U, hU, rfl⟩,
          measurable_const.indicator (hmeas U hU)⟩, ?_, fun _ => tendsto_const_nhds⟩
        intro n x
        by_cases h : x ∈ U <;> simp [h]
    have hzero (H : Finset ℤ) (v : ℤ → ExponentVector s) (hv : ∃ h ∈ H, v h ∉ Λ)
        (w : Marks → ℂ) (hw : w ∈ weights) :
        (∫ p, w p.2 * wordCharacter H v p.1 ∂V.toMeasure) = 0 := by
      obtain ⟨U, hU, rfl⟩ := hw
      have heq (p : WordMarked s) : U.indicator (fun _ => (1 : ℂ)) p.2 * wordCharacter H v p.1 =
          (Prod.snd ⁻¹' U).indicator (fun p : WordMarked s => wordCharacter H v p.1) p := by
        by_cases hp : p.2 ∈ U <;> simp [hp]
      simp_rw [heq]
      rw [integral_indicator (measurable_snd (hmeas U hU))]
      have hcv : Continuous (fun p : WordMarked s => wordCharacter H v p.1) :=
        (continuous_wordCharacter H v).comp continuous_fst
      have hb (p : WordMarked s) : ‖wordCharacter H v p.1‖ ≤ 1 := by
        simp [wordCharacter, LatticeLiftSpec.wordCharacter, norm_prod]
      have tendstoN : Tendsto (fun j => (N j : ℕ)) l atTop := hW.1.mono_left hl
      rcases hU with rfl | hU
      · rw [preimage_univ, Measure.restrict_univ]
        have hcont : Tendsto (fun j => ∫ (p : WordMarked s), wordCharacter H v p.1
            ∂(μ j).toMeasure) l (𝓝 (∫ p, wordCharacter H v p.1 ∂V.toMeasure)) :=
          (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
            (BoundedContinuousFunction.ofNormedAddCommGroup _ hcv 1 hb)
        exact tendsto_nhds_unique hcont (by
          simpa only [Function.comp_def, μ, markEmpirical_total] using
            ((he H v hv).1 (fun _ => 1) (mem_singleton _)).comp tendstoN)
      · obtain ⟨_, ⟨k, a, rfl⟩, _, ht, rfl⟩ := hU
        obtain ⟨t, rfl⟩ := mem_iUnion.mp ht
        apply tendsto_nhds_unique (tendsto_complex_setIntegral hμ
          (measurable_snd ((fiber_open _ _).measurableSet.prod measurableSet_Iic))
          (mark_cut_frontier V hVmarks (factorialModulus k) a t) _ hcv hb)
        simpa only [Function.comp_def, μ, markEmpirical_test] using
          ((he H v hv).2 (factorialModulus k) a t).comp tendstoN
    have hrec := weightedTorusLiftLaw b (canonicalTorusSection b) V weights hd hzero
    apply Subtype.ext
    calc
      V.toMeasure = (((V.map proj).toMeasure).prod (ShiftLimits.ProcessSpec.iid (torusKernelHaar b) :
          Measure (Path (torusKernel b)))).map (markedSampleLift b) := hrec
      _ = ((W'.toMeasure).prod (ShiftLimits.ProcessSpec.iid (torusKernelHaar b) :
          Measure (Path (torusKernel b)))).map (markedSampleLift b) :=
        congrArg (fun Q : ProbabilityMeasure (WordMarked m) =>
          (Q.toMeasure.prod (ShiftLimits.ProcessSpec.iid (torusKernelHaar b) : Measure _)).map
            (markedSampleLift b)) hVproj
      _ = ((markedLift b W).map wordFirst).toMeasure := (markedLift_first b W).symm

  refine ⟨hW.1, ?_⟩
  have ht := (ProbabilityMeasure.continuous_map continuous_wordLast).tendsto _ |>.comp hlim
  have heq : ((markedLift b W).map wordFirst).map wordLast = markedLift b W := by
    rw [map_map_prob _ continuous_wordFirst.measurable continuous_wordLast.measurable]
    apply Subtype.ext
    exact Measure.map_id
  simpa only [Function.comp_def, μ, markEmpirical_last, heq, f] using ht

end

end ComplexShiftLimits.RandomFibres
