import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineConditionalHits
import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Field.ZMod
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineGroups
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace OrdinaryV89.AffineConditionalHits

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AffineCentreSpec AffineGroupsSpec AffineConditionalHitsSpec
open LocalUniformity.Compatible (haar valuation)

local instance (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩
local instance (p : Nat.Primes) (n : ℕ) : NeZero (p.val ^ n) :=
  ⟨pow_ne_zero _ p.property.ne_zero⟩

private theorem localValuation_zero (p : Nat.Primes) :
    valuation p.val (0 : PrimeIntegers p) = ⊤ := ApPadic.valuationZero p.val

private theorem localValuation_residue (p : Nat.Primes) (x : PrimeIntegers p) (a : ℕ) :
    (a : WithTop ℤ) ≤ valuation p.val x ↔ LocalUniformity.Compatible.residue p.val a x = 0 :=
  ApPadic.valuationResidue p.val x a

private theorem valuation_nonnegative (p : Nat.Primes) (x : PrimeIntegers p) :
    0 ≤ valuation p.val x := by
  by_cases hx : x = 0
  · simp [hx, localValuation_zero]
  · obtain ⟨n, u, hn, _⟩ := ApPadic.unitDecomposition p.val x hx
    rw [hn]
    exact_mod_cast Nat.zero_le n

private theorem valuation_eq_zero_iff (p : Nat.Primes) (x : PrimeIntegers p) :
    valuation p.val x = 0 ↔ localResidue p x ≠ 0 := by
  have h := ApPadic.valuationResidue p.val x 1
  change 1 ≤ valuation p.val x ↔ localResidue p x = 0 at h
  rw [← not_iff_not, not_ne_iff, ← h]
  cases hv : valuation p.val x with
  | top => simp
  | coe v =>
    have hn := valuation_nonnegative p x
    rw [hv] at hn
    simp only [← WithTop.coe_zero, ← WithTop.coe_one, WithTop.coe_le_coe,
      WithTop.coe_eq_coe] at hn ⊢
    omega

private theorem valuation_mul (p : Nat.Primes) (x y : ProfiniteInt) :
    CodingWeightSpec.valuation p (x * y) =
      CodingWeightSpec.valuation p x + CodingWeightSpec.valuation p y :=
  ApPadic.valuationMul p.val (x p) (y p)

private theorem primeDivides_iff (p : Nat.Primes) (x : ProfiniteInt) :
    primeDivides p x ↔ localResidue p (x p) = 0 := by
  have h := AffineCentre.mem_dividingPrimes ({p} : Finset Nat.Primes) x p
  simpa only [dividingPrimes, Finset.mem_filter, Finset.mem_singleton, true_and,
    AffineCentreSpec.valuation_ge_one_iff_local, primeDivides] using h.symm

private theorem divides_iff_coordinates (e : ℕ+) (z : ProfiniteInt) :
    ProfiniteInt.Divides (e : ℕ) z ↔ ∀ p : (e : ℕ).primeFactors,
      ((e : ℕ).factorization p.val : WithTop ℤ) ≤
        CodingWeightSpec.valuation (ProfiniteInt.primeIndex p) z := by
  have h (p : (e : ℕ).primeFactors) := ProfiniteInt.residue_primePower (e : ℕ) z p
  constructor
  · intro hz p
    apply (ApPadic.valuationResidue _ _ _).mpr
    change ProfiniteInt.residue (e : ℕ) z = 0 at hz
    rw [← h, hz, map_zero]
  · intro hz
    apply (ProfiniteInt.crt (e : ℕ)).injective
    rw [map_zero]
    funext p
    rw [ProfiniteInt.crt_apply, h]
    exact (ApPadic.valuationResidue _ _ _).mp (hz p)

private theorem prime_index_mem {P S : Finset Nat.Primes} (hSP : S ⊆ P)
    (p : ((primeProduct S : ℕ+) : ℕ).primeFactors) :
    ProfiniteInt.primeIndex p ∈ P := by
  apply hSP
  have hp := Nat.dvd_of_mem_primeFactors p.property
  obtain ⟨q, hq, hd⟩ := ((Nat.prime_of_mem_primeFactors p.property).prime.dvd_finsetProd_iff Subtype.val).mp hp
  have he : q = ProfiniteInt.primeIndex p :=
    Subtype.ext ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors p.property)
      q.property).mp hd).symm
  rwa [← he]

private theorem local_natCast_nondvd (p : Nat.Primes) (n : ℕ) (hn : ¬ p.val ∣ n) :
    valuation p.val (n : PrimeIntegers p) = 0 := by
  apply (valuation_eq_zero_iff p _).mpr
  intro hz
  have he : (n : ZMod (p.val ^ 1)) = 0 := (map_natCast (localResidue p) n).symm.trans hz
  exact hn (by simpa only [pow_one] using (ZMod.natCast_eq_zero_iff n _).mp he)

theorem eligibleFiber : eligibleFiberStatement := by
  classical
  intro lambda Y T₀ z t P K b E hzt
  have hmem (e : ℕ+) (he : e ∈ E) : ∃ S : Finset Nat.Primes, S ⊆ P ∧ S.card = K ∧
      primeProduct S = e := (AffineCentre.mem_divisorSet P K T₀ e).mp he |>.2
  have hfiber : eligibleDivisors E P b t = eligibleDivisors E P b z := by
    apply Finset.filter_congr
    intro e he
    obtain ⟨S, hSP, -, rfl⟩ := hmem e he
    have hd : ProfiniteInt.Divides (primeProduct S : ℕ) t ↔
        ProfiniteInt.Divides (primeProduct S : ℕ) z := by
      simp only [divides_iff_coordinates]
      exact forall_congr' fun p => by rw [hzt _ (prime_index_mem hSP p)]
    refine and_congr_left' hd |>.trans ?_
    apply and_congr_right
    intro hz
    have ht := hd.mpr hz
    have hq (p : Nat.Primes) (hp : p ∈ P) :
        CodingWeightSpec.valuation p (CodingWeightSpec.quotient (primeProduct S) t) =
          CodingWeightSpec.valuation p (CodingWeightSpec.quotient (primeProduct S) z) := by
      have h := hzt p hp
      have hprod : CodingWeightSpec.valuation p
          (((primeProduct S : ℕ) : ProfiniteInt) * CodingWeightSpec.quotient (primeProduct S) t) =
          CodingWeightSpec.valuation p
          (((primeProduct S : ℕ) : ProfiniteInt) * CodingWeightSpec.quotient (primeProduct S) z) := by
        rw [CodingWeight.mul_quotient _ _ ht, CodingWeight.mul_quotient _ _ hz]
        exact h
      simp only [valuation_mul] at hprod
      have hne : CodingWeightSpec.valuation p ((primeProduct S : ℕ) : ProfiniteInt) ≠ ⊤ := by
        change valuation p.val ((primeProduct S : ℕ) : PrimeIntegers p) ≠ ⊤
        rcases ApPadic.unitDecomposition p.val ((primeProduct S : ℕ) : PrimeIntegers p)
          (Nat.cast_ne_zero.mpr (primeProduct S).ne_zero) with ⟨n, u, hn, _⟩
        simp [hn]
      exact WithTop.add_left_cancel hne hprod
    rw [(cutoff P b).dependsOn _ _ hq]
  refine ⟨hfiber, fun hN => ?_⟩
  obtain ⟨e, he⟩ := Finset.card_pos.mp hN
  have ⟨heE, hez, heq⟩ := Finset.mem_filter.mp he
  obtain ⟨S, hSP, hK, rfl⟩ := hmem e heE
  have hcut : (dividingPrimes P (CodingWeightSpec.quotient (primeProduct S) z)).card ≤ b := by
    by_contra hn
    simp [cutoff, divisibilityCount, hn] at heq
  have hsub : dividingPrimes P z ⊆ S ∪
      dividingPrimes P (CodingWeightSpec.quotient (primeProduct S) z) := by
    intro p hp
    rw [Finset.mem_union]
    by_cases hs : p ∈ S
    · exact Or.inl hs
    · right
      have hnd : ¬ p.val ∣ (primeProduct S : ℕ) := by
        intro hd
        obtain ⟨q, hq, hdq⟩ := (p.property.prime.dvd_finsetProd_iff Subtype.val).mp hd
        have hqp : q = p :=
          Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hdq).symm
        exact hs (hqp ▸ hq)
      simp only [dividingPrimes, Finset.mem_filter] at hp ⊢
      refine ⟨hp.1, ?_⟩
      have hv := hp.2
      rw [← CodingWeight.mul_quotient _ _ hez, valuation_mul] at hv
      change 1 ≤ valuation p.val ((primeProduct S : ℕ) : PrimeIntegers p) + _ at hv
      rwa [local_natCast_nondvd p _ hnd, zero_add] at hv
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _ |>.trans (by omega))

private theorem measurableSet_localValuation (p : Nat.Primes) (v : WithTop ℤ) :
    MeasurableSet {x : PrimeIntegers p | valuation p.val x = v} := by
  have h (a : ℕ) : MeasurableSet {x : PrimeIntegers p | (a : WithTop ℤ) ≤ valuation p.val x} := by
    simp only [localValuation_residue]
    exact (measurableSet_singleton 0).preimage
      (LocalUniformity.Compatible.Results.residue_continuous p.val a).measurable
  have hsep {x y : PrimeIntegers p}
      (he : ∀ a : ℕ, ((a : WithTop ℤ) ≤ valuation p.val x) ↔
         (a : WithTop ℤ) ≤ valuation p.val y) : valuation p.val x = valuation p.val y := by
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · rw [hx, hy]
    · obtain ⟨n, u, hn, _⟩ := ApPadic.unitDecomposition p.val y hy
      have hh := he (n + 1)
      have hle := hh.mp (by rw [hx, localValuation_zero]; exact le_top)
      rw [hn] at hle
      exact False.elim (Nat.not_succ_le_self n (by exact_mod_cast hle))
    · obtain ⟨n, u, hn, _⟩ := ApPadic.unitDecomposition p.val x hx
      have hh := he (n + 1)
      have hle := hh.mpr (by rw [hy, localValuation_zero]; exact le_top)
      rw [hn] at hle
      exact False.elim (Nat.not_succ_le_self n (by exact_mod_cast hle))
    · obtain ⟨n, u, hn, _⟩ := ApPadic.unitDecomposition p.val x hx
      obtain ⟨m, w, hm, _⟩ := ApPadic.unitDecomposition p.val y hy
      have h₁ := he n
      have h₂ := he m
      simp [hn, hm] at h₁ h₂
      rw [hn, hm]
      exact_mod_cast le_antisymm h₁ h₂
  by_cases hv : ∃ y : PrimeIntegers p, valuation p.val y = v
  · obtain ⟨y, rfl⟩ := hv
    let S (a : ℕ) : Set (PrimeIntegers p) :=
      if (a : WithTop ℤ) ≤ valuation p.val y then
        {x | (a : WithTop ℤ) ≤ valuation p.val x}
      else {x | (a : WithTop ℤ) ≤ valuation p.val x}ᶜ
    have heq : {x : PrimeIntegers p | valuation p.val x = valuation p.val y} = ⋂ a, S a := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro he a
        by_cases ha : (a : WithTop ℤ) ≤ valuation p.val y <;> simp [S, ha, he]
      · intro he
        apply hsep
        intro a
        by_cases ha : (a : WithTop ℤ) ≤ valuation p.val y <;> simpa [S, ha] using he a
    rw [heq]
    exact MeasurableSet.iInter fun a => by unfold S; split <;> first | exact h a | exact (h a).compl
  · rw [show {x : PrimeIntegers p | valuation p.val x = v} = ∅ by
          ext x; exact iff_false_intro fun hx => hv ⟨x, hx⟩]
    exact MeasurableSet.empty

private theorem measurable_localResidue (p : Nat.Primes) : Measurable (localResidue p) :=
  (LocalUniformity.Compatible.Results.residue_continuous p.val 1).measurable

private theorem localResidue_mass (p : Nat.Primes) (S : Finset (ZMod (p.val ^ 1))) :
    (haar p.val).real ((localResidue p) ⁻¹' (S : Set _)) = (S.card : ℝ) / p.val := by
  let : IsProbabilityMeasure (haar p.val) := ApPadic.haarProbability p.val
  rw [← sum_measureReal_preimage_singleton S
    (fun r _ => (measurableSet_singleton r).preimage (measurable_localResidue p))]
  have hr (r : ZMod (p.val ^ 1)) :
      (haar p.val).real ((localResidue p) ⁻¹' {r}) = (p.val : ℝ)⁻¹ := by
    change ((haar p.val) ((localResidue p) ⁻¹' {r})).toReal = _
    rw [show (haar p.val) ((localResidue p) ⁻¹' {r}) =
      ((p.val : ℝ≥0∞) ^ 1)⁻¹ from ApPadic.cylinderMass p.val 1 r]
    simp
  simp [hr, div_eq_mul_inv]

private theorem coordinate_rectangle (P : Finset Nat.Primes)
    (S : (p : Nat.Primes) → Set (PrimeIntegers p)) (hS : ∀ p ∈ P, MeasurableSet (S p)) :
    ProfiniteInt.haar.real {z | ∀ p ∈ P, z p ∈ S p} =
      ∏ p ∈ P, (haar p.val).real (S p) := by
  have he : {z : ProfiniteInt | ∀ p ∈ P, z p ∈ S p} =
      ⋂ p ∈ P, (fun z : ProfiniteInt => z p) ⁻¹' S p := by
    ext z
    simp
  have hind := ApResidueLaws.coordinateLaws.1
  rw [he, measureReal_def, hind.meas_biInter (fun p hp => ⟨S p, hS p hp, rfl⟩),
    ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← Measure.map_apply (measurable_pi_apply p) (hS p hp), ApResidueLaws.coordinateLaws.2 p]
  rfl

theorem conditionalResidues : conditionalResiduesStatement := by
  classical
  intro P z J S hpos hJ
  let V (p : Nat.Primes) : Set (PrimeIntegers p) :=
    {x | valuation p.val x = valuation p.val (z p)}
  let W (p : Nat.Primes) : Set (PrimeIntegers p) :=
    if p ∈ J then (localResidue p) ⁻¹' (↑((S p).erase 0) : Set _) else V p
  have hV (p : Nat.Primes) : MeasurableSet (V p) := measurableSet_localValuation p _
  have hW (p : Nat.Primes) : MeasurableSet (W p) := by
    unfold W
    split
    · exact ((S p).erase 0).measurableSet.preimage (measurable_localResidue p)
    · exact hV p
  have hzero (p : Nat.Primes) (hp : p ∈ J) : valuation p.val (z p) = 0 := by
    have hn := (Finset.mem_sdiff.mp (hJ hp)).2
    have hm := (Finset.mem_sdiff.mp (hJ hp)).1
    have hd : ¬ 1 ≤ valuation p.val (z p) :=
      fun h => hn (Finset.mem_filter.mpr ⟨hm, h⟩)
    exact (valuation_eq_zero_iff p _).mpr fun h =>
      hd ((localValuation_residue p _ 1).mpr h)
  have hVJ (p : Nat.Primes) (hp : p ∈ J) :
      V p = (localResidue p) ⁻¹' (↑((Finset.univ : Finset (ZMod (p.val ^ 1))).erase 0) : Set _) := by
    ext x
    simp [V, hzero p hp, valuation_eq_zero_iff]
  have haus : valuationFiber P z ∩ {t | ∀ p ∈ J, localResidue p (t p) ∈ S p} =
      {t | ∀ p ∈ P, t p ∈ W p} := by
    ext t
    change (∀ p ∈ P, t p ∈ V p) ∧ (∀ p ∈ J, localResidue p (t p) ∈ S p) ↔
      ∀ p ∈ P, t p ∈ W p
    constructor
    · rintro ⟨h₁, h₂⟩ p hp
      by_cases hj : p ∈ J
      · simpa [W, hj, (valuation_eq_zero_iff p _).mp ((h₁ p hp).trans (hzero p hj))]
          using h₂ p hj
      · simpa [W, hj] using h₁ p hp
    · intro h
      constructor
      · intro p hp
        specialize h p hp
        by_cases hj : p ∈ J
        · have hn : localResidue p (t p) ≠ 0 := (Finset.mem_erase.mp
            (show localResidue p (t p) ∈ (S p).erase 0 by
              simpa only [W, hj, ite_true, mem_preimage, Finset.mem_coe] using h)).1
          exact (valuation_eq_zero_iff p _).mpr hn |>.trans (hzero p hj).symm
        · simpa [W, hj] using h
      · intro p hp
        have hh := h p (Finset.mem_sdiff.mp (hJ hp)).1
        apply Finset.mem_of_mem_erase
        simpa only [W, hp, ite_true, mem_preimage, Finset.mem_coe] using hh
  let f (p : Nat.Primes) : ℝ := if p ∈ J then
    (((S p).erase 0).card : ℝ) / ((p.val : ℝ) - 1) else 1
  have hfactor (p : Nat.Primes) : (haar p.val).real (W p) = f p * (haar p.val).real (V p) := by
    by_cases hp : p ∈ J
    · have heW : W p = (localResidue p) ⁻¹' (↑((S p).erase 0) : Set _) := ite_eq_left hp
      have hef : f p = (((S p).erase 0).card : ℝ) / ((p.val : ℝ) - 1) := ite_eq_left hp
      rw [heW, hVJ p hp, localResidue_mass, localResidue_mass, hef]
      have h₁ : 1 ≤ p.val := p.property.one_lt.le
      have h₂ : (p.val : ℝ) - 1 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast p.property.one_lt.ne')
      simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, pow_one,
        Nat.cast_sub h₁, Nat.cast_one]
      rw [div_mul_div_comm, mul_comm ((p.val : ℝ) - 1) (p.val : ℝ), mul_div_mul_right _ _ h₂]
    · simp [W, f, hp]
  have hjp : J ⊆ P := fun _ hp => (Finset.mem_sdiff.mp (hJ hp)).1
  have hf : ∏ p ∈ P, f p = ∏ p ∈ J, (((S p).erase 0).card : ℝ) / ((p.val : ℝ) - 1) := by
    rw [← Finset.prod_subset hjp (fun p _ hp => ite_eq_right hp : ∀ p ∈ P, p ∉ J → f p = 1)]
    exact Finset.prod_congr rfl fun p hp => ite_eq_left hp
  have hne : ProfiniteInt.haar.real (valuationFiber P z) ≠ 0 :=
    fun h => hpos.ne' ((measureReal_eq_zero_iff).mp h)
  unfold conditionalProbability
  rw [div_eq_iff hne, haus, coordinate_rectangle P W (fun p _ => hW p), ← hf]
  change _ = _ * ProfiniteInt.haar.real {t | ∀ p ∈ P, t p ∈ V p}
  rw [coordinate_rectangle P V (fun p _ => hV p), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => hfactor p

local instance (p : Nat.Primes) : Fact (p.val ^ 1).Prime := ⟨by simpa using p.property⟩

private def root (p : Nat.Primes) (a : Reading) (e : ℕ+) : ZMod (p.val ^ 1) :=
  -((a.intercept : ZMod (p.val ^ 1)) * ((e : ℕ) : ZMod (p.val ^ 1))) /
    ((a.slope : ℕ) : ZMod (p.val ^ 1))

private theorem window_slope_ne (p : Nat.Primes) (a : Reading)
    (h : (a.slope : ℕ) < p.val) : (((a.slope : ℕ) : ZMod (p.val ^ 1))) ≠ 0 := by
  intro hz
  exact (not_le_of_gt h) (Nat.le_of_dvd a.slope.pos (by
    simpa only [pow_one] using (ZMod.natCast_eq_zero_iff _ _).mp hz))

private theorem window_intercept_ne (p : Nat.Primes) (a : Reading)
    (h : a.intercept.natAbs < p.val) : (a.intercept : ZMod (p.val ^ 1)) ≠ 0 := by
  intro hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  rw [pow_one] at hd
  exact (not_le_of_gt h) (Nat.le_of_dvd (Int.natAbs_pos.mpr a.intercept_ne_zero)
    (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)))

private theorem affine_divides_iff (p : Nat.Primes) (a : Reading) (e : ℕ+) (z : ProfiniteInt)
    (ha : (((a.slope : ℕ) : ZMod (p.val ^ 1))) ≠ 0) :
    primeDivides p (affineValue a e z) ↔ localResidue p (z p) = root p a e := by
  rw [primeDivides_iff, root, eq_div_iff ha]
  change localResidue p (((a.slope : ℕ) : PrimeIntegers p) * z p +
    (a.intercept : PrimeIntegers p) * ((e : ℕ) : PrimeIntegers p)) = 0 ↔ _
  simp only [map_add, map_mul, map_natCast, map_intCast, ← eq_neg_iff_add_eq_zero]
  rw [mul_comm ((a.slope : ℕ) : ZMod (p.val ^ 1))]

private theorem root_ne_zero (p : Nat.Primes) (a : Reading) (e : ℕ+) (z : ProfiniteInt)
    (ha : (((a.slope : ℕ) : ZMod (p.val ^ 1))) ≠ 0)
    (hb : (a.intercept : ZMod (p.val ^ 1)) ≠ 0)
    (hd : ProfiniteInt.Divides (e : ℕ) z) (hp : ¬ primeDivides p z) :
    root p a e ≠ 0 := by
  have he : ((e : ℕ) : ZMod (p.val ^ 1)) ≠ 0 := by
    intro h
    apply hp
    rw [primeDivides_iff, ← CodingWeight.mul_quotient _ _ hd]
    change localResidue p (((e : ℕ) : PrimeIntegers p) * CodingWeight.quotient e z p) = 0
    rw [map_mul, map_natCast, h, zero_mul]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hb he)) ha

private theorem root_eq_iff (p : Nat.Primes) (a : Reading) (e e' : ℕ+)
    (ha : (((a.slope : ℕ) : ZMod (p.val ^ 1))) ≠ 0)
    (hb : (a.intercept : ZMod (p.val ^ 1)) ≠ 0) :
    root p a e = root p a e' ↔
      (p.val : ℤ) ∣ ((e : ℕ) : ℤ) - ((e' : ℕ) : ℤ) := by
  unfold root
  rw [div_left_inj' ha, neg_inj, mul_right_inj' hb]
  have hd' := ZMod.intCast_zmod_eq_zero_iff_dvd (((e : ℕ) : ℤ) - ((e' : ℕ) : ℤ)) (p.val ^ 1)
  simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero, Nat.cast_pow, pow_one] using hd'

private theorem group_subset {P : Finset Nat.Primes} {r h : ℕ}
    (partition : PrimePartition P r h) (i : Fin r × Fin h) : partition.groups i ⊆ P := by
  intro p hp
  rw [← partition.cover]
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩

private theorem eligible_divides {E : Finset ℕ+} {P : Finset Nat.Primes} {b : ℕ}
    {z : ProfiniteInt} {e : ℕ+} (he : e ∈ eligibleDivisors E P b z) :
    ProfiniteInt.Divides (e : ℕ) z := by
  classical
  exact (Finset.mem_filter.mp he).2.1

theorem exactMisses : exactMissesStatement := by
  classical
  intro lambda Y T₀ r readings P b E partition i z hread hY hpos e he J
  let a := readings i.1
  have hJ : J ⊆ P \ dividingPrimes P z := Finset.sdiff_subset_sdiff
    (group_subset partition i) (Finset.Subset.refl _)
  have hJY (p : Nat.Primes) (hp : p ∈ J) : Y < (p.val : ℝ) :=
    ((AffineCentre.mem_primeWindow lambda Y p).mp (Finset.mem_sdiff.mp (hJ hp)).1).1
  have ha (p : Nat.Primes) (hp : p ∈ J) : (((a.slope : ℕ) : ZMod (p.val ^ 1))) ≠ 0 :=
    window_slope_ne p a (by exact_mod_cast (hread i.1).1.trans (hJY p hp))
  have hb (p : Nat.Primes) (hp : p ∈ J) : (a.intercept : ZMod (p.val ^ 1)) ≠ 0 :=
    window_intercept_ne p a (by exact_mod_cast (hread i.1).2.trans (hJY p hp))
  have hn (p : Nat.Primes) (hp : p ∈ J) : ¬ primeDivides p z := by
    intro hd
    have hh := Finset.mem_sdiff.mp (hJ hp)
    exact hh.2 ((AffineCentre.mem_dividingPrimes P z p).mpr ⟨hh.1, hd⟩)
  have hr (p : Nat.Primes) (hp : p ∈ J) (d : ℕ+) (hd : d ∈ eligibleDivisors E P b z) :
      root p a d ≠ 0 := root_ne_zero p a d z (ha p hp) (hb p hp) (eligible_divides hd) (hn p hp)
  have hcard (p : Nat.Primes) : (Finset.univ : Finset (ZMod (p.val ^ 1))).card = p.val := by simp
  have hp3 (p : Nat.Primes) (hp : p ∈ J) : 3 ≤ p.val := by
    have : 2 < p.val := by exact_mod_cast hY.trans (hJY p hp)
    omega
  constructor
  · let S (p : Nat.Primes) := Finset.univ.erase (root p a e)
    have hsets : misses J a e = {t | ∀ p ∈ J, localResidue p (t p) ∈ S p} := by
      ext t
      exact forall₂_congr fun p hp => by simp [S, affine_divides_iff p a e t (ha p hp)]
    change conditionalProbability P z (misses J a e) = _
    rw [hsets, conditionalResidues P z J S hpos hJ]
    apply Finset.prod_congr rfl
    intro p hp
    have hpge := hp3 p hp
    have hpr : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    have hz : (0 : ZMod (p.val ^ 1)) ∈ S p := by simp [S, Ne.symm (hr p hp e he)]
    have hcs : (S p).card = p.val - 1 := by
      change (Finset.univ.erase (root p a e)).card = _
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard]
    rw [Finset.card_erase_of_mem hz, hcs, Nat.cast_sub (by omega : 1 ≤ p.val - 1),
      Nat.cast_sub (by omega : 1 ≤ p.val), Nat.cast_one, sub_div, div_self (by linarith)]
  · intro e' he' _
    let S (p : Nat.Primes) := (Finset.univ.erase (root p a e)).erase (root p a e')
    have hsets : misses J a e ∩ misses J a e' =
        {t | ∀ p ∈ J, localResidue p (t p) ∈ S p} := by
      ext t
      simp only [mem_inter_iff, misses, mem_ofPred_eq, ← forall_and]
      exact forall₂_congr fun p hp => by
        simp [S, affine_divides_iff p a e t (ha p hp), affine_divides_iff p a e' t (ha p hp),
          and_comm]
    change conditionalProbability P z (misses J a e ∩ misses J a e') = _
    rw [hsets, conditionalResidues P z J S hpos hJ]
    apply Finset.prod_congr rfl
    intro p hp
    have hpge := hp3 p hp
    have hpr : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    have hz : (0 : ZMod (p.val ^ 1)) ∈ S p := by
      simp [S, Ne.symm (hr p hp e he), Ne.symm (hr p hp e' he')]
    have hsame := root_eq_iff p a e e' (ha p hp) (hb p hp)
    rw [Finset.card_erase_of_mem hz]
    by_cases h : root p a e = root p a e'
    · have hcs : (S p).card = p.val - 1 := by
        simp only [S, ← h, Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ _), hcard]
      rw [ite_eq_left (hsame.mp h), hcs, Nat.cast_sub (by omega : 1 ≤ p.val - 1),
        Nat.cast_sub (by omega : 1 ≤ p.val), Nat.cast_one, sub_div, div_self (by linarith)]
    · have hcs : (S p).card = p.val - 1 - 1 := by
        change ((Finset.univ.erase (root p a e)).erase (root p a e')).card = _
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), hcard]
      rw [ite_eq_right (fun hd => h (hsame.mpr hd)), hcs,
        Nat.cast_sub (by omega : 1 ≤ p.val - 1 - 1),
        Nat.cast_sub (by omega : 1 ≤ p.val - 1), Nat.cast_sub (by omega : 1 ≤ p.val), Nat.cast_one]
      rw [show (p.val : ℝ) - 1 - 1 - 1 = (p.val : ℝ) - 1 - 2 by ring, sub_div,
        div_self (by linarith)]

private theorem log_divisor_bound {lambda Y T₀ : ℝ} (hY : 1 < Y) (e : ℕ+)
    (he : e ∈ divisorSet (primeWindow lambda Y) (productLength Y) T₀) :
    Real.log (e : ℕ) ≤ windowExponent lambda * (productLength Y : ℝ) * Real.log Y := by
  obtain ⟨_, S, hSP, hK, rfl⟩ := (AffineCentre.mem_divisorSet _ _ _ e).mp he
  change Real.log ((∏ p ∈ S, p.val : ℕ) : ℝ) ≤ _
  rw [Nat.cast_prod, Real.log_prod (fun p _ => Nat.cast_ne_zero.mpr p.property.ne_zero)]
  calc
    _ ≤ ∑ p ∈ S, windowExponent lambda * Real.log Y := by
      apply Finset.sum_le_sum
      intro p hp
      have hmax := ((AffineCentre.mem_primeWindow lambda Y p).mp (hSP hp)).2
      rw [← Real.log_rpow (by linarith : 0 < Y)]
      exact Real.log_le_log (by exact_mod_cast p.property.pos) hmax
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hK]; ring

private theorem coincidence_card {lambda Y T₀ : ℝ} (hY : 1 < Y)
    {e e' : ℕ+} (he : e ∈ divisorSet (primeWindow lambda Y) (productLength Y) T₀)
    (he' : e' ∈ divisorSet (primeWindow lambda Y) (productLength Y) T₀) (hne : e ≠ e')
    (S : Finset Nat.Primes) (hS : S ⊆ primeWindow lambda Y)
    (hd : ∀ p ∈ S, (p.val : ℤ) ∣ ((e : ℕ) : ℤ) - ((e' : ℕ) : ℤ)) :
    (S.card : ℝ) ≤ windowExponent lambda * (productLength Y : ℝ) := by
  let d := ((e : ℕ) - (e' : ℕ) : ℤ).natAbs
  have hd₀ : 0 < d := by
    apply Int.natAbs_pos.mpr
    intro h
    exact hne (PNat.eq (by exact_mod_cast sub_eq_zero.mp h))
  have hdiv (p : Nat.Primes) (hp : p ∈ S) : p.val ∣ d :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hd p hp))
  have hD : (∏ p ∈ S, p.val) ∣ d := by
    let f : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : S.map f ⊆ d.primeFactors := by
      intro n hn
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hn
      exact Nat.mem_primeFactors.mpr ⟨p.property, hdiv p hp, hd₀.ne'⟩
    have hprod : (∏ p ∈ S.map f, p) ∣ ∏ n ∈ d.primeFactors, n :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [Finset.prod_map] at hprod
    exact (show (∏ p ∈ S, p.val) ∣ ∏ n ∈ d.primeFactors, n from hprod).trans
      (Nat.prod_primeFactors_dvd d)
  have hle : (d : ℝ) ≤ max ((e : ℕ) : ℝ) ((e' : ℕ) : ℝ) := by
    have h : (d : ℤ) = |((e : ℕ) : ℤ) - ((e' : ℕ) : ℤ)| := Int.natCast_natAbs _
    have h' := congrArg (fun t : ℤ => (t : ℝ)) h
    push_cast at h'
    rw [h']
    exact abs_le.mpr ⟨by linarith [le_max_right ((e : ℕ) : ℝ) ((e' : ℕ) : ℝ),
      show (0 : ℝ) ≤ (e : ℕ) by positivity], by
        linarith [le_max_left ((e : ℕ) : ℝ) ((e' : ℕ) : ℝ),
          show (0 : ℝ) ≤ (e' : ℕ) by positivity]⟩
  have hlogd : Real.log (d : ℝ) ≤ windowExponent lambda * (productLength Y : ℝ) * Real.log Y := by
    apply (Real.log_le_log (by exact_mod_cast hd₀) hle).trans
    rcases le_total ((e : ℕ) : ℝ) ((e' : ℕ) : ℝ) with h | h
    · rw [max_eq_right h]
      exact log_divisor_bound hY e' he'
    · rw [max_eq_left h]
      exact log_divisor_bound hY e he
  apply (le_of_mul_le_mul_right ?_ (Real.log_pos hY))
  calc
    (S.card : ℝ) * Real.log Y = ∑ p ∈ S, Real.log Y := by simp
    _ ≤ ∑ p ∈ S, Real.log (p.val : ℝ) := by
      exact Finset.sum_le_sum fun p hp => Real.log_le_log (by linarith)
        (((AffineCentre.mem_primeWindow lambda Y p).mp (hS hp)).1.le)
    _ = Real.log ((∏ p ∈ S, p.val : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod (fun p _ => Nat.cast_ne_zero.mpr p.property.ne_zero)]
    _ ≤ Real.log (d : ℝ) := Real.log_le_log
      (by exact_mod_cast (Finset.prod_pos (s := S) (f := Subtype.val) fun p _ => p.property.pos))
      (by exact_mod_cast Nat.le_of_dvd hd₀ hD)
    _ ≤ _ := hlogd

private theorem abs_prod_sub_le_sum {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, f i ∈ Icc 0 1) (hg : ∀ i ∈ S, g i ∈ Icc 0 1) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, |f i - g i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hgi := hg i (Finset.mem_insert_self _ _)
    have hfs j (hj : j ∈ S) := hf j (Finset.mem_insert_of_mem hj)
    have hgs j (hj : j ∈ S) := hg j (Finset.mem_insert_of_mem hj)
    have hab : |∏ j ∈ S, f j| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun j hj => (hfs j hj).1)]
      exact Finset.prod_le_one₀ (fun j hj => (hfs j hj).1) fun j hj => (hfs j hj).2
    calc
      _ = |(f i - g i) * (∏ j ∈ S, f j) + g i * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j)| := by
        congr 1
        ring
      _ ≤ |f i - g i| * |∏ j ∈ S, f j| + |g i| * |(∏ j ∈ S, f j) - ∏ j ∈ S, g j| := by
        exact (abs_add_le _ _).trans_eq (by simp only [abs_mul])
      _ ≤ _ := by
        rw [abs_of_nonneg hgi.1]
        calc
          _ ≤ |f i - g i| * 1 + 1 * (∑ j ∈ S, |f j - g j|) :=
            add_le_add (mul_le_mul_of_nonneg_left hab (abs_nonneg _))
              (mul_le_mul (hgi.2) (ih hfs hgs) (abs_nonneg _) zero_le_one)
          _ = _ := by ring

private theorem exp_neg_difference {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have h (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      Real.exp (-s) - Real.exp (-t) ≤ t - s := by
    have h₁ : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h₂ : 1 - Real.exp (-(t - s)) ≤ t - s := by
      linarith [Real.one_sub_le_exp_neg (t - s)]
    calc
      _ = Real.exp (-s) * (1 - Real.exp (-(t - s))) := by
        rw [mul_sub, mul_one, ← Real.exp_add, show -s + -(t - s) = -t by ring]
      _ ≤ 1 * (t - s) := mul_le_mul h₁ h₂
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) zero_le_one
      _ = _ := one_mul _
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    exact (h x y hx hxy).trans_eq (by ring)
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith [h y x hy hyx]

private theorem miss_product_error {Y m β : ℝ} (hY : 4 < Y) (hm : m ∈ Icc 1 2)
    (hβ : 0 ≤ β) (Q D C : Finset Nat.Primes) (k : Nat.Primes → ℝ)
    (hp : ∀ p ∈ Q, Y < (p.val : ℝ))
    (hk : ∀ p ∈ Q, k p ∈ Icc 1 m) (hC : ∀ p ∈ Q, p ∉ C → k p = m) :
    |(∏ p ∈ Q \ D, (1 - k p / ((p.val : ℝ) - 1))) - Real.exp (-m * β)| ≤
      6 / (Y - 1) * reciprocalSum Q +
        (D.card : ℝ) * (2 / Y) + (C.card : ℝ) / (Y - 1) +
        2 * |reciprocalSum Q - β| := by
  classical
  have hY0 : 0 < Y := by linarith
  have hdenY : 0 < Y - 1 := by linarith
  let f (p : Nat.Primes) : ℝ :=
    if p ∈ D then 1 else 1 - k p / ((p.val : ℝ) - 1)
  let g (p : Nat.Primes) : ℝ := Real.exp (- (m / p.val))
  have hf (p : Nat.Primes) (hpQ : p ∈ Q) : f p ∈ Icc 0 1 := by
    by_cases hd : p ∈ D
    · simp [f, hd]
    · have hh := hp p hpQ
      have hh' := hk p hpQ
      have hden : 0 < (p.val : ℝ) - 1 := by linarith
      simp only [f, hd, ite_false, mem_Icc, sub_nonneg, sub_le_self_iff]
      exact ⟨(div_le_one hden).mpr (by linarith [hh'.2, hm.2]), by
        exact div_nonneg (by linarith [hh'.1]) hden.le⟩
  have hg (p : Nat.Primes) (hpQ : p ∈ Q) : g p ∈ Icc 0 1 := by
    have hh := hp p hpQ
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg (by linarith [hm.1]) (by linarith)))⟩
  have per_prime (p : Nat.Primes) (hpQ : p ∈ Q) :
      |f p - g p| ≤ 6 / (Y - 1) * (p.val : ℝ)⁻¹ +
        (if p ∈ D then 2 / Y else 0) + (if p ∈ C then 1 / (Y - 1) else 0) := by
    have hh := hp p hpQ
    have hp0 : 0 < (p.val : ℝ) := by linarith
    have hden : 0 < (p.val : ℝ) - 1 := by linarith
    have hm0 : 0 ≤ m := by linarith [hm.1]
    have hk0 : 0 ≤ k p := by linarith [(hk p hpQ).1]
    have hx0 : 0 ≤ m / (p.val : ℝ) := div_nonneg hm0 hp0.le
    have hx1 : m / (p.val : ℝ) ≤ 1 := (div_le_one hp0).mpr (by linarith [hm.2])
    have ha : |(1 - m / (p.val : ℝ)) - g p| ≤ (m / (p.val : ℝ)) ^ 2 := by
      have h := Real.exp_bound (x := -(m / (p.val : ℝ))) (by simpa [abs_of_nonneg hx0]) (n := 2)
        (by decide)
      norm_num [Finset.sum_range_succ] at h
      rw [abs_sub_comm]
      rw [show 1 - m / (p.val : ℝ) = 1 + -(m / (p.val : ℝ)) by ring]
      exact h.trans (by nlinarith [sq_nonneg (m / (p.val : ℝ))])
    have hterm : (m / (p.val : ℝ)) ^ 2 ≤ (4 / (Y - 1)) * (p.val : ℝ)⁻¹ := by
      rw [div_pow, pow_two (p.val : ℝ), ← div_div, ← div_eq_mul_inv]
      apply div_le_div_of_nonneg_right _ hp0.le
      exact (div_le_div_of_nonneg_right (by nlinarith [hm.2]) hp0.le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
    have hdenY : 0 < Y - 1 := by linarith
    have hY0 : 0 < Y := by linarith
    by_cases hd : p ∈ D
    · have hl : 1 - g p ≤ m / (p.val : ℝ) := by
        linarith [Real.one_sub_le_exp_neg (m / (p.val : ℝ))]
      rw [show f p = 1 by simp [f, hd], abs_of_nonneg (sub_nonneg.mpr (hg p hpQ).2)]
      simp only [hd, ite_true]
      have hm' : m / (p.val : ℝ) ≤ 2 / Y :=
        div_le_div_of_nonneg_right hm.2 hp0.le |>.trans
          (div_le_div_of_nonneg_left (by norm_num) (by linarith) hh.le)
      have hnon : 0 ≤ if p ∈ C then 1 / (Y - 1) else 0 := by split <;> positivity
      linarith [hl.trans hm', show 0 ≤ 6 / (Y - 1) * (p.val : ℝ)⁻¹ by positivity]
    · have hstep : |f p - (1 - m / (p.val : ℝ))| ≤
          2 / (Y - 1) * (p.val : ℝ)⁻¹ + (if p ∈ C then 1 / (Y - 1) else 0) := by
        have hrepr : f p - (1 - m / (p.val : ℝ)) =
            (m - k p) / ((p.val : ℝ) - 1) -
              (m / ((p.val : ℝ) - 1)) * (p.val : ℝ)⁻¹ := by
          simp only [f, hd, ite_false]
          field_simp [hp0.ne', hden.ne']
          ring
        rw [hrepr, abs_sub_comm]
        apply (abs_sub _ _).trans
        rw [abs_of_nonneg (by positivity : 0 ≤ _ * (p.val : ℝ)⁻¹),
          abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hk p hpQ).2) hden.le)]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            ((div_le_div_of_nonneg_right hm.2 hden.le).trans
              (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))) (by positivity)
        · by_cases hc : p ∈ C
          · simp only [hc, ite_true]
            exact (div_le_div_of_nonneg_right (by linarith [(hk p hpQ).1, hm.2]) hden.le).trans
              (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
          · simp [hc, hC p hpQ hc]
      have htri : |f p - g p| ≤ |f p - (1 - m / (p.val : ℝ))| +
          |(1 - m / (p.val : ℝ)) - g p| := abs_sub_le _ _ _
      simp only [hd, ite_false, add_zero]
      have he : 2 / (Y - 1) * (p.val : ℝ)⁻¹ + 4 / (Y - 1) * (p.val : ℝ)⁻¹ =
          6 / (Y - 1) * (p.val : ℝ)⁻¹ := by ring
      linarith [ha.trans hterm]
  have hsum (S : Finset Nat.Primes) {a : ℝ} (ha : 0 ≤ a) :
      (∑ p ∈ Q, if p ∈ S then a else 0) ≤ (S.card : ℝ) * a := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hs : Q.filter (· ∈ S) ⊆ S := fun p hp => (Finset.mem_filter.mp hp).2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hs) ha
  have hprodF : ∏ p ∈ Q, f p = ∏ p ∈ Q \ D, (1 - k p / ((p.val : ℝ) - 1)) := by
    rw [← Finset.prod_subset Finset.sdiff_subset
      (fun p hpQ hp => show f p = 1 by simp [f, show p ∈ D by
        by_contra hn; exact hp (Finset.mem_sdiff.mpr ⟨hpQ, hn⟩)])]
    exact Finset.prod_congr rfl (fun p hp => by simp [f, (Finset.mem_sdiff.mp hp).2])
  have hprodG : ∏ p ∈ Q, g p = Real.exp (-m * reciprocalSum Q) := by
    simp only [g, ← Real.exp_sum, reciprocalSum, Finset.mul_sum, 
      div_eq_mul_inv, neg_mul]
  rw [← hprodF]
  apply (abs_sub_le _ (∏ p ∈ Q, g p) _).trans
  apply add_le_add
  · apply (abs_prod_sub_le_sum Q f g hf hg).trans
    apply (Finset.sum_le_sum per_prime).trans
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, reciprocalSum]
    exact add_le_add (add_le_add_right (hsum D (a := 2 / Y) (by positivity)) _) (by
      simpa only [div_eq_mul_inv, one_mul] using hsum C (show 0 ≤ 1 / (Y - 1) by positivity))
  · rw [hprodG, neg_mul, neg_mul]
    apply (exp_neg_difference (mul_nonneg (by linarith [hm.1])
      (Finset.sum_nonneg fun _ _ => by positivity)) (mul_nonneg (by linarith [hm.1]) hβ)).trans
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith [hm.1] : 0 ≤ m)]
    exact mul_le_mul_of_nonneg_right hm.2 (abs_nonneg _)

private theorem beta_nonnegative (lambda : ℝ) (r : ℕ) (hl : 0 ≤ lambda) :
    0 ≤ beta lambda r := by
  unfold beta
  positivity

private theorem uniformMisses (lambda : ℝ) {r : ℕ} (readings : Fin r → Reading)
    (hl : 10 < lambda) (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ Y : ℝ in atTop,
      let P := primeWindow lambda Y
      let b := cutoffCount lambda
      let β := beta lambda r
      ∀ (partition : PrimePartition P r (extraCount lambda)),
        (∀ i, |reciprocalSum (partition.groups i) - β| < δ) →
        ∀ T₀ z,
          let E := divisorSet P (productLength Y) T₀
          0 < ProfiniteInt.haar (valuationFiber P z) →
          0 < eligibleCount E P b z →
          ∀ i e, e ∈ eligibleDivisors E P b z →
            let J := partition.groups i \ dividingPrimes P z
            |conditionalProbability P z (misses J (readings i.1) e) - Real.exp (-β)| < τ ∧
            ∀ e' ∈ eligibleDivisors E P b z, e ≠ e' →
              |conditionalProbability P z (misses J (readings i.1) e ∩ misses J (readings i.1) e') -
                Real.exp (-2 * β)| < τ := by
  classical
  let β := beta lambda r
  let b := cutoffCount lambda
  let A := windowExponent lambda
  have hβ : 0 ≤ β := beta_nonnegative lambda r (by linarith)
  have hA : 0 < A := Real.exp_pos _
  let δ := min 1 (τ / 8)
  refine ⟨δ, lt_min (by norm_num) (by linarith), ?_⟩
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₈ : δ ≤ τ / 8 := min_le_right _ _
  let err (Y : ℝ) := (12 * (β + 1) + 2 * b) * Y⁻¹ +
    (2 + 2 * A) * (Real.log Y / Y)
  have ht : Tendsto err atTop (𝓝 0) := by
    have hh := (tendsto_inv_atTop_zero.const_mul (12 * (β + 1) + 2 * (b : ℝ))).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (2 + 2 * A))
    simpa only [mul_zero, add_zero, id_eq] using hh
  have hreads : ∀ᶠ Y : ℝ in atTop, readingsBelow readings Y := by
    exact eventually_all.mpr (fun i => (eventually_gt_atTop _).and (eventually_gt_atTop _))
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < τ / 2 by linarith)),
    eventually_gt_atTop (4 : ℝ), hreads] with Y hsmall hY hread
  intro P b' β' partition hmass T₀ z E hpos hN i e he J
  let Q := partition.groups i
  let D := dividingPrimes P z
  let K := productLength Y
  have hP : ∀ p ∈ Q, Y < (p.val : ℝ) := fun p hp =>
    ((AffineCentre.mem_primeWindow lambda Y p).mp (group_subset partition i hp)).1
  have hQ₁ : reciprocalSum Q ≤ β + 1 := by
    have h := (abs_lt.mp (hmass i)).2
    change reciprocalSum Q - β < δ at h
    linarith
  have hQ₀ : 0 ≤ reciprocalSum Q := Finset.sum_nonneg fun p _ => by positivity
  have hD : (D.card : ℝ) ≤ K + b := by
    exact_mod_cast (eligibleFiber lambda Y T₀ z z (fun _ _ => rfl)).2 hN
  have hY₀ : 0 < Y := by linarith
  have hY₁ : 0 < Y - 1 := by linarith
  have hK : (K : ℝ) ≤ Real.log Y := Nat.floor_le (Real.log_nonneg (by linarith))
  have hden : 1 / (Y - 1) ≤ 2 / Y := by
    apply (div_le_div_iff₀ hY₁ hY₀).mpr
    linarith
  have hbound (C : Finset Nat.Primes) (hC : (C.card : ℝ) ≤ A * K) :
      6 / (Y - 1) * reciprocalSum Q +
        (D.card : ℝ) * (2 / Y) + (C.card : ℝ) / (Y - 1) +
        2 * |reciprocalSum Q - β| < τ := by
    have h₁ : 6 / (Y - 1) * reciprocalSum Q ≤ 12 * (β + 1) / Y := by
      calc
        _ ≤ 6 * (2 / Y) * (β + 1) := by
          rw [← mul_one_div]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hden (by norm_num)) hQ₁ hQ₀ (by positivity)
        _ = _ := by ring
    have h₂ : (D.card : ℝ) * (2 / Y) ≤ (Real.log Y + b) * (2 / Y) :=
      mul_le_mul_of_nonneg_right (hD.trans (by linarith)) (by positivity)
    have h₃ : (C.card : ℝ) / (Y - 1) ≤ A * Real.log Y * (2 / Y) := by
      rw [← mul_one_div]
      exact mul_le_mul (hC.trans (mul_le_mul_of_nonneg_left hK hA.le)) hden
        (by positivity) (mul_nonneg hA.le (Real.log_nonneg (by linarith)))
    have h₄ : 2 * |reciprocalSum Q - β| ≤ τ / 4 := by
      linarith [hmass i]
    have hEq : 12 * (β + 1) / Y + (Real.log Y + b) * (2 / Y) +
        A * Real.log Y * (2 / Y) = err Y := by unfold err; ring
    have he' : err Y < τ / 2 := hsmall
    linarith
  obtain ⟨hone, htwo⟩ := exactMisses lambda Y T₀ readings partition i z hread (by linarith) hpos e he
  constructor
  · rw [hone]
    have h := miss_product_error hY (m := 1) (by norm_num) hβ Q D ∅ (fun _ => 1)
      hP (fun _ _ => by norm_num) (fun _ _ _ => rfl)
    have hb := hbound ∅ (by simp; positivity)
    simpa only [neg_mul, one_mul] using h.trans_lt hb
  · intro e' he' hne
    rw [htwo e' he' hne]
    let C := Q.filter fun p => (p.val : ℤ) ∣ ((e : ℕ) : ℤ) - ((e' : ℕ) : ℤ)
    have hC : (C.card : ℝ) ≤ A * K :=
      coincidence_card (by linarith) (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he').1 hne
        C (fun p hp => group_subset partition i (Finset.mem_filter.mp hp).1)
        (fun p hp => (Finset.mem_filter.mp hp).2)
    let k (p : Nat.Primes) : ℝ := if (p.val : ℤ) ∣ ((e : ℕ) : ℤ) - ((e' : ℕ) : ℤ) then 1 else 2
    have hk (p : Nat.Primes) (hp : p ∈ Q) : k p ∈ Icc 1 2 := by unfold k; split <;> norm_num
    have hC' (p : Nat.Primes) (hp : p ∈ Q) (hn : p ∉ C) : k p = 2 :=
      ite_eq_right (fun hd => hn (Finset.mem_filter.mpr ⟨hp, hd⟩))
    exact (miss_product_error hY (by norm_num) hβ Q D C k hP hk hC').trans_lt (hbound C hC)

private theorem measurableSet_valuationFiber (P : Finset Nat.Primes) (z : ProfiniteInt) :
    MeasurableSet (valuationFiber P z) := by
  have he : valuationFiber P z = ⋂ p ∈ P,
      (fun t : ProfiniteInt => t p) ⁻¹' {x | valuation p.val x = valuation p.val (z p)} := by
    ext t
    simp [valuationFiber, CodingWeightSpec.valuation]
  rw [he]
  exact Finset.measurableSet_biInter _ fun p _ =>
    (measurableSet_localValuation p _).preimage (measurable_pi_apply p)

private def fiberLaw (P : Finset Nat.Primes) (z : ProfiniteInt) : Measure ProfiniteInt :=
  cond ProfiniteInt.haar (valuationFiber P z)

private theorem fiberLaw_probability {P : Finset Nat.Primes} {z : ProfiniteInt}
    (hpos : 0 < ProfiniteInt.haar (valuationFiber P z)) : IsProbabilityMeasure (fiberLaw P z) :=
  cond_isProbabilityMeasure hpos.ne'

private theorem fiberLaw_real (P : Finset Nat.Primes) (z : ProfiniteInt) (S : Set ProfiniteInt) :
    (fiberLaw P z).real S = conditionalProbability P z S := by
  rw [fiberLaw, measureReal_def, cond_apply (measurableSet_valuationFiber P z)]
  simp only [conditionalProbability, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv, mul_comm]

private theorem fiberLaw_integral (P : Finset Nat.Primes) (z : ProfiniteInt) (f : ProfiniteInt → ℝ) :
    ∫ t, f t ∂fiberLaw P z = conditionalMean P z f := by
  simp only [fiberLaw, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    conditionalMean, measureReal_def, div_eq_mul_inv, mul_comm]

private theorem ae_mem_valuationFiber (P : Finset Nat.Primes) (z : ProfiniteInt) :
    ∀ᵐ t ∂fiberLaw P z, t ∈ valuationFiber P z := by
  rw [ae_iff]
  have he : {t : ProfiniteInt | t ∉ valuationFiber P z} = (valuationFiber P z)ᶜ := rfl
  rw [he, fiberLaw, cond_apply (measurableSet_valuationFiber P z), inter_compl_self, measure_empty,
    mul_zero]

private def residueRectangle (J : Finset Nat.Primes)
    (S : (p : Nat.Primes) → Finset (ZMod (p.val ^ 1))) : Set ProfiniteInt :=
  {t | ∀ p ∈ J, localResidue p (t p) ∈ S p}

private theorem measurableSet_residueRectangle (J : Finset Nat.Primes)
    (S : (p : Nat.Primes) → Finset (ZMod (p.val ^ 1))) : MeasurableSet (residueRectangle J S) := by
  have he : residueRectangle J S = ⋂ p ∈ J,
      (fun t : ProfiniteInt => localResidue p (t p)) ⁻¹' (S p : Set _) := by
    ext t
    simp [residueRectangle]
  rw [he]
  exact Finset.measurableSet_biInter J fun p _ => (S p).measurableSet.preimage
    ((measurable_localResidue p).comp (measurable_pi_apply p))

private abbrev rectangleSpace (J : Finset Nat.Primes) : MeasurableSpace ProfiniteInt :=
  MeasurableSpace.generateFrom (range (residueRectangle J))

private theorem rectangleSpace_le (J : Finset Nat.Primes) :
    rectangleSpace J ≤ (inferInstance : MeasurableSpace ProfiniteInt) :=
  MeasurableSpace.generateFrom_le (by
    rintro _ ⟨S, rfl⟩
    exact measurableSet_residueRectangle J S)

private theorem iIndep_rectangleSpace {ι : Type*} (P : Finset Nat.Primes) (z : ProfiniteInt)
    (hpos : 0 < ProfiniteInt.haar (valuationFiber P z))
    (J : ι → Finset Nat.Primes) (hJ : ∀ i, J i ⊆ P \ dividingPrimes P z)
    (hd : Pairwise fun i j => Disjoint (J i) (J j)) :
    iIndep (fun i => rectangleSpace (J i)) (fiberLaw P z) := by
  classical
  let μ := fiberLaw P z
  let : IsProbabilityMeasure μ := fiberLaw_probability hpos
  refine iIndepSets.iIndep (fun i => rectangleSpace_le (J i))
    (fun i => range (residueRectangle (J i))) ?_ (fun _ => rfl) ?_
  · rintro i _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _
    refine ⟨fun p => S p ∩ T p, ?_⟩
    ext t
    simp [residueRectangle, forall_and]
  · rw [iIndepSets_iff]
    intro I F hF
    choose S hS using hF
    let T (p : Nat.Primes) : Finset (ZMod (p.val ^ 1)) :=
      if h : ∃ i ∈ I, p ∈ J i then S h.choose h.choose_spec.1 p else Finset.univ
    have hmask (i : ι) (hi : i ∈ I) (p : Nat.Primes) (hp : p ∈ J i) :
        T p = S i hi p := by
      have h : ∃ i ∈ I, p ∈ J i := ⟨i, hi, hp⟩
      have heq : h.choose = i := by
        by_contra hn
        exact Finset.disjoint_left.mp (hd hn) h.choose_spec.2 hp
      simp only [T, dite_eq_left h]
      subst i
      rfl
    have hsets : (⋂ i ∈ I, F i) = residueRectangle (I.biUnion J) T := by
      ext t
      simp only [mem_iInter, residueRectangle, mem_ofPred_eq, Finset.mem_biUnion]
      constructor
      · intro hh p hp
        obtain ⟨i, hi, hp⟩ := hp
        rw [hmask i hi p hp]
        have hh' : t ∈ residueRectangle (J i) (S i hi) := (hS i hi).symm ▸ hh i hi
        exact hh' p hp
      · intro hh i hi
        rw [← hS i hi]
        intro p hp
        rw [← hmask i hi p hp]
        exact hh p ⟨i, hi, hp⟩
    have hsub : I.biUnion J ⊆ P \ dividingPrimes P z := by
      intro p hp
      obtain ⟨i, _, hp⟩ := Finset.mem_biUnion.mp hp
      exact hJ i hp
    have hrect (U : Finset Nat.Primes) (B : (p : Nat.Primes) → Finset (ZMod (p.val ^ 1)))
        (hU : U ⊆ P \ dividingPrimes P z) :
        μ.real (residueRectangle U B) =
          ∏ p ∈ U, (((B p).erase 0).card : ℝ) / ((p.val : ℝ) - 1) :=
      (fiberLaw_real P z _).trans (conditionalResidues P z U B hpos hU)
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
      (ENNReal.prod_ne_top fun _ _ => measure_ne_top μ _)).mp
    change μ.real (⋂ i ∈ I, F i) = (∏ i ∈ I, μ (F i)).toReal
    rw [ENNReal.toReal_prod, hsets, hrect _ _ hsub, Finset.prod_biUnion]
    · apply Finset.prod_congr rfl
      intro i hi
      rw [← hS i hi]
      change _ = μ.real (residueRectangle (J i) (S i hi))
      rw [hrect _ _ (hJ i)]
      exact Finset.prod_congr rfl fun p hp => by rw [hmask i hi p hp]
    · exact fun _ _ _ _ hij => hd hij

private theorem measurableSet_misses_group (J : Finset Nat.Primes) (a : Reading) (e : ℕ+) :
    MeasurableSet[rectangleSpace J] (misses J a e) := by
  classical
  apply MeasurableSpace.measurableSet_generateFrom
  let S (p : Nat.Primes) : Finset (ZMod (p.val ^ 1)) :=
    Finset.univ.filter fun x =>
      ((a.slope : ℕ) : ZMod (p.val ^ 1)) * x +
        (a.intercept : ZMod (p.val ^ 1)) * ((e : ℕ) : ZMod (p.val ^ 1)) ≠ 0
  refine ⟨S, ?_⟩
  ext t
  unfold residueRectangle misses
  simp only [mem_ofPred_eq]
  exact forall₂_congr fun p _ => by
    rw [primeDivides_iff]
    change _ ↔ localResidue p (((a.slope : ℕ) : PrimeIntegers p) * t p +
      (a.intercept : PrimeIntegers p) * ((e : ℕ) : PrimeIntegers p)) ≠ 0
    simp [S]

private theorem mem_group_hit_iff {P : Finset Nat.Primes} {r h : ℕ}
    (part : PrimePartition P r h) (readings : Fin r → Reading)
    (z t : ProfiniteInt) (ht : t ∈ valuationFiber P z) (e : ℕ+)
    (he : ProfiniteInt.Divides (e : ℕ) t) :
    divisionHit part readings e t ↔
      ∀ i, t ∈ (misses (part.groups i \ dividingPrimes P z) (readings i.1) e)ᶜ := by
  classical
  unfold divisionHit
  simp only [he, true_and, mem_compl_iff, misses, mem_ofPred_eq, not_forall, not_not]
  refine forall_congr' fun i => ?_
  simp only [Finset.mem_sdiff]
  refine exists_congr fun p => ?_
  by_cases hp : p ∈ part.groups i
  · have hP := group_subset part i hp
    have hD : p ∈ dividingPrimes P z ↔ primeDivides p t := by
      have h := ht p hP
      simp only [dividingPrimes, Finset.mem_filter, hP, true_and]
      rw [← h]
      exact (AffineCentreSpec.valuation_ge_one_iff_local p t).trans (primeDivides_iff p t).symm
    simp [hp, hD]
  · simp [hp]

private theorem measureReal_unit_interval {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set Ω) : μ.real S ∈ Icc 0 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (subset_univ S)).trans_eq probReal_univ⟩

private theorem conditionalGateMoments {lambda Y T₀ : ℝ} {r : ℕ}
    (partition : PrimePartition (primeWindow lambda Y) r (extraCount lambda))
    (readings : Fin r → Reading) (z : ProfiniteInt) {τ : ℝ}
    (hl : 0 ≤ lambda) :
    let P := primeWindow lambda Y
    let E := divisorSet P (productLength Y) T₀
    let b := cutoffCount lambda
    let β := beta lambda r
    let c := gateConstant lambda r
    let g := (r * extraCount lambda : ℕ)
    (hpos : 0 < ProfiniteInt.haar (valuationFiber P z)) →
    (∀ i e, e ∈ eligibleDivisors E P b z →
      let J := partition.groups i \ dividingPrimes P z
      |conditionalProbability P z (misses J (readings i.1) e) - Real.exp (-β)| < τ ∧
      ∀ e' ∈ eligibleDivisors E P b z, e ≠ e' →
        |conditionalProbability P z (misses J (readings i.1) e ∩ misses J (readings i.1) e') -
          Real.exp (-2 * β)| < τ) →
    ∀ e ∈ eligibleDivisors E P b z,
      |conditionalMean P z (divisionGate partition readings e) - c| ≤ g * τ ∧
      ∀ e' ∈ eligibleDivisors E P b z, e ≠ e' →
        |conditionalMean P z (fun t => divisionGate partition readings e t *
            divisionGate partition readings e' t) - c ^ 2| ≤ g * (3 * τ) := by
  classical
  intro P E b β c g hpos herr e he
  let μ := fiberLaw P z
  let : IsProbabilityMeasure μ := fiberLaw_probability hpos
  let I := Fin r × Fin (extraCount lambda)
  let J (i : I) := partition.groups i \ dividingPrimes P z
  let M (i : I) (d : ℕ+) := misses (J i) (readings i.1) d
  let H (d : ℕ+) : Set ProfiniteInt := ⋂ i, (M i d)ᶜ
  let B := 1 - Real.exp (-β)
  have hB : B ∈ Icc 0 1 := by
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (beta_nonnegative lambda r hl))), sub_le_self _ (Real.exp_pos _).le⟩
  have hB₂ : B ^ 2 ∈ Icc 0 1 :=
    ⟨sq_nonneg _, pow_le_one₀ hB.1 hB.2⟩
  have hJ (i : I) : J i ⊆ P \ dividingPrimes P z :=
    Finset.sdiff_subset_sdiff (group_subset partition i) (Finset.Subset.refl _)
  have hdisj : Pairwise fun i j => Disjoint (J i) (J j) := by
    intro i j hij
    exact (partition.disjoint hij).mono Finset.sdiff_subset Finset.sdiff_subset
  have hind := iIndep_rectangleSpace P z hpos J hJ hdisj
  have hMm (i : I) (d : ℕ+) : MeasurableSet[rectangleSpace (J i)] (M i d) :=
    measurableSet_misses_group (J i) _ _
  have hM (i : I) (d : ℕ+) : MeasurableSet (M i d) := rectangleSpace_le _ _ (hMm i d)
  have hH (d : ℕ+) : MeasurableSet (H d) := MeasurableSet.iInter fun i => (hM i d).compl
  have hgate (d : ℕ+) (hd : d ∈ eligibleDivisors E P b z) :
      divisionGate partition readings d =ᵐ[μ] (H d).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_mem_valuationFiber P z] with t ht
    have hEq := (eligibleFiber lambda Y T₀ z t ht).1
    have hdt : d ∈ eligibleDivisors E P b t := hEq.symm ▸ hd
    have hHit : divisionHit partition readings d t ↔ t ∈ H d := by
      rw [mem_iInter]
      exact mem_group_hit_iff partition readings z t ht d (eligible_divides hdt)
    by_cases hx : t ∈ H d
    · simp [divisionGate, hHit.mpr hx, hx]
    · have hn : ¬ divisionHit partition readings d t := fun hh => hx (hHit.mp hh)
      simp [divisionGate, hn, hx]
  have hprod (F : I → Set ProfiniteInt) (hF : ∀ i, MeasurableSet[rectangleSpace (J i)] (F i)) :
      μ.real (⋂ i, F i) = ∏ i, μ.real (F i) := by
    change (μ (⋂ i, F i)).toReal = _
    rw [hind.meas_iInter hF, ENNReal.toReal_prod]
    rfl
  have hfirst (d : ℕ+) (hd : d ∈ eligibleDivisors E P b z) (i : I) :
      |μ.real (M i d) - Real.exp (-β)| < τ := by
    rw [fiberLaw_real]
    exact (herr i d hd).1
  have hc : c = B ^ g := rfl
  have hcard : Fintype.card I = g := by simp [I, g]
  constructor
  · rw [← fiberLaw_integral, integral_congr_ae (hgate e he)]
    have hi : ∫ t, (H e).indicator (fun _ => (1 : ℝ)) t ∂μ = μ.real (H e) :=
      integral_indicator_one (hH e)
    rw [hi]
    change |μ.real (⋂ i, (M i e)ᶜ) - c| ≤ _
    have hconst : (∏ _i : I, B) = c := by rw [hc, Finset.prod_const, Finset.card_univ, hcard]
    rw [hprod _ (fun i => (hMm i e).compl), ← hconst]
    exact (abs_prod_sub_le_sum Finset.univ _ _ (fun i _ => measureReal_unit_interval μ _)
      (fun _ _ => hB)).trans (by
        have hsum : (∑ _i : I, τ) = (g : ℝ) * τ := by simp [hcard, nsmul_eq_mul]
        rw [← hsum]
        apply Finset.sum_le_sum
        intro i _
        rw [probReal_compl_eq_one_sub (hM i e)]
        change |1 - μ.real (M i e) - (1 - Real.exp (-β))| ≤ τ
        rw [show 1 - μ.real (M i e) - (1 - Real.exp (-β)) =
          -(μ.real (M i e) - Real.exp (-β)) by ring, abs_neg]
        exact (hfirst e he i).le)
  · intro e' he' hne
    have hprodGate : (fun t => divisionGate partition readings e t * divisionGate partition readings e' t) =ᵐ[μ]
        (H e ∩ H e').indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hgate e he, hgate e' he'] with t h₁ h₂
      rw [h₁, h₂]
      by_cases hte : t ∈ H e <;> by_cases hte' : t ∈ H e' <;> simp [hte, hte']
    have hinter : H e ∩ H e' = ⋂ i, ((M i e)ᶜ ∩ (M i e')ᶜ) := by
      ext t
      simp [H, forall_and]
    have hc₂ : c ^ 2 = (B ^ 2) ^ g := by rw [hc, ← pow_mul, ← pow_mul, mul_comm]
    have hi : ∫ t, (H e ∩ H e').indicator (fun _ => (1 : ℝ)) t ∂μ = μ.real (H e ∩ H e') :=
      integral_indicator_one ((hH e).inter (hH e'))
    have hconst : (∏ _i : I, B ^ 2) = c ^ 2 := by rw [hc₂, Finset.prod_const, Finset.card_univ, hcard]
    rw [← fiberLaw_integral, integral_congr_ae hprodGate, hi,
      hinter, hprod _ (fun i => (hMm i e).compl.inter (hMm i e').compl), ← hconst]
    exact (abs_prod_sub_le_sum Finset.univ _ _ (fun i _ => measureReal_unit_interval μ _)
      (fun _ _ => hB₂)).trans (by
        have hsum : (∑ _i : I, 3 * τ) = (g : ℝ) * (3 * τ) := by simp [hcard, nsmul_eq_mul]
        rw [← hsum]
        apply Finset.sum_le_sum
        intro i _
        have hMpair : μ.real ((M i e)ᶜ ∩ (M i e')ᶜ) =
            1 - μ.real (M i e) - μ.real (M i e') + μ.real (M i e ∩ M i e') := by
          rw [← compl_union, probReal_compl_eq_one_sub ((hM i e).union (hM i e'))]
          linarith [measureReal_union_add_inter (μ := μ) (s := M i e) (hM i e')]
        rw [hMpair]
        have he2 : Real.exp (-2 * β) = Real.exp (-β) ^ 2 := by
          rw [pow_two, ← Real.exp_add]
          congr 1
          ring
        have hee := hfirst e he i
        have hee' := hfirst e' he' i
        have hp : |μ.real (M i e ∩ M i e') - Real.exp (-2 * β)| < τ := by
          rw [fiberLaw_real]
          exact (herr i e he).2 e' he' hne
        simp only [abs_lt] at hee hee' hp
        apply (abs_le.mpr ⟨?_, ?_⟩)
        all_goals
          rw [he2] at hp
          unfold B
          linarith [hee.1, hee.2, hee'.1, hee'.2, hp.1, hp.2])

private theorem squared_average_bound {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Finset ι) (hS : S.Nonempty)
    (X : ι → Ω → ℝ) (hXm : ∀ i ∈ S, Measurable (X i))
    (hX : ∀ i ∈ S, ∀ x, X i x ∈ Icc 0 1)
    (c η : ℝ) (hc : c ∈ Icc 0 1) (hη : 0 ≤ η)
    (h₁ : ∀ i ∈ S, |(∫ x, X i x ∂μ) - c| ≤ η)
    (h₂ : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |(∫ x, X i x * X j x ∂μ) - c ^ 2| ≤ η) :
    ∫ x, ((∑ i ∈ S, X i x) / (S.card : ℝ) - c) ^ 2 ∂μ ≤
      1 / (S.card : ℝ) + 3 * η := by
  classical
  let n : ℝ := S.card
  have hn : 0 < n := Nat.cast_pos.mpr hS.card_pos
  let Z (i : ι) (x : Ω) := X i x - c
  have hZ (i : ι) (hi : i ∈ S) (x : Ω) : |Z i x| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [(hX i hi x).1, hc.2], by linarith [(hX i hi x).2, hc.1]⟩
  have hXi (i : ι) (hi : i ∈ S) : Integrable (X i) μ :=
    Integrable.of_bound (hXm i hi).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hX i hi x).1]; exact (hX i hi x).2)
  have hZZ (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      Integrable (fun x => Z i x * Z j x) μ :=
    Integrable.of_bound (((hXm i hi).sub measurable_const).mul
      ((hXm j hj).sub measurable_const)).aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hZ i hi x) (hZ j hj x) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hXX (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      Integrable (fun x => X i x * X j x) μ :=
    Integrable.of_bound ((hXm i hi).mul (hXm j hj)).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hX i hi x).1 (hX j hj x).1)]
      exact (mul_le_mul (hX i hi x).2 (hX j hj x).2 (hX j hj x).1 zero_le_one).trans_eq (one_mul 1))
  have hoff (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) (hij : i ≠ j) :
      ∫ x, Z i x * Z j x ∂μ ≤ 3 * η := by
    have hr : (fun x => Z i x * Z j x) = fun x =>
        X i x * X j x - c * X i x - c * X j x + c ^ 2 := by funext x; unfold Z; ring
    let f₁ (x : Ω) := X i x * X j x
    let f₂ (x : Ω) := c * X i x
    let f₃ (x : Ω) := c * X j x
    have hf₁ : Integrable f₁ μ := hXX i hi j hj
    have hf₂ : Integrable f₂ μ := (hXi i hi).const_mul c
    have hf₃ : Integrable f₃ μ := (hXi j hj).const_mul c
    rw [hr]
    change (∫ x, ((f₁ - f₂ - f₃) x + (fun _ : Ω => c ^ 2) x) ∂μ) ≤ _
    rw [integral_add ((hf₁.sub hf₂).sub hf₃) (integrable_const _),
      integral_sub' (hf₁.sub hf₂) hf₃, integral_sub' hf₁ hf₂]
    unfold f₁ f₂ f₃
    rw [integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    have hmain := (abs_le.mp (h₂ i hi j hj hij)).2
    have hlow₁ := (abs_le.mp (h₁ i hi)).1
    have hlow₂ := (abs_le.mp (h₁ j hj)).1
    nlinarith [mul_le_mul_of_nonneg_left hlow₁ hc.1, mul_le_mul_of_nonneg_left hlow₂ hc.1,
      mul_le_mul_of_nonneg_right hc.2 hη]
  have hdiag (i : ι) (hi : i ∈ S) : ∫ x, Z i x * Z i x ∂μ ≤ 1 := by
    have h := integral_mono (hZZ i hi i hi) (integrable_const (1 : ℝ)) (fun x => show Z i x * Z i x ≤ 1 by
      simpa only [← pow_two, sq_abs] using pow_le_one₀ (abs_nonneg (Z i x)) (hZ i hi x) (n := 2))
    simpa [probReal_univ] using h
  have heq (x : Ω) : ((∑ i ∈ S, X i x) / n - c) ^ 2 =
      n⁻¹ ^ 2 * ∑ i ∈ S, ∑ j ∈ S, Z i x * Z j x := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← pow_two, ← mul_pow]
    congr 1
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    change _ = n⁻¹ * ((∑ i ∈ S, X i x) - n * c)
    field_simp [hn.ne']
  change ∫ x, ((∑ i ∈ S, X i x) / n - c) ^ 2 ∂μ ≤ 1 / n + 3 * η
  simp_rw [heq]
  rw [integral_const_mul, integral_finsetSum _ (fun i hi =>
    integrable_finsetSum _ (fun j hj => hZZ i hi j hj))]
  have hDouble :
      (∑ i ∈ S, ∫ x, ∑ j ∈ S, Z i x * Z j x ∂μ) =
        ∑ i ∈ S, ∑ j ∈ S, ∫ x, Z i x * Z j x ∂μ := by
    apply Finset.sum_congr rfl
    intro i hi
    exact integral_finsetSum S (fun j hj => hZZ i hi j hj)
  rw [hDouble]
  have hrow (i : ι) (hi : i ∈ S) :
      (∑ j ∈ S, ∫ x, Z i x * Z j x ∂μ) ≤ 1 + n * (3 * η) := by
    rw [← Finset.sum_erase_add _ _ hi]
    have hb : (∑ j ∈ S.erase i, ∫ x, Z i x * Z j x ∂μ) ≤ ∑ _j ∈ S.erase i, 3 * η :=
      Finset.sum_le_sum fun j hj => hoff i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
    simp only [Finset.sum_const, nsmul_eq_mul] at hb
    have hcard : ((S.erase i).card : ℝ) ≤ n := Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset i S))
    linarith [hdiag i hi, hb.trans (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 3 * η))]
  calc
    _ ≤ n⁻¹ ^ 2 * (∑ _i ∈ S, (1 + n * (3 * η))) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow) (sq_nonneg _)
    _ = 1 / n + 3 * η := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change n⁻¹ ^ 2 * (n * (1 + n * (3 * η))) = _
      field_simp

private theorem gate_mem_Icc {P : Finset Nat.Primes} {r h : ℕ}
    (partition : PrimePartition P r h) (readings : Fin r → Reading) (e : ℕ+) (z : ProfiniteInt) :
    divisionGate partition readings e z ∈ Icc 0 1 := by
  classical
  unfold divisionGate
  split <;> simp

theorem uniformEstimates : uniformEstimatesStatement := by
  classical
  intro lambda r readings hl _ ε hε
  let g : ℝ := (r * extraCount lambda : ℕ)
  let η := ε / 4
  let τ := η / (3 * (g + 1))
  have hg : 0 ≤ g := by unfold g; positivity
  have hη : 0 < η := by unfold η; positivity
  have hτ : 0 < τ := by unfold τ; positivity
  have hte : τ < ε := by
    unfold τ
    apply (div_lt_iff₀ (by positivity)).mpr
    unfold η
    nlinarith
  have hτg : g * (3 * τ) ≤ η := by
    unfold τ
    have hp : 0 < 3 * (g + 1) := by positivity
    rw [show g * (3 * (η / (3 * (g + 1)))) = (g * 3 * η) / (3 * (g + 1)) by ring]
    exact (div_le_iff₀ hp).mpr (by nlinarith)
  obtain ⟨δ, hδ, hY⟩ := uniformMisses lambda readings hl τ hτ
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hY] with Y hY
  intro P K b h β c partition hmass T₀ z E N hpos hN
  have hmiss := hY partition hmass T₀ z hpos hN
  have hm := conditionalGateMoments partition readings z (by linarith) hpos hmiss
  have hmean (e : ℕ+) (he : e ∈ eligibleDivisors E P b z) :=
    (hm e he).1.trans (by nlinarith : g * τ ≤ g * (3 * τ)) |>.trans hτg
  have hpair (e : ℕ+) (he : e ∈ eligibleDivisors E P b z)
      (e' : ℕ+) (he' : e' ∈ eligibleDivisors E P b z) (hne : e ≠ e') :=
    (hm e he).2 e' he' hne |>.trans hτg
  refine ⟨fun i e he => ⟨(hmiss i e he).1.trans hte,
    fun e' he' hne => ((hmiss i e he).2 e' he' hne).trans hte⟩, ?_, ?_⟩
  · have hηε : η < ε := by unfold η; linarith
    exact fun e he => ⟨(hmean e he).trans_lt hηε,
      fun e' he' hne => (hpair e he e' he' hne).trans_lt hηε⟩
  · let μ := fiberLaw P z
    let : IsProbabilityMeasure μ := fiberLaw_probability hpos
    let S := eligibleDivisors E P b z
    let X := divisionGate partition readings
    have hc : c ∈ Icc 0 1 := by
      have hp : Real.exp (-β) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (beta_nonnegative lambda r (by linarith)))
      have h₁ : 0 ≤ 1 - Real.exp (-β) := sub_nonneg.mpr hp
      have h₂ : 1 - Real.exp (-β) ≤ 1 := sub_le_self _ (Real.exp_pos _).le
      exact ⟨pow_nonneg h₁ _, pow_le_one₀ h₁ h₂⟩
    have hb := squared_average_bound μ S (Finset.card_pos.mp hN) X
      (fun i _ => AffineGroups.measurable_divisionGate partition readings i)
      (fun i _ => gate_mem_Icc partition readings i)
      c η hc hη.le (fun e he => by rw [fiberLaw_integral]; exact hmean e he)
      (fun e he e' he' hne => by rw [fiberLaw_integral]; exact hpair e he e' he' hne)
    rw [← fiberLaw_integral, integral_congr_ae (g := fun t => ((∑ e ∈ S, X e t) / (N : ℝ) - c) ^ 2)]
    · have hSN : S.card = N := rfl
      exact hb.trans (by rw [hSN]; unfold η; linarith)
    · filter_upwards [ae_mem_valuationFiber P z] with t ht
      simp only [gateAverage, eligibleCount]
      rw [(eligibleFiber lambda Y T₀ z t ht).1]
      rfl

private theorem valuationFiber_eq (P : Finset Nat.Primes) (z : ProfiniteInt) :
    valuationFiber P z = valuationTuple P ⁻¹' {valuationTuple P z} := by
  ext t
  change (∀ p ∈ P, CodingWeightSpec.valuation p t = CodingWeightSpec.valuation p z) ↔
    valuationTuple P t = valuationTuple P z
  exact ⟨fun h => funext fun p => h p.val p.property, fun h p hp => congrFun h ⟨p, hp⟩⟩

private theorem measurable_valuationTuple (P : Finset Nat.Primes) :
    @Measurable _ _ inferInstance ⊤ (valuationTuple P) := by
  intro S _
  have he : valuationTuple P ⁻¹' S = ⋃ v : S, valuationTuple P ⁻¹' {v.val} := by
    ext t
    simp
  rw [he]
  refine MeasurableSet.iUnion fun v => ?_
  have heq : valuationTuple P ⁻¹' {v.val} = ⋂ p : P,
      (fun t : ProfiniteInt => t p.val) ⁻¹' {x | valuation p.val.val x = v.val p} := by
    ext t
    simp [valuationTuple, CodingWeightSpec.valuation, funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun p => (measurableSet_localValuation p.val _).preimage
    (measurable_pi_apply p.val)

private theorem ae_positive_valuationFiber (P : Finset Nat.Primes) :
    ∀ᵐ z ∂ProfiniteInt.haar, 0 < ProfiniteInt.haar (valuationFiber P z) := by
  rw [ae_iff]
  let Z : Set (P → WithTop ℤ) := {v | ProfiniteInt.haar (valuationTuple P ⁻¹' {v}) = 0}
  have he : {z | ¬ 0 < ProfiniteInt.haar (valuationFiber P z)} =
      ⋃ v : Z, valuationTuple P ⁻¹' {v.val} := by
    ext z
    simp [Z, valuationFiber_eq, pos_iff_ne_zero]
  rw [he]
  exact measure_iUnion_null fun v => v.property

theorem conditionalMeanVersion : conditionalMeanVersionStatement := by
  intro P
  refine ⟨ae_positive_valuationFiber P, ?_⟩
  intro f hf
  let μ := ProfiniteInt.haar
  have hm : valuationSpace P ≤ (inferInstance : MeasurableSpace ProfiniteInt) :=
    (measurable_valuationTuple P).comap_le
  let g := μ[f | valuationSpace P]
  have hg : Measurable[valuationSpace P] g := stronglyMeasurable_condExp.measurable
  filter_upwards [ae_positive_valuationFiber P] with z hz
  have hmg : MeasurableSet[valuationSpace P] (valuationFiber P z) := by
    rw [valuationFiber_eq]
    exact ⟨_, trivial, rfl⟩
  have hconst (t : ProfiniteInt) (ht : t ∈ valuationFiber P z) : g t = g z := by
    obtain ⟨S, _, hS⟩ := MeasurableSpace.measurableSet_comap.mp (hg (measurableSet_singleton (g z)))
    have hzS : z ∈ valuationTuple P ⁻¹' S := hS.symm ▸ (show z ∈ g ⁻¹' {g z} by simp)
    rw [valuationFiber_eq] at ht
    have htS : t ∈ valuationTuple P ⁻¹' S := by
      change valuationTuple P t ∈ S
      rw [show valuationTuple P t = valuationTuple P z from ht]
      exact hzS
    exact show t ∈ g ⁻¹' {g z} from hS ▸ htS
  have heq : g =ᵐ[μ.restrict (valuationFiber P z)] fun _ => g z := by
    change ∀ᵐ t ∂μ.restrict (valuationFiber P z), g t = g z
    exact (ae_restrict_iff' (hm _ hmg)).mpr (ae_of_all μ hconst)
  have hint := setIntegral_condExp hm hf hmg
  change (∫ t in valuationFiber P z, g t ∂μ) = _ at hint
  rw [integral_congr_ae heq, setIntegral_const, smul_eq_mul] at hint
  have hn : μ.real (valuationFiber P z) ≠ 0 :=
    fun h => hz.ne' ((measureReal_eq_zero_iff).mp h)
  change conditionalMean P z f = g z
  unfold conditionalMean
  exact (div_eq_iff hn).mpr (by rw [mul_comm]; exact hint.symm)

end

end OrdinaryV89.AffineConditionalHits
