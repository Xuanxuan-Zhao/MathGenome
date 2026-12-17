import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BinomialPhases
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CosetTest
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CandidateBounds
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

namespace ComplexShiftLimits

open scoped BigOperators
open CandidateBoundsSpec

private theorem iterate_difference_pow (j : ℕ) (Q : Path Circle) (m : ℕ) :
    iteratedPhaseDifference j (Q ^ m) = (iteratedPhaseDifference j Q) ^ m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change unitPhaseDifference^[j + 1] (Q ^ m) = (unitPhaseDifference^[j + 1] Q) ^ m
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change unitPhaseDifference (iteratedPhaseDifference j (Q ^ m)) =
      unitPhaseDifference (iteratedPhaseDifference j Q) ^ m
    rw [ih]
    funext n
    simp only [unitPhaseDifference, TopCoordinatesSpec.unitPhaseDifference,
      TopCoordinatesSpec.phaseDifference, Pi.pow_apply, div_pow]

private theorem leading_const (k : ℕ) (c : Circle) :
    leadingDifference (k + 1) (fun _ => c) = 1 := by
  have hc (z : Circle) : unitPhaseDifference (fun _ => z) = 1 := by
    funext n
    exact div_self' z
  change (unitPhaseDifference^[k + 1] (fun _ => c)) 0 = 1
  rw [Function.iterate_succ_apply, hc]
  have h1 : unitPhaseDifference (1 : Path Circle) = 1 := hc 1
  rw [Function.iterate_fixed h1]
  rfl

private theorem top_order_on_progression (L : ℕ+) (k : ℕ) (Q : Path Circle)
    (hQ : IsPhasePolynomial (k + 1) Q)
    (hc : ∀ n : ℤ, Q (1 + n * (L : ℕ)) = Q 1) :
    leadingDifference (k + 1) Q ^ ((L : ℕ) ^ (k + 1)) = 1 := by
  have h := (phasePolynomialProgression (k + 1) Q 1 (L : ℕ) hQ).2
  rw [show (fun n : ℤ => Q (1 + n * (L : ℕ))) = (fun _ => Q 1) from funext hc,
    leading_const] at h
  exact_mod_cast h.symm

private theorem triangle_succ (k : ℕ) :
    (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
  rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ (by decide)]

/-- Killing the top coefficient drops the degree, giving the same torsion bound as
the triangular change of binomial basis. -/
theorem coefficientBound : coefficientBoundStatement := by
  intro L k
  induction k with
  | zero =>
    intro Q hQ hc
    exact ⟨fun j hj => by omega, fun hk => by omega⟩
  | succ k ih =>
    intro Q hQ hc
    have ht := top_order_on_progression L k Q hQ hc
    let m := (L : ℕ) ^ (k + 1)
    have he : iteratedPhaseDifference (k + 1) Q = fun _ => leadingDifference (k + 1) Q := by
      funext n
      simpa only [iteratedPhaseDifference, TopCoordinatesSpec.iteratedPhaseDifference,
        unitPhaseDifference, TopCoordinatesSpec.unitPhaseDifference, phaseDifference, one_pow, zpow_one] using
        phasePolynomialStepDifference (k + 1) Q 1 n hQ
    have hdeg : IsPhasePolynomial k (Q ^ m) := by
      change iteratedPhaseDifference (k + 1) (Q ^ m) = 1
      rw [iterate_difference_pow, he]
      funext n
      exact ht
    have hconst : ∀ n : ℤ, (Q ^ m) (1 + n * (L : ℕ)) = (Q ^ m) 1 := by
      intro n
      simp only [Pi.pow_apply, hc n]
    refine ⟨fun j hj => ?_, fun _ => ht⟩
    rw [triangle_succ, pow_add, mul_comm ((L : ℕ) ^ (k * (k + 1) / 2)), pow_mul]
    by_cases h : j.val < k + 1
    · have hlow := (ih (Q ^ m) hdeg hconst).1 ⟨j.val, h⟩ hj
      change iteratedPhaseDifference j.val (Q ^ m) 1 ^ _ = 1 at hlow
      rw [iterate_difference_pow] at hlow
      exact hlow
    · have hjk : j.val = k + 1 := by omega
      change (iteratedPhaseDifference j.val Q 1 ^ _) ^ _ = 1
      rw [hjk, he]
      change (leadingDifference (k + 1) Q ^ m) ^ _ = 1
      rw [ht, one_pow]

private theorem dvd_choose_period (D k j : ℕ) (hj : 0 < j) (hjk : j ≤ k) :
    D ∣ (D * k.factorial).choose j := by
  obtain ⟨u, hu⟩ := (Nat.dvd_factorial hj hjk : j ∣ k.factorial)
  cases hn : D * k.factorial with
  | zero =>
    rw [Nat.choose_eq_zero_of_lt hj]
    exact dvd_zero D
  | succ n =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    have he := Nat.add_one_mul_choose_eq n i
    change (n + 1) * n.choose i = (n + 1).choose (i + 1) * (i + 1) at he
    have hn' : n + 1 = D * ((i + 1) * u) := hn.symm.trans (congrArg (D * ·) hu)
    have hcancel : (i + 1) * (n + 1).choose (i + 1) =
        (i + 1) * (D * (u * n.choose i)) := calc
      _ = (n + 1) * n.choose i := by rw [he, mul_comm]
      _ = _ := by rw [hn']; ring
    exact ⟨u * n.choose i, Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) hcancel⟩

private theorem signedBinomial_period_mod (D k : ℕ) (x : ℤ) (j : ℕ) (hj : j ≤ k) :
    (D : ℤ) ∣ signedBinomial (x + (D * k.factorial : ℕ)) j - signedBinomial x j := by
  rw [add_comm x, signedBinomialAdd, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ']
  simp only [Nat.sub_zero, signedBinomial, TopCoordinatesSpec.signedBinomial,
    Ring.choose_zero_right, one_mul, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hd := dvd_choose_period D k (i + 1) (by omega) (by omega)
  have hcast : (D : ℤ) ∣ ((D * k.factorial).choose (i + 1) : ℤ) := by exact_mod_cast hd
  rw [Ring.choose_natCast]
  exact dvd_mul_of_dvd_left hcast _

theorem binomialPeriod : binomialPeriodStatement := by
  intro k D A hA x
  change (∏ j : Fin (k + 1), A j ^ signedBinomial (x + (D * k.factorial : ℕ)) j.val) =
    ∏ j : Fin (k + 1), A j ^ signedBinomial x j.val
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j.val = 0
  · simp [hj, signedBinomial, TopCoordinatesSpec.signedBinomial]
  obtain ⟨u, hu⟩ := signedBinomial_period_mod D k x j.val (by have := j.isLt; omega)
  have hroot : A j ^ (D : ℤ) = 1 := by exact_mod_cast hA j (Nat.pos_of_ne_zero hj)
  have he := congrArg (fun m : ℤ => A j ^ m) hu
  simp only [zpow_sub, zpow_mul, hroot, one_zpow] at he
  exact div_eq_one.mp he

private theorem candidate_constant_on_one {B : Set Nat.Primes} {k : ℕ}
    {χ₁ χ₂ : ResidueSpec.ModelCharacter} {w₁ w₂ : Phase}
    {a : ZMod (comparisonModulus B k χ₁ χ₂ : ℕ)} {Q : Path Circle}
    (h : (a, Q) ∈ comparisonCandidates B k χ₁ χ₂ w₁ w₂) :
    ∀ n : ℤ, Q (1 + n * (comparisonModulus B k χ₁ χ₂ : ℕ)) = Q 1 := by
  intro n
  have he : ((1 + n * (comparisonModulus B k χ₁ χ₂ : ℕ) : ℤ) :
      ZMod (comparisonModulus B k χ₁ χ₂ : ℕ)) = 1 := by
    simp only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, add_zero]
  have hu : IsUnit (((1 + n * (comparisonModulus B k χ₁ χ₂ : ℕ) : ℤ)) :
      ZMod (comparisonModulus B k χ₁ χ₂ : ℕ)) := he.symm ▸ isUnit_one
  have hc := h.2.2 _ hu
  have h1 := h.2.2 1 (by simpa only [Int.cast_one] using isUnit_one)
  rw [he] at hc
  rw [Int.cast_one] at h1
  exact hc.trans h1.symm

private theorem translate_difference (j : ℕ) (Q : Path Circle) (b : ℤ) :
    iteratedPhaseDifference j (fun n => Q (b + n)) =
      fun n => iteratedPhaseDifference j Q (b + n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change unitPhaseDifference^[j + 1] (fun n => Q (b + n)) =
      fun n => (unitPhaseDifference^[j + 1] Q) (b + n)
    simp only [Function.iterate_succ_apply']
    change unitPhaseDifference (iteratedPhaseDifference j (fun n => Q (b + n))) =
      fun n => unitPhaseDifference (iteratedPhaseDifference j Q) (b + n)
    rw [ih]
    funext n
    simp only [unitPhaseDifference, TopCoordinatesSpec.unitPhaseDifference,
      TopCoordinatesSpec.phaseDifference, add_assoc]

set_option maxHeartbeats 800000 in
theorem candidateFiniteTest : candidateFiniteTestStatement := by
  intro B k χ₁ χ₂ w₁ w₂ L D M a Q
  constructor
  · intro h
    have hshift : IsPhasePolynomial k (fun n => Q (1 + n)) := by
      simpa only [mul_one] using (phasePolynomialProgression k Q 1 1 h.2.1).1
    obtain ⟨A, hA, _⟩ := (phasePolynomialExpansion k _).mp hshift
    have hcoord (j : Fin (k + 1)) : iteratedPhaseDifference j.val Q 1 = A j := by
      have he := congrFun (translate_difference j.val Q 1) 0
      rw [hA, (binomialPhaseCoordinates k A).2 j, add_zero] at he
      exact he.symm
    have hpath : Q = fun n => binomialPhase A (n - 1) := by
      funext n
      have he := congrFun hA (n - 1)
      rwa [show 1 + (n - 1) = n by omega] at he
    refine ⟨h.1, A, hpath, ?_, ?_, ?_⟩
    · have h1 := h.2.2 1 (by simpa only [Int.cast_one] using isUnit_one)
      rw [Int.cast_one] at h1
      exact (hcoord 0).symm.trans h1
    · intro j hj
      rw [← hcoord j]
      exact (coefficientBound L k Q h.2.1 (candidate_constant_on_one h)).1 j hj
    · intro n hn
      have he := h.2.2 (n.val : ℤ) (by simpa only [Int.cast_natCast] using hn)
      rw [Int.cast_natCast] at he
      exact (congrFun hpath n.val).symm.trans he
  · rintro ⟨ha, A, rfl, _, hroot, htest⟩
    refine ⟨ha, ?_, ?_⟩
    · have hp := (phasePolynomialProgression k (binomialPhase A) (-1) 1
        (binomialPhaseCoordinates k A).1).1
      simpa only [mul_one, sub_eq_add_neg, add_comm (-1 : ℤ)] using hp
    · intro n hn
      have hD : 0 < D := pow_pos L.pos _
      have hM : 0 < M := Nat.lcm_pos L.pos (Nat.mul_pos hD (Nat.factorial_pos _))
      let : NeZero M := ⟨hM.ne'⟩
      let r : Fin M := ⟨(n : ZMod M).val, ZMod.val_lt _⟩
      have hr : ((r.val : ℤ) : ZMod M) = (n : ZMod M) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).mp hr
      have hcast : (r.val : ZMod (L : ℕ)) = (n : ZMod (L : ℕ)) := by
        have hd : ((L : ℕ) : ℤ) ∣ (M : ℤ) := by
          exact_mod_cast (Nat.dvd_lcm_left (L : ℕ) (D * k.factorial))
        rw [← Int.cast_natCast]
        exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (L : ℕ)).mpr
          (hb ▸ dvd_mul_of_dvd_left hd b)
      obtain ⟨t, ht⟩ := Nat.dvd_lcm_right (L : ℕ) (D * k.factorial)
      have hp : Function.Periodic (binomialPhase A) (M : ℤ) := by
        change M = _ at ht
        rw [ht, Nat.cast_mul, mul_comm]
        exact (binomialPeriod k D A hroot).nat_mul t
      have hvalue : binomialPhase A ((r.val : ℤ) - 1 + b * (M : ℤ)) =
          binomialPhase A ((r.val : ℤ) - 1) := hp.int_mul b ((r.val : ℤ) - 1)
      have he : (r.val : ℤ) - 1 + b * (M : ℤ) = n - 1 := by
        rw [mul_comm, ← hb]
        ring
      rw [he] at hvalue
      have hz := htest r (hcast.symm ▸ hn)
      rw [hcast] at hz
      exact hvalue.trans hz

theorem candidateTopOrder : candidateTopOrderStatement := by
  intro B k χ₁ χ₂ w₁ w₂ hk t ht
  obtain ⟨⟨a, Q⟩, h, rfl⟩ := ht
  exact (coefficientBound _ k Q h.2.1 (candidate_constant_on_one h)).2 hk

private theorem finite_circle_roots (D : ℕ) (hD : D ≠ 0) :
    Finite {z : Circle // z ^ D = 1} := by
  let : NeZero D := ⟨hD⟩
  let embed (z : {z : Circle // z ^ D = 1}) : rootsOfUnity D ℂ :=
    rootsOfUnity.mkOfPowEq (z.val : ℂ) (by simpa only [Circle.coe_pow, Circle.coe_one] using congrArg ((↑) : Circle → ℂ) z.prop)
  apply Finite.of_injective embed
  intro x y h
  apply Subtype.ext
  apply Circle.coe_injective
  exact congrArg (fun ζ : rootsOfUnity D ℂ => ζ.val.val) h

theorem comparisonCandidatesFinite : comparisonCandidatesFiniteStatement := by
  classical
  intro B k χ₁ χ₂ w₁ w₂
  let L := comparisonModulus B k χ₁ χ₂
  let D := (L : ℕ) ^ (k * (k + 1) / 2)
  let R := {z : Circle // z ^ D = 1}
  let : Finite R := finite_circle_roots D (pow_ne_zero _ L.ne_zero)
  let : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  let reconstruct (c : ZMod (L : ℕ) × (Fin (k + 1) → R)) : ZMod (L : ℕ) × Path Circle :=
    (c.1, fun n => binomialPhase (fun j : Fin (k + 1) =>
      if j.val = 0 then comparisonRatio B k χ₁ χ₂ w₁ w₂ c.1 1 else (c.2 j).val) (n - 1))
  refine (Set.finite_range reconstruct).subset ?_
  rintro ⟨a, Q⟩ h
  obtain ⟨_, A, hQ, h0, hroot, _⟩ := (candidateFiniteTest B k χ₁ χ₂ w₁ w₂ a Q).mp h
  let fill (j : Fin (k + 1)) : R :=
    if hj : j.val = 0 then ⟨1, one_pow _⟩ else ⟨A j, hroot j (Nat.pos_of_ne_zero hj)⟩
  have hA : (fun j : Fin (k + 1) =>
      if j.val = 0 then comparisonRatio B k χ₁ χ₂ w₁ w₂ a 1 else (fill j).val) = A := by
    funext j
    by_cases hj : j.val = 0
    · have hzero : j = 0 := Fin.ext hj
      rw [ite_eq_left hj, hzero]
      exact h0.symm
    · rw [ite_eq_right hj]
      unfold fill
      rw [dite_eq_right hj]
  exact ⟨(a, fill), by simp only [reconstruct, hA, hQ]⟩

theorem comparisonPhasesFinite : comparisonPhasesFiniteStatement := by
  intro B k χ₁ χ₂ w₁ w₂
  exact (comparisonCandidatesFinite B k χ₁ χ₂ w₁ w₂).image _

theorem candidateDegreeZero : candidateDegreeZeroStatement := by
  intro B χ₁ χ₂ w₁ w₂ L a Q
  constructor
  · intro h
    have hconst (n : ℤ) : Q n = Q 1 := by
      have he := phasePolynomialProgressionConstant 0 Q 1 1 (Q 1) h.2.1
        (fun j => by have hj : j.val = 0 := by omega
                     rw [hj]; rfl) (n - 1)
      simpa only [mul_one, show 1 + (n - 1) = n by omega] using he
    have h1 := h.2.2 1 (by simpa only [Int.cast_one] using isUnit_one)
    rw [Int.cast_one] at h1
    refine ⟨h.1, funext (fun n => (hconst n).trans h1), fun x hx => ?_⟩
    have hx' : (((x.val : ℕ) : ℤ) : ZMod (L : ℕ)) = x := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact (hx' ▸ (h.2.2 (x.val : ℤ) (hx'.symm ▸ hx)).symm).trans
      ((hconst (x.val : ℤ)).trans h1)
  · rintro ⟨ha, rfl, h⟩
    exact ⟨ha, by funext n; exact div_self' _, fun n hn => (h n hn).symm⟩

end ComplexShiftLimits
