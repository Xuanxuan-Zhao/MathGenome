import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C02_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Generated
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RealRadical
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Real ideals and the real radical in an arbitrary commutative ring. -/

namespace JointGeometry.GEO13

open scoped BigOperators

abbrev IsRealIdeal := @Specs.JointGeometry.GEO13.IsRealIdeal
abbrev realRadical := @Specs.JointGeometry.GEO13.realRadical
abbrev realRadicalIdeal := @Specs.JointGeometry.GEO13.realRadicalIdeal

variable {A : Type*} [CommRing A]

theorem IsRealIdeal.isRadical (J : Ideal A) (hJ : IsRealIdeal J) : J.IsRadical := by
  apply (Ideal.isRadical_iff_pow_one_lt 2 (by decide)).2
  intro a ha
  exact hJ 1 (fun _ => a) (by simpa using ha) 0

private theorem mem_of_mem_realRadical {I J : Ideal A} (hIJ : I ≤ J)
    (hJ : IsRealIdeal J) {f : A} (hf : f ∈ realRadical I) : f ∈ J := by
  obtain ⟨m, _, n, a, ha⟩ := hf
  have hsum : (∑ j, (Fin.cons (f ^ m) a j) ^ 2) ∈ J := by
    simpa [Fin.sum_univ_succ, pow_mul, Nat.mul_comm 2 m] using hIJ ha
  exact hJ.isRadical J ⟨m, by simpa using hJ (n + 1) (Fin.cons (f ^ m) a) hsum 0⟩

open private residueEvaluation_eq_zero from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ResidueOrders in
private theorem isRealIdeal_of_orderable_residue (o : ResidueOrder A) :
    IsRealIdeal o.ideal := by
  let _ := o.isPrime
  let _ := o.order
  let _ := o.ordered
  intro n a ha j
  rw [← residueEvaluation_eq_zero (p := o.ideal)] at ha ⊢
  simp only [map_sum, map_pow] at ha
  exact (Finset.sum_sq_eq_zero_iff Finset.univ (fun i => residueEvaluation o.ideal (a i))).mp
    ha j (Finset.mem_univ j)

theorem realRadical_eq_prime_intersection (I : Ideal A) :
    realRadical I = (realRadicalIdeal I : Set A) := by
  classical
  ext f
  change f ∈ realRadical I ↔ f ∈ realRadicalIdeal I
  change f ∈ realRadical I ↔ f ∈ sInf _
  rw [Ideal.mem_sInf]
  constructor
  · intro hf p hp
    obtain ⟨hIp, hp, o, ho⟩ := hp
    exact mem_of_mem_realRadical hIp (isRealIdeal_of_orderable_residue ⟨p, hp, o, ho⟩) hf
  · intro hf
    have hcert : ∃ s ∈ Submonoid.powers f, ∃ t ∈ sumOfSquares A, ∃ i ∈ I,
        s ^ 2 + t + i = 0 := by
      by_contra hnone
      have heval :=
        (exists_orderedField_evaluation_iff_no_certificate
          (sumOfSquares A) I (Submonoid.powers f) isPreordering_sumOfSquares).2 hnone
      obtain ⟨P, hP, _, hI, hS⟩ :=
        (exists_orderedField_evaluation_iff_exists_primeCone
          (sumOfSquares A) I (Submonoid.powers f)).1 heval
      obtain ⟨o, _, ho⟩ := primeCones_residueOrder_bijOn.surjOn hP
      have hsupp := (residuePullback_support o).trans (congrArg coneSupport ho)
      have hIo : I ≤ o.ideal := by
        intro x hx
        change x ∈ (o.ideal : Set A)
        rw [hsupp]
        exact hI hx
      have hfo := hf (I := o.ideal) ⟨hIo, o.isPrime, o.order, o.ordered⟩
      exact Set.disjoint_left.mp hS (Submonoid.mem_powers f) (hsupp ▸ hfo)
    obtain ⟨s, hs, t, ht, i, hi, heq⟩ := hcert
    obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff s f).1 hs
    obtain ⟨n, a, rfl⟩ := ht
    have hsum : (f ^ m) ^ 2 + ∑ j, a j ^ 2 ∈ I := by
      rw [eq_neg_of_add_eq_zero_left heq]
      exact I.neg_mem hi
    -- Multiplying by f² gives a positive exponent even when the power in the
    -- obstruction was the zeroth power.
    refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), n, fun j => a j * f, ?_⟩
    simpa only [Nat.mul_succ, pow_add, ← pow_mul, Nat.mul_comm 2 m, mul_pow,
      Finset.sum_mul, add_mul] using I.mul_mem_right (f ^ 2) hsum

theorem realRadical_isLeast (I : Ideal A) :
    IsLeast {J : Ideal A | I ≤ J ∧ IsRealIdeal J} (realRadicalIdeal I) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f hf
    exact Ideal.mem_sInf.2 fun _ hp => hp.1 hf
  · intro n a ha j
    refine Ideal.mem_sInf.2 fun p hp => ?_
    have hpSum := Ideal.mem_sInf.1 ha hp
    obtain ⟨_, hp', o, ho⟩ := hp
    exact isRealIdeal_of_orderable_residue ⟨p, hp', o, ho⟩ n a hpSum j
  · intro J hJ f hf
    have hcert : f ∈ realRadical I := by
      rwa [realRadical_eq_prime_intersection]
    exact mem_of_mem_realRadical hJ.1 hJ.2 hcert

end JointGeometry.GEO13
