import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_01_Conductor
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_01_Multipliers
import Mathlib.RingTheory.Ideal.GoingUp

namespace JointGeometry

open Multipliers

universe u v

variable {A : Type u} {K : Type v} [CommRing A] [IsDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K]

-- Every prime containing J is the contraction of a prime in the normalization.
-- A product with a factor in J therefore belongs to J whenever it lands in A.
private theorem mem_of_normalization_mul {J : Ideal A} (hJ : J.IsRadical)
    {b c : A} (hb : b ∈ J) (y : integralClosure A K)
    (hc : algebraMap A K c = (y : K) * algebraMap A K b) : c ∈ J := by
  rw [← hJ.radical, Ideal.radical_eq_sInf, Submodule.mem_sInf]
  intro p hp
  have : Ideal.IsPrime p := hp.2
  let B := integralClosure A K
  obtain ⟨q⟩ := (inferInstance : Nonempty (Ideal.primesOver p B))
  apply (Ideal.mem_of_liesOver q.1 p c).mpr
  have he : algebraMap A B c = y * algebraMap A B b := Subtype.ext hc
  rw [he]
  exact q.1.mul_mem_left y ((Ideal.mem_of_liesOver q.1 p b).mp (hp.1 hb))

/-- The endomorphism algebra of a radical test ideal is the base ring exactly
when the base ring is normal. Its realization in the fraction field is the
multiplier algebra, computed by the indicated colon ideal. -/
theorem normalizerCriterion : Specs.NormalizerCriterionStatement := by
  intro A _ _ _ K _ _ _ _ J a ha hJ hloc
  have hbase := rangeSubsetMultipliers K J
  have hcl := multipliersLeIntegralClosure K J a ha
  refine ⟨endEquivMultipliers K J a ha, hbase, multipliersEqColonFractions K J a ha, hcl, ?_⟩
  constructor
  · intro heq
    let SendsIntoBase (n : ℕ) :=
      ∀ x ∈ J ^ n, ∀ y : integralClosure A K,
        ∃ z : A, algebraMap A K z = algebraMap A K x * (y : K)
    obtain ⟨n, hn⟩ := conductorPower A K J hloc
    -- If the next power sends the normalization into A, each product at
    -- this power preserves J. The assumed equality then puts it in A.
    have descend (m : ℕ) (hs : SendsIntoBase (m + 1)) : SendsIntoBase m := by
      intro x hx y
      let u : integralClosure A K := algebraMap A (integralClosure A K) x * y
      have hu : (u : K) ∈ multipliers K J := mem_multipliers_iff.mpr (by
        intro b hb
        have hxb : x * b ∈ J ^ (m + 1) := by
          rw [pow_succ]
          exact Ideal.mul_mem_mul hx hb
        obtain ⟨c, hc⟩ := hs (x * b) hxb y
        have he : algebraMap A K c = (u : K) * algebraMap A K b := by
          simpa only [u, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, map_mul,
            mul_assoc, mul_left_comm, mul_comm] using hc
        exact ⟨c, mem_of_normalization_mul hJ hb u he, he⟩)
      exact (Set.ext_iff.mp heq (u : K)).mp hu
    have hz : SendsIntoBase 0 := by
      change SendsIntoBase n at hn
      induction n with
      | zero => exact hn
      | succ m ih => exact ih (descend m hn)
    apply (isIntegrallyClosed_iff K).mpr
    intro v hv
    have h1 : (1 : A) ∈ J ^ 0 := by simp
    simpa only [map_one, one_mul] using hz 1 h1 ⟨v, hv⟩
  · intro hnormal
    refine Set.Subset.antisymm (fun x hx ↦ ?_) hbase
    exact (isIntegrallyClosed_iff K).mp hnormal ((mem_integralClosure_iff A K).mp (hcl hx))

end JointGeometry
