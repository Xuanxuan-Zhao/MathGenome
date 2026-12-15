import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Multilinear.Basic

open scoped BigOperators Classical

namespace OrdinaryV89.ApTopBracket

abbrev Fiber {A B : Type*} (f : A → B) (b : B) := {a : A // f a = b}

abbrev MultiDegree (R : Type*) := R → ℕ

noncomputable def degree {R : Type*} [Fintype R] (β : MultiDegree R) : ℕ :=
  ∑ r, β r

noncomputable def multiFactorial {R : Type*} [Fintype R] (β : MultiDegree R) : ℕ :=
  ∏ r, (β r).factorial

noncomputable def totalDegree {B R : Type*} [Fintype B]
    (β : B → MultiDegree R) : MultiDegree R :=
  fun r => ∑ b, β b r

noncomputable def removeOne {R : Type*} (β : MultiDegree R) (r : R) : MultiDegree R :=
  fun q => β q - if q = r then 1 else 0

noncomputable def slopePolynomial {K R : Type*} [Field K] [Fintype R]
    (v : R → K) : MvPolynomial R K :=
  ∑ r, MvPolynomial.C (v r) * MvPolynomial.X r

noncomputable def slotCoefficient {A K R : Type*} [Fintype A] [Fintype R] [Field K]
    (β : MultiDegree R) (slope : A → R → K) : K :=
  (∏ i, slopePolynomial (slope i) : MvPolynomial R K).coeff (Finsupp.equivFunOnFinite.symm β)

/-- A block assignment is an ordered partition via its fibers. The first slot is none. -/
abbrev Partition {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]
    (β : B → MultiDegree R) (firstBlock : B) :=
  {f : Option A → B // f none = firstBlock ∧
    ∀ b, Fintype.card (Fiber f b) = degree (β b)}

noncomputable def partitionCoefficient {A B R K : Type*}
    [Fintype A] [Fintype B] [Fintype R] [Field K]
    (β : B → MultiDegree R) (firstBlock : B) (slope : Option A → R → K) : K :=
  ∑ f : Partition (A := A) β firstBlock,
    ∏ b, slotCoefficient (β b) (fun i : Fiber f.val b => slope i.val)

noncomputable def firstSlotFormula {A B R K : Type*}
    [Fintype A] [Fintype B] [Fintype R] [Field K]
    (β : B → MultiDegree R) (firstBlock : B) (slope : Option A → R → K) : K :=
  ((∏ b, multiFactorial (β b) : ℕ) : K)⁻¹ *
    ∑ r ∈ Finset.univ.filter (fun r => 0 < β firstBlock r),
      (β firstBlock r : K) * (multiFactorial (removeOne (totalDegree β) r) : K) *
      slope none r * slotCoefficient (removeOne (totalDegree β) r) (fun i => slope (some i))

universe uA uB uR uK uM

def Formula : Prop :=
  ∀ {A : Type uA} {B : Type uB} {R : Type uR} {K : Type uK}
    [Fintype A] [Fintype B] [Fintype R] [Field K] [CharZero K]
    (β : B → MultiDegree R) (firstBlock : B),
    (∀ b, 0 < degree (β b)) →
    (∑ b, degree (β b)) = Fintype.card (Option A) →
    ∀ slope : Option A → R → K,
      partitionCoefficient β firstBlock slope = firstSlotFormula β firstBlock slope

def ScalarSymmetricMultilinearity : Prop :=
  ∀ {A : Type uA} {B : Type uB} {R : Type uR} {K : Type uK}
    [Fintype A] [Fintype B] [Fintype R] [Field K] [CharZero K]
    (β : B → MultiDegree R) (firstBlock : B),
    (∀ b, 0 < degree (β b)) →
    (∑ b, degree (β b)) = Fintype.card (Option A) →
    ∃ m : MultilinearMap K (fun _ : Option A => R → K) K,
      (∀ slope, m slope = partitionCoefficient β firstBlock slope) ∧
      ∀ (π : Equiv.Perm A) slope, m (slope ∘ Equiv.optionCongr π) = m slope

/-- The fixed value can be a scalar or the ordered bracket evaluated in a fixed copy, including
any fixed frequency and normalization factors. The permutation acts on the slopes only. -/
def SymmetricMultilinearity : Prop :=
  ∀ {A : Type uA} {B : Type uB} {R : Type uR} {K : Type uK} {M : Type uM}
    [Fintype A] [Fintype B] [Fintype R] [Field K] [CharZero K]
    [AddCommGroup M] [Module K M]
    (β : B → MultiDegree R) (firstBlock : B),
    (∀ b, 0 < degree (β b)) →
    (∑ b, degree (β b)) = Fintype.card (Option A) →
    ∀ fixed : M,
      ∃ m : MultilinearMap K (fun _ : Option A => R → K) M,
        (∀ slope, m slope = partitionCoefficient β firstBlock slope • fixed) ∧
        ∀ (π : Equiv.Perm A) slope, m (slope ∘ Equiv.optionCongr π) = m slope

end OrdinaryV89.ApTopBracket
