import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Defs

namespace JointGeometry.MultiplierSpecs

universe u v

/-- The subalgebra of scalars preserving the image of the ideal in the field. -/
def multipliers {A : Type u} (K : Type v) [CommRing A] [Field K] [Algebra A K]
    (J : Ideal A) : Subalgebra A K where
  carrier := {x | ∀ b ∈ J, ∃ c ∈ J, algebraMap A K c = x * algebraMap A K b}
  zero_mem' b _ := ⟨0, J.zero_mem, by simp⟩
  one_mem' b hb := ⟨b, hb, by simp⟩
  add_mem' hx hy b hb := by
    obtain ⟨c, hc, hxc⟩ := hx b hb
    obtain ⟨d, hd, hyd⟩ := hy b hb
    exact ⟨c + d, J.add_mem hc hd, by rw [map_add, hxc, hyd, add_mul]⟩
  mul_mem' hx hy b hb := by
    obtain ⟨c, hc, hyc⟩ := hy b hb
    obtain ⟨d, hd, hxd⟩ := hx c hc
    exact ⟨d, hd, by rw [hxd, hyc, mul_assoc]⟩
  algebraMap_mem' r b hb :=
    ⟨r * b, J.mul_mem_left r hb, map_mul (algebraMap A K) r b⟩

/-- The set of fractions with numerator in the colon ideal `(aJ : J)`. -/
def colonFractions {A : Type u} (K : Type v) [CommRing A] [Field K] [Algebra A K]
    (J : Ideal A) (a : A) : Set K :=
  {x | ∃ c ∈ (Ideal.span ({a} : Set A) * J).colon (J : Set A),
    x = algebraMap A K c / algebraMap A K a}

set_option linter.checkUnivs false in
def MultipliersType :=
  ∀ {A : Type u} (K : Type v) [CommRing A] [Field K] [Algebra A K],
    Ideal A → Subalgebra A K

set_option linter.checkUnivs false in
def ColonFractionsType :=
  ∀ {A : Type u} (K : Type v) [CommRing A] [Field K] [Algebra A K],
    Ideal A → A → Set K

def EndEquivMultipliersStatement : Prop :=
  ∀ {A : Type u} [CommRing A] [IsDomain A] (K : Type v)
    [Field K] [Algebra A K] [IsFractionRing A K]
    (J : Ideal A) (a : J), (a : A) ≠ 0 →
    ∃ e : Module.End A J ≃ₐ[A] multipliers K J,
      (∀ f : Module.End A J, (e f : K) =
        algebraMap A K (f a : A) / algebraMap A K (a : A)) ∧
      (∀ x : multipliers K J, ∀ b : J,
        algebraMap A K (e.symm x b : A) = (x : K) * algebraMap A K (b : A))

def MultipliersEqColonFractionsStatement : Prop :=
  ∀ {A : Type u} [CommRing A] [IsDomain A] (K : Type v)
    [Field K] [Algebra A K] [IsFractionRing A K]
    (J : Ideal A) (a : J), (a : A) ≠ 0 →
    (multipliers K J : Set K) = colonFractions K J (a : A)

def RangeSubsetMultipliersStatement : Prop :=
  ∀ {A : Type u} [CommRing A] (K : Type v) [Field K] [Algebra A K] (J : Ideal A),
    Set.range (algebraMap A K) ⊆ (multipliers K J : Set K)

def MultipliersLeIntegralClosureStatement : Prop :=
  ∀ {A : Type u} [CommRing A] [IsDomain A] (K : Type v)
    [Field K] [Algebra A K] [IsFractionRing A K] [IsNoetherianRing A]
    (J : Ideal A) (a : J), (a : A) ≠ 0 →
    multipliers K J ≤ integralClosure A K

end JointGeometry.MultiplierSpecs
