import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_03_Adjunction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_01
import Mathlib.RingTheory.Localization.Away.Basic

namespace Specs.GEO02.D02_03.Loop

open JointGeometry JointGeometry.Normalization
open JointGeometry.MultiplierSpecs

universe u v w

section Invariants

variable {A : Type v} {K : Type w} [CommRing A] [IsDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K]

/-- The intermediate rings remain finite, and the canonical map after
inverting the test element is an isomorphism. -/
def intermediateInvariant : Prop :=
  ∀ [IsNoetherianRing A] [Module.Finite A (integralClosure A K)]
    (a : A) (_ha : a ≠ 0) (_hn : IsIntegrallyClosed (Localization.Away a))
    (B : Subalgebra A K) (_hB : B ≤ integralClosure A K),
    Module.Finite A B ∧ Function.Bijective
      (IsLocalization.Away.map (Localization.Away a)
        (Localization.Away (algebraMap A B a)) (algebraMap A B) a)

/-- The radical of the test element is supported on all nonnormal primes. -/
def radicalTest : Prop :=
  ∀ (a : A) (_ha : a ≠ 0) (_hn : IsIntegrallyClosed (Localization.Away a))
    (B : Subalgebra A K) (_hB : B ≤ integralClosure A K)
    (p : Ideal B) [p.IsPrime],
    ¬ IsIntegrallyClosed (Localization.AtPrime p) →
      (Ideal.span {algebraMap A B a}).radical ≤ p

end Invariants

section Algorithm

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
  {K : Type w} [Field K] [Algebra A K] [Algebra k K]

/-- A strict transition in the embedded ideal-quotient loop. -/
def advances {C : ScalarCoding k} (P : BasePresentation C A) (a : A)
    (Q R : EmbeddedPresentation) : Prop :=
  Q.Intermediate K P ∧ R.Intermediate K P ∧
  ∃ h : algebraMap A K a ∈ Q.image K P,
    let b : Q.image K P := ⟨algebraMap A K a, h⟩
    let J : Ideal (Q.image K P) := (Ideal.span {b}).radical
    (Ideal.span {b} * J).colon (J : Set (Q.image K P)) ≠ Ideal.span {b} ∧
    Q.image K P < R.image K P ∧
    (R.image K P : Set K) = colonFractions K J b

/-- A valid final presentation records the entire evaluation kernel and the
images of the generators in the original fraction field. -/
def outputCorrect (E : EffectiveField k) (P : BasePresentation E.toScalarCoding A)
    (a : A) (Q : EmbeddedPresentation) : Prop :=
  Q.Intermediate K P ∧
  Relation.ReflTransGen (advances (K := K) P a) (P.initialCode E) Q ∧
  (Q.image K P : Set K) = (integralClosure A K : Set K) ∧
  ∃ h : algebraMap A K a ∈ Q.image K P,
    let b : Q.image K P := ⟨algebraMap A K a, h⟩
    let J : Ideal (Q.image K P) := (Ideal.span {b}).radical
    (Ideal.span {b} * J).colon (J : Set (Q.image K P)) = Ideal.span {b}

/-- The input polynomial code represents the nonzero test element of A.
The procedure returns finite presentation and embedding codes. -/
def normalizationProcedure :=
  ∀ [IsDomain A] [IsFractionRing A K] [IsScalarTower k A K]
    [Module.Finite A (integralClosure A K)]
    (E : EffectiveField k) (P : BasePresentation E.toScalarCoding A)
    (p : PolynomialCode) (_hp : p.Valid E.toScalarCoding P.code.1)
    (_ha : P.evalCode p ≠ 0) (_hn : IsIntegrallyClosed (Localization.Away (P.evalCode p)))
    (_radical : RadicalAlgorithm K P (P.evalCode p)),
    {Q : EmbeddedPresentation // outputCorrect (K := K) E P (P.evalCode p) Q}

end Algorithm

def intermediateInvariantType : Prop :=
  ∀ {A : Type v} {K : Type w} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K], intermediateInvariant (A := A) (K := K)

def radicalTestType : Prop :=
  ∀ {A : Type v} {K : Type w} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K], radicalTest (A := A) (K := K)

def normalizationProcedureType :=
  ∀ {k : Type u} {A : Type v} {K : Type w} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra A K] [Algebra k K], normalizationProcedure (k := k) (A := A) (K := K)

end Specs.GEO02.D02_03.Loop
