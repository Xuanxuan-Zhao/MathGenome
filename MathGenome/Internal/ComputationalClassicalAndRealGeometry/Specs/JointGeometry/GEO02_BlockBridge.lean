import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_VariableBlocks
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

namespace JointGeometry.Specs.BlockBridge

open VariableBlocks
open scoped MonomialOrder
universe u v w

def inclusionInjectiveType : Prop :=
  ∀ (K : Type u) [CommSemiring K] (m r : ℕ),
    Function.Injective (inclusionValue K m r)

def supportInclusionType : Prop :=
  ∀ {K : Type u} [CommSemiring K] {m r : ℕ} (f : MvPolynomial (Fin m) K),
    (inclusionValue K m r f).support = f.support.image (extendExponentValue r)

def coeffInclusionType : Prop :=
  ∀ {K : Type u} [CommSemiring K] {m r : ℕ}
    (f : MvPolynomial (Fin m) K) (a : Fin m →₀ ℕ),
    (inclusionValue K m r f).coeff (extendExponentValue r a) = f.coeff a

def memRangeInclusionType : Prop :=
  ∀ {K : Type u} [CommSemiring K] {m r : ℕ} (f : MvPolynomial (Fin (m + r)) K),
    f ∈ Set.range (inclusionValue K m r) ↔
      ∀ a ∈ f.support, ∀ j : Fin r, a (addedIndexValue m r j) = 0

def aevalInclusionType : Prop :=
  ∀ {K : Type u} {L : Type v} [CommSemiring K] [CommSemiring L] [Algebra K L]
    {m r : ℕ} (x : Fin (m + r) → L) (f : MvPolynomial (Fin m) K),
    MvPolynomial.aeval x (inclusionValue K m r f) =
      MvPolynomial.aeval (projectValue x) f

def lastVariableInclusionType : Prop :=
  ∀ {K : Type u} [CommSemiring K] {n : ℕ} (f : MvPolynomial (Fin n) K),
    lastVariableValue K n (inclusionValue K n 1 f) = Polynomial.C f

def coeffLastCoefficientType : Prop :=
  ∀ {K : Type u} [CommSemiring K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (a : Fin n →₀ ℕ) (d : ℕ),
    (lastCoefficientValue f d).coeff a = f.coeff (appendExponentValue a d)

def memSupportLastCoefficientType : Prop :=
  ∀ {K : Type u} [CommSemiring K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (a : Fin n →₀ ℕ) (d : ℕ),
    a ∈ (lastCoefficientValue f d).support ↔ appendExponentValue a d ∈ f.support

def lastDegreeSupportEqImageType : Prop :=
  ∀ {K : Type u} [CommSemiring K] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K),
    lastDegreeSupportValue f = f.support.image (fun a => a (Fin.last n))

def coeffSpecializeLastType : Prop :=
  ∀ {K : Type u} {L : Type v} [CommSemiring K] [CommSemiring L] [Algebra K L]
    {n : ℕ} (x : Fin n → L) (f : MvPolynomial (Fin (n + 1)) K) (d : ℕ),
    (specializeLastValue x f).coeff d = MvPolynomial.aeval x (lastCoefficientValue f d)

def evalSpecializeLastType : Prop :=
  ∀ {K : Type u} {L : Type v} [CommSemiring K] [CommSemiring L] [Algebra K L]
    {n : ℕ} (x : Fin n → L) (z : L) (f : MvPolynomial (Fin (n + 1)) K),
    (specializeLastValue x f).eval z = MvPolynomial.aeval (appendPointValue x z) f

/-- Restrict the comparison of exponents along extension by zero. -/
def IsRestriction {m r : ℕ} (small : MonomialOrder.{0, v} (Fin m))
    (large : MonomialOrder.{0, w} (Fin (m + r))) : Prop :=
  ∀ a b, a ≼[small] b ↔ extendExponentValue r a ≼[large] extendExponentValue r b

def existsRestrictedOrderType : Prop :=
  ∀ {m r : ℕ} (large : MonomialOrder.{0, w} (Fin (m + r))),
    ∃ small : MonomialOrder.{0, w} (Fin m), IsRestriction small large

def degreeInclusionType : Prop :=
  ∀ {K : Type u} [CommSemiring K] {m r : ℕ}
    (small : MonomialOrder.{0, v} (Fin m)) (large : MonomialOrder.{0, w} (Fin (m + r))),
    IsRestriction small large →
    ∀ f : MvPolynomial (Fin m) K,
      large.degree (inclusionValue K m r f) = extendExponentValue r (small.degree f)

def leadingCoeffInclusionType : Prop :=
  ∀ {K : Type u} [CommSemiring K] {m r : ℕ}
    (small : MonomialOrder.{0, v} (Fin m)) (large : MonomialOrder.{0, w} (Fin (m + r))),
    IsRestriction small large →
    ∀ f : MvPolynomial (Fin m) K,
      large.leadingCoeff (inclusionValue K m r f) = small.leadingCoeff f

/-- Under the block comparison, testing the leading exponent suffices. -/
def memRangeInclusionIffDegreeType : Prop :=
  ∀ {K : Type u} [CommSemiring K] {m r : ℕ}
    (large : MonomialOrder.{0, w} (Fin (m + r))),
    (∀ (a : Fin m →₀ ℕ) (b : Fin (m + r) →₀ ℕ),
      (∃ j : Fin r, 0 < b (addedIndexValue m r j)) → extendExponentValue r a ≺[large] b) →
    ∀ f : MvPolynomial (Fin (m + r)) K,
      f ∈ Set.range (inclusionValue K m r) ↔
        ∀ j : Fin r, large.degree f (addedIndexValue m r j) = 0

end JointGeometry.Specs.BlockBridge
