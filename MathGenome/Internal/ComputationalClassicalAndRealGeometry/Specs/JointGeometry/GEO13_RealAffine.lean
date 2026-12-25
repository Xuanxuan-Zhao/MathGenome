import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Order

/-! Shared conventions for real affine algebraic sets in GEO-13. -/

namespace Specs.JointGeometry.RealAffine

universe u
noncomputable section

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

abbrev zeroLocusType := ∀ {n : ℕ}, Set (Poly n) → Set (Point n)

def zeroLocus : zeroLocusType :=
  fun equations => {x | ∀ p ∈ equations, MvPolynomial.eval x p = 0}

abbrev vanishingIdealType := ∀ {n : ℕ}, Set (Point n) → Ideal (Poly n)

def vanishingIdeal : vanishingIdealType :=
  fun X => ⨅ x : X, RingHom.ker (MvPolynomial.eval (x : Point _))

abbrev zariskiClosureType := ∀ {n : ℕ}, Set (Point n) → Set (Point n)

def zariskiClosure : zariskiClosureType :=
  fun X => zeroLocus (vanishingIdeal X : Set (Poly _))

abbrev isAlgebraicType := ∀ {n : ℕ}, Set (Point n) → Prop

def isAlgebraic : isAlgebraicType :=
  fun X => ∃ equations, X = zeroLocus equations

abbrev coordRingType := ∀ {n : ℕ}, Set (Point n) → Type

abbrev coordRing : coordRingType :=
  fun X => Poly _ ⧸ vanishingIdeal X

abbrev principalOpenType := ∀ {n : ℕ} (X : Set (Point n)), Poly n → Set X

def principalOpen : principalOpenType :=
  fun X q => {x : X | MvPolynomial.eval (x : Point _) q ≠ 0}

abbrev zariskiTopologyType := ∀ {n : ℕ} (X : Set (Point n)), TopologicalSpace X

def zariskiTopology : zariskiTopologyType :=
  fun X => TopologicalSpace.generateFrom (Set.range (principalOpen X))

abbrev representsQuotientOnType :=
  ∀ {n : ℕ} {X : Set (Point n)}, (X → ℝ) → Set X → Poly n → Poly n → Prop

def representsQuotientOn : representsQuotientOnType :=
  fun f U p q => ∀ x ∈ U,
    MvPolynomial.eval x.val q ≠ 0 ∧
      f x = MvPolynomial.eval x.val p / MvPolynomial.eval x.val q

abbrev isRegularType := ∀ {n : ℕ} {X : Set (Point n)}, (X → ℝ) → Prop

def isRegular : isRegularType :=
  fun {n} {X} f => ∀ x : X, ∃ g p q : Poly n,
    x ∈ principalOpen X g ∧ representsQuotientOn f (principalOpen X g) p q

abbrev isGlobalQuotientType := ∀ {n : ℕ} {X : Set (Point n)}, (X → ℝ) → Prop

def isGlobalQuotient : isGlobalQuotientType :=
  fun f => ∃ p q, representsQuotientOn f Set.univ p q

abbrev realPointsType.{v} := ∀ (A : Type v) [CommRing A] [Algebra ℝ A], Type v

abbrev realPoints : realPointsType.{u} :=
  fun A _ _ => A →ₐ[ℝ] ℝ

abbrev evalPointType :=
  ∀ {n : ℕ} {X : Set (Point n)}, X → realPoints (coordRing X)

def evalPoint : evalPointType := fun {_} {X} x =>
  Ideal.Quotient.liftₐ (vanishingIdeal X) (MvPolynomial.aeval x.val)
    (fun p hp => by
      change p ∈ ⨅ y : X, RingHom.ker (MvPolynomial.eval y.val) at hp
      exact (Ideal.mem_iInf.mp hp) x)

abbrev pointIdealType.{v} :=
  ∀ {A : Type v} [CommRing A] [Algebra ℝ A], realPoints A → Ideal A

abbrev pointIdeal : pointIdealType.{u} :=
  fun φ => RingHom.ker φ.toRingHom

instance pointIdeal_isMaximal {A : Type u} [CommRing A] [Algebra ℝ A]
    (φ : realPoints A) : (pointIdeal φ).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective φ.toRingHom (fun r =>
    ⟨algebraMap ℝ A r, φ.commutes r⟩)

instance pointIdeal_isPrime {A : Type u} [CommRing A] [Algebra ℝ A]
    (φ : realPoints A) : (pointIdeal φ).IsPrime :=
  (pointIdeal_isMaximal φ).isPrime

abbrev localRingAtType.{v} :=
  ∀ {A : Type v} [CommRing A] [Algebra ℝ A], realPoints A → Type v

abbrev localRingAt : localRingAtType.{u} :=
  fun φ => Localization.AtPrime (pointIdeal φ)

abbrev localDimensionType.{v} :=
  ∀ {A : Type v} [CommRing A] [Algebra ℝ A], realPoints A → WithBot ℕ∞

def localDimension : localDimensionType.{u} :=
  fun φ => ringKrullDim (localRingAt φ)

abbrev jacobianRowsType := ∀ {n : ℕ}, Ideal (Poly n) → Point n → Submodule ℝ (Point n)

/-- The span of the rows obtained by differentiating every relation at the point. -/
def jacobianRows : jacobianRowsType :=
  fun I x => Submodule.span ℝ
    (Set.range fun p : I => fun i => MvPolynomial.eval x (MvPolynomial.pderiv i p.val))

abbrev jacobianRankType := ∀ {n : ℕ}, Ideal (Poly n) → Point n → ℕ

def jacobianRank : jacobianRankType :=
  fun I x => Module.finrank ℝ (jacobianRows I x)

abbrev isNonsingularAtType := ∀ {n : ℕ} {X : Set (Point n)}, X → Prop

/-- The Jacobian rank is the ambient dimension minus the local Krull dimension. -/
def isNonsingularAt : isNonsingularAtType :=
  fun {n} {X} x =>
    (jacobianRank (vanishingIdeal X) x.val : WithBot ℕ∞) +
      localDimension (evalPoint x) = (n : WithBot ℕ∞)

abbrev isNonsingularType := ∀ {n : ℕ}, Set (Point n) → Prop

def isNonsingular : isNonsingularType :=
  fun X => ∀ x : X, isNonsingularAt x

abbrev normalizationType.{v} :=
  ∀ (A : Type v) [CommRing A] [IsDomain A], Subalgebra A (FractionRing A)

abbrev normalization : normalizationType.{u} :=
  fun A _ _ => integralClosure A (FractionRing A)

abbrev normalizationMapType.{v} :=
  ∀ (A : Type v) [CommRing A] [Algebra ℝ A] [IsDomain A], A →ₐ[ℝ] normalization A

def normalizationMap : normalizationMapType.{u} :=
  fun A _ _ _ => IsScalarTower.toAlgHom ℝ A (normalization A)

abbrev normalizationProjectionType.{v} :=
  ∀ {A : Type v} [CommRing A] [Algebra ℝ A] [IsDomain A],
    realPoints (normalization A) → realPoints A

def normalizationProjection : normalizationProjectionType.{u} :=
  fun φ => φ.comp (normalizationMap _)

end

end Specs.JointGeometry.RealAffine
