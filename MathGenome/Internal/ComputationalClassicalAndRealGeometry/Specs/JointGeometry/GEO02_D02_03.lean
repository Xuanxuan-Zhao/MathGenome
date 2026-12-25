import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_03_Loop
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_03_Discriminant
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace Specs.GEO02.D02_03

set_option linter.checkUnivs false

open JointGeometry JointGeometry.Normalization Polynomial
open JointGeometry.GEO02_D02_03_Discriminant.Specs

/-- The conditional algorithm for an effectively presented affine domain. -/
abbrev conditionalNormalizationType := @Loop.normalizationProcedureType

/-- The two presenting variables are ordered (y,x), with the outer
polynomial variable corresponding to the first index. -/
noncomputable def planeCoordinates : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] PlanePolynomial :=
  (MvPolynomial.finSuccEquiv ℚ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)))

noncomputable def planeEvaluation (F : PlanePolynomial) :
    MvPolynomial (Fin 2) ℚ →ₐ[ℚ] AdjoinRoot F :=
  ((AdjoinRoot.mkₐ F).restrictScalars ℚ).comp planeCoordinates.toAlgHom

/-- A rational coefficient table specifies the input equation. Its relation
is read in the two standard coordinates of the plane. -/
def planePresentationType :=
  ∀ (E : EffectiveField ℚ) (F : PlanePolynomial) (d : ℕ)
    (f : Fin (d + 1) → CoefficientCode),
    F.natDegree = d → (∀ i, denoteCoefficient (f i) = F.coeff i) →
    {P : BasePresentation E.toScalarCoding (AdjoinRoot F) //
      ∃ h : P.code.1 = 2, P.eval =
        (planeEvaluation F).comp (MvPolynomial.rename (Fin.cast h))}

/-- The radical routine applies uniformly when the affine presentation is
finite over the rational polynomial ring and the test element comes from that
ring. The ambient fraction field is an arbitrary compatible model. -/
def finiteFibreNormalizationType :=
  ∀ {A K : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Algebra ℚ[X] A] [IsScalarTower ℚ ℚ[X] A] [Module.Finite ℚ[X] A]
    [Field K] [Algebra A K] [Algebra ℚ K] [IsScalarTower ℚ A K] [IsFractionRing A K]
    [Module.Finite A (integralClosure A K)]
    (E : EffectiveField ℚ) (P : BasePresentation E.toScalarCoding A)
    (a : ℚ[X]), a ≠ 0 →
    ∀ p : PolynomialCode, p.Valid E.toScalarCoding P.code.1 →
    P.evalCode p = algebraMap ℚ[X] A a → P.evalCode p ≠ 0 →
    IsIntegrallyClosed (Localization.Away (P.evalCode p)) →
    {Q : EmbeddedPresentation // Loop.outputCorrect (K := K) E P (P.evalCode p) Q}

/-- A specialization to a finite presentation in the standard plane
coordinates. Only the equation and its rational coefficient data are used
to obtain the discriminant and the radical generators. -/
def presentedPlaneNormalizationType :=
  ∀ (E : EffectiveField ℚ) (F : PlanePolynomial) (d : ℕ)
    (f : Fin (d + 1) → CoefficientCode),
    F.Monic → (hI : Irreducible F) → 0 < d → F.natDegree = d →
    (∀ i, denoteCoefficient (f i) = F.coeff i) →
    (P : BasePresentation E.toScalarCoding (AdjoinRoot F)) →
    (h : P.code.1 = 2) →
    P.eval = (planeEvaluation F).comp (MvPolynomial.rename (Fin.cast h)) →
    letI : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime hI.prime
    {Q : EmbeddedPresentation //
      Loop.outputCorrect (K := FractionRing (AdjoinRoot F)) E P (discriminantImage F) Q}

/-- Correctness in the original fraction field, including the full presentation
kernel, the ideal-quotient trace, and the terminal principal-colon test. -/
def PlaneOutput (E : EffectiveField ℚ) (F : PlanePolynomial) [IsDomain (AdjoinRoot F)]
    (Q : EmbeddedPresentation) : Prop :=
  ∃ (P : BasePresentation E.toScalarCoding (AdjoinRoot F)) (h : P.code.1 = 2),
    P.eval = (planeEvaluation F).comp (MvPolynomial.rename (Fin.cast h)) ∧
    Loop.outputCorrect (K := FractionRing (AdjoinRoot F)) E P (discriminantImage F) Q

/-- The plane algorithm is uniform in the exact representation of the rationals. -/
def planeNormalizationType :=
  ∀ (E : EffectiveField ℚ) (F : PlanePolynomial) (d : ℕ)
    (f : Fin (d + 1) → CoefficientCode),
    F.Monic → (hI : Irreducible F) → 0 < d → F.natDegree = d →
    (∀ i, denoteCoefficient (f i) = F.coeff i) →
    letI : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime hI.prime
    {Q : EmbeddedPresentation // PlaneOutput E F Q}

/-- Specialization with rational arithmetic supplied by the implementation.
Input consists of the finite coefficient table of a monic irreducible curve
equation of positive degree in the outer variable. -/
def rationalPlaneNormalizationType :=
  ∀ (F : PlanePolynomial) (d : ℕ) (f : Fin (d + 1) → CoefficientCode),
    F.Monic → (hI : Irreducible F) → 0 < d → F.natDegree = d →
    (∀ i, denoteCoefficient (f i) = F.coeff i) →
    letI : IsDomain (AdjoinRoot F) := AdjoinRoot.isDomain_of_prime hI.prime
    {Q : EmbeddedPresentation // ∃ E : EffectiveField ℚ, PlaneOutput E F Q}

end Specs.GEO02.D02_03
