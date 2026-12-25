import Mathlib.Analysis.Calculus.FDeriv.Basic
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_AffineCotangent
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_01

open Set
open JointGeometry.Nash

namespace Specs.JointGeometry.AffineCharts

open RealAffine

/-- In standard Euclidean coordinates, a regular real point has an analytic
graph chart of its algebraic local dimension. -/
def RegularGraphChart : Prop :=
  ∀ {n : ℕ} {X : Set (Point n)} (x : X),
    isAlgebraic X → isNonsingularAt x →
    ∃ d k : ℕ, localDimension (evalPoint x) = (d : WithBot ℕ∞) ∧
      ∃ c : AnalyticGraphChart ((coordinates n) ⁻¹' X) d k,
        (coordinates n).symm x.val ∈ c.ambient

/-- The local chart and its inverse are Nash, with open semialgebraic
coordinate image and a ball neighborhood in the ambient space. -/
def RegularNashChart : Prop :=
  ∀ {n : ℕ} {X : Set (Point n)} (x : X),
    isAlgebraic X → isNonsingularAt x →
    ∃ (d : ℕ) (r : ℝ) (V : Set (Euclidean d)),
      localDimension (evalPoint x) = (d : WithBot ℕ∞) ∧
      0 < r ∧ IsOpen V ∧ IsSemialgebraic V ∧
      ∃ e : (((coordinates n) ⁻¹' X) ∩ Metric.ball ((coordinates n).symm x.val) r :
        Set (Euclidean n)) ≃ V, IsNashDiffeomorphism e

/-- The equations may be written after inverting denominators at the point.
The numerator relations hold in the localization of the full real vanishing
ideal, as witnessed by a common multiplier that is nonzero at the point. -/
def FullRankLocalEquations : Prop :=
  ∀ {n d k : ℕ} {X : Set (Point n)} (x : X)
    (s : Euclidean n ≃L[ℝ] (Euclidean d × Euclidean k))
    (p : Fin k → Poly n) (q : Poly n) (U : Set (Euclidean n))
    (B : Euclidean k ≃L[ℝ] Euclidean k),
    isAlgebraic X →
    MvPolynomial.eval x.val q ≠ 0 →
    (∀ i, q * p i ∈ vanishingIdeal X) →
    IsOpen U → (coordinates n).symm x.val ∈ U →
    (∀ z ∈ U, z ∈ (coordinates n) ⁻¹' X ↔ polynomialMap p z = 0) →
    HasFDerivAt (fun b => polynomialMap p (s.symm ((s ((coordinates n).symm x.val)).1, b)))
      (B : Euclidean k →L[ℝ] Euclidean k) (s ((coordinates n).symm x.val)).2 →
    localDimension (evalPoint x) = (d : WithBot ℕ∞) ∧ isNonsingularAt x

/-- A common denominator gives the rational formulation on a principal
open of the given real algebraic locus. -/
noncomputable def rationalEquationMap {n k : ℕ} (p : Fin k → Poly n) (q : Poly n)
    (z : Euclidean n) : Euclidean k :=
  (MvPolynomial.eval (coordinates n z) q)⁻¹ • polynomialMap p z

def FullRankRationalEquations : Prop :=
  ∀ {n d k : ℕ} {X : Set (Point n)} (x : X)
    (s : Euclidean n ≃L[ℝ] (Euclidean d × Euclidean k))
    (p : Fin k → Poly n) (q : Poly n) (U : Set (Euclidean n))
    (B : Euclidean k ≃L[ℝ] Euclidean k),
    isAlgebraic X →
    MvPolynomial.eval x.val q ≠ 0 →
    (∀ y ∈ principalOpen X q, rationalEquationMap p q ((coordinates n).symm y.val) = 0) →
    IsOpen U → (coordinates n).symm x.val ∈ U →
    (∀ z ∈ U, z ∈ (coordinates n) ⁻¹' X ↔ rationalEquationMap p q z = 0) →
    HasFDerivAt
      (fun b => rationalEquationMap p q (s.symm ((s ((coordinates n).symm x.val)).1, b)))
      (B : Euclidean k →L[ℝ] Euclidean k) (s ((coordinates n).symm x.val)).2 →
    localDimension (evalPoint x) = (d : WithBot ℕ∞) ∧ isNonsingularAt x

/-- A change of rational coordinates inducing an isomorphism of the real
local rings preserves the local dimension and the real Jacobian criterion. -/
def LocalRingChange : Prop :=
  ∀ {n m : ℕ} {X : Set (Point n)} {Y : Set (Point m)} (x : X) (y : Y),
    (localRingAt (evalPoint x) ≃+* localRingAt (evalPoint y)) →
    localDimension (evalPoint x) = localDimension (evalPoint y) ∧
      (isNonsingularAt x ↔ isNonsingularAt y)

end Specs.JointGeometry.AffineCharts
