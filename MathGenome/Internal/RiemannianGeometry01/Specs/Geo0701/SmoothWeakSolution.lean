import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.InteriorH2
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.WeakDirichlet

noncomputable section

namespace Geo0701.SmoothWeakSolution.Spec

open Set Metric MeasureTheory P201Specs P201Specs.InteriorH2 P201Specs.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise

/-- The directional derivative in the fixed Euclidean coordinates. -/
abbrev coordinatePartial {n : ℕ} (i : Fin n) (f : Space n → ℝ) (x : Space n) : ℝ :=
  fderiv ℝ f x (coordinate n i)

/-- The operator field uses the actual action of the matrix on Euclidean space. -/
abbrev operator {n : ℕ} (A : MatrixField n) (x : Space n) :
    Space n →L[ℝ] Space n :=
  matrixOperator (A x)

/-- A smooth classical solution representing the given weak solution.
Every continuous representative agrees pointwise with it on the domain. -/
def HasSmoothRepresentative {n : ℕ} (Ω : Domain n) (A : MatrixField n)
    (u : Space n → ℝ) : Prop :=
  ∃ h : Space n → ℝ, ContDiffOn ℝ ∞ h Ω ∧
    h =ᵐ[domainMeasure Ω] u ∧
    (∀ x ∈ Ω, divergence (fun y => operator A y (gradient h y)) x = 0) ∧
    (∀ x ∈ Ω,
      (∑ i : Fin n, ∑ j : Fin n, A x i j * coordinatePartial i (coordinatePartial j h) x) +
      (∑ i : Fin n, ∑ j : Fin n, coordinatePartial i (fun y => A y i j) x * coordinatePartial j h x) = 0) ∧
    (∀ w : Space n → ℝ, ContinuousOn w Ω → w =ᵐ[domainMeasure Ω] u → EqOn w h Ω)

/-- Interior smoothness and the classical homogeneous equation for a local weak solution. -/
def smoothWeakSolution : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (a : Space n) (R : ℝ) (A : MatrixField n)
      (u : Space n → ℝ),
    let Ω : Domain n := ⟨ball a R, isOpen_ball⟩
    ContDiffOn ℝ ∞ A Ω → LocallyUniformlyElliptic Ω (operator A) →
    LocallyH Ω 1 u → LocalWeakEquation Ω (operator A) u (fun _ => 0) →
    HasSmoothRepresentative Ω A u

/-- The same conclusion for an H¹ class satisfying the compact-test identity. -/
def smoothWeakSolutionOfWeakEquation : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (a : Space n) (R : ℝ) (A : MatrixField n),
    let Ω : Domain n := ⟨ball a R, isOpen_ball⟩
    ∀ u : H ℝ Ω 1,
    ContDiffOn ℝ ∞ A Ω → LocallyUniformlyElliptic Ω (operator A) →
    WeakEquation Ω (operator A) u (fun _ => 0) →
    HasSmoothRepresentative Ω A (hUnderlying Ω 1 u)

end Geo0701.SmoothWeakSolution.Spec
