import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Separate
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Binomial

namespace JointGeometry.GroebnerCones.HilbertSpec

open MvPolynomial
open scoped Polynomial

variable {K : Type*} [Field K] {n : ℕ}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Dimension of the degree-`t` component of a polynomial subspace. -/
noncomputable def hilbert (W : Submodule K (MvPolynomial (Fin n) K)) (t : ℕ) : ℕ :=
  Module.finrank K (W ⊓ homogeneousSubmodule (Fin n) K t : Submodule K _)

/-- Number of degree-`t` monomials in a cone of dimension parameter `i`
and base degree `u`. -/
def coneCount (i u t : ℕ) : ℕ :=
  if i = 0 then (if t = u then 1 else 0)
  else if u ≤ t then (t - u + i - 1).choose (i - 1) else 0

/-- The binomial polynomial with argument `X - u + i - 1`. -/
noncomputable def endpointTerm (u i : ℕ) : ℚ[X] :=
  Ring.choose (Polynomial.X - (u : ℚ[X]) + (i : ℚ[X]) - 1) i

/-- The eventual contribution from positive-dimensional cones. -/
noncomputable def conePolynomial (cones : ι → Cone K n) : ℚ[X] := by
  classical
  exact ∑ j ∈ Finset.univ.filter (fun j => 0 < (cones j).dimension),
    Ring.choose (Polynomial.X - ((cones j).baseDegree : ℚ[X]) +
      ((cones j).dimension : ℚ[X]) - 1) ((cones j).dimension - 1)

/-- The principal ideal as a vector subspace. -/
noncomputable def principal (f : MvPolynomial (Fin n) K) :
    Submodule K (MvPolynomial (Fin n) K) :=
  LinearMap.range (LinearMap.mulLeft K f)

/-- The splitting into the principal ideal and two spaces with exact standard
cone decompositions. The decompositions and homogeneity of the generator
make all three summands graded. -/
structure ExactSplitting (f : MvPolynomial (Fin n) K) (e : ℕ)
    (W V : Submodule K (MvPolynomial (Fin n) K))
    (A : ι → Cone K n) (B : κ → Cone K n) : Prop where
  nonzero : f ≠ 0
  homogeneous : f.IsHomogeneous e
  decomposeW : IsConeDecomposition A W
  decomposeV : IsConeDecomposition B V
  standardW : IsStandard e A
  standardV : IsStandard 0 B
  exactW : IsExact A
  exactV : IsExact B
  disjointWV : Disjoint W V
  disjointPrincipal : Disjoint (principal f) (W ⊔ V)
  spans : principal f ⊔ (W ⊔ V) = ⊤

def coneHilbert : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} (C : Cone K n) (t : ℕ),
    hilbert C.submodule t = coneCount C.dimension C.baseDegree t

def decompositionHilbert : Prop :=
  ∀ {K : Type*} [Field K] {n : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Cone K n} {W : Submodule K (MvPolynomial (Fin n) K)},
    IsConeDecomposition C W → ∀ t,
    hilbert W t = ∑ j, coneCount (C j).dimension (C j).baseDegree t

def fullDimensionEndpoints : Prop :=
  ∀ {K : Type*} [Field K] {n e : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : MvPolynomial (Fin n) K} {W V : Submodule K (MvPolynomial (Fin n) K)}
    {A : ι → Cone K n} {B : κ → Cone K n},
    ExactSplitting f e W V A B → 0 < n → endpoint e A n = e ∧ endpoint 0 B n = 0

def conePolynomialFormula : Prop :=
  ∀ {K : Type*} [Field K] {n s : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Cone K n}, IsStandard s C → IsExact C →
    conePolynomial C = Ring.choose (Polynomial.X - (s : ℚ[X]) + (n : ℚ[X])) n - 1 -
      ∑ i ∈ Finset.Icc 1 n, endpointTerm (endpoint s C i) i

def polynomialIdentity : Prop :=
  ∀ {K : Type*} [Field K] {n e : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : MvPolynomial (Fin n) K} {W V : Submodule K (MvPolynomial (Fin n) K)}
    {A : ι → Cone K n} {B : κ → Cone K n},
    ExactSplitting f e W V A B → 0 < n →
    ∑ i ∈ Finset.Icc 1 (n - 1),
      (endpointTerm (endpoint e A i) i + endpointTerm (endpoint 0 B i) i -
        2 * endpointTerm e i) = 0

def baseDegreeBound : Prop :=
  ∀ {K : Type*} [Field K] {n e : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : MvPolynomial (Fin n) K} {W V : Submodule K (MvPolynomial (Fin n) K)}
    {A : ι → Cone K n} {B : κ → Cone K n},
    ExactSplitting f e W V A B → 0 < n →
    (∀ j, (A j).baseDegree < max (endpoint e A 1) (endpoint 0 B 1)) ∧
    (∀ j, (B j).baseDegree < max (endpoint e A 1) (endpoint 0 B 1))

end JointGeometry.GroebnerCones.HilbertSpec
