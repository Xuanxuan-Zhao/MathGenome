import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Normal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Cones
import Mathlib.RingTheory.Ideal.Colon

namespace JointGeometry.GroebnerCones.Complement.Spec

open MvPolynomial
open Specs.JointGeometry.Groebner

universe u v w

attribute [local instance] MvPolynomial.gradedAlgebra
open scoped Classical


/-- A maximum-degree generator from the original set can be kept in a finite list. -/
def finiteGenerators : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (S : Set (MvPolynomial (Fin n) K)) (f : (MvPolynomial (Fin n) K)),
    f ∈ S → ∃ fs : List (MvPolynomial (Fin n) K), (∀ g ∈ fs, g ∈ S) ∧
      Ideal.span (↑(f :: fs).toFinset : Set (MvPolynomial (Fin n) K)) = Ideal.span S

/-- A list with a chosen maximum-degree member admits that member as its first entry. -/
def maximumFirst : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (fs : List (MvPolynomial (Fin n) K)) (f : (MvPolynomial (Fin n) K)),
    f ∈ fs → ∃ gs : List (MvPolynomial (Fin n) K), fs.Perm (f :: gs)

/-- Raising the starting degree preserves the space and its finite direct sum. -/
def raiseStart : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] {ι : Type w} [Fintype ι]
    (s : ℕ) (C : ι → Cone K n) (W : Submodule K (MvPolynomial (Fin n) K)),
    IsConeDecomposition C W → IsStandard s C →
    ∃ (κ : Type w) (_ : Fintype κ) (D : κ → Cone K n),
      IsConeDecomposition D W ∧ IsStandard (s + 1) D

/-- The normal space of a homogeneous colon, multiplied by the new generator,
is the graded direct complement at a generator-adjunction step. -/
def colonComplement : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (f : (MvPolynomial (Fin n) K)),
    I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
    f ≠ 0 → f.IsHomogeneous f.totalDegree →
    let J := I.colon ({f} : Set (MvPolynomial (Fin n) K))
    let W := (standardMonomialSpanValue m J).map (LinearMap.mulLeft K f)
    J.IsHomogeneous (homogeneousSubmodule (Fin n) K) ∧
    Disjoint (I.restrictScalars K) W ∧
    I.restrictScalars K ⊔ W = (I ⊔ Ideal.span ({f} : Set (MvPolynomial (Fin n) K))).restrictScalars K ∧
    (∀ p ∈ W, ∀ d, homogeneousComponent d p ∈ W) ∧
    (J = ⊤ → W = ⊥) ∧
    ∃ (ι : Type) (_ : Fintype ι) (C : ι → Cone K n),
      IsConeDecomposition C W ∧ IsStandard f.totalDegree C

/-- The input ideal is the graded direct sum of its first principal ideal
and a space with a standard cone decomposition starting at the maximum degree. -/
def idealComplement : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0,v} (Fin n))
    (f : (MvPolynomial (Fin n) K)) (fs : List (MvPolynomial (Fin n) K)),
    (∀ g ∈ f :: fs, g ≠ 0 ∧ g.IsHomogeneous g.totalDegree ∧ g.totalDegree ≤ f.totalDegree) →
    ∃ (W : Submodule K (MvPolynomial (Fin n) K)) (ι : Type) (_ : Fintype ι) (C : ι → Cone K n),
      Disjoint ((Ideal.span ({f} : Set (MvPolynomial (Fin n) K))).restrictScalars K) W ∧
      (Ideal.span ({f} : Set (MvPolynomial (Fin n) K))).restrictScalars K ⊔ W =
        (Ideal.span (↑(f :: fs).toFinset : Set (MvPolynomial (Fin n) K))).restrictScalars K ∧
      (∀ p ∈ W, ∀ d, homogeneousComponent d p ∈ W) ∧
      IsConeDecomposition C W ∧ IsStandard f.totalDegree C

end JointGeometry.GroebnerCones.Complement.Spec
