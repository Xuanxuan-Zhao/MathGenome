import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Quadrics
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix

namespace JointGeometry.QuadricPolaritySpec

open ProjectiveSpec QuadricsSpec

variable {K ι : Type*} [Field K] [Fintype ι]

/-- The vector subspace whose projectivization is the polar hyperplane. -/
noncomputable def polarSubspace (H : HomogeneousQuadric K ι)
    (p : Projectivization K (ι → K)) : Submodule K (ι → K) :=
  (dotProductBilin K K ((H : Matrix ι ι K) *ᵥ p.rep)).ker

set_option linter.checkUnivs false in
def polarSubspaceType :=
  ∀ {K ι : Type*} [Field K] [Fintype ι], HomogeneousQuadric K ι →
    Projectivization K (ι → K) → Submodule K (ι → K)

def polarCoordinates : Prop :=
  ∀ {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι],
    (2 : K) ≠ 0 → 3 ≤ Fintype.card ι →
    ∀ (H : HomogeneousQuadric K ι), IsNonsingular H →
      ∀ (x : ι → K) (hx : x ≠ 0),
        (H : Matrix ι ι K) *ᵥ x ≠ 0 ∧
          polarSubspace H (Projectivization.mk K x hx) =
            (dotProductBilin K K ((H : Matrix ι ι K) *ᵥ x)).ker

def polarBijection : Prop :=
  ∀ {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι],
    (2 : K) ≠ 0 → 3 ≤ Fintype.card ι →
    ∀ (H : HomogeneousQuadric K ι), IsNonsingular H →
      Function.Injective (polarSubspace H) ∧
        Set.range (polarSubspace H) = {W | IsHyperplane W}

def polarReciprocity : Prop :=
  ∀ {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι],
    (2 : K) ≠ 0 → 3 ≤ Fintype.card ι →
    ∀ (H : HomogeneousQuadric K ι), IsNonsingular H →
      ∀ p q : Projectivization K (ι → K),
        q ∈ pointSet (polarSubspace H p) ↔ p ∈ pointSet (polarSubspace H q)

def polarDifferential : Prop :=
  ∀ {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι],
    (2 : K) ≠ 0 → 3 ≤ Fintype.card ι →
    ∀ (H : HomogeneousQuadric K ι), IsNonsingular H →
      ∀ (x : ι → K), x ≠ 0 → linearTerm H x ≠ 0 ∧
        ∀ y, linearTerm H x y = 2 * (x ⬝ᵥ ((H : Matrix ι ι K) *ᵥ y))

def polarTangent : Prop :=
  ∀ {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι],
    (2 : K) ≠ 0 → 3 ≤ Fintype.card ι →
    ∀ (H : HomogeneousQuadric K ι), IsNonsingular H →
      ∀ (x : ι → K) (hx : x ≠ 0), homogeneousEval H x = 0 →
        polarSubspace H (Projectivization.mk K x hx) = tangentSpace H x ∧
          Projectivization.mk K x hx ∈ pointSet (tangentSpace H x)

/-- The tangent hyperplanes form the image of the quadric under polarity. -/
def dualTangentEquation : Prop :=
  ∀ {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι],
    (2 : K) ≠ 0 → 3 ≤ Fintype.card ι →
    ∀ (H : HomogeneousQuadric K ι), IsNonsingular H →
      ∀ (u : ι → K), u ≠ 0 →
        ((dotProductBilin K K u).ker ∈ polarSubspace H '' zeroLocus H ↔
          u ⬝ᵥ ((H : Matrix ι ι K)⁻¹ *ᵥ u) = 0)

end JointGeometry.QuadricPolaritySpec
