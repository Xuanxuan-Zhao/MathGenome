import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_ResolutionDefs

namespace Specs.JointGeometry.GEO02.Cancel

open ModuleDefs ResolutionDefs
open scoped Matrix

noncomputable section

variable {k : Type*} [Field k] {n r : ℕ}
variable {target : Fin r → ℤ} {N : Submodule (Polynomial k n) (FreeModule k n r)}

abbrev Res := FiniteGradedFreeResolution (k := k) (n := n) target N

abbrev D (R : Res (target := target) (N := N)) (j : ℕ) :=
  (R.differential j).mulVecLin

def degreePreserving {p q : ℕ} (source : Fin p → ℤ) (dest : Fin q → ℤ)
    (f : FreeModule k n p →ₗ[Polynomial k n] FreeModule k n q) : Prop :=
  ∀ d x, x ∈ freeDegreePiece source d → f x ∈ freeDegreePiece dest d

/-- Projection onto the two-term summand, written as the boundary of its contracting homotopy. -/
def diskProjection (R : Res (target := target) (N := N))
    (H : ∀ j, FreeModule k n (R.rank j) →ₗ[Polynomial k n] FreeModule k n (R.rank (j+1))) :
    ∀ j, FreeModule k n (R.rank j) →ₗ[Polynomial k n] FreeModule k n (R.rank j)
  | 0 => (D R 0).comp (H 0)
  | j+1 => (D R (j+1)).comp (H (j+1)) + (H j).comp (D R j)

/-- A graded splitting over the identity of the resolved module. The disk is generated
by the source pivot vector and its image, and is contracted by the inverse pivot. -/
structure Cancellation (R R' : Res (target := target) (N := N))
    (i : ℕ) (a : Fin (R.rank i)) (b : Fin (R.rank (i+1))) where
  scalar : k
  scalar_ne_zero : scalar ≠ 0
  pivot : R.differential i a b = MvPolynomial.C scalar
  equal_shift : R.shifts (i+1) b = R.shifts i a
  same_length : R'.length = R.length
  rank_profile : ∀ j, R'.rank j + (if j = i ∨ j = i+1 then 1 else 0) = R.rank j
  inclusion : ∀ j, FreeModule k n (R'.rank j) →ₗ[Polynomial k n] FreeModule k n (R.rank j)
  project : ∀ j, FreeModule k n (R.rank j) →ₗ[Polynomial k n] FreeModule k n (R'.rank j)
  homotopy : ∀ j, FreeModule k n (R.rank j) →ₗ[Polynomial k n] FreeModule k n (R.rank (j+1))
  include_graded : ∀ j, degreePreserving (R'.shifts j) (R.shifts j) (inclusion j)
  project_graded : ∀ j, degreePreserving (R.shifts j) (R'.shifts j) (project j)
  homotopy_graded : ∀ j, degreePreserving (R.shifts j) (R.shifts (j+1)) (homotopy j)
  homotopy_at_pivot : ∀ x, homotopy i x =
    Pi.single b (MvPolynomial.C scalar⁻¹ * x a)
  homotopy_off_pivot : ∀ j, j ≠ i → homotopy j = 0
  include_chain : ∀ j x, D R j (inclusion (j+1) x) = inclusion j (D R' j x)
  project_chain : ∀ j x, project j (D R j x) = D R' j (project (j+1) x)
  include_augmentation : ∀ x, R.augmentation (inclusion 0 x) = R'.augmentation x
  project_augmentation : ∀ x, R'.augmentation (project 0 x) = R.augmentation x
  retract : ∀ j x, project j (inclusion j x) = x
  split_identity : ∀ j x, inclusion j (project j x) + diskProjection R homotopy j x = x

def cancelPivotType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} {target : Fin r → ℤ}
    {N : Submodule (Polynomial k n) (FreeModule k n r)}
    (R : FiniteGradedFreeResolution target N) (i : ℕ)
    (a : Fin (R.rank i)) (b : Fin (R.rank (i+1))),
    R.differential i a b ∉ homogeneousMaximalIdeal k n →
    ∃ R', Nonempty (Cancellation R R' i a b)

def CancellationStep (R' R : Res (target := target) (N := N)) : Prop :=
  ∃ i a b, Nonempty (Cancellation R R' i a b)

def minimizeType : Prop :=
  ∀ {k : Type*} [Field k] {n r : ℕ} {target : Fin r → ℤ}
    {N : Submodule (Polynomial k n) (FreeModule k n r)}
    (R : FiniteGradedFreeResolution target N),
    ∃ R', Relation.ReflTransGen CancellationStep R' R ∧ isMinimal R'

end

end Specs.JointGeometry.GEO02.Cancel
