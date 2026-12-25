import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Projective
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace JointGeometry.Pascal

variable {F : Type*} [Field F]

/-- A triple of homogeneous representatives is collinear when all three vectors lie
in the two-dimensional subspace of a projective line. -/
def Collinear (a : Fin 3 → Fin 3 → F) : Prop :=
  ∃ L : Submodule F (Fin 3 → F), ProjectiveSpec.IsLine L ∧ ∀ i, a i ∈ L

/-- The representatives are nonzero, their projective points are distinct, and
each triple indexed by distinct indices is noncollinear. -/
def InGeneralPosition (a : Fin 6 → Fin 3 → F) : Prop :=
  (∀ i, a i ≠ 0) ∧
    Function.Injective (fun i => Submodule.span F {a i}) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ Collinear ![a i, a j, a k]

/-- The first five vertices are the conic points at infinity, zero, one, u and v. -/
def vertices (u v x y z : F) : Fin 6 → Fin 3 → F :=
  ![![0, 0, 1], ![1, 0, 0], ![1, 1, 1], ![1, u, u ^ 2], ![1, v, v ^ 2], ![x, y, z]]

/-- The vector subspace of the side through two homogeneous representatives. -/
def join (a b : Fin 3 → F) : Submodule F (Fin 3 → F) :=
  Submodule.span F {a} ⊔ Submodule.span F {b}

/-- The vector intersections for sides 12 and 45, 23 and 56, 34 and 61. -/
def oppositeSideMeets (a : Fin 6 → Fin 3 → F) :
    Fin 3 → Submodule F (Fin 3 → F) :=
  ![join (a 0) (a 1) ⊓ join (a 3) (a 4),
    join (a 1) (a 2) ⊓ join (a 4) (a 5),
    join (a 2) (a 3) ⊓ join (a 5) (a 0)]

/-- The paper's row representatives in the same order as the opposite-side meets. -/
def oppositeSideRows (u v x y z : F) : Matrix (Fin 3) (Fin 3) F :=
  let m := z - y - v * (v - 1) * x
  let ℓ := v * z - v ^ 2 * y
  !![1, 0, -u * v; m, ℓ, ℓ; x, y, -u * x + (u + 1) * y]

end JointGeometry.Pascal

namespace JointGeometry.PascalSpec

open Pascal

def collinearIffDetZero : Prop :=
  ∀ {F : Type*} [Field F] (a : Matrix (Fin 3) (Fin 3) F),
    Collinear a ↔ a.det = 0

def oppositeSideRowsDet : Prop :=
  ∀ {F : Type*} [Field F] (u v x y z : F),
    (oppositeSideRows u v x y z).det = u * v * (v - 1) * (x * z - y ^ 2)

def oppositeSideRowsRepresentMeets : Prop :=
  ∀ {F : Type*} [Field F] (u v x y z : F),
    u ≠ 0 → u ≠ 1 → v ≠ 0 → v ≠ 1 → u ≠ v →
    InGeneralPosition (vertices u v x y z) →
    ∀ i, oppositeSideRows u v x y z i ≠ 0 ∧
      Submodule.span F {oppositeSideRows u v x y z i} =
        oppositeSideMeets (vertices u v x y z) i

def oppositeSideRowsCollinearIff : Prop :=
  ∀ {F : Type*} [Field F] (u v x y z : F),
    u ≠ 0 → v ≠ 0 → v ≠ 1 →
    (Collinear (oppositeSideRows u v x y z) ↔ x * z = y ^ 2)

end JointGeometry.PascalSpec
