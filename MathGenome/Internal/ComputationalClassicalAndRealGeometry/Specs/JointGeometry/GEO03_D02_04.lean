import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Quadrics

namespace JointGeometry.BrianchonSpec

open ProjectiveSpec QuadricsSpec

variable {F : Type*} [Field F]

/-- The vertex with index `i` is the intersection of the lines with indices
`i` and `i + 1`, where addition wraps around at six. -/
def vertices (L : Fin 6 → Submodule F (Fin 3 → F)) :
    Fin 6 → Submodule F (Fin 3 → F) :=
  fun i => L i ⊓ L (i + 1)

/-- The joins of opposite vertices, in cyclic order. -/
def diagonals (L : Fin 6 → Submodule F (Fin 3 → F)) :
    Fin 3 → Submodule F (Fin 3 → F) :=
  ![vertices L 0 ⊔ vertices L 3, vertices L 1 ⊔ vertices L 4,
    vertices L 2 ⊔ vertices L 5]

/-- A contact point is represented by a nonzero isotropic vector, and its
tangent is the kernel of the first-order term of the conic equation there. -/
def IsTangent (H : HomogeneousQuadric F (Fin 3)) (L : Submodule F (Fin 3 → F)) : Prop :=
  ∃ x : Fin 3 → F, x ≠ 0 ∧ homogeneousEval H x = 0 ∧ tangentSpace H x = L

/-- Brianchon's criterion for a hexagon of six distinct lines in general position.
The conic is given by a projective equation, so uniqueness is up to scaling. -/
def brianchon : Prop :=
  ∀ {F : Type*} [Field F], (2 : F) ≠ 0 →
    ∀ L : Fin 6 → Submodule F (Fin 3 → F),
      (∀ i, IsLine (L i)) → Function.Injective L →
      (∀ i : Fin 3 ↪ Fin 6, ¬ ∃ p : Projectivization F (Fin 3 → F),
        ∀ j, p ∈ pointSet (L (i j))) →
      (∀ i, ∃ p : Projectivization F (Fin 3 → F), p.submodule = vertices L i) ∧
      (∀ i, IsLine (diagonals L i)) ∧
      ((∃ p : Projectivization F (Fin 3 → F), ∀ i, p ∈ pointSet (diagonals L i)) ↔
        ∃ E : ProjectiveEquation F (Fin 3),
          IsNonsingular E.rep ∧ ∀ i, IsTangent E.rep (L i)) ∧
      (∀ E E' : ProjectiveEquation F (Fin 3),
        IsNonsingular E.rep → (∀ i, IsTangent E.rep (L i)) →
        IsNonsingular E'.rep → (∀ i, IsTangent E'.rep (L i)) → E = E')

end JointGeometry.BrianchonSpec
