import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D02_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_PascalDet

namespace JointGeometry.PascalSixPointSpec

variable {F : Type*} [Field F]

/-- Vector subspaces of the intersections of the three pairs of opposite sides. -/
def oppositeMeets (p : Fin 6 → Projectivization F (Fin 3 → F)) :
    Fin 3 → Submodule F (Fin 3 → F) :=
  let side := fun i j => (p i).submodule ⊔ (p j).submodule
  ![side 0 1 ⊓ side 3 4, side 1 2 ⊓ side 4 5, side 2 3 ⊓ side 5 0]

/-- The opposite-side intersections are projective points. They are collinear
exactly when a conic contains the six vertices. Every such conic is nonsingular
and its equation is unique up to nonzero scalar multiplication. -/
def sixPointConic : Prop :=
  ∀ {F : Type*} [Field F], (2 : F) ≠ 0 →
    ∀ p : Fin 6 → Projectivization F (Fin 3 → F),
      Function.Injective p →
      (∀ i : Fin 3 ↪ Fin 6, ∀ L : Submodule F (Fin 3 → F),
        ProjectiveSpec.IsLine L → ¬ ∀ j, p (i j) ∈ ProjectiveSpec.pointSet L) →
      (∀ i, ∃ q : Projectivization F (Fin 3 → F), q.submodule = oppositeMeets p i) ∧
      ((∃ L : Submodule F (Fin 3 → F),
          ProjectiveSpec.IsLine L ∧ ∀ i, oppositeMeets p i ≤ L) ↔
        ∃ E : QuadricsSpec.ProjectiveEquation F (Fin 3),
          ∀ i, p i ∈ QuadricsSpec.projectiveLocus E) ∧
      ∀ E : QuadricsSpec.ProjectiveEquation F (Fin 3),
        (∀ i, p i ∈ QuadricsSpec.projectiveLocus E) →
        QuadricsSpec.IsNonsingular E.rep ∧
        ∀ E' : QuadricsSpec.ProjectiveEquation F (Fin 3),
          (∀ i, p i ∈ QuadricsSpec.projectiveLocus E') → E' = E

end JointGeometry.PascalSixPointSpec
