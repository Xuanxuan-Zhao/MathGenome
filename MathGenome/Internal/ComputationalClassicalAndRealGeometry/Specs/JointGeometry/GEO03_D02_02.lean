import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Quadrics

namespace JointGeometry.FivePointConicSpec

/-- Five indexed points in the projective plane, with no line containing
the points at three distinct indices, determine a unique projective equation.
Its symmetric matrix is invertible. -/
def fivePointConic : Prop :=
  ∀ {F : Type*} [Field F], (2 : F) ≠ 0 →
    ∀ p : Fin 5 → Projectivization F (Fin 3 → F),
      (∀ i : Fin 3 ↪ Fin 5, ∀ L : Submodule F (Fin 3 → F),
        ProjectiveSpec.IsLine L → ¬ ∀ j, p (i j) ∈ ProjectiveSpec.pointSet L) →
      ∃ E : QuadricsSpec.ProjectiveEquation F (Fin 3),
        QuadricsSpec.IsNonsingular E.rep ∧
        (∀ i, p i ∈ QuadricsSpec.projectiveLocus E) ∧
        ∀ E' : QuadricsSpec.ProjectiveEquation F (Fin 3),
          (∀ i, p i ∈ QuadricsSpec.projectiveLocus E') → E' = E

end JointGeometry.FivePointConicSpec
