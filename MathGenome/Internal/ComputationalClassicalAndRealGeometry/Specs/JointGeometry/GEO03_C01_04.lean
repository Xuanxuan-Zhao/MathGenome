import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_DirectedSides

/-! GEO03-C01-04, directed Ceva with the parallel case. -/

set_option linter.checkUnivs false

namespace JointGeometry.Specs.GEO03

def DirectedCeva : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {A B C D E F : P} (h : IsDirectedTriangle A B C D E F),
    let AD := affineSpan ℝ ({A, D} : Set P)
    let BE := affineSpan ℝ ({B, E} : Set P)
    let CF := affineSpan ℝ ({C, F} : Set P)
    let rD := directedRatio h.2.1
    let rE := directedRatio h.2.2.1
    let rF := directedRatio h.2.2.2
    let commonPoint := fun X : P => X ∈ AD ∧ X ∈ BE ∧ X ∈ CF
    let allParallel := Parallel AD BE ∧ Parallel AD CF
    (rD * rE * rF = 1 ↔ (∃ X, commonPoint X) ∨ allParallel) ∧
    (rD * rE * rF = 1 → ((∃ X, commonPoint X) ↔ rE * rD + 1 + rD ≠ 0)) ∧
    ((∃ X, commonPoint X) → ∃! X, commonPoint X) ∧
    AD ≠ BE ∧ BE ≠ CF ∧ CF ≠ AD

end JointGeometry.Specs.GEO03
