import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_CADDefs

namespace JointGeometry.CAD

abbrev RationalPolynomial := @JointGeometry.Specs.CAD.RationalPolynomial
abbrev Cell := @JointGeometry.Specs.CAD.Cell
abbrev Stack := @JointGeometry.Specs.CAD.Stack
abbrev CylindricalDecomposition := @JointGeometry.Specs.CAD.CylindricalDecomposition
noncomputable abbrev polynomialSign := @JointGeometry.Specs.CAD.polynomialSign
abbrev SignInvariantOn := @JointGeometry.Specs.CAD.SignInvariantOn
abbrev SignInvariant := @JointGeometry.Specs.CAD.SignInvariant
noncomputable abbrev derivativeClosure := @JointGeometry.Specs.CAD.derivativeClosure
noncomputable abbrev truncateAt := @JointGeometry.Specs.CAD.truncateAt
noncomputable abbrev sylvesterAtDegree := @JointGeometry.Specs.CAD.sylvesterAtDegree
abbrev matrixMinor := @JointGeometry.Specs.CAD.matrixMinor
abbrev matrixMinors := @JointGeometry.Specs.CAD.matrixMinors
noncomputable abbrev productProjection := @JointGeometry.Specs.CAD.productProjection
noncomputable abbrev project := @JointGeometry.Specs.CAD.project
abbrev CoordinateCode := @JointGeometry.Specs.CAD.CoordinateCode
abbrev CoordinateCode.Denotes := @JointGeometry.Specs.CAD.CoordinateCode.Denotes
abbrev Sample := @JointGeometry.Specs.CAD.Sample
abbrev Sample.Denotes := @JointGeometry.Specs.CAD.Sample.Denotes
abbrev Sample.Extends := @JointGeometry.Specs.CAD.Sample.Extends
abbrev Sample.LiesIn := @JointGeometry.Specs.CAD.Sample.LiesIn
abbrev StackIndex := @JointGeometry.Specs.CAD.StackIndex
abbrev SampleTree := @JointGeometry.Specs.CAD.SampleTree
abbrev SampleChildren := @JointGeometry.Specs.CAD.SampleChildren

open Finset Polynomial

/-- Derivatives beyond the finite enumeration bound are zero. -/
theorem mem_derivativeClosure {n : ℕ} (family : Finset (RationalPolynomial (n + 1)))
    (q : RationalPolynomial (n + 1)) :
    q ∈ derivativeClosure family ↔ q ∈ family ∨
      q ≠ 0 ∧ ∃ f ∈ family, ∃ j : ℕ,
        Specs.VariableBlocks.lastVariableValue ℚ n q =
          (Polynomial.derivative : Polynomial (RationalPolynomial n) →
            Polynomial (RationalPolynomial n))^[j]
              (Specs.VariableBlocks.lastVariableValue ℚ n f) := by
  let e := Specs.VariableBlocks.lastVariableValue ℚ n
  simp only [derivativeClosure, Specs.CAD.derivativeClosure, mem_union, mem_biUnion,
    mem_image, mem_erase, mem_range]
  constructor
  · rintro (hq | ⟨f, hf, p, ⟨hp, j, -, rfl⟩, hq⟩)
    · exact Or.inl hq
    · have he := congrArg e hq
      rw [e.apply_symm_apply] at he
      refine Or.inr ⟨?_, f, hf, j, he.symm⟩
      intro h
      apply hp
      exact he.trans ((congrArg e h).trans e.map_zero)
  · rintro (hq | ⟨hq, f, hf, j, hj⟩)
    · exact Or.inl hq
    · have hp : e q ≠ 0 := fun h => hq (e.injective (h.trans e.map_zero.symm))
      have hlt : j < (e f).natDegree + 1 := by
        by_contra! h
        exact hp (hj.trans (Polynomial.iterate_derivative_eq_zero (p := e f) (by omega)))
      exact Or.inr ⟨f, hf, e q, ⟨hp, j, hlt, hj.symm⟩, e.symm_apply_apply q⟩

end JointGeometry.CAD
