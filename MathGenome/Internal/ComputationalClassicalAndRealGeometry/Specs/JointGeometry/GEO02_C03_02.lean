import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_02_Closure

namespace JointGeometry.Specs.ProjectedFiber

open VariableBlocks

universe u

/-- Closure of the projection in the Zariski topology on the retained coordinates. -/
def projectedClosureType : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {m r : ℕ}
    (I : Ideal (MvPolynomial (Fin (m + r)) K)),
    @closure _ (ProjectedClosure.affineZariskiTopologyValue K m)
      (projectValue (m := m) (r := r) '' zeroLocusValue K I) =
      zeroLocusValue K (contractionValue (m := m) (r := r) I)

/-- A positive-degree generator whose leading last-variable coefficient stays nonzero
at a point of the contracted zero locus ensures that the point lifts. -/
def liftOfLeadingCoefficientType : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {n s : ℕ}
    (f : Fin s → MvPolynomial (Fin (n + 1)) K) (a : Fin n → K),
    let I := Ideal.span (Set.range f)
    a ∈ zeroLocusValue K (contractionValue (m := n) (r := 1) I) →
    (∃ j, 0 < (lastVariableValue K n (f j)).natDegree ∧
      MvPolynomial.aeval a (lastVariableValue K n (f j)).leadingCoeff ≠ 0) →
    ∃ b : K, appendPointValue a b ∈ zeroLocusValue K I

end JointGeometry.Specs.ProjectedFiber
