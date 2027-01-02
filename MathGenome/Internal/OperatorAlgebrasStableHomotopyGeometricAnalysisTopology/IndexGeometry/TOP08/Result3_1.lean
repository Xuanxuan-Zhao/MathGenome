import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_1

noncomputable section
namespace IndexGeometry.TOP08

open P202Specs.Topology P202.Cellular P202.Topology.MappingCylinder JointTopology.Homotopy
universe u

/-- Relative torsion in the additive Whitehead group of the coefficient space. -/
abbrev HasRelativeTorsion : SimpleSpec.RelativeType.{u} := @SimpleSpec.relative.{u}

/-- Torsion on one connected component, based in the target. -/
abbrev HasWhiteheadTorsion : SimpleSpec.TorsionType.{u} := @SimpleSpec.torsion.{u}

/-- A finite CW equivalence with zero torsion on each paired component. -/
abbrev IsSimpleEquivalence : SimpleSpec.SimpleType.{u} := @SimpleSpec.simple.{u}

/-- Chosen compatible triangulation with the specified subset a subcomplex. -/
abbrev TriangulatedPair : SimpleSpec.PairType := SimpleSpec.pair

/-- Simplicity measured in the chosen smooth triangulations. -/
abbrev IsSmoothSimpleEquivalence : SimpleSpec.SmoothSimpleType := @SimpleSpec.smoothSimple

theorem HasWhiteheadTorsion.of_cellular
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]
    [Finite (Σ n, Cell X n)] [Finite (Σ n, Cell Y n)]
    (f : ContinuousMap.HomotopyEquiv X Y) (hf : IsCellular f.toFun)
    (b : Y) (τ : Wh (Pi1 Y b))
    (h : @HasRelativeTorsion (P202.Topology.MappingCylinder.Space f.toFun) Y _ _
      (Cells.cwStructure f.toFun hf) (bottomSubcomplex f.toFun hf) (retract f.toFun) b τ) :
    HasWhiteheadTorsion f.toFun b τ := by
  unfold HasWhiteheadTorsion SimpleSpec.torsion
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ⟨f, rfl⟩,
    f.toFun, hf, ContinuousMap.Homotopic.refl f.toFun, ?_⟩
  exact h

end IndexGeometry.TOP08
