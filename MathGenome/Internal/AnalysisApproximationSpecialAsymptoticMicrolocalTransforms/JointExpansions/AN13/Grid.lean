import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Grid

/-! Public names for the chapter 8 constructions. The canonical data and
recursive equations live in Grid so later specifications can use them. -/
noncomputable section
namespace JointExpansions.AN13

abbrev dyadicCube := @Grid.dyadicCube
abbrev dyadicPartition := @Grid.dyadicPartition
abbrev omega := @Grid.omega
abbrev domainMeasure := @Grid.domainMeasure
abbrev box := @Grid.box
abbrev root := @Grid.root
abbrev child := @Grid.child
abbrev leaves := @Grid.leaves
abbrev splits := @Grid.splits
abbrev complexity := @Grid.complexity
abbrev fullGrid := @Grid.fullGrid
abbrev cubeAverage := @Grid.cubeAverage
abbrev leafAverages := @Grid.leafAverages
abbrev gridAverage := @Grid.gridAverage

end JointExpansions.AN13
