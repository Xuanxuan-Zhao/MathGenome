import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Cellular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Spaces
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C1_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellApprox
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWTopology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SingularPathPullback
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular JointTopology JointTopology.Homotopy
open CategoryTheory
open KTheoryFoundations.TopologyModelSpec (vertex)
open KTheoryFoundations.Topology hiding vertex
open KTheoryFoundations.Homotopy.SingularPathPullback
open scoped unitInterval Simplicial
universe u v

namespace IndexGeometry.TOP05.Cellular

theorem cofibration : CellularSpec.cofibration.{u,v} := C1_6.subcomplexCofibration

theorem basedExtension : CellularSpec.basedExtension.{u} := by
  intro X C₀ A Y hY
  let : CWStructure X := C₀.val
  intro f h h₀ hp
  obtain ⟨gx, ga, hi⟩ := C1_6.subcomplexCofibration.{u,u} X A.val
  let : HCG.Spec.Generated Y := hY.1
  obtain ⟨H, hstart, hA⟩ := hi.2 Y f.hom h h₀
  exact ⟨H, hstart, hA, fun t => (hA ⟨X.point, A.property⟩ t).trans (hp t)⟩

theorem relativeCellular : CellularSpec.relativeCellular.{u,v} :=
  JointTopology.relativeCellularApproximation

theorem compactSubset : CellularSpec.compactSubset.{u} := CWTopology.compact

theorem relativeApproximation : CellularSpec.relativeApproximation.{u} := C2_2.relative

theorem absoluteApproximation : CellularSpec.absoluteApproximation.{u} := C2_2.absolute

lemma point_mem_zero (X : BasedSpace.{u}) (C₀ : basedCells X) :
    letI : CWStructure X := C₀.val
    X.point ∈ skeleton X 0 := by
  let : CWStructure X := C₀.val
  obtain ⟨e, he⟩ := C₀.property
  exact Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨by simp, Set.mem_iUnion.mpr ⟨e, he⟩⟩⟩

theorem basedWhitehead : CellularSpec.basedWhitehead.{u} := by
  intro X Y cx cy f hf
  let : CWStructure X := cx.val
  let : CWStructure Y := cy.val
  obtain ⟨g, hg, hgf, hfg⟩ := C2_3.whiteheadBased f.hom hf X.point Y.point
    (point_mem_zero X cx) (point_mem_zero Y cy) f.point_eq
  exact ⟨⟨g, hg⟩, hgf, hfg⟩

theorem singularCounit : CellularSpec.singularCounit.{u} := by
  constructor
  · intro X
    exact ⟨⟨realizationCWStructure (TopCat.toSSet.obj X)⟩,
      (whiteheadCompatibility _).mp (singularCounit_weakEquivalence X)⟩
  · intro X Y f
    exact sSetTopAdj.counit.naturality f

open private realizationOpenCell_eq realizationChart_zero
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private lemma vertex_cell (S : SSet.{u}) (a : S _⦋0⦌) :
    letI := realizationCWStructure S
    ∃ e : Cell (SSet.toTop.obj S) 0, vertex a ∈ openCell (SSet.toTop.obj S) 0 e := by
  let := realizationCWStructure S
  let c : S.nonDegenerate 0 := ⟨a, by simp⟩
  refine ⟨c, (realizationOpenCell_eq S 0 c _).mpr
    ⟨Convexity.StdSimplex.single 0, ?_, realizationChart_zero a _⟩⟩
  intro j
  have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [hj]
  simp

theorem basedApproximation : CellularSpec.basedApproximation.{u} := by
  intro X
  let S := TopCat.toSSet.obj X.space
  let W := SSet.toTop.obj S
  let : CWStructure W := realizationCWStructure S
  let : T2Space W := CWStructure.hausdorff
  refine ⟨⟨C1_6.cwGenerated W, (weakHausdorff_of_t2 : WeakHausdorff.{u} W)⟩,
    ⟨⟨realizationCWStructure S, vertex_cell S (TopCat.toSSetObj₀Equiv.symm X.point)⟩⟩,
    ⟨(sSetTopAdj.counit.app X.space).hom, counit_vertex X.space X.point⟩,
    rfl, (singularCounit.1 X.space).2⟩

theorem singularVertexNatural : CellularSpec.singularVertexNatural.{u} := by
  intro X Y f
  rw [vertexNaturality]
  exact congrArg (fun y : Y => vertex (TopCat.toSSetObj₀Equiv.symm y)) f.point_eq

end IndexGeometry.TOP05.Cellular
