import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar

/-! The actual path-fiber comparisons for the regular stages of a left bar module. -/

noncomputable section

open CategoryTheory Opposite Convexity
open scoped Simplicial Topology unitInterval

universe u

namespace KTheoryFoundations.BarStageComparisonSpec

open ReducedBarSpec TopologyModelSpec

variable {X : ReducedSimplicialBar.{u}}

abbrev FirstRow (X : ReducedSimplicialBar.{u}) := (realizedRows X).space.obj (op ⦋1⦌)

abbrev ModuleSpace (L : BarModuleDiagram X .left) := L.realizedRows.obj (op ⦋0⦌)

abbrev TotalSpace (L : BarModuleDiagram X .left) := realize L.realizedRows

abbrev BaseSpace (X : ReducedSimplicialBar.{u}) := realize (realizedRows X).space

abbrev baseVertex (X : ReducedSimplicialBar.{u}) := basepoint (realizedRows X)

abbrev StageMap (L : BarModuleDiagram X .left) :=
  (regularCoherentLeftModule X).Hom L (𝟙 X.rows)

abbrev projection (L : BarModuleDiagram X .left) : C(TotalSpace L, BaseSpace X) :=
  (realizeMap L.realizedAugmentation).hom

abbrev Fiber (L : BarModuleDiagram X .left) :=
  HomotopyFiber (projection L) (baseVertex X)

abbrev stageRowMap {L : BarModuleDiagram X .left} (f : StageMap L) :
    FirstRow X ⟶ ModuleSpace L :=
  f.realizedMap.app (op ⦋0⦌)

/-- The degree-zero characteristic point of a module element. -/
def zeroChart (L : BarModuleDiagram X .left) (y : ModuleSpace L) : TotalSpace L :=
  characteristic L.realizedRows ⦋0⦌ (y, ULift.up (StdSimplex.single 0))

theorem projection_zeroChart (L : BarModuleDiagram X .left) (y : ModuleSpace L) :
    projection L (zeroChart L y) = baseVertex X := by
  exact (realizeMap_characteristic L.realizedAugmentation ⦋0⦌ y _).trans
    (congrArg (zeroChart (BarModuleDiagram.trivial X .left)) ((realizedRows X).eq_zero _))

/-- Inclusion of the realized zero row in the actual path fiber. -/
def zeroRowInclusion (L : BarModuleDiagram X .left) : C(ModuleSpace L, Fiber L) where
  toFun y := ⟨(zeroChart L y, ContinuousMap.const I (baseVertex X)),
    (projection_zeroChart L y).symm, rfl⟩
  continuous_toFun := by
    have h : Continuous (zeroChart L) := by
      apply (characteristic L.realizedRows ⦋0⦌).hom.continuous.comp
      change Continuous[_, (kProd (ModuleSpace L) (simplex.obj ⦋0⦌)).str]
        (fun y : ModuleSpace L ↦ (y, ULift.up (StdSimplex.single 0)))
      have : CompactlyGeneratedSpace (ModuleSpace L) := kification_cg _
      apply continuous_from_uCompactlyGeneratedSpace
      intro S g
      exact continuous_test (B := TopCat.of (ModuleSpace L × simplex.obj ⦋0⦌))
        ⟨fun s ↦ (g s, ULift.up (StdSimplex.single 0)), g.continuous.prodMk continuous_const⟩
    exact (h.prodMk continuous_const).subtype_mk _

/-- The representative of the regular stage in the path fiber. -/
abbrev stageInclusion {L : BarModuleDiagram X .left} (f : StageMap L) :
    C(FirstRow X, Fiber L) :=
  (zeroRowInclusion L).comp (stageRowMap f).hom

abbrev stageUnit {L : BarModuleDiagram X .left} (f : StageMap L) : TotalSpace L :=
  zeroChart L (stageRowMap f (monoidalUnit (realizedRows X)))

theorem projection_stageUnit {L : BarModuleDiagram X .left} (f : StageMap L) :
    projection L (stageUnit f) = baseVertex X :=
  projection_zeroChart L _

/-- Project an endpoint-fixed path to a loop at the actual reduced vertex. -/
def projectedLoop {L : BarModuleDiagram X .left} {e : TotalSpace L} (f : StageMap L)
    (he : projection L e = baseVertex X) (α : Path (stageUnit f) e) : Loops (baseVertex X) :=
  (α.map (projection L).continuous).cast (projection_stageUnit f).symm he.symm

/-- First traverse the actual bar edge and then the fixed projected loop. -/
def edgeThenLoop (X : ReducedSimplicialBar.{u}) (ℓ : Loops (baseVertex X)) :
    C(FirstRow X, Loops (baseVertex X)) :=
  letI : CompactlyGeneratedSpace (FirstRow X) := kification_cg _
  ⟨fun x ↦ (completionUnit (realizedRows X) x).trans ℓ,
    (completionUnit (realizedRows X)).continuous.path_trans continuous_const⟩

/-- Reverse a loop and include it at the specified endpoint in the path fiber. -/
def reversedLoopsInFiber {L : BarModuleDiagram X .left} {e : TotalSpace L}
    (he : projection L e = baseVertex X) : C(Loops (baseVertex X), Fiber L) :=
  (loopsToFiber (⟨projection L, he⟩ : BasedMap e (baseVertex X))).map.comp
    ⟨Path.symm, Path.continuous_symm⟩

def stageComparison : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} {L : BarModuleDiagram X .left} (f : StageMap L)
    {e : TotalSpace L} (he : projection L e = baseVertex X) (α : Path (stageUnit f) e),
    (stageInclusion f).Homotopic
      ((reversedLoopsInFiber he).comp (edgeThenLoop X (projectedLoop f he α)))

/-- At the stage unit the constant segment may be removed, leaving the reversed actual edge. -/
def stageComparisonAtUnit : Prop :=
  ∀ {X : ReducedSimplicialBar.{u}} {L : BarModuleDiagram X .left} (f : StageMap L),
    letI : CompactlyGeneratedSpace (FirstRow X) := kification_cg _
    (stageInclusion f).Homotopic
      ((reversedLoopsInFiber (projection_stageUnit f)).comp (completionUnit (realizedRows X)))

end KTheoryFoundations.BarStageComparisonSpec
