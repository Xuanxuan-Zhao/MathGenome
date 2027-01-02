import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Spaces

noncomputable section
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05

/- Re-export the canonical definitions so downstream theorems and their
independent specifications use definitionally identical spaces. -/
abbrev Objects : Spaces.ObjectsType := @Spaces.Objects
abbrev Maps : Spaces.MapsType := @Spaces.Maps
abbrev Classes : Spaces.ClassesType := @Spaces.Classes
abbrev product : Spaces.productType := @Spaces.product
abbrev mappingSpace : Spaces.mappingSpaceType := @Spaces.mappingSpace
abbrev smashProduct : Spaces.smashProductType := @Spaces.smashProduct
abbrev plus : Spaces.plusType := @Spaces.plus
abbrev bouquet : Spaces.bouquetType := @Spaces.bouquet
abbrev sphere : Spaces.sphereType := @Spaces.sphere
abbrev pi : Spaces.piType := @Spaces.pi
abbrev components : Spaces.componentsType := @Spaces.components
abbrev basedCells : Spaces.basedCellsType := @Spaces.basedCells
abbrev pairs : Spaces.pairsType := @Spaces.pairs
abbrev dimensionLE : Spaces.dimensionLEType := @Spaces.dimensionLE
abbrev hasDimension : Spaces.hasDimensionType := @Spaces.hasDimension
abbrev finiteCells : Spaces.finiteCellsType := @Spaces.finiteCells
abbrev connected : Spaces.connectedType := @Spaces.connected
abbrev homotopyFiber : Spaces.homotopyFiberType := @Spaces.homotopyFiber
abbrev connectedMap : Spaces.connectedMapType := @Spaces.connectedMap

/-- Cubical degree zero records path components. -/
def piZeroEquiv (X : BasedSpace) : pi 0 X ≃ components X.space :=
  HomotopyGroup.pi0EquivZerothHomotopy

@[simp] theorem connected_neg_one (X : TopCat) : connected (-1) X ↔ Nonempty X := by
  constructor
  · exact fun h => h.1 le_rfl
  · intro h
    exact ⟨fun _ => h, fun h' => by omega, fun n hn hn' => by omega⟩

theorem connectedMap_zero_iff {X Y : BasedSpace} (f : BasedMap X Y) :
    connectedMap 0 f ↔ ∀ y : Y, Nonempty (homotopyFiber f y) := by
  change (∀ y : Y, connected ((0 : ℤ) - 1) (homotopyFiber f y)) ↔ _
  simp only [zero_sub, connected_neg_one]

end IndexGeometry.TOP05
