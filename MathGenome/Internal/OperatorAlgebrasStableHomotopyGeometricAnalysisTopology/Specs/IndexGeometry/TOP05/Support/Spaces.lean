import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellStructures
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open JointGeometry.Spectra.Specs
open P202.Cellular
open scoped unitInterval
universe u

namespace IndexGeometry.TOP05.Spaces

/- The ambient BasedSpace operations are also defined on raw spaces.
The category of the chapter restricts objects by IsCGWH. -/

abbrev ObjectsType := Type (u+1)

abbrev Objects : ObjectsType.{u} :=
  {X : BasedSpace.{u} // IsCGWH X}

abbrev MapsType := BasedSpace.{u} → BasedSpace.{u} → Type u

abbrev Maps : MapsType.{u} :=
  BasedMap

abbrev ClassesType := BasedSpace.{u} → BasedSpace.{u} → Type u

abbrev Classes : ClassesType.{u} :=
  basedHomotopyClasses

abbrev productType := BasedSpace.{u} → BasedSpace.{u} → BasedSpace.{u}

abbrev product : productType.{u} :=
  fun X Y =>
  letI : TopologicalSpace (X × Y) := TopologicalSpace.compactlyGenerated.{u} (X × Y)
  based (X × Y) (X.point, Y.point)

abbrev mappingSpaceType := BasedSpace.{u} → BasedSpace.{u} → BasedSpace.{u}

abbrev mappingSpace : mappingSpaceType.{u} :=
  fun X Y =>
  let t : TopologicalSpace (BasedMap X Y) :=
    TopologicalSpace.induced BasedMap.hom (inferInstance : TopologicalSpace C(X, Y))
  letI : TopologicalSpace (BasedMap X Y) :=
    @TopologicalSpace.compactlyGenerated.{u} (BasedMap X Y) t
  based (BasedMap X Y) (BasedMap.const X Y)

abbrev smashProductType := BasedSpace.{u} → BasedSpace.{u} → BasedSpace.{u}

abbrev smashProduct : smashProductType.{u} :=
  smash

abbrev plusType := TopCat.{u} → BasedSpace.{u}

abbrev plus : plusType.{u} :=
  fun X =>
  based (X ⊕ (PUnit : Type u)) (Sum.inr PUnit.unit)

abbrev bouquetType := {J : Type u} → (J → BasedSpace.{u}) → BasedSpace.{u}

abbrev bouquet : bouquetType.{u} :=
  @wedgeSpace

abbrev sphereType := ℕ → BasedSpace.{0}

abbrev sphere : sphereType :=
  fun n =>
  based (Sphere (n + 1)) ⟨EuclideanSpace.single 0 1, by
    simp [EuclideanSpace.single]⟩

abbrev piType := ℕ → BasedSpace.{u} → Type u

abbrev pi : piType.{u} :=
  fun n X => HomotopyGroup.Pi n X X.point

abbrev componentsType := TopCat.{u} → Type u

abbrev components : componentsType.{u} :=
  fun X => ZerothHomotopy X

abbrev basedCellsType := (X : BasedSpace.{u}) → Type (u+1)

abbrev basedCells : basedCellsType.{u} :=
  fun X =>
  {C : CWStructure X // letI := C
                       ∃ e : Cell X 0, X.point ∈ openCell X 0 e}

abbrev pairsType := (X : BasedSpace.{u}) → basedCells X → Type u

abbrev pairs : pairsType.{u} :=
  fun X C =>
  letI : CWStructure X := C.val
  {A : Subcomplex X // X.point ∈ A.carrier}

abbrev dimensionLEType := (X : BasedSpace.{u}) → basedCells X → ℕ → Prop

abbrev dimensionLE : dimensionLEType.{u} :=
  fun X C d =>
  letI : CWStructure X := C.val
  ∀ n, Nonempty (Cell X n) → n ≤ d

abbrev hasDimensionType := (X : BasedSpace.{u}) → basedCells X → ℕ → Prop

abbrev hasDimension : hasDimensionType.{u} :=
  fun X C d =>
  letI : CWStructure X := C.val
  dimensionLE X C d ∧ Nonempty (Cell X d)

abbrev finiteCellsType := (X : BasedSpace.{u}) → basedCells X → Prop

abbrev finiteCells : finiteCellsType.{u} :=
  fun X C =>
  letI : CWStructure X := C.val
  Finite (Σ n, Cell X n)

abbrev connectedType := ℤ → TopCat.{u} → Prop

abbrev connected : connectedType.{u} :=
  fun c X =>
  (-1 ≤ c → Nonempty X) ∧
  (0 ≤ c → PathConnectedSpace X) ∧
  ∀ (n : ℕ), 1 ≤ n → (n : ℤ) ≤ c → ∀ x : X, Subsingleton (HomotopyGroup.Pi n X x)

abbrev homotopyFiberType := {X Y : BasedSpace.{u}} → BasedMap X Y → Y → TopCat.{u}

abbrev homotopyFiber : homotopyFiberType.{u} :=
  fun {X Y} f y =>
  let F := {p : X × C(I, Y) // p.2 0 = f p.1 ∧ p.2 1 = y}
  letI : TopologicalSpace F := TopologicalSpace.compactlyGenerated.{u} F
  TopCat.of F

abbrev connectedMapType := ℕ → {X Y : BasedSpace.{u}} → BasedMap X Y → Prop

abbrev connectedMap : connectedMapType.{u} :=
  fun k {_ Y} f =>
  ∀ y : Y, connected ((k : ℤ) - 1) (homotopyFiber f y)

end IndexGeometry.TOP05.Spaces
