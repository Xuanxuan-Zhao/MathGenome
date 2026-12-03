import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RelativeObstructionStages
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RelativeHurewicz
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.PlusCellModel
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HigherHomotopy
import Mathlib.RepresentationTheory.Basic

noncomputable section

open CategoryTheory Set
open P202.Cellular P202Specs.Topology P202Specs.RelativeSingularChains
open P202Specs.CellularChains (referenceDiskPair pairConnecting)
open P202Specs.GoodPairQuotient (quotientSpace collapseSetoid)
open P202Specs.SingularChains (homology homologyFunctor)
open P202Specs.PrismHomotopy (PairHomotopy)
open P202.Topology
open scoped unitInterval Topology MonoidAlgebra

namespace KTheoryFoundations.CellularObstructionCocycleSpec

open CoverHomologySpec PlusCellModelSpec RelativeObstructionStageSpec TopologyModelSpec
open RelativeDiskHomotopySpec (prismPair)

universe u v w

/-- The prism boundary other than the interior of the bottom face. -/
def horn (k : ℕ) : Set (prismPair.{u} k).space :=
  {x | x.down.1 ∈ Cube.boundary (Fin k) ∨ x.down.2 = 1}

theorem horn_subset (k : ℕ) : horn.{u} k ⊆ (prismPair.{u} k).subspace :=
  fun _ hx => hx.imp id Or.inr

def prismPole (k : ℕ) : (prismPair.{u} k).sub :=
  ⟨ULift.up (fun _ => 1, 1), Or.inr (Or.inr rfl)⟩

def bottom (k : ℕ) (x : I^Fin k) : (prismPair.{u} k).sub :=
  ⟨ULift.up (x, 0), Or.inr (Or.inl rfl)⟩

/-- A representative of the boundary quotient parametrization. The pair
homotopy calibrates the representative by the identity of the oriented disk.
Its trace on the horn stays in the horn, which it collapses at time one. -/
structure BoundaryChart (k : ℕ) where
  disk : prismPair.{u} k ⟶ prismPair.{u} k
  deformation : PairHomotopy (𝟙 (prismPair.{u} k)) disk
  preservesHorn : ∀ t x, x ∈ horn.{u} k → deformation.homotopy (t, x) ∈ horn.{u} k
  collapse : ∀ x ∈ horn.{u} k, disk.map x = (prismPole k).val

def BoundaryChart.cube {k : ℕ} (b : BoundaryChart.{u} k) :
    ↥(GenLoop (Fin k) (prismPair.{u} k).sub (prismPole k)) :=
  ⟨⟨fun x => b.disk.restrict (bottom k x),
    b.disk.restrict.hom.continuous.comp
      ((Homeomorph.ulift.symm.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)⟩,
    fun _ hx => Subtype.ext (b.collapse _ (Or.inl hx))⟩

/-- The map of the cubical sphere represented by a cube whose boundary is constant. -/
def sphereMap {m : ℕ} {X : TopCat.{u}} {x : X} (g : CubeMap m x) :
    quotientSpace (RelativeHurewiczSpec.cubePair.{u} m) ⟶ X :=
  TopCat.ofHom
    ⟨Quotient.lift (fun a : (RelativeHurewiczSpec.cubePair.{u} m).space => g a.down)
      (by
        intro a b h
        change a = b ∨ (a.down ∈ CubeBoundary m ∧ b.down ∈ CubeBoundary m) at h
        rcases h with rfl | ⟨ha, hb⟩
        · rfl
        · exact (GenLoop.boundary g _ ha).trans (GenLoop.boundary g _ hb).symm),
      continuous_quot_lift _ (g.val.continuous.comp Homeomorph.ulift.continuous)⟩

/-- Fix the orientation of the cube sphere before choosing a disk chart. -/
abbrev SphereOrientation (m : ℕ) :=
  ℤ ≃ₗ[ℤ] homology ℤ ℤ (quotientSpace (RelativeHurewiczSpec.cubePair.{u} m)) (m : ℤ)

/-- Extend the deck action on the abelian higher homotopy group to the group ring. -/
def coefficientRepresentation {G : Type w} [Group G] {Y : TopCat.{v}} {y : Y} {k : ℕ}
    (ρ : G →* MulAut (HigherPi (k + 2) Y y)) :
    Representation ℤ G (Additive (HigherPi (k + 2) Y y)) where
  toFun q := ((ρ q).toMonoidHom.toAdditive).toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    intro a
    exact congrArg (fun e : MulAut (HigherPi (k + 2) Y y) => Additive.ofMul (e a.toMul))
      (map_one ρ)
  map_mul' q r := by
    apply LinearMap.ext
    intro a
    exact congrArg (fun e : MulAut (HigherPi (k + 2) Y y) => Additive.ofMul (e a.toMul))
      (map_mul ρ q r)

abbrev Coefficients {G : Type w} [Group G] {Y : TopCat.{v}} {y : Y} {k : ℕ}
    (ρ : G →* MulAut (HigherPi (k + 2) Y y)) :=
  (coefficientRepresentation ρ).asModule

section Input

variable {Z : TopCat.{u}} [CWStructure Z] (A : Subcomplex Z) (k : ℕ)
variable {z : stageSet A (k + 3)} (U : BasedUniversalCover Z z.val)
variable {G : Type w} [Group G] (label : G ≃* Pi1 Z z.val)
variable {Y : TopCat.{v}} {y : Y} (f : BasedMap z y)

abbrev deckLabels : G →* deck U.projection.map :=
  U.deckEquiv.toMonoidHom.comp label.toMonoidHom

abbrev ObstructionLayer := stageLayerPair U.projection.map A (k + 3)

def projectLower : C((ObstructionLayer A k U).sub, stageSet A (k + 3)) :=
  ⟨fun x => ⟨U.projection.map x.val.val, x.property⟩,
    (U.projection.map.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩

def liftedBasepoint : (ObstructionLayer A k U).sub := by
  have hz : U.projection.map U.point ∈ stageSet A (k + 3) := by
    rw [U.projection.point]
    exact z.property
  exact ⟨⟨U.point, stageSet_mono A (Nat.le_succ _) hz⟩, hz⟩

def liftedMap : BasedMap (liftedBasepoint A k U) y :=
  ⟨f.map.comp (projectLower A k U),
    (congrArg f.map (Subtype.ext U.projection.point)).trans f.point⟩

abbrev CCell (j : ℕ) := (cellularChains U.projection.map (deckLabels A k U label) A).X j

/-- Pull back the higher transport action through the actual inclusion
of the lower stage into the space covered by the based universal cover. -/
def IsCoefficientAction (ρ : G →* MulAut (HigherPi (k + 2) Y y)) : Prop :=
  ∀ (q : G) (d : Path z z),
    loopClass (d.map (downstairsInclusion A (k + 2)).continuous) = label q →
    ρ q = CubeCollar.equiv (n := k + 1)
      (((d.map f.map.continuous).cast f.point.symm f.point.symm).symm)

def diskBoundaryCube (b : BoundaryChart.{u} (k + 2))
    (D : prismPair.{u} (k + 2) ⟶ ObstructionLayer A k U) :
    CubeMap (k + 2) ((liftedMap A k U f).map (D.restrict (prismPole (k + 2)))) :=
  cubeMap
    (PointedMap.mk ((liftedMap A k U f).map.comp D.restrict.hom) rfl) b.cube

abbrev DiskOrientation :=
  ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (referenceDiskPair.{u} (k + 3)) ((k + 3 : ℕ) : ℤ)

/-- The oriented cube sphere maps to the reference boundary with the sign
specified by the connecting homomorphism of the reference disk pair. -/
def CalibratesBoundary (k : ℕ) (s : SphereOrientation.{u} (k + 2))
    (b : BoundaryChart.{u} (k + 2))
    (e : referenceDiskPair.{u} (k + 3) ≅ prismPair.{u} (k + 2))
    (o : DiskOrientation.{u} k) : Prop :=
  (homologyFunctor ℤ ℤ ((k + 2 : ℕ) : ℤ)).map
    (sphereMap b.cube ≫ e.inv.restrict) (s 1) =
  pairConnecting ℤ ℤ (referenceDiskPair.{u} (k + 3)) (k + 2) (o 1)

/-- The oriented attaching sphere and transport along any path in the lower
stage upstairs determine the cochain on every lifted characteristic class. -/
def IsGeometricCochain (ρ : G →* MulAut (HigherPi (k + 2) Y y))
    (b : BoundaryChart.{u} (k + 2))
    (e : referenceDiskPair.{u} (k + 3) ≅ prismPair.{u} (k + 2))
    (o : DiskOrientation.{u} k)
    (φ : CCell A k U label (k + 3) →ₗ[ℤ[G]] Coefficients ρ) : Prop :=
  ∀ (c : Cell Z (k + 3)) (L : C(Disk (k + 3), U.space))
    (hL : U.projection.map.comp L = characteristic Z (k + 3) c)
    (ω : relativeHomology ℤ ℤ (referenceDiskPair.{u} (k + 3)) ((k + 3 : ℕ) : ℤ))
    (x : CCell A k U label (k + 3)),
    IsCharacteristicClass U.projection.map (deckLabels A k U label) A (k + 3) c L hL ω x →
    let D := e.inv ≫ diskToStageLayer U.projection.map A (k + 3) c L hL
    ∀ d : Path (liftedBasepoint A k U) (D.restrict (prismPole (k + 2))),
      φ x = (o.symm ω) • Additive.ofMul
        (CubeCollar.equiv (n := k + 1)
          (((d.map (liftedMap A k U f).map.continuous).cast
            (liftedMap A k U f).point.symm rfl).symm)
          (cubeClass (diskBoundaryCube A k U f b D)))

end Input

/-- The degree-three and degree-four cellular obstructions with values
in the higher homotopy of the arbitrary connected target. -/
def obstructionCochain : Prop :=
  ∀ {Z : TopCat.{u}} [CWStructure Z] (A : Subcomplex Z) (k : ℕ), k ≤ 1 →
    ∀ (z : stageSet A (k + 3)) (U : BasedUniversalCover Z z.val)
      {G : Type w} [Group G] (label : G ≃* Pi1 Z z.val)
      {Y : TopCat.{v}} [CWStructure Y] [PathConnectedSpace Y] {y : Y} (f : BasedMap z y),
    ∀ s : SphereOrientation.{u} (k + 2),
    ∃ ρ : G →* MulAut (HigherPi (k + 2) Y y), IsCoefficientAction A k label f ρ ∧
      ∃ (b : BoundaryChart.{u} (k + 2))
        (e : referenceDiskPair.{u} (k + 3) ≅ prismPair.{u} (k + 2))
        (o : DiskOrientation.{u} k)
        (φ : CCell A k U label (k + 3) →ₗ[ℤ[G]] Coefficients ρ),
      CalibratesBoundary k s b e o ∧ IsGeometricCochain A k U label f ρ b e o φ

/-- The geometric cochain annihilates the actual cellular boundary for
each calibrated choice of its chart and orientation. -/
def obstructionCochain_cocycle : Prop :=
  ∀ {Z : TopCat.{u}} [CWStructure Z] (A : Subcomplex Z) (k : ℕ), k ≤ 1 →
    ∀ (z : stageSet A (k + 3)) (U : BasedUniversalCover Z z.val)
      {G : Type w} [Group G] (label : G ≃* Pi1 Z z.val)
      {Y : TopCat.{v}} [CWStructure Y] [PathConnectedSpace Y] {y : Y} (f : BasedMap z y)
      (ρ : G →* MulAut (HigherPi (k + 2) Y y)), IsCoefficientAction A k label f ρ →
    ∀ (s : SphereOrientation.{u} (k + 2)) (b : BoundaryChart.{u} (k + 2))
      (e : referenceDiskPair.{u} (k + 3) ≅ prismPair.{u} (k + 2))
      (o : DiskOrientation.{u} k)
      (φ : CCell A k U label (k + 3) →ₗ[ℤ[G]] Coefficients ρ),
      CalibratesBoundary k s b e o → IsGeometricCochain A k U label f ρ b e o φ →
      ∀ x, φ (cellularBoundary U.projection.map (deckLabels A k U label) A (k + 3) x) = 0

end KTheoryFoundations.CellularObstructionCocycleSpec
