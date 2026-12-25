import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ProductProbeCoordinates

noncomputable section

open CategoryTheory
open AdvancedHomologicalAlgebra FilteredPage FiniteFiltrationConvergence

universe u

namespace JointGeometry.PathSerre.CellularBaseCupSpecs

open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs (Cell characteristic layer)
open SkeletalSpecs (baseFiltration skeletalLayerComparison)
open RelativeShuffleSpecs (ProductCell)
open ProductProbeSpecs (DiskGenerators ProductBasis BaseStagePreserving
  baseLayerMap baseRectangleClass)
open ProductDiagonalSpecs (diagonal)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev ClosedBase (B : BasedCW.{u}) (p : ℕ) :=
  (closed (baseFiltration B) p p : ModuleCat F₂)

/-- The ordinary class of a closed cochain in the base filtration. -/
abbrev totalClass (B : BasedCW.{u}) (p : ℕ) :
    ClosedBase B p ⟶ HC F₂ B.space p :=
  closedClass (baseFiltration B) p p ≫ (cohomologyPiece (baseFiltration B) p p).arrow

/-- Restriction of a closed cochain to the canonical relative layer. -/
def layerClass (B : BasedCW.{u}) (p : ℕ) :
    ClosedBase B p ⟶ HCR F₂ (layer (𝟙 B.space) p) p :=
  let F := baseFiltration B
  (F.step p).liftCycles (Subobject.ofLE _ _ inf_le_left) ((p : ℤ)+1) (by simp)
      (closed_step_d F p p) ≫
    (F.step p).homologyπ p ≫
    HomologicalComplex.homologyMap
      (F.projection p ≫ ((skeletalLayerComparison (𝟙 B.space)).iso p).hom) p

/-- The scalar cellular coordinate of the restricted cocycle. -/
def cellValue (B : BasedCW.{u}) (g : DiskGenerators B) (p : ℕ)
    (x : ClosedBase B p) (c : Cell B p) : F₂ :=
  relativeKronecker F₂ _ _ (layerClass B p x)
    ((relativeHomologyFunctor F₂ p).map (characteristic B p c) (g p))

/-- The tensor of the two scalar coordinate functions, supported on the
specified bidegree of the product layer. -/
def rectangleValue (B : BasedCW.{u}) (p s : ℕ)
    (a : Cell B p → F₂) (b : Cell B s → F₂) (c : ProductCell B (p+s)) : F₂ := by
  classical
  exact if hi : c.val.1.1 = p then
    if hj : c.val.2.1 = s then a (hi ▸ c.val.1.2) * b (hj ▸ c.val.2.2) else 0
  else 0

namespace Expected

/-- The closed scalar representatives in step p give every class in degree p. -/
def baseClosedSurjective : Prop :=
  ∀ (B : BasedCW.{u}) (p : ℕ), Function.Surjective (totalClass B p)

/-- Pullback along the given cellular diagonal computes the scalar cup with
the coefficients of that same approximation. -/
def cellularBaseCup : Prop :=
  ∀ (B : BasedCW.{u})
    (δ : C(B.toBasedSpace, B.toBasedSpace × B.toBasedSpace))
    (hδ : BaseStagePreserving B δ) (_ : ContinuousMap.Homotopic δ (diagonal B.space))
    (g : DiskGenerators B) (_ : ∀ n, g n ≠ 0)
    (p s : ℕ) (b : ProductBasis B (p+s))
    (_ : ∀ c, b c = baseRectangleClass B g (p+s) c)
    (x : ClosedBase B p) (y : ClosedBase B s),
    ∃ z : ClosedBase B (p+s),
      totalClass B (p+s) z = cup F₂ B.space p s (totalClass B p x) (totalClass B s y) ∧
      ∀ c : Cell B (p+s),
        let α := b.repr ((relativeHomologyFunctor F₂ (↑(p+s) : ℤ)).map
          (characteristic B (p+s) c ≫ baseLayerMap B δ hδ (p+s)) (g (p+s)))
        cellValue B g (p+s) z c =
          α.sum (fun d a => a * rectangleValue B p s (cellValue B g p x) (cellValue B g s y) d)

end Expected
end JointGeometry.PathSerre.CellularBaseCupSpecs
