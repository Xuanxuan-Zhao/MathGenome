import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ExternalProduct
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_RelativeShuffleCompatibility
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.RelativeHomologyKunneth

noncomputable section

open CategoryTheory Set
open scoped DirectSum TensorProduct unitInterval

universe u

namespace JointGeometry.PathSerre.ProductProbeSpecs

open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.Homology.Specs (Pair H HR relativeHomologyFunctor homologyFunctor)
open JointGeometry.PathLayers.Specs
open ProductDiagonalSpecs (WeakProduct baseProductStage endpointProductStage endpointProduct diagonal)
open RelativeShuffleSpecs (ProductCell cross)
open ExternalProductSpecs (total productLayer rectangleCross)
open P202Specs.RelativeFundamentalClass.Triple (subspacePair)
open P202Specs.RelativeFundamentalClass.CollarLocalization (subspacePairMap)
open P202Specs.AlexanderWhitney (Diagonal productSpace)
open Top03Specs.HomologyCrossProduct (unionPair homologyCrossProduct absoluteToRelative)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The layer of the sum filtration, in the ordinary product of the bases. -/
def baseProductLayer (B : BasedCW.{u}) (n : ℕ) : Pair.{u} :=
  subspacePair (baseProductStage B n) (baseProductStage B (n+1))

/-- Include a base rectangle with its two lower faces in the product layer. -/
def baseRectangleMap (B : BasedCW.{u}) (i j : ℕ) :
    unionPair (layer (𝟙 B.space) i) (layer (𝟙 B.space) j) ⟶ baseProductLayer B (i+j) := by
  have hrect {a b n : ℕ} (h : a+b<n) :
      stageSet (𝟙 B.space) (a+1) ×ˢ stageSet (𝟙 B.space) (b+1) ⊆ baseProductStage B n :=
    fun _ hz => mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨h, hz⟩⟩⟩
  have hm (x : (unionPair (layer (𝟙 B.space) i) (layer (𝟙 B.space) j)).space) :
      (x.1.val, x.2.val) ∈ baseProductStage B (i+j+1) :=
    hrect (a := i) (b := j) (by omega) ⟨x.1.property,x.2.property⟩
  refine ⟨TopCat.ofHom ⟨fun x => ⟨(x.1.val,x.2.val),hm x⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk hm⟩, ?_⟩
  intro x hx
  rcases hx with hx | hx
  · cases i with
    | zero =>
      have h : x.1.val ∈ stageSet (𝟙 B.space) 0 := hx
      simp [stageSet, skeletonBelow, Topology.CWComplex.skeletonLT_zero_eq_empty] at h
    | succ i => exact hrect (a := i) (b := j) (by omega) ⟨hx,x.2.property⟩
  · cases j with
    | zero =>
      have h : x.2.val ∈ stageSet (𝟙 B.space) 0 := hx
      simp [stageSet, skeletonBelow, Topology.CWComplex.skeletonLT_zero_eq_empty] at h
    | succ j => exact hrect (a := i) (b := j) (by omega) ⟨x.1.property,hx⟩

abbrev DiskGenerators (_B : BasedCW.{u}) := ∀ n, HR F₂ (disk.{u} n) n

/-- The normalized basis vector is the cross of the two base characteristic classes. -/
def baseRectangleClass (B : BasedCW.{u}) (g : DiskGenerators B) (n : ℕ)
    (c : ProductCell B n) : HR F₂ (baseProductLayer B n) n := by
  obtain ⟨⟨⟨i,a⟩,⟨j,b⟩⟩,hc⟩ := c
  change i+j=n at hc
  subst n
  exact (relativeHomologyFunctor F₂ ((i+j : ℕ) : ℤ)).map (baseRectangleMap B i j)
    (cross (layer (𝟙 B.space) i) (layer (𝟙 B.space) j) i j
      ((relativeHomologyFunctor F₂ i).map (characteristic B i a) (g i))
      ((relativeHomologyFunctor F₂ j).map (characteristic B j b) (g j)))

abbrev ProductBasis (B : BasedCW.{u}) (n : ℕ) :=
  Module.Basis (ProductCell B n) F₂ (HR F₂ (baseProductLayer B n) n)

def BaseStagePreserving (B : BasedCW.{u}) (δ : C(B.toBasedSpace, B.toBasedSpace × B.toBasedSpace)) : Prop :=
  ∀ p, MapsTo δ (skeletonBelow B p) (baseProductStage B p)

def baseLayerMap (B : BasedCW.{u}) (δ : C(B.toBasedSpace, B.toBasedSpace × B.toBasedSpace))
    (h : BaseStagePreserving B δ) (p : ℕ) :
    layer (𝟙 B.space) p ⟶ baseProductLayer B p :=
  subspacePairMap δ (h p) (h (p+1))

def PathStagePreserving (B : BasedCW.{u}) (δ : pathSpace B ⟶ total B) : Prop :=
  ∀ p, MapsTo δ (stageSet (endpoint B) p) (endpointProductStage B p)

def pathLayerMap (B : BasedCW.{u}) (δ : pathSpace B ⟶ total B)
    (h : PathStagePreserving B δ) (p : ℕ) :
    layer (endpoint B) p ⟶ productLayer B p :=
  subspacePairMap δ.hom (h p) (h (p+1))

abbrev LoopPair (B : BasedCW.{u}) := emptyPair (fiber B)
abbrev LoopTensor (B : BasedCW.{u}) (d : ℕ × ℕ) :=
  Top03Specs.RelativeHomologyKunneth.TensorSummand F₂ (LoopPair B) (LoopPair B) d
abbrev LoopTensorSum (B : BasedCW.{u}) (q : ℕ) :=
  Top03Specs.RelativeHomologyKunneth.TensorSum F₂ (LoopPair B) (LoopPair B) q

/-- The graded Künneth map on the two empty-relative fiber pairs. -/
def fiberCross (B : BasedCW.{u}) (q : ℕ) :
    LoopTensorSum B q →ₗ[F₂] HR F₂ (unionPair (LoopPair B) (LoopPair B)) q := by
  classical
  apply DirectSum.toModule
  rintro ⟨⟨r,s⟩,h⟩
  change r+s=q at h
  subst q
  exact homologyCrossProduct F₂ (LoopPair B) (LoopPair B) r s

def fiberDiagonalClass (B : BasedCW.{u}) (q : ℕ) (z : H F₂ (fiber B) q) :
    HR F₂ (unionPair (LoopPair B) (LoopPair B)) q :=
  absoluteToRelative F₂ _ q
    ((homologyFunctor F₂ q).map (TopCat.ofHom (diagonal (fiber B))) z)

abbrev DiskLifts (B : BasedCW.{u}) :=
  ∀ (p : ℕ), Cell B p → (diskProduct B p ⟶ layer (endpoint B) p)

def relativeProbe (B : BasedCW.{u}) (p q : ℕ)
    (g : HR F₂ (disk.{u} p) p) (l : diskProduct B p ⟶ layer (endpoint B) p) :
    (↥(HR F₂ (LoopPair B) q)) →ₗ[F₂] (↥(HR F₂ (layer (endpoint B) p) ((p+q : ℕ) : ℤ))) :=
  ((relativeHomologyFunctor F₂ ((p+q : ℕ) : ℤ)).map l).hom.comp
    ((homologyCrossProduct F₂ (disk p) (LoopPair B) p q).comp
      (TensorProduct.mk F₂ (↥(HR F₂ (disk.{u} p) p)) (↥(HR F₂ (LoopPair B) q)) g))

/-- A fiber tensor on a pair of cells gives the corresponding endpoint
rectangle class, using the shuffle on the actual layer pairs. -/
def endpointRectangle (B : BasedCW.{u}) (g : DiskGenerators B) (l : DiskLifts B)
    (n q : ℕ) (c : ProductCell B n) :
    LoopTensorSum B q →ₗ[F₂] HR F₂ (productLayer B n) ((n+q : ℕ) : ℤ) := by
  classical
  obtain ⟨⟨⟨i,a⟩,⟨j,b⟩⟩,hc⟩ := c
  change i+j=n at hc
  subst n
  apply DirectSum.toModule
  rintro ⟨⟨r,s⟩,hs⟩
  change r+s=q at hs
  subst q
  have e : (i+r)+(j+s) = (i+j)+(r+s) := Nat.add_add_add_comm i r j s
  exact e ▸
    (((relativeHomologyFunctor F₂ (((i+r)+(j+s) : ℕ) : ℤ)).map
        (ExternalProductSpecs.rectangleLayerMap B i j)).hom.comp
      ((homologyCrossProduct F₂ (layer (endpoint B) i) (layer (endpoint B) j) (i+r) (j+s)).comp
        (TensorProduct.map (relativeProbe B i r (g i) (l i a)) (relativeProbe B j s (g j) (l j b)))))

namespace Expected

def baseProductBasis : Prop :=
  ∀ (B : BasedCW.{u}) (g : DiskGenerators B), (∀ n, g n ≠ 0) →
    ∀ n, ∃ b : ProductBasis B n, ∀ c, b c = baseRectangleClass B g n c

def fiberCrossBijective : Prop :=
  ∀ (B : BasedCW.{u}) (q : ℕ), Function.Bijective (fiberCross B q)

/-- For each cellular approximation, the terminal lift has the indicated
formula with the coefficients of that very approximation on the base. -/
def productProbeCoordinates : Prop :=
  ∀ (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace]
    (A : C(unitInterval × B.toBasedSpace, WeakProduct B))
    (h₀ : ∀ x, (A (0,x)).point = (x,x))
    (h₁ : ∀ n, MapsTo (fun x => (A (1,x)).point) (skeletonBelow B n) (baseProductStage B n))
    (g : DiskGenerators B) (hg : ∀ n, g n ≠ 0)
    (l : DiskLifts B) (hl : ∀ n c, IsDiskLift B n c (l n c))
    (b : ∀ n, ProductBasis B n) (hb : ∀ n c, b n c = baseRectangleClass B g n c),
    ∃ (δ : C(B.toBasedSpace, B.toBasedSpace × B.toBasedSpace))
      (hδ : ∀ x, δ x = (A (1,x)).point)
      (L : C(unitInterval × pathSpace B, total B))
      (hL : ∀ t x, endpointProduct B (L (t,x)) = (A (t,endpoint B x)).point)
      (hstage : PathStagePreserving B
        (TopCat.ofHom (L.comp ⟨fun x => (1,x), continuous_const.prodMk continuous_id⟩))),
      (∀ x, L (0,x) = (x,x)) ∧
      ∀ (n q : ℕ) (i : Cell B n) (z : H F₂ (fiber B) q) (w : LoopTensorSum B q),
        fiberCross B q w = fiberDiagonalClass B q z →
        let α := (b n).repr ((relativeHomologyFunctor F₂ n).map
          (characteristic B n i ≫ baseLayerMap B δ (fun p x hx => (hδ x).symm ▸ h₁ p hx) n) (g n))
        (relativeHomologyFunctor F₂ ((n+q : ℕ) : ℤ)).map
          (pathLayerMap B _ hstage n) (cellProbe B n q (g n) (l n i) z) =
          α.sum (fun c a => a • endpointRectangle B g l n q c w)

end Expected
end JointGeometry.PathSerre.ProductProbeSpecs
