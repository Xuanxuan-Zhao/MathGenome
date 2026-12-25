import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathLayers

/-! Product skeleta and the lifted diagonal for the based endpoint fibration. -/

noncomputable section

open CategoryTheory Set
open scoped unitInterval

universe u v

namespace JointGeometry.PathSerre.ProductDiagonalSpecs

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.PathLayers.Specs

/-- The product stage of total cell dimension strictly less than `p`. -/
def productStage {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space) (p : ℕ) :
    Set (X × X) :=
  ⋃ (i : ℕ) (j : ℕ) (_ : i + j < p), stageSet f (i + 1) ×ˢ stageSet f (j + 1)

def baseProductStage (B : BasedCW.{u}) (p : ℕ) : Set (B.toBasedSpace × B.toBasedSpace) :=
  productStage (𝟙 B.space) p

def endpointProductStage (B : BasedCW.{u}) (p : ℕ) : Set (pathSpace B × pathSpace B) :=
  productStage (endpoint B) p

def closedCell (B : BasedCW.{u}) (n : ℕ) (c : Cell B n) : Set B.toBasedSpace :=
  letI := B.cells
  Topology.CWComplex.closedCell (C := (univ : Set B.toBasedSpace)) n c

/-- The underlying pairs of the CW product. -/
structure WeakProduct (B : BasedCW.{u}) where
  point : B.toBasedSpace × B.toBasedSpace

def rectangle {B : BasedCW.{u}} {i j : ℕ} (c : Cell B i) (d : Cell B j)
    (z : closedCell B i c × closedCell B j d) : WeakProduct B :=
  ⟨(z.1.val, z.2.val)⟩

/-- The final topology of the products of closed cells. -/
instance (B : BasedCW.{u}) : TopologicalSpace (WeakProduct B) :=
  ⨆ (i : ℕ) (j : ℕ) (c : Cell B i) (d : Cell B j),
    TopologicalSpace.coinduced (rectangle c d) inferInstance

def diagonal (X : Type u) [TopologicalSpace X] : C(X, X × X) :=
  ContinuousMap.id X |>.prodMk (ContinuousMap.id X)

def endpointProduct (B : BasedCW.{u}) :
    C(pathSpace B × pathSpace B, B.toBasedSpace × B.toBasedSpace) :=
  ⟨fun z => (endpoint B z.1, endpoint B z.2),
    ((endpoint B).hom.continuous.comp continuous_fst).prodMk
      ((endpoint B).hom.continuous.comp continuous_snd)⟩

/-- The CW approximation takes place in the weak product and starts at the diagonal. -/
def HasCellularDiagonal (B : BasedCW.{u}) : Prop :=
  ∃ H : C(unitInterval × B.toBasedSpace, WeakProduct B),
    (∀ x, (H (0, x)).point = (x, x)) ∧
    ∀ p, MapsTo (fun x => (H (1, x)).point) (skeletonBelow B p) (baseProductStage B p)

/-- The ordinary-product homotopy, together with a lift over its full duration. -/
def HasLiftedDiagonal (B : BasedCW.{u}) : Prop :=
  ∃ (H : C(unitInterval × B.toBasedSpace, WeakProduct B))
    (L : C(unitInterval × pathSpace B, pathSpace B × pathSpace B)),
    (∀ x, (H (0, x)).point = (x, x)) ∧
    (∀ p, MapsTo (fun x => (H (1, x)).point) (skeletonBelow B p) (baseProductStage B p)) ∧
    (∀ γ, L (0, γ) = (γ, γ)) ∧
    (∀ t γ, endpointProduct B (L (t, γ)) = (H (t, endpoint B γ)).point) ∧
    ∀ p, MapsTo (fun γ => L (1, γ)) (stageSet (endpoint B) p) (endpointProductStage B p)

namespace Expected

def productStage_type :=
  ∀ {B : BasedCW.{u}} {X : TopCat.{u}}, (X ⟶ B.space) → ℕ → Set (X × X)

def baseProductStage_type :=
  ∀ B : BasedCW.{u}, ℕ → Set (B.toBasedSpace × B.toBasedSpace)

def endpointProductStage_type :=
  ∀ B : BasedCW.{u}, ℕ → Set (pathSpace B × pathSpace B)

def weakProductToProduct : Prop :=
  ∀ B : BasedCW.{u}, Continuous (WeakProduct.point (B := B))

def weakProductCW : Prop :=
  ∀ B : BasedCW.{u}, ∃ hausdorff : T2Space (WeakProduct B),
    letI := hausdorff
    ∃ cells : Topology.CWComplex (univ : Set (WeakProduct B)),
      letI := cells
      ∀ p : ℕ,
        (Topology.CWComplex.skeletonLT (univ : Set (WeakProduct B)) p : Set (WeakProduct B)) =
          WeakProduct.point ⁻¹' baseProductStage B p

def cellularDiagonal := ∀ B : BasedCW.{u}, HasCellularDiagonal B

def liftedDiagonal := ∀ B : BasedCW.{u}, HasLiftedDiagonal B

def pathHomotopyLifting : Prop :=
  ∀ (B : BasedCW.{u}) {S : Type v} [TopologicalSpace S]
    (γ : C(S, pathSpace B)) (H : C(unitInterval × S, B.toBasedSpace)),
    (∀ x, H (0, x) = endpoint B (γ x)) →
    ∃ L : C(unitInterval × S, pathSpace B),
      (∀ x, L (0, x) = γ x) ∧ ∀ t x, endpoint B (L (t, x)) = H (t, x)

end Expected

end JointGeometry.PathSerre.ProductDiagonalSpecs
