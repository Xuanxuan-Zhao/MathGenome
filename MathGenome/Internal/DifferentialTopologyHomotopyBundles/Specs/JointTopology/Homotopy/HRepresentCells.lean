import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HUniversal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCellCoh
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellApprox

noncomputable section
universe u v
open CategoryTheory HomologicalComplex P202.Cellular
open P202Specs.RelativeSingularChains P202Specs.CellularChains
open P202Specs.RelativeFundamentalClass P202Specs.UniversalCoefficientsCohomology
open JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
namespace JointTopology.Homotopy.HRepresentCells.Spec
open HUniversal.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {A : Type v} [AddCommGroup A]
  {r : ℕ} {y : Y} {L : Subcomplex X}

abbrev Orient (n : ℕ) := ℤ ≃ₗ[ℤ] relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ)
abbrev Data (L : Subcomplex X) (A : Type v) [AddCommGroup A] (n : ℕ) :=
  group L ℤ ℤ n →ₗ[ℤ] A
abbrev PartialMap (L : Subcomplex X) (n : ℕ) (y : Y) :=
  layer L n ⟶ boundaryPair Y {y}

def generator {n : ℕ} (o : Orient.{u} n) (i : Index L n) :=
  (HDiskClass.Spec.R n).map (diskMap L n i) (o 1)

def read (a : cohom A r y) {P : Pair.{u}} (f : P ⟶ boundaryPair Y {y}) :
    relativeHomology ℤ ℤ P ((r+1 : ℕ) : ℤ) →ₗ[ℤ] A :=
  (evaluation ℤ A (red y) _ a).comp ((HDiskClass.Spec.R (r+1)).map f).hom

def delta (c : Data L A (r+1)) : Data L A (r+2) :=
  c.comp (CellChains.boundary L ℤ ℤ (r+1)).hom

def attaching (p : PartialMap L (r+1) y) (i : Index L (r+2)) :=
  (diskMap L (r+2) i).restrict ≫ lower L (r+2) ≫ p.map

/-- Evaluate on the boundary orientation of the actual attaching sphere.
The sphere need not carry its marked point to the vertex. -/
def obstruction (a : cohom A r y) (p : PartialMap L (r+1) y)
    (o : Orient.{u} (r+2)) (i : Index L (r+2)) : A :=
  evaluation ℤ A (red y) _ a (project r y
    ((HDiskClass.Spec.H (r+1)).map (attaching p i)
      (pairConnecting ℤ ℤ (referenceDiskPair (r+2)) (r+1) (o 1))))

def fills (p : PartialMap L (r+1) y) (i : Index L (r+2)) : Prop :=
  ∃ f : (referenceDiskPair.{u} (r+2)).space ⟶ TopCat.of Y,
    ∀ t : (referenceDiskPair.{u} (r+2)).sub, f t.val = attaching p i t

def extendsMap (p : PartialMap L (r+1) y) (f : C(X,Y)) : Prop :=
  ∀ t : stage L (r+2), f t.val = p.map t

def represents (a : cohom A r y) (c : Data L A (r+1))
    (f : total L ⟶ boundaryPair Y {y}) : Prop :=
  ∀ m : BCellCoh.Model L,
    ∃ b : Algebraic.cycles (BCellCoh.cellular A L) ((r+1 : ℕ) : ℤ),
      (∀ z : group L ℤ ℤ (r+1), (show (BCellCoh.cells L).X ((r+1 : ℕ) : ℤ) →ₗ[ℤ] A
        from b.val) ((BCellCoh.atNat (CCell L) (r+1)).inv z) = c z) ∧
      cycleClass ℤ _ _ b = BCellCoh.comparison A m _
        (homologyMap (BCellCoh.pull A (BCellCoh.rel.map f)) _ a)

def disks (a : cohom A r y) (o : Orient.{u} (r+1)) : Prop :=
  let D := referenceDiskPair.{u} (r+1)
  (∀ x : A, ∃ f : D ⟶ boundaryPair Y {y}, read a f (o 1) = x) ∧
  ∀ f g : D ⟶ boundaryPair Y {y}, read a f (o 1) = read a g (o 1) ↔
    Nonempty (f.map.hom.HomotopyRel g.map.hom D.subspace)

/-- A word in oriented edges, allowing integral powers. Its abelianization
is compared to the homology of the actual attaching loop in the vertex pair. -/
def words (a : cohom A 0 y) (p : PartialMap L 1 y) (o : Orient.{u} 1)
    (d : Orient.{u} 2) (i : Index L 2) : Prop :=
  let loop := (diskMap L 2 i).restrict ≫ lower L 2
  let column := homologyMap (projection HDiskClass.Spec.K (layer L 1)) (1 : ℤ)
    ((HDiskClass.Spec.H 1).map loop (pairConnecting ℤ ℤ (referenceDiskPair 2) 1 (d 1)))
  let ab := fun w : List (Index L 1 × ℤ) =>
    (w.map fun e => e.2 • generator o e.1).sum
  (∃ w, ab w = column) ∧ ∀ w, ab w = column →
    obstruction a p d i = (w.map fun e => e.2 • read a p (generator o e.1)).sum

def statement (x : X) (L : Subcomplex X) (M : Model A r Y) (a : cohom A r M.point) : Prop :=
  (∀ f : C(X,Y), f x = M.point → ∃ g : C(X,Y),
    Nonempty (f.HomotopyRel g {x}) ∧ (∀ n, Set.MapsTo g (skeletonLT X n) (skeletonLT Y n)) ∧
    ∀ t ∈ stage L (r+1), g t = M.point) ∧
  Nonempty (Orient.{u} (r+1)) ∧ Nonempty (Orient.{u} (r+2)) ∧
  (∀ o : Orient.{u} (r+1), disks a o ∧
    Function.Bijective (fun c : Data L A (r+1) => fun i : Index L (r+1) => c (generator o i))) ∧
  (∀ c : Data L A (r+1), ∃ p : PartialMap L (r+1) M.point, read a p = c ∧
    Set.MapsTo p.map Set.univ (skeletonLT Y (r+2))) ∧
  ∀ p : PartialMap L (r+1) M.point,
    (∀ o i, obstruction a p o i = delta (read a p) (generator o i) ∧
      (fills p i ↔ obstruction a p o i = 0)) ∧
    ((∃ f : C(X,Y), f x = M.point ∧ extendsMap p f) ↔ delta (read a p) = 0) ∧
    (Set.MapsTo p.map Set.univ (skeletonLT Y (r+2)) → delta (read a p) = 0 →
      ∃ f : CellularMap X Y, f.map x = M.point ∧ extendsMap p f.map) ∧
    ∀ f : total L ⟶ boundaryPair Y {M.point}, extendsMap p f.map.hom →
      represents a (read a p) f

def representCells : Prop :=
  ∃ h : Hure.{u}, normalized h ∧
    ∀ (A : Type v) [AddCommGroup A] (r : ℕ) (Y : Type u) [TopologicalSpace Y]
      [CWStructure Y] (M : Model A r Y), HEM.Spec.sparse M →
      PathConnectedSpace Y ∧ ∃ a : cohom A r M.point, realizes h M a ∧
      ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (x : X), x ∈ skeleton X 0 →
        (∃ L : Subcomplex X, L.carrier = {x}) ∧
        ∀ L : Subcomplex X, L.carrier = {x} → statement x L M a ∧
          ∀ e : r = 0, ∀ (p : PartialMap L 1 M.point) o d i,
            words (e ▸ a : cohom A 0 M.point) p o d i
end JointTopology.Homotopy.HRepresentCells.Spec
