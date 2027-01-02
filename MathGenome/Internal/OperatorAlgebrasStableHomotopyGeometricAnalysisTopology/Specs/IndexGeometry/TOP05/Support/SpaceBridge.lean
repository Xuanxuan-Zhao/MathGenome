import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Spaces
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_1

noncomputable section
open JointGeometry.Spectra.Specs Topology P202.Cellular P202Specs.Topology
open JointTopology.Homotopy
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.SpaceBridge
open Spaces

def exponentialLaw : Prop :=
  ∀ (A X Y : BasedSpace.{u}), IsCGWH A → IsCGWH X → IsCGWH Y →
    ∀ f : A → C(X,Y), Continuous[inferInstance, TopologicalSpace.compactlyGenerated.{u} C(X,Y)] f ↔
      Continuous (X := product A X) (Y := Y) (fun p => f p.1 p.2)

def smashPoint (X A : BasedSpace.{u}) (x : X) (a : A) : smash X A := Quot.mk _ (x,a)

def smashAdjunction : Prop :=
  ∀ (A X Y : BasedSpace.{u}), IsCGWH A → IsCGWH X → IsCGWH Y →
    IsCGWH (mappingSpace X Y) ∧
    ∃ e : Maps (smash X A) Y ≃ Maps A (mappingSpace X Y),
      (∀ f a x, (show BasedMap X Y from e f a) x = f (smashPoint X A x a)) ∧
      (∀ H : I → Maps (smash X A) Y,
        Continuous (fun p : I × smash X A => H p.1 p.2) ↔
        Continuous (Y := mappingSpace X Y) (fun p : I × A => e (H p.1) p.2)) ∧
      ∃ E : Classes (smash X A) Y ≃ Classes A (mappingSpace X Y),
        ∀ f, E (Quotient.mk _ f) = Quotient.mk _ (e f)

def circle : BasedSpace.{u} := based (ULift.{u} (sphere 1)) (ULift.up (sphere 1).point)

def suspensionComparison : Prop :=
  ∃ q : C(I,circle.{u}), IsQuotientMap q ∧ (∀ t, q t = circle.point ↔ t = 0 ∨ t = 1) ∧
    (∀ s t, q s = q t → s = t ∨ q s = circle.point) ∧
    ∀ X : BasedSpace.{u}, IsCGWH X →
      ∃ e : suspension X ≃ₜ smash circle X, e (suspension X).point = (smash circle X).point ∧
        ∀ t x, e (suspMk X t x) = smashPoint circle X (q t) x

def rawClass {X : BasedSpace.{u}} {n : ℕ} (a : CubicalLoop n X) : pi n X := Quotient.mk _ a

def cubicalComparison : Prop :=
  ∀ X : BasedSpace.{u},
    (∃ e : pi 0 X ≃ HPi.Spec.components X, ∀ a : CubicalLoop 0 X,
      e (Quotient.mk _ a) = HPi.Spec.componentPoint (a default)) ∧
    ∀ n : ℕ, ∃ e : (pi (n+1) X)ᵐᵒᵖ ≃* HPi.Spec.positivePi n X X.point,
      (∀ a : CubicalLoop (n+1) X, e (MulOpposite.op (Quotient.mk _ a)) = cubeClass a) ∧
      ∀ (i : Fin (n+1)) (a b : CubicalLoop (n+1) X),
        cubeClass (GenLoop.transAt i a b) = cubeClass a * cubeClass b ∧
        (Quotient.mk _ (GenLoop.transAt i a b) : pi (n+1) X) =
          rawClass (X := X) b * rawClass (X := X) a

def sphereComparison : Prop :=
  ∀ n : ℕ, ∃ q : C(UnitCube (n+1), sphere (n+1)), IsQuotientMap q ∧
    (∀ t, q t = (sphere (n+1)).point ↔ t ∈ CubeBoundary (n+1)) ∧
    (∀ s t, q s = q t → s = t ∨ q s = (sphere (n+1)).point) ∧
    ∀ X : BasedSpace.{u},
      ∃ F : PointedMap (sphere (n+1)) X (sphere (n+1)).point X.point → pi (n+1) X,
        (∀ f, ∃ a : CubicalLoop (n+1) X, a.val = f.map.comp q ∧ F f = Quotient.mk _ a) ∧
        Function.Surjective F ∧ ∀ f g, F f = F g ↔ Nonempty (f.BasedHomotopy g)

def cwComparison : Prop :=
  ∀ (X : BasedSpace.{u}) (C : basedCells X),
    letI : CWStructure X := C.val
    ∃ D : CWComplex (Set.univ : Set X),
      letI := D
      (∃ h : ∃ i : Topology.CWComplex.cell (Set.univ : Set X) 0,
          X.point ∈ CWComplex.openCell (C := Set.univ) 0 i,
        (BasedCW.mk X C.val.hausdorff D h).toBasedSpace = X) ∧
      (∃ e : ∀ n, Cell X n ≃ Topology.CWComplex.cell (Set.univ : Set X) n,
        ∀ n i, CWComplex.openCell (C := Set.univ) n (e n i) = openCell X n i ∧
          CWComplex.closedCell (C := Set.univ) n (e n i) = closedCell X n i) ∧
      (∀ n : ℕ, (CWComplex.skeletonLT (Set.univ : Set X) n : Set X) = skeletonLT X n) ∧
      ∀ A : pairs X C, ∃ B : RelCWComplex.Subcomplex (Set.univ : Set X),
        B.carrier = A.val.carrier ∧ X.point ∈ B.carrier

end IndexGeometry.TOP05.SpaceBridge
