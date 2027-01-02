import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FamilyLoops
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Pencil

noncomputable section
namespace IndexGeometry.TOP05.BottInverseSpec
open Products BottSpec FamilyLoopsSpec BundleKSpec
universe u

/-- A realization of the companion pencil in coordinates on the direct sum. -/
def Minus {X : Type u} [TopologicalSpace X] {E : PlaneBundle ℂ X} {n : ℕ}
    (a : Coefficients E n) (P : PlaneBundle ℂ X) : Prop :=
  ∃ (V : PlaneBundle ℂ X) (c : ∀ x, (Fin (n+1) → E.Fiber x) ≃ₗ[ℂ] V.Fiber x)
    (L : PencilSpec.Data V),
    (∀ {T : Type u} [TopologicalSpace T] (x : T → X) (v : ∀ y, Fin (n+1) → E.Fiber (x y)),
      Continuous x → (Continuous (fun y => V.point (x y) (c (x y) (v y))) ↔
        ∀ i, Continuous fun y => E.point (x y) (v y i))) ∧
    (∀ x w v, z w • L.a.linear x (c x v) + L.b.linear x (c x v) =
      c x (pencil a x w v)) ∧ PencilSpec.Inner L P

def squareType : Prop :=
  ∀ t : Binary.{0}, TensorRing t → t S2 beta beta = 0 ∧
    ∃ h : ℤ → K0 S2, h 0 = Products.line S2 ∧
      (∀ i, t S2 (ofBundle H.dual) (h i) = h (i+1)) ∧
      ∀ i, h i = Products.line S2 + i • beta

def realizationType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {E : PlaneBundle ℂ X} {n : ℕ} (a : Coefficients E n),
    (∀ x w, Function.Bijective (polynomial a x w)) → ∃ P, Minus a P

def inverseType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (t : Binary.{u}), TensorRing t →
    ∀ (p : K0 X →+ K0 (X × S2)) (r : K0 S2 →+ K0 (X × S2)),
    BundleGroup.Pulls ContinuousMap.fst p → BundleGroup.Pulls ContinuousMap.snd r →
    ∃ e : K0 (X × S2) ≃+ K0 X × K0 X,
      (∀ x y, e.symm (x,y) = p x + t _ (p y) (r beta)) ∧
      ∀ (E : PlaneBundle ℂ X) (f : LoopIso E) D, clutched E f D →
      ∀ m n (a : Coefficients E n), PathOf (action f) (laurent m a) false →
      ∀ P, Minus a P →
        e (ofBundle D) = (ofBundle E, ofBundle P - m • ofBundle E) ∧
        ofBundle D = t _ (p (ofBundle E)) (r (Products.line S2 + (-(m : ℤ)) • beta)) +
          t _ (p (ofBundle P)) (r beta)
end IndexGeometry.TOP05.BottInverseSpec
