import Mathlib.Topology.Homotopy.HomotopyGroup
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CubeSubstitution
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.OrderedOperads
import Mathlib.Topology.Homotopy.Contractible

noncomputable section
namespace Specs.JointFoundations.FND08
open _root_.JointFoundations.FND08
universe w

abbrev IntervalOrders (A : Type w) :=
  Ordered.Operation (fun _ : Unit => False) false (fun _ : A => ()) ()

def intervalOrder {A : Type w} [Finite A] (b : LittleCubes 1 A) : IntervalOrders A where
  lt i j := (cubeCenters b).val i 0 < (cubeCenters b).val j 0
  irrefl _ := lt_irrefl _
  trans := lt_trans
  tri i j := (lt_trichotomy _ _).imp_right (Or.imp_left fun h =>
    (cubeCenters b).property.2 (funext fun k => by
      rw [Subsingleton.elim k (0 : Fin 1)]
      exact h))
  output := by simp
  extreme := by simp

def intervalOrderType := ∀ {A : Type w} [Finite A], LittleCubes 1 A → IntervalOrders A

def intervalOrderMorphismType : Prop :=
  ∃ F : (littleCubesOperad.{w} 1).Hom (discreteTop assValue),
    ∀ {A : Type w} [Finite A] (b : LittleCubes 1 A),
      F.map (x := fun _ : A => ()) (z := ()) b = intervalOrder b

def intervalOrderFiberType : Prop :=
  ∀ {A : Type w} [Finite A] (o : IntervalOrders A),
    ContractibleSpace {b : LittleCubes 1 A // intervalOrder b = o}

/-- Stronger than a weak equivalence, with the specified forward map. -/
def intervalOrderEquivType : Prop :=
  ∀ (A : Type w) [Finite A],
    letI : TopologicalSpace (IntervalOrders A) := ⊥
    ∃ e : ContinuousMap.HomotopyEquiv (LittleCubes 1 A) (IntervalOrders A), ∀ b, e b = intervalOrder b

def intervalOrderEmptyType : Prop :=
  ∀ (A : Type w) [Finite A] [IsEmpty A],
    Nonempty (Unique (LittleCubes 1 A)) ∧ Nonempty (Unique (IntervalOrders A))

/-- Postcomposition on cubical representatives, modulo homotopy relative to the boundary. -/
def inducedCubicalMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) (n : ℕ) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (f x) :=
  Quotient.map (fun p : GenLoop (Fin n) X x =>
    (⟨f.comp p.val, fun y hy => congrArg f (p.property y hy)⟩ : GenLoop (Fin n) Y (f x)))
    (by
      intro a b h
      obtain ⟨H⟩ := (show GenLoop.Homotopic a b from h)
      exact ⟨H.compContinuousMap f⟩)

/-- Includes path components at n = 0, with the empty boundary of the point. -/
def intervalOrderWeakType : Prop :=
  ∀ (A : Type w) [Finite A],
    letI : TopologicalSpace (IntervalOrders A) := ⊥
    ∃ h : Continuous (intervalOrder (A := A)), ∀ (x : LittleCubes 1 A) (n : ℕ),
      Function.Bijective (inducedCubicalMap ⟨intervalOrder,h⟩ x n)

end Specs.JointFoundations.FND08
