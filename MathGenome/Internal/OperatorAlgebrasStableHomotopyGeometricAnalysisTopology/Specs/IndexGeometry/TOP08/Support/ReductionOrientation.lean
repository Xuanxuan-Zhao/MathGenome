import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.StableReduction
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits

noncomputable section
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
namespace IndexGeometry.TOP08.Orientation
open Ordered Extension
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

abbrev Z := ModuleCat.of ℤ (ULift.{1} ℤ)
abbrev H (r : Rank) : Base ⥤ ModuleCat.{1} ℤ :=
  SSet.homologyFunctor Z (r.val - 1)

variable {r : Rank} {E B A : Base} {π : E ⟶ BG r} {f g : B ⟶ BG r}

/-- Comparison on the family over any test map, including vertices and edges. -/
def induced {e : Comp π f} (h : IsComparison e g) (a : A ⟶ B) :
    pullback (a ≫ f) π ⟶ pullback (a ≫ g) π :=
  pullback.lift (pullback.fst _ _) (incl π a rfl ≫ e)
    (by simp [incl,h.choose,pullback.condition])

abbrev Generator (π : E ⟶ BG r) (f : B ⟶ BG r) :=
  ∀ a : Δ[0] ⟶ B, Z ≅ (H r).obj (pullback (a ≫ f) π)

def face (π : E ⟶ BG r) (f : B ⟶ BG r) (b : Δ[1] ⟶ B) (v : Δ[0] ⟶ Δ[1]) :
    pullback ((v ≫ b) ≫ f) π ⟶ pullback (b ≫ f) π :=
  incl π v (Category.assoc _ _ _).symm

/-- The two generators agree in homology over the edge. -/
def Coherent (o : Generator π f) : Prop :=
  ∀ (b : Δ[1] ⟶ B) (v w : Δ[0] ⟶ Δ[1]),
    (o (v ≫ b)).hom ≫ (H r).map (face π f b v) =
    (o (w ≫ b)).hom ≫ (H r).map (face π f b w)

abbrev Oriented (π : E ⟶ BG r) (f : B ⟶ BG r) := {o : Generator π f // Coherent o}

def Preserves {e : Comp π f} (h : IsComparison e g) (x : Oriented π f)
    (y : Oriented π g) : Prop :=
  ∀ a, (x.val a).hom ≫ (H r).map (induced h a) = (y.val a).hom

def Comparison : Prop :=
  ∀ {r : Rank} {E B : Base} {π : E ⟶ BG r}, Universal π →
  ∀ {f g : B ⟶ BG r} {e : Comp π f} (h : IsComparison e g),
    (∀ a : Δ[0] ⟶ B, IsIso ((H r).map (induced h a))) ∧
    ∀ y : Oriented π g, ∃! x : Oriented π f, Preserves h x y

def Invariance : Prop :=
  ∀ {r : Rank} {E B : Base} {π : E ⟶ BG r} {f g : B ⟶ BG r}
    {e d : Comp π f} (h : IsComparison e g) (k : IsComparison d g),
    OverHomotopy (pullback.fst f π ≫ g) π e d →
    ∀ a : Δ[0] ⟶ B, (H r).map (induced h a) = (H r).map (induced k a)

def Along (P : Track f g) (x : Oriented π f) (y : Oriented π g) : Prop :=
  (∃ t : Comp π P.map, Transport P t) ∧
  ∀ t : Comp π P.map, Transport P t →
    ∃ h : IsComparison (bottom P t) g, Preserves h x y

def TransportOrientation : Prop :=
  ∀ {r : Rank} {E B : Base} {π : E ⟶ BG r}, Universal π →
    ∀ {f g : B ⟶ BG r} (P : Track f g) (y : Oriented π g),
      ∃! x : Oriented π f, Along P x y

/-- Orient a vector classifier by its fibrewise compactification at the shifted stage. -/
abbrev VectorOrientation (n : ℕ) (π : E ⟶ Stable.sphereStage (n+1))
    (j : TopCat.toSSet.obj (Stable.PlaneSpace n) ⟶ Stable.sphereStage (n+1))
    (u : B ⟶ TopCat.toSSet.obj (Stable.PlaneSpace n)) :=
  Oriented π (u ≫ j)

def LiftOrientation : Prop :=
  ∀ (n : ℕ) {E B : Base} {π : E ⟶ Stable.sphereStage (n+1)}, Universal π →
    ∀ {j : TopCat.toSSet.obj (Stable.PlaneSpace n) ⟶ Stable.sphereStage (n+1)}
      {s : B ⟶ Stable.sphereStage (n+1)} (l : Stable.Lift j s) (y : Oriented π s),
      ∃! x : VectorOrientation n π j l.vector, Along ⟨l.path,l.start,l.finish⟩ x y

end IndexGeometry.TOP08.Orientation
