import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Prism
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.QEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open scoped Simplicial
noncomputable section
universe u
namespace Specs.JointFoundations.FND08.Span

abbrev Ar (Y : SSet.{u}) := (ihom (Δ[1] : SSet.{u})).obj Y
def endAt (X : SSet.{u}) (b : Bool) : X ⟶ X ⊗ Δ[1] :=
  if b then SSet.ι₁ else SSet.ι₀

def run (Y : SSet.{u}) : Ar Y ⊗ Δ[1] ⟶ Y :=
  (β_ _ _).hom ≫ (ihom.ev _).app Y

def ev (Y : SSet.{u}) (b : Bool) : Ar Y ⟶ Y := endAt _ b ≫ run Y

def segment {Y : SSet.{u}} (a : (Ar Y) _⦋0⦌) : Δ[1] ⟶ Y :=
  lift (SSet.const a) (𝟙 _) ≫ run Y

def transpose {X Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y) : X ⟶ Ar Y :=
  curry ((β_ _ _).hom ≫ H)

def Evaluations : Prop :=
  ∀ {Y : SSet.{u}} [Quasicategory Y], Quasicategory (Ar Y) ∧
    ∀ a c : (Ar Y) _⦋0⦌, InvertibleSegment (segment a) → InvertibleSegment (segment c) →
    ∀ b : Bool, IsTrivialKanFibration (MapRPost a c (ev Y b)) ∧
      WeakHomotopyEquivalence (MapRPost a c (ev Y b))

-- HEq compares maps with target endpoints identified by the preceding equations.
def Naturality : Prop :=
  ∀ {Y Z : SSet.{u}} [Quasicategory Y] [Quasicategory Z] (p : Y ⟶ Z),
    let q := (ihom (Δ[1] : SSet)).map p
    (∀ a : (Ar Y) _⦋0⦌, InvertibleSegment (segment a) →
      InvertibleSegment (segment (q.app _ a))) ∧
    ∀ b : Bool, ev Y b ≫ p = q ≫ ev Z b ∧
      ∀ a c : (Ar Y) _⦋0⦌,
        HEq (MapRPost a c (ev Y b) ≫ MapRPost _ _ p)
          (MapRPost a c q ≫ MapRPost _ _ (ev Z b))

def Simultaneous : Prop :=
  ∀ {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (F G : X ⟶ Y) (H : X ⊗ Δ[1] ⟶ Y), IsNaturalEquivalence F G H →
    let T := transpose H
    T ≫ ev Y false = F ∧ T ≫ ev Y true = G ∧
    (∀ x : X _⦋0⦌, InvertibleSegment (segment (T.app _ x))) ∧
    ∀ x y : X _⦋0⦌,
      HEq (MapRPost x y T ≫ MapRPost _ _ (ev Y false)) (MapRPost x y F) ∧
      HEq (MapRPost x y T ≫ MapRPost _ _ (ev Y true)) (MapRPost x y G)

end Specs.JointFoundations.FND08.Span
