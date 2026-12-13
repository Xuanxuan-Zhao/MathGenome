import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayPowerTransport

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe v

namespace GeoVolumeTwo.MotDayFiberRectification
open Mot MotDay.Operations MotDay.Core MotDayPowerTransport

/-- Every output of a flag family depends only on the inputs over it. -/
def Fiberwise (E : SymmetricMonoidal.{v}) (C : SSet.{v}) : Prop :=
  ∀ n (x : (nerve PointedArity.{v+1}).obj (op n)) (i j : Mot.Index n) (h : i ≤ j)
    m (s : Mot.Flag n m) (w : Mot.Admissible i j s),
    let p := (x.obj i).size
    let q := (x.obj j).size
    let φ : Fin p → Option (Fin q) := x.map (homOfLE h)
    ∃ f : Mot.Family m (power C p) (power C q),
      HEq ((E.val.app _ x).act i j m s w) f ∧
      ∃ g : ∀ o : Fin q, Mot.Family m (power C (arity φ o)) C,
        f = collect (fun o => (SSet.stdSimplex.obj m ◁ select C φ o) ≫ g o)

def Expected.rectify : Prop :=
  ∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v})
    (c : Coordinates D C), Strict c →
    ∃ (E : SymmetricMonoidal.{v}) (d : Coordinates E C)
      (k : Vertex (Day.strong D E)) (a : value D.val 1 ⟶ value E.val 1),
      Strict d ∧ Day.component (F := D) (G := E) k a ∧
      NaturallyEquivalent (single c ≫ a) (single d) ∧ Fiberwise E C

end GeoVolumeTwo.MotDayFiberRectification
