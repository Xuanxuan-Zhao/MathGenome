import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredTriangle

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.FilteredTransfer
open FilteredTriangle

def reordered {K : SSet.{u+1}} (F : K ⟶ Spaces.{u}) (c : Vertex (cocones F)) :
    Cell K ⟶ Spaces.{u} :=
  (K ◁ fst _ _) ≫ (β_ _ _).hom ≫ uncurry (legs F c)

def Expected.transfer : Prop :=
  ∀ {K : SSet.{u+1}}, Small.{u} K.N → ∀ (F : K ⟶ Spaces.{u})
    (c d : Vertex (cocones F)), IsColimit F c → IsColimit F d →
    ∀ (H : Leg F (apex F c)) (G : Leg F (apex F d)),
    H.val = reordered F c → G.val = reordered F d →
    ∀ (p : Obj (apex F c) ⟶ Obj (apex F d)), Post H p G →
    ∀ (n : ℕ) (x : Vertex (Obj (apex F c))), Function.Bijective (onGroup p (n+1) x)

end GeoVolumeTwo.Mot.FilteredTransfer
