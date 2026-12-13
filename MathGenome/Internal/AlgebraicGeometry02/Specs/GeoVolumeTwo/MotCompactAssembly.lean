import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping

open CategoryTheory SSet
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.CompactAssembly.Expected

def assemble : Prop :=
  ∀ (B : SSet.{u+1}), Small.{u} B.N →
  let C := Mapping B.op Spaces.{u}
  ∀ (K : SSet.{u+1}), Small.{u} K.N →
  ∀ (f : K ⟶ C) (c : Vertex (cocones f)), IsColimit f c →
  let P := { A : K.Subcomplex // SSet.Finite A }
  ∀ d : ∀ A : P, Vertex (cocones (A.val.ι ≫ f)),
    (∀ A, IsColimit _ (d A)) →
    ∃ r : nerve P ⟶ C,
      (∀ i : Vertex (nerve P), r.app _ i = apex _ (d (nerveEquiv i))) ∧
      ∃ t, IsColimit r t ∧ apex r t = apex f c

end GeoVolumeTwo.Mot.CompactAssembly.Expected
