import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpaces

open CategoryTheory
universe u v
namespace GeoVolumeTwo.MotFilteredCompactClosure.Expected
open GeoVolumeTwo.Mot

/-- A colimit of κ-compact objects is κ-compact if its indexing simplicial set
has fewer than κ nondegenerate simplices. The cardinal and the quasicategory
may lie in independent universes. -/
def compactClosure : Prop :=
  ∀ (κ : Cardinal.{v}), κ.IsRegular →
  ∀ (C : SSet.{u}) [C.Quasicategory], HasSmallColimits.{u,v} C →
  ∀ (K : SSet.{u}), Cardinal.lift.{v} (Cardinal.mk K.N) < Cardinal.lift.{u} κ →
  ∀ (D : K ⟶ C), (∀ k : Vertex K, CompactAt κ (D.app _ k)) →
  ∀ d, IsColimit D d → CompactAt κ (apex D d)

end GeoVolumeTwo.MotFilteredCompactClosure.Expected
