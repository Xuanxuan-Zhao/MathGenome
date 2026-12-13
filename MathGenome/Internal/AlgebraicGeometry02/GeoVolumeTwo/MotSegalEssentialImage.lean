import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalEssentialImage
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalDiagrams
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalRectification
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalReconstruction

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace GeoVolumeTwo.MotSegalEssentialImage
open MotCategoriesComparison

/-- Rectify a local presheaf and use the zero row of its complete model
as the small quasicategory whose Γ realizes that presheaf up to isomorphism. -/
theorem essentialImage : Mot.SegalEssentialImage.Expected.essentialImage.{u} := by
  intro s hs y hy
  obtain ⟨S, w, hS, hw, ⟨e⟩⟩ := MotSegalRectification.rectification s hs y hy
  obtain ⟨z, hz, ⟨f⟩⟩ := MotSegalReconstruction.reconstruction S w hS hw
  obtain ⟨_, _, _, _, _, rows⟩ := hS
  let C : SSet.{u} := zeroRow.obj (stdSimplex.op ⋙ S)
  have : C.Quasicategory := (rows (op ⦋0⦌)).1
  exact ⟨Coherent.point C, z, hz, ⟨e ≪≫ f⟩⟩

end GeoVolumeTwo.MotSegalEssentialImage
