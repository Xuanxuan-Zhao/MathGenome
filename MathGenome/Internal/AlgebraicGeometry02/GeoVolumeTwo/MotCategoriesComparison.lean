import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCategoriesComparison
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalFullyFaithful
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalLocality
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalDiagrams
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalEssentialImage

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalFullyFaithful
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotSegalLocality
open CategoryTheory MonoidalClosed
universe u

namespace GeoVolumeTwo.MotCategoriesComparison
open Mot

/-- A map of endpoint fibers inducing postcomposition on the underlying
families of edges is the canonical map on mapping spaces. -/
private lemma post_of_uncurry {A B : SSet.{u}} (F : A ⟶ B) (x y : Vertex A)
    (g : mappingSpace x y ⟶ mappingSpace (F.app _ x) (F.app _ y))
    (h : uncurry (g ≫ forgetEndpoints _ _) = uncurry (forgetEndpoints x y) ≫ F) :
    g = Hom.post F x y := by
  apply Hom.ext
  rw [← Category.id_comp (Hom.post F x y), Hom.post_panel, Hom.panel, Hom.panel,
    Category.id_comp]
  exact h

/-- The full subcomplex on the local vertices and any other local image
are isomorphic by their unique factorization properties. -/
private theorem LocalModel.reduce (G : Categories.{u} ⟶ LocalModel.model.{u})
    (hG : CategoricalEquivalence G) : Mot.CategoriesComparison.Expected.comparison.{u} := by
  refine ⟨Strict.relations, ?_⟩
  intro D _ i hi
  let k := LocalModel.uniqueIso (LocalModel.image (Set.range Strict.relations)) hi
  exact ⟨G ≫ k.hom, LocalModel.transport G hG k⟩

/-- Factor the coherent Γ functor through the full subcomplex cut out by
the spine inclusions and the endpoint of the walking isomorphism. -/
theorem comparison_conditional
    (fullyFaithful : Mot.SegalFullyFaithful.Expected.fullyFaithful.{u})
    (locality : Mot.SegalLocality.Expected.locality.{u}) :
    Mot.CategoriesComparison.Expected.comparison.{u} := by
  have : Categories.{u}.Quasicategory := MotCategoriesQuasi.quasi
  have : simplicialSpaces.{u}.Quasicategory := Tests.presheafQuasi
  have : LocalModel.model.{u}.Quasicategory := LocalModel.modelQuasi
  obtain ⟨F, hF, maps⟩ := fullyFaithful
  have ff : Recognition.FF F := by
    intro x y
    obtain ⟨g, hg, h⟩ := maps x y
    rwa [← post_of_uncurry F x y g h]
  have image := LocalModel.image (Set.range Strict.relations.{u})
  have localF (x : Vertex Categories.{u}) :
      Relations.Local (Set.range Strict.relations) (F.app _ x) :=
    @locality _ relations_tests (underlying x) (x.ob 0).property _ (hF x)
  obtain ⟨G, hG, _⟩ := image.2 _ F localF
  apply LocalModel.reduce G
  apply Recognition.equivalence (Recognition.descend G (by rw [hG]; exact ff))
  intro y
  obtain ⟨x, z, hz, iso⟩ :=
    MotSegalEssentialImage.essentialImage _ relations_tests _ (image.1 y)
  have eq : z = F.app _ x :=
    (@MotSegalDiagrams.realization (underlying x) (x.ob 0).property).unique hz (hF x)
  rw [eq, ← hG] at iso
  exact ⟨x, Recognition.isoLift iso⟩

end GeoVolumeTwo.MotCategoriesComparison

universe v8_closure_0f7f89bc6eb93fc2_u0
theorem _root_.«GeoVolumeTwo».«MotCategoriesComparison».«comparison» : _root_.«GeoVolumeTwo».«Mot».«CategoriesComparison».«Expected».«comparison».{v8_closure_0f7f89bc6eb93fc2_u0} :=
  @_root_.«GeoVolumeTwo».«MotCategoriesComparison».«comparison_conditional».{v8_closure_0f7f89bc6eb93fc2_u0} (@_root_.«GeoVolumeTwo».«MotSegalFullyFaithful».«fullyFaithful».{v8_closure_0f7f89bc6eb93fc2_u0}) (@_root_.«GeoVolumeTwo».«MotSegalLocality».«locality».{v8_closure_0f7f89bc6eb93fc2_u0})
