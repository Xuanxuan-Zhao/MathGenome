import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiCoherentAffineTest
import Mathlib.AlgebraicGeometry.RelativeGluing
import Mathlib.CategoryTheory.Yoneda

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace Specs.SchemeFoundations.RelativeSpectrum

open QuasiCoherentAffineTest AssociatedAffineSheaves

noncomputable section

variable {S : Scheme.{u}}

/-- The spectra of the section rings on the affine basis, with the actual restriction maps. -/
def chartDiagram (B : AlgebraSheaf S) : S.affineOpens ⥤ Scheme.{u} where
  obj U := Spec (algebraSections B U.1).right
  map i := Spec.map (algebraRes B i.le)
  map_id U := by simp [algebraRes, algebraSections]; rfl
  map_comp i j := by rw [← Spec.map_comp]; congr 1; rw [← Functor.map_comp]; rfl

/-- The chart maps to the corresponding open subschemes of the base. -/
def chartBase (B : AlgebraSheaf S) :
    chartDiagram B ⟶ S.directedAffineCover.functorOfLocallyDirected where
  app U := Spec.map (algebraSections B U.1).hom ≫ U.2.isoSpec.inv
  naturality U V i := by
    change Spec.map (algebraRes B i.le) ≫
        (Spec.map (algebraSections B V.1).hom ≫ V.2.isoSpec.inv) =
      (Spec.map (algebraSections B U.1).hom ≫ U.2.isoSpec.inv) ≫ S.homOfLE i.le
    simp only [← Category.assoc, ← Spec.map_comp]
    have h := B.hom.hom.naturality (homOfLE (show U.1 ≤ V.1 from i.le)).op
    change ringRes i.le ≫ (algebraSections B U.1).hom =
      (algebraSections B V.1).hom ≫ algebraRes B i.le at h
    rw [← h, Spec.map_comp, Category.assoc, Category.assoc]
    congr 1
    rw [← cancel_epi U.2.isoSpec.hom]
    simp only [Iso.hom_inv_id_assoc]
    rw [U.2.isoSpec_hom, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc]
    rw [← V.2.isoSpec_hom, Iso.hom_inv_id, Category.comp_id]

/-- A gluing is a colimit of the affine charts, with each chart a pullback over the base. -/
structure Gluing (B : AlgebraSheaf S) (P : Over S) where
  ι : chartDiagram B ⟶ (Functor.const _).obj P.left
  isColimit : IsColimit (Cocone.mk P.left ι)
  isPullback (U : S.affineOpens) :
    IsPullback ((chartBase B).app U) (ι.app U) U.1.ι P.hom

def relativeSpectrumType := ∀ S : Scheme.{u}, QCAlgebra S → Over S

/-- The relative spectrum is the chosen gluing of the affine spectra. -/
def relativeSpectrum : relativeSpectrumType.{u} := fun S B =>
  @Classical.epsilon (Over S) ⟨Over.mk (𝟙 S)⟩ (fun P => Nonempty (Gluing B.obj P))

def relativeSpectrum_gluing : Prop :=
  ∀ (S : Scheme.{u}) (B : QCAlgebra S), Nonempty (Gluing B.obj (relativeSpectrum S B))

/-- The target sheaf algebra of a test scheme is its pushed-forward structure sheaf. -/
def testAlgebra (T : Over S) : AlgebraSheaf S := Under.mk (structureMap T.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the functions of a test scheme along a morphism over the base. -/
def testAlgebraMap {T T' : Over S} (g : T ⟶ T') : testAlgebra T' ⟶ testAlgebra T :=
  Under.homMk (show (testAlgebra T').right ⟶ (testAlgebra T).right from ⟨
    { app := fun U => g.left.appLE (T'.hom ⁻¹ᵁ U.unop) (T.hom ⁻¹ᵁ U.unop) (by
        rw [← Over.w g]; rfl)
      naturality := fun U V i => by
        change T'.left.presheaf.map _ ≫ g.left.appLE _ _ _ =
          g.left.appLE _ _ _ ≫ T.left.presheaf.map _
        rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map] }⟩) (by
    apply CategoryTheory.Sheaf.hom_ext
    refine NatTrans.ext (funext fun U => ?_)
    change T'.hom.app U.unop ≫ g.left.appLE _ _ _ = T.hom.app U.unop
    rw [← Scheme.Hom.comp_appLE]
    simp only [Over.w, Scheme.Hom.appLE_eq_app])

set_option backward.isDefEq.respectTransparency false in
def testAlgebraFunctor (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ AlgebraSheaf S where
  obj T := testAlgebra T.unop
  map g := testAlgebraMap g.unop
  map_id T := by
    apply Under.UnderMorphism.ext
    apply CategoryTheory.Sheaf.hom_ext
    refine NatTrans.ext (funext fun U => ?_)
    change (𝟙 T.unop.left : T.unop.left ⟶ T.unop.left).appLE _ _ _ = 𝟙 _
    simp [Scheme.Hom.appLE]; exact CategoryTheory.Functor.map_id _ _
  map_comp f g := by
    apply Under.UnderMorphism.ext
    apply CategoryTheory.Sheaf.hom_ext
    refine NatTrans.ext (funext fun U => ?_)
    change (g.unop.left ≫ f.unop.left).appLE _ _ _ =
      f.unop.left.appLE _ _ _ ≫ g.unop.left.appLE _ _ _
    rw [Scheme.Hom.appLE_comp_appLE]

/-- The represented functor, contravariant in the test scheme. -/
abbrev tests (B : AlgebraSheaf S) : (Over S)ᵒᵖ ⥤ Type u :=
  testAlgebraFunctor S ⋙ coyoneda.obj (op B)

def relativeSpectrum_represents : Prop :=
  ∀ (S : Scheme.{u}) (B : QCAlgebra S),
    Nonempty ((tests B.obj).RepresentableBy (relativeSpectrum S B))

/-- Precomposition in the sheaf algebra corresponds to a unique map of relative spectra. -/
def relativeSpectrum_natural_algebra : Prop :=
  ∀ (S : Scheme.{u}) (B C : QCAlgebra S) (a : B.obj ⟶ C.obj)
    (rB : (tests B.obj).RepresentableBy (relativeSpectrum S B))
    (rC : (tests C.obj).RepresentableBy (relativeSpectrum S C)),
    ∃! f : relativeSpectrum S C ⟶ relativeSpectrum S B,
      ∀ (T : Over S) (g : T ⟶ relativeSpectrum S C),
        rB.homEquiv (g ≫ f) = a ≫ rC.homEquiv g

def relativeSpectrum_unique : Prop :=
  ∀ (S : Scheme.{u}) (B : QCAlgebra S) (P : Over S)
    (r : (tests B.obj).RepresentableBy (relativeSpectrum S B))
    (q : (tests B.obj).RepresentableBy P),
    ∃! e : relativeSpectrum S B ≅ P,
      ∀ (T : Over S) (g : T ⟶ relativeSpectrum S B),
        q.homEquiv (g ≫ e.hom) = r.homEquiv g

end

end Specs.SchemeFoundations.RelativeSpectrum
