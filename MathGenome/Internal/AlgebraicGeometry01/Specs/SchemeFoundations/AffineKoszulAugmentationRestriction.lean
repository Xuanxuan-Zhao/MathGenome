import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineRegularImmersionKoszulModel

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry ModuleCat.Algebra ChangeOfRings
open _root_.AdvCommAlg.Koszul _root_.AdvCommAlg.Koszul.SelfDuality
open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel
open Specs.SchemeFoundations.AffineModuleOperations (PullbackComparisonType
  IsPullbackAdjunctionComparison)
open Scheme.Modules

universe u

namespace Specs.SchemeFoundations.AffineKoszulAugmentationRestriction

variable {X Z : Scheme.{u}} {i : Z ⟶ X} {U V : X.affineOpens}

abbrev sectionRestriction (h : V ≤ U) : A U ⟶ A V :=
  X.presheaf.map (homOfLE h).op

abbrev inclusion (h : V ≤ U) : chart V ⟶ chart U :=
  Spec.map (sectionRestriction h)

theorem inclusion_comp (h : V ≤ U) : inclusion h ≫ U.2.fromSpec = V.2.fromSpec :=
  U.2.map_fromSpec V.2 (homOfLE h).op

instance (h : V ≤ U) : IsOpenImmersion (inclusion h) := by
  letI : IsOpenImmersion (inclusion h ≫ U.2.fromSpec) := by
    rw [inclusion_comp]
    infer_instance
  exact IsOpenImmersion.of_comp (inclusion h) U.2.fromSpec

abbrev restriction (h : V ≤ U) := restrictFunctor (inclusion h)

abbrev restrictionComplex (h : V ≤ U) :=
  (restriction h).mapHomologicalComplex (.up ℤ)

/-- The canonical identification of the two restrictions of an ambient module. -/
def composedRestriction (h : V ≤ U) :
    restrict U ⋙ restriction h ≅ restrict V :=
  (restrictFunctorComp (inclusion h) U.2.fromSpec).symm ≪≫
    restrictFunctorCongr (inclusion_comp h)

def restrictedAugmentationTarget (h : V ≤ U) :
    (restrictionComplex h).obj ((restrictComplex U).obj (singleZero (closedUnit i))) ≅
      (restrictComplex V).obj (singleZero (closedUnit i)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => (composedRestriction h).app ((singleZero (closedUnit i)).X p))
    (fun p q _ => (composedRestriction h).hom.naturality ((singleZero (closedUnit i)).d p q) |>.symm)

abbrev extended (h : V ≤ U) := ModuleCat.extendScalars (sectionRestriction h).hom

/-- The original degree numbered by a natural exterior degree. -/
abbrev degree (B : Presentation i U) (q : ℕ) :
    (koszul B).X (-(q : ℤ)) ≅ tilde ((listComplex B.generators).X q) :=
  HomologicalComplex.extendXIso _ _ rfl

/-- Literal coordinate restriction with the equality of lengths of the ordered lists. -/
def restrictVector (h : V ≤ U) {x : List (A U)} {y : List (A V)}
    (hy : y = x.map (sectionRestriction h).hom)
    (v : Fin x.length → A U) : Fin y.length → A V :=
  fun j => sectionRestriction h (v (Fin.cast (by rw [hy, List.length_map]) j))

/-- Scalar extension on an exterior power, characterized on pure tensors of wedges. -/
def IsExteriorScalarExtension (h : V ≤ U) {x : List (A U)} {y : List (A V)}
    (hy : y = x.map (sectionRestriction h).hom) (q : ℕ)
    (e : (extended h).obj ((listComplex x).X q) ≅ (listComplex y).X q) : Prop :=
  ∀ (b : A V) (v : Fin q → Fin x.length → A U),
    e.hom (b ⊗ₜ[A U, (sectionRestriction h).hom] exteriorPower.ιMulti (A U) q v) =
      b • exteriorPower.ιMulti (A V) q (fun j => restrictVector h hy (v j))

/-- On global sections, a numerator restricts by the module restriction map
to the image of the new affine chart. -/
def restrictGlobal (h : V ≤ U) (M : (chart U).Modules)
    (s : Γ(M, ⊤)) : Γ((restriction h).obj M, ⊤) :=
  (M.restrictAppIso (inclusion h) ⊤).inv
    (M.presheaf.map (homOfLE le_top).op s)

/-- The ordered coordinate wedge of the original length. -/
def orderedWedge (x : List (A U)) :=
  exteriorPower.ιMulti (A U) x.length (Pi.basisFun (A U) (Fin x.length))

/-- The ordered wedge on the refined chart, placed in the original top degree. -/
def refinedOrderedWedge (h : V ≤ U) {x : List (A U)} {y : List (A V)}
    (hy : y = x.map (sectionRestriction h).hom) :=
  exteriorPower.ιMulti (A V) x.length
    (fun j => (Pi.basisFun (A V) (Fin y.length)) (Fin.cast (by rw [hy, List.length_map]) j))

/-- On every affine subopen meeting the closed subscheme, the augmented
comparison is normalized by the actual ring restriction and ordered basis. -/
def refinementType : Prop :=
  ∀ {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    {U V : X.affineOpens} (h : V ≤ U) (_ : Nonempty (i ⁻¹ᵁ V.1))
    (B : Presentation i U) (a : Augmentation B),
    ∃ (D : Presentation i V) (hy : D.generators = B.generators.map (sectionRestriction h).hom)
      (d : Augmentation D)
      (b : PullbackComparisonType (sectionRestriction h))
      (e : (restrictionComplex h).obj (koszul B) ≅ koszul D)
      (t : ∀ q, (extended h).obj ((listComplex B.generators).X q) ≅
        (listComplex D.generators).X q),
      IsPullbackAdjunctionComparison (sectionRestriction h) b ∧
      (∀ q, IsExteriorScalarExtension h hy q (t q)) ∧
      (∀ q : ℕ,
        e.hom.f (-(q : ℤ)) ≫ (degree D q).hom =
          (restriction h).map (degree B q).hom ≫
            ((restrictFunctorIsoPullback (inclusion h)).hom.app _) ≫
            b.hom.app ((listComplex B.generators).X q) ≫
            (tilde.functor (A V)).map (t q).hom) ∧
      e.hom ≫ d.map =
        (restrictionComplex h).map a.map ≫ (restrictedAugmentationTarget (i := i) h).hom ∧
      (∀ r : A U,
        (e.hom.f (-(B.generators.length : ℤ)) ≫ (degree D B.generators.length).hom).app ⊤
          (restrictGlobal h _ ((degree B B.generators.length).inv.app ⊤
            (tilde.toOpen ((listComplex B.generators).X B.generators.length) ⊤
              (r • orderedWedge B.generators)))) =
          tilde.toOpen ((listComplex D.generators).X B.generators.length) ⊤
            (sectionRestriction h r • refinedOrderedWedge h hy))

end Specs.SchemeFoundations.AffineKoszulAugmentationRestriction
