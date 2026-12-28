import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IndElements
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Presentability
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.C02_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.FilteredElements
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

open CategoryTheory Limits Opposite
namespace JointFoundations.FND08
universe w
variable {A I : Type w} [SmallCategory A] [SmallCategory I]
  (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalFiltered I κ]
  {D : I ⥤ Aᵒᵖ ⥤ Type w} (c : Cocone D)

omit [IsCardinalFiltered I κ] in
private lemma leg_apply {i k : I} (u : i ⟶ k) (a : Aᵒᵖ) (x : (D.obj i).obj a) :
    (c.ι.app k).app a ((D.map u).app a x) = (c.ι.app i).app a x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (c.w u) a) x

theorem liftElementsDiagram (hc : IsColimit c)
    {J : Type w} [SmallCategory J] (F : J ⥤ Elements c.pt)
    (h : HasCardinalLT (Arrow J) κ) :
    ∃ (i : I) (x : ∀ j, (D.obj i).obj (F.obj j).unop.obj),
      (∀ j, (c.ι.app i).app _ (x j) = (F.obj j).unop.val) ∧
      ∀ {j k} (f : j ⟶ k), (D.obj i).map (F.map f).unop.hom (x k) = x j := by
  have := isFiltered_of_isCardinalFiltered I κ
  have ev (a : Aᵒᵖ) := isColimitOfPreserves ((evaluation _ _).obj a) hc
  have rep (j : J) : ∃ (i : I) (x : (D.obj i).obj (F.obj j).unop.obj),
      (c.ι.app i).app _ x = (F.obj j).unop.val :=
    Types.jointly_surjective_of_isColimit (ev _) _
  choose s y hy using rep
  obtain ⟨i, ⟨u⟩⟩ := IsCardinalFiltered.exists_max s (hasCardinalLT_of_hasCardinalLT_arrow h)
  let x (j : J) := (D.map (u j)).app _ (y j)
  have hx (j : J) : (c.ι.app i).app _ (x j) = (F.obj j).unop.val :=
    (leg_apply c (u j) _ _).trans (hy j)
  have eventual (f : Arrow J) : ∃ (k : I) (p : i ⟶ k),
      (D.map p).app _ ((D.obj i).map (F.map f.hom).unop.hom (x f.right)) =
        (D.map p).app _ (x f.left) := by
    apply (Types.FilteredColimit.isColimit_eq_iff' (ev (F.obj f.left).unop.obj)
      (i := i) ((D.obj i).map (F.map f.hom).unop.hom (x f.right)) (x f.left)).mp
    exact ((c.ι.app i).naturality_apply _ _).trans (by
      rw [hx]
      exact (F.map f.hom).unop.map_val.trans (hx f.left).symm)
  choose k p hp using eventual
  obtain ⟨m, q, b, hb⟩ := IsCardinalFiltered.wideSpan p h
  refine ⟨m, fun j => (D.map b).app _ (x j),
    fun j => (leg_apply c b _ _).trans (hx j), ?_⟩
  intro j l g
  rw [← NatTrans.naturality_apply, ← hb (Arrow.mk g), D.map_comp]
  exact congrArg ((D.map (q (Arrow.mk g))).app _ ) (hp (Arrow.mk g))

theorem elementsFilteredColimit (hc : IsColimit c)
    (hd : ∀ i, IsCardinalFiltered (Elements (D.obj i)) κ) :
    IsCardinalFiltered (Elements c.pt) κ where
  nonempty_cocone {J} _ F h := by
    obtain ⟨i, x, hx, hf⟩ := liftElementsDiagram κ c hc F h
    let G : J ⥤ Elements (D.obj i) :=
      { obj := fun j => op ((D.obj i).elementsMk _ (x j))
        map := fun {j k} f => (Functor.Elements.homMk (x := (D.obj i).elementsMk _ (x k))
          (y := (D.obj i).elementsMk _ (x j)) (F.map f).unop.hom (hf f)).op
        map_id := fun j => by
          apply elementHom_ext
          have e := congrArg (elementsProjection c.pt).map (F.map_id j)
          exact e
        map_comp := fun f g => by
          apply elementHom_ext
          have e := congrArg (elementsProjection c.pt).map (F.map_comp f g)
          exact e }
    let t := IsCardinalFiltered.cocone G h
    let α := c.ι.app i
    refine ⟨{ pt := op (c.pt.elementsMk _ (α.app _ t.pt.unop.val))
              ι := { app := fun j => (Functor.Elements.homMk
                       (x := c.pt.elementsMk _ (α.app _ t.pt.unop.val))
                       (y := (F.obj j).unop) (t.ι.app j).unop.hom ?_).op
                     naturality := ?_ } }⟩
    · exact (α.naturality_apply _ _).symm.trans
        ((congrArg (α.app _) (t.ι.app j).unop.map_val).trans (hx j))
    · intro j k f
      apply elementHom_ext
      have e := congrArg (elementsProjection (D.obj i)).map (t.ι.naturality f)
      exact e

theorem isCardinalInd_iff (P : Aᵒᵖ ⥤ Type w) :
    IsCardinalInd A κ P ↔ IsCardinalFiltered (Elements P) κ := by
  constructor
  · rintro ⟨J, _, _, ⟨p⟩⟩
    apply elementsFilteredColimit κ (Cocone.mk P p.ι) p.isColimit
    intro j
    obtain ⟨a, ⟨e⟩⟩ := p.prop_diag_obj j
    have r := (Functor.RepresentableBy.yoneda a).ofIso e
    exact (IsInitial.op _ (Functor.Elements.isInitialOfRepresentableBy r)).isCardinalFiltered κ
  · intro h
    refine ⟨Elements P, inferInstance, h, ⟨?_⟩⟩
    exact { diag := elementsProjection P ⋙ shrinkYoneda.{w}
            ι := (densityCocone P).ι
            isColimit := densityIsColimit P
            prop_diag_obj := fun j => ⟨(elementsProjection P).obj j,
              ⟨(shrinkYonedaIsoYoneda.app _).symm⟩⟩ }

theorem cardinalIndClosed (A : Type w) [SmallCategory A] (κ : Cardinal.{w})
    [Fact κ.IsRegular] : (IsCardinalInd A κ).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    constructor
    rintro P ⟨p⟩
    exact (isCardinalInd_iff κ P).mpr
      (elementsFilteredColimit κ (Cocone.mk P p.ι) p.isColimit
        (fun j => (isCardinalInd_iff κ _).mp (p.prop_diag_obj j)))

end JointFoundations.FND08
