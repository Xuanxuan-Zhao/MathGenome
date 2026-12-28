import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ReflectiveLimits
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
namespace JointFoundations.FND08
universe w v u j k

theorem reflectiveComputation :
    Specs.JointFoundations.FND08.reflectiveComputation.{w,v,u,j,k} := by
  intro E _ C _ i a _ _ adj J _ F
  let : Reflective i := { L := a, adj := adj }
  let : PreservesLimitsOfShape J i := adj.rightAdjoint_preservesLimits.1
  let : PreservesColimitsOfShape J a := adj.leftAdjoint_preservesColimits.1
  refine ⟨fun _ => hasLimit_of_reflective F i, inferInstance, ?_,
    fun _ h => ⟨isColimitOfPreserves a h⟩⟩
  intro h
  let c := a.mapCocone (colimit.cocone (F ⋙ i))
  have t : IsColimit c := isColimitOfPreserves a (colimit.isColimit _)
  apply HasColimit.mk ⟨_, (IsColimit.precomposeInvEquiv _ _).symm t⟩
  exact (isoWhiskerLeft F (asIso adj.counit) :) ≪≫ F.rightUnitor

-- A representative in the base diagram determines the set of colimit classes
-- lying over it. Cartesian transition squares make this independent of the representative.
private theorem setsUniversal {J : Type w} [SmallCategory J] {F : J ⥤ Type w}
    {c : Cocone F} (hc : IsColimit c) : IsUniversalColimit c := by
  intro G d α f _ hα pb
  have h := (Types.isColimit_iff_coconeTypesIsColimit c).mp ⟨hc⟩
  apply (Types.isColimit_iff_coconeTypesIsColimit d).mpr
  constructor
  constructor
  · intro a b hab
    obtain ⟨i,x,rfl⟩ := G.ιColimitType_jointly_surjective a
    obtain ⟨j,y,rfl⟩ := G.ιColimitType_jointly_surjective b
    change d.ι.app i x = d.ι.app j y at hab
    have e : F.ιColimitType i (α.app i x) = F.ιColimitType j (α.app j y) := by
      apply h.bijective.1
      exact (ConcreteCategory.congr_hom (pb i).w x).symm.trans
        ((congrArg (fun z => f z) hab).trans (ConcreteCategory.congr_hom (pb j).w y))
    let P (p : Σ i, F.obj i) := ∃ z : G.obj p.1, α.app p.1 z = p.2 ∧
      G.ιColimitType p.1 z = G.ιColimitType i x
    have inv : ∀ p q, F.ColimitTypeRel p q → P p = P q := by
      rintro ⟨l,s⟩ ⟨m,t⟩ ⟨g,hg⟩
      change l ⟶ m at g
      change t = F.map g s at hg
      subst t
      dsimp only [P]
      apply propext
      constructor
      · rintro ⟨z,hz,ez⟩
        change α.app l z = s at hz
        subst s
        exact ⟨G.map g z, ConcreteCategory.congr_hom (α.naturality g) z,
          (Quot.sound (r := G.ColimitTypeRel) (a := ⟨l,z⟩) (b := ⟨m,G.map g z⟩)
            ⟨g,rfl⟩).symm.trans ez⟩
      · rintro ⟨z,hz,ez⟩
        obtain ⟨z',hm,hs⟩ := Types.exists_of_isPullback (hα g) z s hz
        exact ⟨z',hs,(Quot.sound (r := G.ColimitTypeRel) (a := ⟨l,z'⟩) (b := ⟨m,z⟩)
          ⟨g,hm.symm⟩).trans ez⟩
    have hy : P ⟨j,α.app j y⟩ :=
      Eq.mp (congrArg (Quot.lift P inv) e) (show P ⟨i,α.app i x⟩ from ⟨x,rfl,rfl⟩)
    obtain ⟨z,hz,ez⟩ := hy
    have he : d.ι.app j z = d.ι.app j y :=
      (congrArg (G.descColimitType (G.coconeTypesEquiv.symm d)) ez).trans hab
    exact ez.symm.trans (congrArg (G.ιColimitType j) (Types.ext_of_isPullback (pb j) he hz))
  · intro z
    obtain ⟨i,x,hx⟩ := Types.jointly_surjective_of_isColimit hc (f z)
    obtain ⟨y,hy,_⟩ := Types.exists_of_isPullback (pb i) z x hx.symm
    exact ⟨G.ιColimitType i y,hy⟩

private theorem presheafUniversal {C J : Type w} [SmallCategory C] [SmallCategory J]
    {F : J ⥤ (Cᵒᵖ ⥤ Type w)} {c : Cocone F} (hc : IsColimit c) :
    IsUniversalColimit c := by
  intro G d α f h hα pb
  refine ⟨evaluationJointlyReflectsColimits d fun x => ?_⟩
  let ev := (evaluation Cᵒᵖ (Type w)).obj x
  exact (setsUniversal (isColimitOfPreserves ev hc) (ev.mapCocone d)
    (whiskerRight α ev) (ev.map f)
    (by apply NatTrans.ext; funext j; simpa using! ev.congr_map (congr_app h j))
    (hα.whiskerRight ev) (fun j => (pb j).map ev)).some

private theorem sliceSquare {E : Type u} [Category.{v} E] [HasPullbacks E]
    {X Y : E} (f : X ⟶ Y) {A B : Over Y} (g : A ⟶ B) :
    IsPullback ((Over.pullback f).map g).left (pullback.fst A.hom f)
      (pullback.fst B.hom f) g.left := by
  apply IsPullback.of_right _ _ (IsPullback.of_hasPullback B.hom f).flip
  · simp only [Over.pullback_map_left, pullback.lift_snd, Over.w]
    exact (IsPullback.of_hasPullback A.hom f).flip
  · simp

private theorem slicePreserves {E : Type u} [Category.{v} E] [HasPullbacks E]
    [HasColimitsOfSize.{w,w} E]
    (hu : ∀ (J : Type w) [SmallCategory J] (F : J ⥤ E) (c : Cocone F),
      IsColimit c → IsUniversalColimit c)
    {X Y : E} (f : X ⟶ Y) : PreservesColimitsOfSize.{w,w} (Over.pullback f) := by
  refine ⟨?_⟩
  intro J _
  constructor
  intro F
  constructor
  intro c hc
  let α : ((F ⋙ Over.pullback f) ⋙ Over.forget X) ⟶ F ⋙ Over.forget Y :=
    { app := fun j => pullback.fst (F.obj j).hom f
      naturality := fun _ _ g => (sliceSquare f (F.map g)).w }
  have h := hu J _ _ (isColimitOfPreserves (Over.forget Y) hc)
  refine ⟨isColimitOfReflects (Over.forget X) ?_⟩
  exact (h ((Over.forget X).mapCocone ((Over.pullback f).mapCocone c)) α
    (pullback.fst c.pt.hom f) (NatTrans.ext (funext fun j =>
      (sliceSquare f (c.ι.app j)).w.symm))
    (fun _ _ g => sliceSquare f (F.map g)) (fun j => sliceSquare f (c.ι.app j))).some

theorem reflectiveLimits : Specs.JointFoundations.FND08.reflectiveLimits.{w,v,u} := by
  rintro E _ ⟨C, _, i, a, _, _, ⟨adj⟩, _⟩
  let : Reflective i := { L := a, adj := adj }
  have hl : HasLimitsOfSize.{w,w} E := hasLimits_of_reflective i
  have hc : HasColimitsOfSize.{w,w} E := hasColimits_of_reflective i
  have hu : ∀ (J : Type w) [SmallCategory J] (F : J ⥤ E) (c : Cocone F),
      IsColimit c → IsUniversalColimit c := by
    intro J _ F c h
    let e : (F ⋙ i) ⋙ a ≅ F := (isoWhiskerLeft F (asIso adj.counit) :) ≪≫ F.rightUnitor
    have t := (presheafUniversal (colimit.isColimit (F ⋙ i))).map_reflective adj
    have s := t.precompose_isIso e.inv
    exact s.of_iso (IsColimit.uniqueUpToIso s.isColimit h)
  exact ⟨hl, hc, hasFiniteLimits_of_hasLimitsOfSize E, hu, fun _ _ f => slicePreserves hu f⟩

end JointFoundations.FND08
