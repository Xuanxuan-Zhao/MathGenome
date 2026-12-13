import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalDiagrams

open CategoryTheory CartesianMonoidalCategory Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.SegalModel
open GeoVolumeTwo.MotCategoriesComparison SSet.HomotopyCategory

variable (S : SSet.{u}ᵒᵖ ⥤ SSet.{u})

def comparison (A : SSet.{u}) (n : SimplexCategoryᵒᵖ) (t : (S.obj (op A)).obj n) :
    A ⟶ (stdSimplex.op ⋙ S) ⋙ (evaluation _ _).obj n where
  app m := ↾fun x => (S.map (SSet.yonedaEquiv.symm x).op).app n t
  naturality := by
    intro m l a
    ext x
    change (S.map (SSet.yonedaEquiv.symm (A.map a x)).op).app n t =
      (S.map (stdSimplex.map a.unop).op).app n ((S.map (SSet.yonedaEquiv.symm x).op).app n t)
    have e : SSet.yonedaEquiv.symm (A.map a x) =
        stdSimplex.map a.unop ≫ SSet.yonedaEquiv.symm x := by
      apply SSet.yonedaEquiv.injective
      erw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      rfl
    rw [e, op_comp, S.map_comp]
    rfl

def CompleteModel : Prop :=
  let X := stdSimplex.op ⋙ S
  (∀ A, (S.obj (op A)).KanComplex) ∧
  (∀ A n, Function.Bijective (comparison S A n)) ∧
  (∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], Fibration (S.map i.op)) ∧
  (∀ m, Kan.Trivial (S.map (Spine.chain m).ι.op)) ∧
  Kan.Trivial (S.map endpointInclusion.op) ∧
  ∀ n, SSet.Quasicategory (X ⋙ (evaluation _ _).obj n) ∧
    CategoricalEquivalence (Functor.whiskerRight (Reedy.expand X) ((evaluation _ _).obj n))

def Realizes (w : Vertex simplicialSpaces.{u}) : Prop :=
  ∃ h : ∀ d, ((stdSimplex.op ⋙ S).obj d).KanComplex,
    w = Named (Strict.realize (stdSimplex.op ⋙ S) h)

def edgeMap (e : Spaces.{u} _⦋1⦌) : (e.ob 0).val ⟶ (e.ob 1).val :=
  lift (SSet.const (SSet.stdSimplex.const 0 0 _)) (𝟙 _) ≫
    e.act 0 1 ⦋0⦌ (fun _ => Set.univ) (by
      refine ⟨monotone_const, fun t => ⟨Set.mem_univ _, Set.mem_univ _, ?_⟩⟩
      intro x _
      exact ⟨Fin.zero_le _, Fin.le_last _⟩)

namespace Expected
def CompleteModelType := type_of% (@CompleteModel.{u})
def RealizesType := type_of% (@Realizes.{u})

def edgeIso : Prop := ∀ e : Spaces.{u} _⦋1⦌,
  WeakEquivalence (edgeMap e) → IsIso (homMk (Edge.mk' e))

def realizeIso : Prop :=
  ∀ (F G : SimplexCategoryᵒᵖ ⥤ SSet.{u})
    (hF : ∀ d, (F.obj d).KanComplex) (hG : ∀ d, (G.obj d).KanComplex)
    (p : F ⟶ G), (∀ d, WeakEquivalence (p.app d)) →
    Nonempty (mk (Named (Strict.realize F hF)) ≅ mk (Named (Strict.realize G hG)))
end Expected
end GeoVolumeTwo.Mot.SegalModel
