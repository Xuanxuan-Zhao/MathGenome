import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentAlgebras
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IntervalInverse
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D04_03

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.D04_06
open _root_.JointFoundations.FND08 Operadic SOp IntervalHom IntervalNerve IntervalInverse
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance 10] HC.vertices
attribute [local instance] base uliftCategory

/-- Reindex the color along the equivalence ULift C ≃ C. -/
def raiseColor (P : SimplicialOperad.{0,u,u}) : SimplicialOperad.{u,u,u} where
  Color := ULift P.Color
  Op x z := P.Op (fun i => (x i).down) z.down
  reindex e _ _ a := P.reindex e a
  unit z := P.unit z.down
  subst g f := P.subst g f
  reindex_natural θ _ _ _ _ e _ _ a := P.reindex_natural θ e a
  unit_natural θ z := P.unit_natural θ z.down
  subst_natural θ _ _ _ _ _ _ _ g f := P.subst_natural θ g f
  reindex_refl a := P.reindex_refl a
  reindex_trans e d _ _ a := P.reindex_trans e d a
  reindex_subst e d _ _ _ g f := P.reindex_subst e d g f
  unit_subst a := P.unit_subst a
  subst_unit a := P.subst_unit a
  subst_assoc a b c := P.subst_assoc a b c

/-- Exhibit the original coherent nerve over the base and its strict
isomorphism to the model with the color in the operation universe. -/
def model (P : SimplicialOperad.{0,u,u}) : Prop :=
  ∃ (C : SimplicialCategory.{u} (Obj P))
    (D : SimplicialCategory.{u} (Obj (raiseColor P))),
    Realizes P C ∧ Realizes (raiseColor P) D ∧
    (letI := C
     letI := D
     ∃ (p : SimplicialFunctor.{u} (Obj P) FinStar)
       (e : baseIso.{u}) (i : CoherentNerve (Obj P) ≅ CoherentNerve (Obj (raiseColor P)))
       (r : CoherentNerve (Obj (raiseColor P)) ⟶ Base),
       Projects P p ∧ Canonical e ∧
       i.hom ≫ r = CoherentNerveMap p ≫ e.inv ≫ changeBase ∧
       OperatorSegal.labels (raiseColor P) r ∧ InfinityOperad r)

def models : Prop := ∀ n : ℕ, 1 ≤ n → model (cubes.{u} n)

def algebras {X Y : SSet.{u}} (q : X ⟶ Y) (r : Y ⟶ Base) : Prop :=
  ∀ {V : SSet.{u}} (v : V ⟶ Base), SymmetricMonoidal v →
    ∃ (_ : Quasicategory (CoherentAlgebras r v))
      (_ : Quasicategory (CoherentAlgebras (q ≫ r) v))
      (F : CoherentAlgebras r v ⟶ CoherentAlgebras (q ≫ r) v),
      (∀ d H, (F.app d H).val = q ▷ stdSimplex.obj d.unop ≫ H.val) ∧
      CategoricalEquivalence F

def comparison : Prop :=
  ∃ (C : SimplicialCategory.{u} (Obj (cubes.{u} 1)))
    (D : SimplicialCategory.{u} (Obj target.{u})),
    Realizes (cubes 1) C ∧ Realizes target D ∧
    (letI := C
     letI := D
     ∃ (p : SimplicialFunctor.{u} (Obj (cubes.{u} 1)) FinStar)
       (r : SimplicialFunctor.{u} (Obj target.{u}) FinStar)
       (G : SimplicialFunctor.{u} (Obj (cubes.{u} 1)) (Obj target.{u}))
       (F : Comparison.{u}) (e : baseIso.{u})
       (a : HC.ordinary (Obj target.{u}) ≅ CoherentNerve (Obj target.{u})),
       Projects (cubes 1) p ∧ Projects target r ∧ Canonical e ∧ Canonical a ∧
       (∀ (I : Type u) [Finite I] d x (t : Dom.{u} d),
         (opMap F I).app d x = intervalOrder (value (T := LittleCubes 1 I) x t)) ∧
       G.obj = id ∧ (∀ X Y d, HEq ((G.map X Y).app d) ((totalMap F X Y).app d)) ∧
       ∃ _h : IsQuasicategory (CoherentNerve (Obj (cubes.{u} 1))),
       ∃ q : CoherentNerve (Obj (cubes.{u} 1)) ⟶ HC.ordinary (Obj target.{u}),
         q = CoherentNerveMap G ≫ a.inv ∧
         q ≫ CategoryTheory.nerveMap (HC.onVertices r) = CoherentNerveMap p ≫ e.inv ∧
         IsTrivialKanFibration q ∧ CategoricalEquivalence q ∧
         conclusion q (CategoryTheory.nerveMap (HC.onVertices r) ≫ changeBase) ∧
         algebras q (CategoryTheory.nerveMap (HC.onVertices r) ≫ changeBase))

def intervals : Prop :=
  intervalOrderMorphismType.{u} ∧ intervalOrderWeakType.{u} ∧ models.{u} ∧ comparison.{u}

end Specs.JointFoundations.FND08.D04_06
