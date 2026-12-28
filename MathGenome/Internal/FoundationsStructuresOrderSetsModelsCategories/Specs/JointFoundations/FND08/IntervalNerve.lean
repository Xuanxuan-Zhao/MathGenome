import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IntervalHom
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentDiscrete

noncomputable section
open CategoryTheory JointFoundations.FND08
namespace Specs.JointFoundations.FND08.IntervalNerve
open SOp IntervalHom
universe w
attribute [local instance 10] HC.vertices

/-- The ordinary nerve comparison sends an arrow to the constant cube on it. -/
def Canonical {A : Type} [S : SimplicialCategory.{w} A]
    (e : HC.ordinary A ≅ CoherentNerve A) : Prop :=
  ∀ d (X : (HC.ordinary A).obj d), (e.hom.app d X).obj = X.obj ∧
    ∀ i j (f : i ⟶ j) k (y : (HC.hom.{w} i j).obj k),
      HEq (((e.hom.app d X).map i j).app k y)
        ((S.Hom (X.obj i) (X.obj j)).map (HC.collapse k) (X.map f))

attribute [local instance] base

/-- The base uses the ordinary category of finite pointed sets with
universe-lifted pointed maps, as in SOp.base. -/
abbrev baseIso := @HC.ordinary.{w,0} FinStar base ≅ @CoherentNerve.{w,0} FinStar base

def Projects (P : SimplicialOperad.{0,w,w}) [SimplicialCategory.{w} (Obj P)]
    (p : SimplicialFunctor.{w} (Obj P) FinStar) : Prop :=
  p.obj = Sigma.fst ∧ ∀ X Y d, HEq ((p.map X Y).app d)
    (TypeCat.ofHom (fun a : (hom P X Y).obj d => ULift.up.{w} a.1))

def construction : Prop :=
  ∃ e : baseIso.{w}, Canonical e ∧
  ∀ n : ℕ, 1 ≤ n → ∃ C, Realizes (cubes.{w} n) C ∧
    (letI := C
     IsQuasicategory (CoherentNerve (Obj (cubes.{w} n))) ∧
     ∃ p : SimplicialFunctor.{w} (Obj (cubes.{w} n)) FinStar, Projects (cubes n) p ∧
       ∃ π : CoherentNerve (Obj (cubes.{w} n)) ⟶ HC.ordinary FinStar,
         π = CoherentNerveMap p ≫ e.inv)

def comparison : Prop :=
  ∃ (C : SimplicialCategory.{w} (Obj (cubes.{w} 1)))
    (D : SimplicialCategory.{w} (Obj target.{w})),
    Realizes (cubes 1) C ∧ Realizes target D ∧
    (letI := C
     letI := D
     ∃ (p : SimplicialFunctor.{w} (Obj (cubes.{w} 1)) FinStar)
       (r : SimplicialFunctor.{w} (Obj target.{w}) FinStar)
       (G : SimplicialFunctor.{w} (Obj (cubes.{w} 1)) (Obj target.{w}))
       (F : Comparison.{w}) (e : baseIso.{w})
       (a : HC.ordinary (Obj target.{w}) ≅ CoherentNerve (Obj target.{w})),
       Projects (cubes 1) p ∧ Projects target r ∧ Canonical e ∧ Canonical a ∧
       (∀ (I : Type w) [Finite I] d x (t : Dom.{w} d),
         (opMap F I).app d x = intervalOrder (value (T := LittleCubes 1 I) x t)) ∧
       G.obj = id ∧ (∀ X Y d, HEq ((G.map X Y).app d) ((totalMap F X Y).app d)) ∧
       IsQuasicategory (CoherentNerve (Obj (cubes.{w} 1))) ∧
       ∃ q : CoherentNerve (Obj (cubes.{w} 1)) ⟶ HC.ordinary (Obj target.{w}),
         q = CoherentNerveMap G ≫ a.inv ∧
         q ≫ CategoryTheory.nerveMap (HC.onVertices r) = CoherentNerveMap p ≫ e.inv ∧
         IsTrivialKanFibration q)

end Specs.JointFoundations.FND08.IntervalNerve
