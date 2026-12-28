import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IntervalNerve
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.InfinityOperads
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.IntervalInverse
open Operadic
universe w
set_option backward.isDefEq.respectTransparency false

def conclusion {X Y : SSet.{w}} [Quasicategory X] (q : X ⟶ Y) (r : Y ⟶ Base) : Prop :=
  (∀ (x y : X _⦋0⦌) {m n : FinStar} (a : m ⟶ n),
    ∃ h : M (q ≫ r) x y a ⟶ M r (q.app _ x) (q.app _ y) a,
      h ≫ (relative r _ _ a).ι = (relative (q ≫ r) x y a).ι ≫ WideMapPost x y q ∧
      SimplicialHomotopyEquivalence h) ∧
  (∀ {x y : X _⦋0⦌} (e : Edge x y), CoCartesian (q ≫ r) e ↔ CoCartesian r (e.map q)) ∧
  PreservesInert (q ≫ r) r q ∧
  ∃ s : Y ⟶ X, s ≫ q = 𝟙 Y ∧ s ≫ q ≫ r = r ∧ PreservesInert r (q ≫ r) s ∧
    ∃ D : X ⊗ coherentIso ⟶ X,
      lift (𝟙 X) (SSet.const coherentIso.x₀) ≫ D = q ≫ s ∧
      lift (𝟙 X) (SSet.const coherentIso.x₁) ≫ D = 𝟙 X ∧
      D ≫ q = fst _ _ ≫ q ∧
      IsNaturalEquivalence (q ≫ s) (𝟙 X) (X ◁ yonedaEquiv.symm coherentIso.hom.edge ≫ D)

def general : Prop := ∀ {X Y : SSet.{w}} [Quasicategory X] (q : X ⟶ Y) (r : Y ⟶ Base),
  IsTrivialKanFibration q → conclusion q r

open SOp IntervalHom IntervalNerve
attribute [local instance 10] HC.vertices
attribute [local instance] base uliftCategory

def rebase : @Functor FinStar (HC.vertices.{w} FinStar) (ULift.{w} FinStar) (uliftCategory FinStar) where
  obj := ULift.up
  map f := f.down
  map_id _ := rfl
  map_comp _ _ := rfl

def changeBase : @HC.ordinary.{w,0} FinStar base ⟶ Base.{w} where
  app _ := ↾fun X => X ⋙ rebase
  naturality _ _ _ := rfl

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
       ∃ _h : IsQuasicategory (CoherentNerve (Obj (cubes.{w} 1))),
       ∃ q : CoherentNerve (Obj (cubes.{w} 1)) ⟶ HC.ordinary (Obj target.{w}),
         q = CoherentNerveMap G ≫ a.inv ∧
         q ≫ CategoryTheory.nerveMap (HC.onVertices r) = CoherentNerveMap p ≫ e.inv ∧
         IsTrivialKanFibration q ∧ conclusion q (CategoryTheory.nerveMap (HC.onVertices r) ≫ changeBase))
end Specs.JointFoundations.FND08.IntervalInverse
