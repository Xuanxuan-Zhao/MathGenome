import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_23
import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section
open CategoryTheory Opposite
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial
variable {G : Type u} [Group G]

def copies (T : Type u) (V : SSet.{u}) : SSet.{u} where
  obj n := T × V.obj n
  map t := ↾fun p => (p.1,V.map t p.2)
  map_id n := by rw [V.map_id]; rfl
  map_comp t s := by rw [V.map_comp]; rfl

def copiesMap {T U : Type u} {V W : SSet.{u}} (a : T → U) (f : V ⟶ W) :
    copies T V ⟶ copies U W where
  app n := ↾fun p => (a p.1,f.app n p.2)
  naturality n m t := by
    apply ConcreteCategory.hom_ext
    intro p
    exact congrArg (Prod.mk (a p.1)) (f.naturality_apply t p.2)

variable (A : Orbit G)

/-- Product of the constant simplicial representable with V, evaluated pointwise. -/
def diagramTensor : SSet.{u} ⥤ Diagram G where
  obj V := {
    obj B := copies (B.unop ⟶ A) V
    map a := copiesMap (fun b => a.unop ≫ b) (𝟙 V)
    map_id _ := by rfl
    map_comp _ _ := by rfl }
  map f := {
    app _ := copiesMap id f
    naturality _ _ _ := by rfl }
  map_id _ := by rfl
  map_comp _ _ := by rfl

def orbitTensor : SSet.{u} ⥤ GSSet G where
  obj V := {
    V := copies (Coset A.subgroup) V
    ρ := {
      toFun g := .of (copiesMap (fun x => g • x) (𝟙 V))
      map_one' := by
        simp only [one_smul]
        rfl
      map_mul' g h := by
        simp only [mul_smul]
        rfl } }
  map f := {
    hom := copiesMap id f
    comm _ := by rfl }
  map_id _ := by rfl
  map_comp _ _ := by rfl

abbrev evaluation := (CategoryTheory.evaluation (Orbit G)ᵒᵖ SSet.{u}).obj (op A)

namespace Spec
def coendAdjunction : Prop :=
  ∀ (G : Type u) [Group G], ∃ adj : L G ⊣ Phi G,
    ∀ (F : Diagram G) (X : GSSet G) (p : (L G).obj F ⟶ X)
      (A : Orbit G) (n : SimplexCategoryᵒᵖ) (v : (F.obj (op A)).obj n)
      (x : Coset A.subgroup),
      (((adj.homEquiv F X p).app (op A)).app n v).val x =
        p.hom.app n (Quot.mk (Glue F n) ⟨A,x,v⟩)

def tensorComparison : Prop :=
  ∀ (G : Type u) [Group G] (A : Orbit G),
    ∃ e : diagramTensor A ⋙ L G ≅ orbitTensor A,
      ∀ (V : SSet.{u}) (B : Orbit G) (n : SimplexCategoryᵒᵖ)
        (x : Coset B.subgroup) (a : B ⟶ A) (v : V.obj n),
        (e.hom.app V).hom.app n
          (Quot.mk (Glue ((diagramTensor A).obj V) n) ⟨B,x,a,v⟩) = (a.val x,v)

def diagramEvaluation : Prop :=
  ∀ (G : Type u) [Group G] (A : Orbit G),
    ∃ adj : diagramTensor A ⊣ evaluation A,
      ∀ (V : SSet.{u}) (F : Diagram G) (p : (diagramTensor A).obj V ⟶ F)
        (n : SimplexCategoryᵒᵖ) (v : V.obj n),
        (adj.homEquiv V F p).app n v = (p.app (op A)).app n (𝟙 A,v)

def orbitEvaluation : Prop :=
  ∀ (G : Type u) [Group G] (A : Orbit G),
    ∃ adj : orbitTensor A ⊣ Phi G ⋙ evaluation A,
      ∀ (V : SSet.{u}) (X : GSSet G) (p : (orbitTensor A).obj V ⟶ X)
        (n : SimplexCategoryᵒᵖ) (v : V.obj n) (x : Coset A.subgroup),
        ((adj.homEquiv V X p).app n v).val x = p.hom.app n (x,v)
end Spec
end JointTopology.Homotopy.Equivariant.Simplicial
