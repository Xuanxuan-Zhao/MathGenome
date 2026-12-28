import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_20
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Yoneda

noncomputable section
open CategoryTheory Opposite
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial
abbrev Diagram (G : Type u) [Group G] := (Orbit G)ᵒᵖ ⥤ SSet.{u}
abbrev GSSet (G : Type u) [Group G] := Action SSet.{u} G
variable {G : Type u} [Group G]
namespace Spec

variable (F : Diagram G) (n : SimplexCategoryᵒᵖ)
abbrev Summands := Σ A : Orbit G, Coset A.subgroup × (F.obj (op A)).obj n

inductive Glue : Summands F n → Summands F n → Prop where
  | arrow {A B : Orbit G} (a : A ⟶ B) (x : Coset A.subgroup) (v : (F.obj (op B)).obj n) :
      Glue ⟨B, a.val x, v⟩ ⟨A, x, (F.map a.op).app n v⟩

abbrev Coend := Quot (Glue F n)

variable {n} {m : SimplexCategoryᵒᵖ}
/-- Includes all face and degeneracy operators. -/
def reindex (t : n ⟶ m) : Coend F n → Coend F m :=
  Quot.map (fun p => ⟨p.1, p.2.1, (F.obj (op p.1)).map t p.2.2⟩) (by
    intro p q h
    cases h with
    | arrow a x v =>
      dsimp
      rw [← (F.map a.op).naturality_apply t v]
      exact Glue.arrow a x _)

def underlying : SSet.{u} where
  obj := Coend F
  map t := ↾(reindex F t)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨A,x,v⟩
    change Quot.mk (Glue F n) ⟨A,x,(F.obj (op A)).map (𝟙 n) v⟩ = _
    rw [(F.obj (op A)).map_id]
    rfl
  map_comp t s := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    rintro ⟨A,x,v⟩
    change Quot.mk (Glue F _) ⟨A,x,(F.obj (op A)).map (t ≫ s) v⟩ = _
    rw [Functor.map_comp]
    rfl

def translate (g : G) (n : SimplexCategoryᵒᵖ) : Coend F n → Coend F n :=
  Quot.map (fun p => ⟨p.1, g • p.2.1, p.2.2⟩) (by
    intro p q h
    cases h with
    | arrow a x v =>
      dsimp
      rw [← a.property]
      exact Glue.arrow a _ v)

def act (g : G) : underlying F ⟶ underlying F where
  app n := ↾(translate F g n)
  naturality n m t := by
    apply ConcreteCategory.hom_ext
    intro z
    exact Quot.inductionOn z (fun _ => rfl)

def realize : GSSet G where
  V := underlying F
  ρ := {
    toFun g := .of (act F g)
    map_one' := by
      apply CategoryTheory.End.ext
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro z
      refine Quot.inductionOn z ?_
      rintro ⟨A,x,v⟩
      change Quot.mk (Glue F n) ⟨A,(1 : G) • x,v⟩ = _
      rw [one_smul]
      rfl
    map_mul' g h := by
      apply CategoryTheory.End.ext
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro z
      refine Quot.inductionOn z ?_
      rintro ⟨A,x,v⟩
      change Quot.mk (Glue F n) ⟨A,(g*h) • x,v⟩ = _
      rw [mul_smul]
      rfl }

variable {F} {D : Diagram G}
def coendMap (η : F ⟶ D) (n : SimplexCategoryᵒᵖ) : Coend F n → Coend D n :=
  Quot.map (fun p => ⟨p.1,p.2.1,(η.app (op p.1)).app n p.2.2⟩) (by
    intro p q h
    cases h with
    | @arrow A B a x v =>
      have e := NatTrans.congr_app (η.naturality a.op) n
      have hv : (η.app (op A)).app n ((F.map a.op).app n v) =
          (D.map a.op).app n ((η.app (op B)).app n v) :=
        ConcreteCategory.congr_hom e v
      dsimp
      rw [hv]
      exact Glue.arrow a x _)

def realizeMap (η : F ⟶ D) : realize F ⟶ realize D where
  hom := {
    app n := ↾(coendMap η n)
    naturality n m t := by
      apply ConcreteCategory.hom_ext
      intro z
      refine Quot.inductionOn z ?_
      rintro ⟨A,x,v⟩
      exact congrArg (fun w => Quot.mk (Glue D m) ⟨A,x,w⟩)
        ((η.app (op A)).naturality_apply t v) }
  comm g := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact Quot.inductionOn z (fun _ => rfl)

abbrev LType := ∀ (G : Type u) [Group G], Diagram G ⥤ GSSet G
def L : LType.{u} := fun G _ => {
  obj := realize
  map := realizeMap
  map_id F := by
    apply Action.hom_ext
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact Quot.inductionOn z (fun _ => rfl)
  map_comp η θ := by
    apply Action.hom_ext
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    exact Quot.inductionOn z (fun _ => rfl) }

variable (X : GSSet G) (A : Orbit G)

/-- The orbit-map model of the fixed simplices from 5.20. -/
abbrev OrbitMaps (n : SimplexCategoryᵒᵖ) :=
  {f : Coset A.subgroup → X.V.obj n //
    ∀ (g : G) x, f (g • x) = (X.ρ g).asHom.app n (f x)}

def fixedSet : SSet.{u} where
  obj := OrbitMaps X A
  map t := ↾fun f => ⟨fun x => X.V.map t (f.val x), fun g x => by
    dsimp only
    rw [f.property]
    exact ((X.ρ g).asHom.naturality_apply t (f.val x)).symm⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    funext x
    change X.V.map (𝟙 n) (f.val x) = f.val x
    rw [X.V.map_id]
    rfl
  map_comp t s := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    funext x
    exact X.V.map_comp_apply t s (f.val x)

def fixedDiagram : Diagram G where
  obj B := fixedSet X B.unop
  map a := {
    app n := ↾fun f => ⟨fun x => f.val (a.unop.val x), fun g x => by
      dsimp only
      rw [a.unop.property, f.property]⟩
    naturality _ _ _ := by rfl }
  map_id _ := by rfl
  map_comp _ _ := by rfl

variable {X} {Y : GSSet G}
def fixedMap (p : X ⟶ Y) : fixedDiagram X ⟶ fixedDiagram Y where
  app B := {
    app n := ↾fun f => ⟨fun x => p.hom.app n (f.val x), fun g x => by
      dsimp only
      rw [f.property]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (p.comm g) n) (f.val x)⟩
    naturality n m t := by
      apply ConcreteCategory.hom_ext
      intro f
      apply Subtype.ext
      funext x
      exact p.hom.naturality_apply t (f.val x) }
  naturality _ _ _ := by rfl

abbrev PhiType := ∀ (G : Type u) [Group G], GSSet G ⥤ Diagram G
def Phi : PhiType.{u} := fun G _ => {
  obj := fixedDiagram
  map := fixedMap
  map_id _ := by rfl
  map_comp _ _ := by rfl }

abbrev representableType := ∀ (G : Type u) [Group G], Orbit G ⥤ Diagram G
def representable : representableType.{u} := fun G _ =>
  yoneda ⋙ (Functor.whiskeringRight (Orbit G)ᵒᵖ (Type u) SSet.{u}).obj
    (Functor.const SimplexCategoryᵒᵖ)

end Spec
end JointTopology.Homotopy.Equivariant.Simplicial
