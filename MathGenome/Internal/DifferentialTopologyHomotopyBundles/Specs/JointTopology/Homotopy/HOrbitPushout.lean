import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_23
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Limits.Types.Filtered

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace JointTopology.Homotopy.Equivariant.Simplicial.Cells
variable {G : Type u} [Group G] {I : Type u} (H : I → Orbit G)
  (V W : I → SSet.{u}) (K : Orbit G) (n : SimplexCategoryᵒᵖ)

abbrev Pieces (P : I → Type u) := Σ i, P i × (V i).obj n
abbrev Raw := Pieces V n (fun i => Coset (H i).subgroup)
abbrev Tested := Pieces V n (fun i => K ⟶ H i)

def changeCell {P Q : I → Type u} (a : ∀ i, P i → Q i) {m : SimplexCategoryᵒᵖ}
    (t : n ⟶ m) (x : Pieces V n P) : Pieces V m Q :=
  ⟨x.1, a _ x.2.1, (V x.1).map t x.2.2⟩

def family (P : I → Type u) : SSet.{u} where
  obj n := Pieces V n P
  map {n _} t := ↾(changeCell V n (fun _ => id) t)
  map_id n := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i,x,v⟩
    simp [changeCell]
  map_comp t s := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i,x,v⟩
    simp [changeCell]

def labels {P Q : I → Type u} (a : ∀ i, P i → Q i) : family V P ⟶ family V Q where
  app _ := ↾fun x => ⟨x.1, a _ x.2.1, x.2.2⟩
  naturality _ _ _ := rfl

def orbits : GSSet G where
  V := family V (fun i => Coset (H i).subgroup)
  ρ := {
    toFun g := .of (labels V (fun _ x => g • x))
    map_one' := by
      apply CategoryTheory.End.ext
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨i,x,v⟩
      change (⟨i,(1:G) • x,v⟩ : Raw H V n) = ⟨i,x,v⟩
      rw [one_smul]
    map_mul' g h := by
      apply CategoryTheory.End.ext
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨i,x,v⟩
      change (⟨i,(g*h) • x,v⟩ : Raw H V n) = ⟨i,g • h • x,v⟩
      rw [mul_smul] }

def diagrams : Diagram G where
  obj A := family V (fun i => A.unop ⟶ H i)
  map a := labels V (fun _ x => a.unop ≫ x)
  map_id _ := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨i,x,v⟩
    change (⟨i,𝟙 _ ≫ x,v⟩ : Tested H V _ n) = ⟨i,x,v⟩
    rw [Category.id_comp]
  map_comp _ _ := by rfl

variable {V W} (f : ∀ i, V i ⟶ W i)
def onCells (P : I → Type u) : family V P ⟶ family W P where
  app n := ↾fun x => ⟨x.1,x.2.1,(f x.1).app n x.2.2⟩
  naturality a b t := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i,x,v⟩
    exact congrArg (fun w => (⟨i,x,w⟩ : Pieces W b P)) ((f i).naturality_apply t v)

def attach : orbits H V ⟶ orbits H W where
  hom := onCells f _
  comm _ := rfl

def attachDiagram : diagrams H V ⟶ diagrams H W where
  app _ := onCells f _
  naturality _ _ _ := rfl

variable (V) in
def compare : Tested H V K n → Spec.OrbitMaps (orbits H V) K n :=
  fun x => ⟨fun q => ⟨x.1,x.2.1.val q,x.2.2⟩, fun g q => by
    dsimp only
    rw [x.2.1.property]
    rfl⟩

def computation : Prop := ∀ {G : Type u} [Group G] {I : Type u} (H : I → Orbit G)
    {V W : I → SSet.{u}} (f : ∀ i, V i ⟶ W i), (∀ i, Mono (f i)) →
    Mono (attach H f).hom ∧ Mono (attachDiagram H f) ∧
    ∀ (K : Orbit G) (n : SimplexCategoryᵒᵖ),
      Function.Bijective (compare H V K n) ∧ Function.Bijective (compare H W K n) ∧
      ∀ x, ((Spec.Phi G |>.map (attach H f)).app (op K)).app n (compare H V K n x) =
        compare H W K n (((attachDiagram H f).app (op K)).app n x)

abbrev test (K : Orbit G) := Spec.Phi G ⋙ (evaluation _ _).obj (op K)
abbrev atOrbit (K : Orbit G) := (evaluation (Orbit G)ᵒᵖ SSet.{u}).obj (op K)

def square {C : Type (u+1)} [Category.{u} C] (T : C ⥤ SSet.{u})
    (inj : ∀ {A B : C}, (A ⟶ B) → Prop) : Prop :=
  ∀ {A B X Y : C} (i : A ⟶ B) (a : A ⟶ X) (b : B ⟶ Y) (j : X ⟶ Y),
    inj i → IsPushout i a b j → Mono j ∧ inj j ∧ Mono (T.map j) ∧
      IsPushout (T.map i) (T.map a) (T.map b) (T.map j)

def union {C : Type (u+1)} [Category.{u} C] (T : C ⥤ SSet.{u})
    (inj : ∀ {A B : C}, (A ⟶ B) → Prop) : Prop :=
  ∀ {J : Type v} [SmallCategory J] [IsFiltered J] [HasColimitsOfShape J (Type u)] (F : J ⥤ C)
    (c : Cocone F), (∀ {i j} (f : i ⟶ j), inj (F.map f)) → IsColimit c →
    (∀ i, Mono (c.ι.app i) ∧ inj (c.ι.app i) ∧ Mono (T.map (c.ι.app i))) ∧
      Nonempty (IsColimit (T.mapCocone c))

def preservation : Prop := ∀ {G : Type u} [Group G] (K : Orbit G),
  square (test K) (fun f => Mono f.hom) ∧ union.{u,v} (test K) (fun f => Mono f.hom) ∧
  square (atOrbit K) (fun f => Mono f) ∧ union.{u,v} (atOrbit K) (fun f => Mono f)
end JointTopology.Homotopy.Equivariant.Simplicial.Cells
