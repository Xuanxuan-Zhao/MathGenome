import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStrongOuterHorns
open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v
namespace GeoVolumeTwo.MotExtensionStrongRestriction
open Mot MotYonedaFree MotYonedaFree.Transport

namespace SeveralVariables
variable {A C E D : SSet.{v}}
def Both (P : (C ⟶ D) → Prop) (Q : (E ⟶ D) → Prop) (f : C ⊗ E ⟶ D) : Prop :=
  (∀ y : Vertex E, P (lift (𝟙 C) (SSet.const y) ≫ f)) ∧
  (∀ x : Vertex C, Q (lift (SSet.const x) (𝟙 E) ≫ f))

def powMap (j : A ⟶ C) (n : ℕ) : power A n ⟶ power C n where
  app m := ↾fun x i => j.app m (x i)
  naturality := by
    intro m l f
    ext x; funext i
    exact NatTrans.naturality_apply j f _

def cons (A : SSet.{v}) (n : ℕ) : A ⊗ power A n ≅ power A (n+1) where
  hom := {
    app := fun m => ↾fun x => Fin.cons x.1 x.2
    naturality := by
      intro m l f
      ext x; funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl }
  inv := {
    app := fun m => ↾fun y => (y 0,fun j => y j.succ)
    naturality := by intros; rfl }
  hom_inv_id := by rfl
  inv_hom_id := by
    ext m x; funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

def Separate (P : (C ⟶ D) → Prop) : ∀ n : ℕ, (power C n ⟶ D) → Prop
  | 0, _ => True
  | n+1, f => Both P (Separate P n) ((cons C n).hom ≫ f)


def coord (T : SSet.{v}) {m : ℕ} (i : Fin m) : power T m ⟶ T where
  app _ := ↾fun x => x i
  naturality := by intros; rfl

abbrev compacts (T : SSet.{u+1}) := fullPart T (Compact.{u+1,u})

def PreservesFiltered {T R : SSet.{u+1}} (f : T ⟶ R) : Prop :=
  ∀ J : SSet.{u+1}, Small.{u} J.N → FilteredAt Cardinal.aleph0.{u} J →
    ∀ (g : J ⟶ T) c, IsColimit g c →
      ∃ d, Diagram.imageCocone f g c d ∧ IsColimit (g ≫ f) d

def FilteredRestriction (T : SSet.{u+1}) : Prop :=
  ∀ R : SSet.{u+1}, Presentable.{u+1,u} R →
    Kan.Trivial ((fullPart (Mapping T R)
      (fun v => PreservesFiltered (unname v))).ι ≫
      (MonoidalClosed.pre (compacts T).ι).app R)

def P {T R Y Z : SSet.{u+1}} {n m : ℕ}
    (r : power T n ⟶ Y) (z : Z ⟶ power R m) (f : Y ⟶ Z) : Prop :=
  ∀ i : Fin m, Separate PreservesFiltered n (r ≫ f ≫ z ≫ coord R i)

def Expected.localLift : Prop :=
  ∀ {T R : SSet.{u+1}} [T.Quasicategory] [R.Quasicategory],
  FilteredRestriction T → Presentable.{u+1,u} R →
  ∀ (n m : ℕ) {X Y Z : SSet.{u+1}} [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    (x : X ⟶ power (compacts T : SSet) n) (y : Y ⟶ power T n) (z : Z ⟶ power R m),
    CategoricalEquivalence x → CategoricalEquivalence y → CategoricalEquivalence z →
    ∀ r : power T n ⟶ Y, NaturallyEquivalent (y ≫ r) (𝟙 Y) →
      NaturallyEquivalent (r ≫ y) (𝟙 _) →
    ∀ a : X ⟶ Y, NaturallyEquivalent (a ≫ y) (x ≫ powMap (compacts T).ι n) →
      CoreLiftUpTo a Z (P r z)
end SeveralVariables
end GeoVolumeTwo.MotExtensionStrongRestriction
