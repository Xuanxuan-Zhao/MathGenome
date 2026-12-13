import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelationsRankSection

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MotRelationsRankUnion
open Mot SSet
variable {P : Type u} [PartialOrder P]

namespace Square
def upper (s : P) : (nerve P).Subcomplex where
  obj _ := {z | s ≤ z.obj 0}
  map φ := by
    intro z h
    exact le_trans h (leOfHom (z.map (homOfLE (Fin.zero_le _))))

abbrev U (s : P) := (upper s).toSSet
abbrev inc {s t : P} (h : s ≤ t) : U t ⟶ U s :=
  Subcomplex.homOfLE (fun _ _ hx => h.trans hx)
def origin (s : P) : Vertex (U s) := ⟨ComposableArrows.mk₀ s,le_refl s⟩
abbrev I := (Δ[1] : SSet.{u})
def ep (X : SSet.{u}) (i : Fin 2) : X ⟶ X ⊗ I where
  app m := ↾fun x => (x,stdSimplex.const 1 i m)
  naturality := by intros; rfl

abbrev Side (F : System P) := ∀ s, U s ⊗ I ⟶ F.D s
def Compatible (F : System P) (a : Side F) : Prop :=
  ∀ {s t : P} (h : s ≤ t), (inc h ▷ I) ≫ a s = a t ≫ F.res h
end Square
open Square

def Expected.fillSquare : Prop :=
  ∀ {P : Type u} [PartialOrder P] (F : System P) {E : SSet.{u}} (p : ∀ i, F.D i ⟶ E)
    (_ : ∀ {i j} (h : i ≤ j), F.res h ≫ p i = p j)
    (_ : ∀ i, (F.D i).Quasicategory)
    (A B C D : Side F),
    Compatible F A → Compatible F B → Compatible F C → Compatible F D →
    (∀ s, ep _ 0 ≫ A s = ep _ 0 ≫ C s) →
    (∀ s, ep _ 1 ≫ A s = ep _ 0 ≫ D s) →
    (∀ s, ep _ 0 ≫ B s = ep _ 1 ≫ C s) →
    (∀ s, ep _ 1 ≫ B s = ep _ 1 ≫ D s) →
    (∀ s (k : Fin 2) y, Contractible (mappingSpace ((ep _ k ≫ C s).app _ (origin s)) y)) →
    ∃ w : (nerve P ⊗ I) ⊗ I ⟶ E, ∀ s,
      ((ep _ 0 ▷ I) ≫ (((upper s).ι ▷ I) ▷ I)) ≫ w = A s ≫ p s ∧
      ((ep _ 1 ▷ I) ≫ (((upper s).ι ▷ I) ▷ I)) ≫ w = B s ≫ p s ∧
      ep _ 0 ≫ (((upper s).ι ▷ I) ▷ I) ≫ w = C s ≫ p s ∧
      ep _ 1 ≫ (((upper s).ι ▷ I) ▷ I) ≫ w = D s ≫ p s

end GeoVolumeTwo.MotRelationsRankUnion
