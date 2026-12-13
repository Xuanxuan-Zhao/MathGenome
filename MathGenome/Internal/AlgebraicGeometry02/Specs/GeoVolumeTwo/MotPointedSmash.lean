import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedGeneration
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedTests

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based
open Motivic Relations MotSite SSet.HomotopyCategory
variable {A C D : SSet.{u+1}}

def Stable (L : C ⟶ D) (prod : C ⊗ C ⟶ C) : Prop :=
  ∀ x : Vertex C, ∀ a : Arrow C, Inverts {a} L →
    Inverts {a} (lift (SSet.const x) (𝟙 C) ≫ prod ≫ L) ∧
    Inverts {a} (lift (𝟙 C) (SSet.const x) ≫ prod ≫ L)

/-- Products and coproducts of the two projections are computed in the
functor infinity-category. They exist by presentability and are uniquely
identified there by their ordinary universal properties in its homotopy
category (actual infinity-products and coproducts induce these). -/
def QuotientDiagram (x y z s : Vertex C) : Prop :=
  ∃ (w p : Vertex C) (i : mk x ⟶ mk w) (j : mk y ⟶ mk w)
    (r : mk p ⟶ mk x) (t : mk p ⟶ mk y),
    (∀ (b : Vertex C) (a : mk x ⟶ mk b) (d : mk y ⟶ mk b),
      ∃! f : mk w ⟶ mk b, i ≫ f = a ∧ j ≫ f = d) ∧
    (∀ (b : Vertex C) (a : mk b ⟶ mk x) (d : mk b ⟶ mk y),
      ∃! f : mk b ⟶ mk p, f ≫ r = a ∧ f ≫ t = d) ∧
    ∃ (a : SSet.Edge w p) (b : SSet.Edge w z)
      (f : Span ⟶ C) (c : Vertex (cocones f)),
      i ≫ homMk a ≫ r = 𝟙 _ ∧ j ≫ homMk a ≫ t = 𝟙 _ ∧
      (∃ (l : mk z ⟶ mk x) (m : mk z ⟶ mk y),
        i ≫ homMk a ≫ t = i ≫ homMk b ≫ m ∧ j ≫ homMk a ≫ r = j ≫ homMk b ≫ l) ∧
      SSet.yonedaEquiv (branch 2 (by decide) ≫ f) = a.edge ∧
      SSet.yonedaEquiv (branch 1 (by decide) ≫ f) = b.edge ∧
      IsColimit f c ∧ Nonempty (mk (apex f c) ≅ mk s)

def Smash (F : C ⊗ C ⟶ C) : Prop :=
  ∃ z : Vertex C, Initial z ∧ Terminal z ∧
    QuotientDiagram (Named (fst C C)) (Named (snd C C)) (Named (SSet.const z)) (Named F)

variable {k : Type u} [Field k]
def ProductFormula (j : B k ⟶ C) (sm : C ⊗ C ⟶ C) : Prop :=
  ∀ X Y : Site k, ∃ Z : Site k,
    Nonempty (obj Z ≅ Over.mk (Limits.pullback.snd (obj X).hom (obj Y).hom ≫ (obj Y).hom)) ∧
    Nonempty (mk (sm.app _ (j.app _ (nerveEquiv.symm X), j.app _ (nerveEquiv.symm Y))) ≅
      mk (j.app _ (nerveEquiv.symm Z)))

def Expected.smash : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) (t : Vertex (P k)), Terminal t →
    (∃ z : Vertex (H M), (inclusion M).app _ z = t) →
    let y := (localization M).app _ t
    Terminal y →
    ∀ (L : Under t ⟶ Under y) (R : Under y ⟶ Under t),
      L ≫ sectionMap y = sectionMap t ≫ (ihom Δ[1]).map (localization M) →
      L ≫ forget y = forget t ≫ localization M →
      Adj L R → Yoneda.fullyFaithful R →
      ∀ F : H M ⟶ Under y, Adj F (forget y) →
        ∀ p : P k ⊗ P k ⟶ P k, Adj (lift (𝟙 _) (𝟙 _)) p → Separate p →
          Stable (localization M) p →
          ∃ (raw : Under t ⊗ Under t ⟶ Under t) (sm : Under y ⊗ Under y ⟶ Under y),
            Smash raw ∧ Smash sm ∧ NaturallyEquivalent (raw ≫ L) ((L ⊗ₘ L) ≫ sm) ∧
            Separate sm ∧ ProductFormula (M.j ≫ localization M ≫ F) sm

end GeoVolumeTwo.Mot.Based
