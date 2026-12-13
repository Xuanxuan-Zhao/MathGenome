import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedProducts

open CategoryTheory MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based
open Motivic

def Generates {A C : SSet.{u+1}} (j : A ⟶ C) : Prop :=
  ∀ x : Vertex C, ∃ J : SSet.{u+1}, Small.{u} J.N ∧
    ∃ f : J ⟶ C, (∀ b : Vertex J, ∃ a : Vertex A, f.app _ b = j.app _ a) ∧
      ∃ c, IsColimit f c ∧ apex f c = x

def Expected.generation : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) (t : Vertex (P k)), Terminal t →
    (∃ z : Vertex (H M), (inclusion M).app _ z = t) →
    let y := (localization M).app _ t
    Terminal y →
    ∀ (L : Under t ⟶ Under y) (R : Under y ⟶ Under t),
      L ≫ sectionMap y = sectionMap t ≫ (ihom Δ[1]).map (localization M) →
      L ≫ forget y = forget t ≫ localization M →
      Adj L R → Yoneda.fullyFaithful R →
      ∀ F : H M ⟶ Under y, Adj F (forget y) →
        Presentable.{u+1,u} (Under y) ∧ Generates (M.j ≫ localization M ≫ F)

end GeoVolumeTwo.Mot.Based
