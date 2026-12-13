import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockCutFan
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks.Calculation

def Triangle {C : SSet.{u+1}} (a b c : Vertex (Mapping Δ[1] C)) : Prop :=
  ∃ z : Vertex (Mapping Δ[2] C), (edgeRestriction C 2).app _ z = a ∧
    (edgeRestriction C 0).app _ z = b ∧ (edgeRestriction C 1).app _ z = c

namespace Expected

def finiteDistribution : Prop :=
  ∀ {C : SSet.{u+1}} [C.Quasicategory], HasSmallColimits.{u+1,u} C →
  ∀ (prod : C ⊗ C ⟶ C), Adj (lift (𝟙 C) (𝟙 C)) prod → Separate prod →
  ∀ {m : ℕ}, 2 ≤ m →
  ∀ (J : SSet.{u+1}) [J.Quasicategory] (I : Fin m → SSet.{u+1}),
  (∀ b, (I b).Quasicategory) → (∀ b, Small.{u} (I b).N) →
  ∀ (π : ∀ b, J ⟶ I b),
  (∀ l, Function.Bijective (fun x : J.obj l => fun b => (π b).app l x)) →
  ∀ (F : J ⟶ C) (G : ∀ b, I b ⟶ C)
    (c : Vertex (cocones F)) (d : ∀ b, Vertex (cocones (G b))),
    IsColimit F c → (∀ b, IsColimit (G b) (d b)) →
  ∀ (η : Fin m → Vertex (Mapping Δ[1] (Mapping J C))),
    (∀ b, (evalAt _ 1 0).app _ (η b) = Named F ∧
      (evalAt _ 1 1).app _ (η b) = Named (π b ≫ G b)) →
    (∀ x : Vertex J, FiniteFan (F.app _ x) (fun b => (G b).app _ ((π b).app _ x))
      (fun b => ((ihom Δ[1]).map (Diagram.evaluate C x)).app _ (η b))) →
  ∀ (e : Fin m → Vertex (Mapping Δ[1] C)),
    (∀ b, (evalAt _ 1 0).app _ (e b) = c.val.1 ∧
      (evalAt _ 1 1).app _ (e b) = (d b).val.1) →
    (∀ b, ∃ w : Vertex (Mapping Δ[1] (Mapping J C)),
      Triangle c.val.2 (((ihom Δ[1]).map (diagonal J C)).app _ (e b)) w ∧
      Triangle (η b) (((ihom Δ[1]).map ((MonoidalClosed.pre (π b)).app C)).app _
        (d b).val.2) w) →
    FiniteFan c.val.1 (fun b => (d b).val.1) e

end Expected
end GeoVolumeTwo.Mot.Based.Blocks.Calculation
