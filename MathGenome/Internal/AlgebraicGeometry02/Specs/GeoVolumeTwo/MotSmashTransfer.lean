import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedProducts

open CategoryTheory MonoidalCategory
universe u
namespace GeoVolumeTwo.Mot.Based

/-- Descent of separate cocontinuity along a reflective localization. -/
def Expected.smashTransfer : Prop :=
  ∀ {A B : SSet.{u+1}} [A.Quasicategory] [B.Quasicategory],
    HasSmallColimits.{u+1,u} A → HasSmallColimits.{u+1,u} B →
    ∀ {L : A ⟶ B} {R : B ⟶ A}, Adj L R → Mot.Yoneda.fullyFaithful R →
      Relations.Preserves.{u+1,u} L →
      ∀ {r : A ⊗ A ⟶ A} {s : B ⊗ B ⟶ B}, Separate r →
        NaturallyEquivalent (r ≫ L) ((L ⊗ₘ L) ≫ s) → Separate s

end GeoVolumeTwo.Mot.Based
