import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DoubleEquation
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PointSteps

open AlgebraicGeometry CategoryTheory IsLocalRing
universe u

namespace GeoVolumeTwo.SURA12

/-- Ordinary point blowups over z, requiring singularity on the current model. -/
inductive SingularChain (X : Scheme.{u}) (z : X) :
    (Y : Scheme.{u}) → (Y ⟶ X) → ℕ → Prop where
  | nil : SingularChain X z X (𝟙 X) 0
  | step {Y f n} (prev : SingularChain X z Y f n)
      (p : Y) (closed : IsClosed ({p} : Set Y)) (image : f p = z)
      (singular : ¬ IsRegularLocalRing (Y.presheaf.stalk p)) :
      SingularChain X z (pointBlowup Y p).left ((pointBlowup Y p).hom ≫ f) (n+1)

end GeoVolumeTwo.SURA12

open GeoVolumeTwo GeoVolumeTwo.SURA12
namespace Specs.GeoVolumeTwo.SURA12

def result : Prop :=
  ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsNoetherianRing A],
    DoubleEquation.Hyp A →
    ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec A) (n : ℕ),
      SingularChain (Spec A) (closedPoint A) Y f n ∧
      ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)

end Specs.GeoVolumeTwo.SURA12
