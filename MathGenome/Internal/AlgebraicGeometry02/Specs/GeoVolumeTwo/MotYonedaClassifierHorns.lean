import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaClassifier

open CategoryTheory MonoidalCategory
universe u
namespace GeoVolumeTwo.MotYoneda.Pointed.Classifier.Expected
open Mot

def outputQuasicategory : Prop :=
  ∀ (p : Vertex Spaces.{u}), Diagram.objectSpace p = 𝟙_ SSet →
    (output p : SSet).Quasicategory

def projectInner : Prop :=
  ∀ (p : Vertex Spaces.{u}), Diagram.objectSpace p = 𝟙_ SSet →
    SSet.InnerFibration (project p)

end GeoVolumeTwo.MotYoneda.Pointed.Classifier.Expected
