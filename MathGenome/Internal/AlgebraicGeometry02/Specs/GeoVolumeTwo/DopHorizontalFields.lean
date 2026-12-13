import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopAnalytic

open AlgebraicGeometry GeoVolumeTwo GeoVolumeTwo.Analytification
open GeoVolumeTwo.AnalyticD GeoVolumeTwo.Differential
namespace Specs.GeoVolumeTwo.DopHorizontalFields

def regularFields : Prop :=
  ∀ (X : Space) [Fact (good X)] (n : ℕ), SmoothVariety X →
    SmoothOfRelativeDimension n X.hom →
    ∃ (B : AnalyticFunctor) (O : Functions (An X)), Holomorphic X B O ∧
      ∃ r : RegularMap X B O, ∀ U V (h : Above X V U) (P : Op X U),
        AlgebraicField P → ∃ Q : Operator O V, ExtendsField r h P Q

end Specs.GeoVolumeTwo.DopHorizontalFields
