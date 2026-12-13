import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopAnalytic

open TopologicalSpace GeoVolumeTwo.AnalyticD

namespace Specs.GeoVolumeTwo.SpencerInjectives

def existence : Prop :=
  ∀ {T : TopCat.{0}} (O : Functions T),
    (∀ {U : Opens T} (P Q : Operator O U), DifferentialOperator P →
      DifferentialOperator Q → DifferentialOperator (P + Q)) →
    (∀ {U : Opens T} (P Q : Operator O U), DifferentialOperator P →
      DifferentialOperator Q → DifferentialOperator (P * Q)) →
    (∀ {U V : Opens T} (h : V ≤ U) (P : Operator O U),
      DifferentialOperator P → DifferentialOperator (cut h P)) →
    (∀ {U : Opens T} (f : Sec O.F U), DifferentialOperator (times O f)) →
    ∀ M : DModule O, Nonempty (Resolution M)

end Specs.GeoVolumeTwo.SpencerInjectives
