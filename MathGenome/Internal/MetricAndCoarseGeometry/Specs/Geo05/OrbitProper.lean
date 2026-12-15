import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Actions

namespace Specs.Geo05

universe u v

/-- Properness of an isometric action on a proper metric space is detected
by finite bounded displacement sets at any basepoint. -/
def isProperAction_iff_hasFiniteDisplacements : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [MetricSpace X] [ProperSpace X]
    [MulAction G X] [IsIsometricSMul G X] (o : X),
    IsProperAction G X ↔ HasFiniteDisplacements G o

/-- Every point stabilizer of a proper isometric action is finite. -/
def finite_stabilizer_of_isProperAction : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [MetricSpace X] [ProperSpace X]
    [MulAction G X] [IsIsometricSMul G X] (o : X),
    IsProperAction G X → Finite (MulAction.stabilizer G o)

end Specs.Geo05
