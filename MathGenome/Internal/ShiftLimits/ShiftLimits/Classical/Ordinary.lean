import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Ordinary
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrdinaryClassical

namespace ShiftLimits.Classical.Ordinary

universe u

theorem classicalConditions : OrdinarySpec.classicalConditions.{u} :=
  OrdinaryV89.OrdinaryClassical.classicalConditions.{u}

theorem nearNegativeConditions : OrdinarySpec.nearNegativeConditions.{u} :=
  OrdinaryV89.OrdinaryClassical.nearNegativeConditions.{u}

theorem radialDefectConditions : OrdinarySpec.radialDefectConditions.{u} :=
  OrdinaryV89.OrdinaryClassical.radialDefectConditions.{u}

theorem affinePowers : OrdinarySpec.affinePowers.{u} :=
  OrdinaryV89.OrdinaryClassical.affinePowers.{u}

theorem mixedAffinePowers : OrdinarySpec.mixedAffinePowers.{u} :=
  OrdinaryV89.OrdinaryClassical.mixedAffinePowers.{u}

theorem uniformSarnak : OrdinarySpec.uniformSarnak.{u} :=
  OrdinaryV89.OrdinaryClassical.uniformSarnak.{u}

end ShiftLimits.Classical.Ordinary
