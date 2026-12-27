import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C04_03
import MathGenome.Internal.RealAnalysis.D11.Ch08.Tonelli
import MathGenome.Internal.RealAnalysis.D11.Ch08.Fubini

universe u v

namespace JointAnalysis.AN03.C04_03

theorem tonelli : Specs.JointAnalysis.AN03.C04_03.tonelli.{u, v} :=
  D11.Ch08.Tonelli.tonelli.{u, v}

theorem fubini : Specs.JointAnalysis.AN03.C04_03.fubini.{u, v} :=
  D11.Ch08.Fubini.fubini.{u, v}

end JointAnalysis.AN03.C04_03
