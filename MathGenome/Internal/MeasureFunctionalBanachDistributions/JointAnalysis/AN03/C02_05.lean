import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C02_05
import MathGenome.Internal.RealAnalysis.D11.Ch05.MonotoneSeries
import MathGenome.Internal.RealAnalysis.D11.Ch05.Fatou

universe u
namespace JointAnalysis.AN03.C02_05

theorem monotone_convergence : Specs.JointAnalysis.AN03.C02_05.monotone_convergence.{u} :=
  D11.Ch05.MonotoneSeries.monotone_convergence.{u}

theorem fatou : Specs.JointAnalysis.AN03.C02_05.fatou.{u} :=
  D11.Ch05.Fatou.fatou.{u}

end JointAnalysis.AN03.C02_05
