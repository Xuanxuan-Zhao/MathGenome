import MathGenome.Internal.RealAnalysis.Specs.D11.Ch05.MonotoneSeries
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch05.Fatou

universe u
namespace Specs.JointAnalysis.AN03.C02_05

/-- AN03-C02-05. Successive inequalities and convergence hold outside
one measurable null set. The integrals increase to their supremum. -/
def monotone_convergence : Prop :=
  Specs.D11.Ch05.MonotoneSeries.monotone_convergence.{u}

/-- AN03-C02-05. The pointwise liminf and both integrals allow infinity. -/
def fatou : Prop := Specs.D11.Ch05.Fatou.fatou.{u}

end Specs.JointAnalysis.AN03.C02_05
