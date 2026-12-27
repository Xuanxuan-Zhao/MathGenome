import MathGenome.Internal.RealAnalysis.Specs.D11.Ch08.Tonelli
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch08.Fubini

universe u v

namespace Specs.JointAnalysis.AN03.C04_03

/-- Both measurable section integrals and the two equalities in ℝ≥0∞. -/
def tonelli : Prop := Specs.D11.Ch08.Tonelli.tonelli.{u, v}

/-- Scalar integrability includes measurability and finite absolute integral.
Both section integrals use zero on every nonintegrable section. -/
def fubini : Prop := Specs.D11.Ch08.Fubini.fubini.{u, v}

end Specs.JointAnalysis.AN03.C04_03
