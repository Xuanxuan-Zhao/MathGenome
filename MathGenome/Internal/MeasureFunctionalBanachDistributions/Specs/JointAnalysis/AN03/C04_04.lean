import MathGenome.Internal.RealAnalysis.Specs.D11.Ch08.CompletedProduct

universe u v

namespace Specs.JointAnalysis.AN03.C04_04

/-- AN03-C04-04, nonnegative case. The domain uses the completion of the
ordinary product. Each inner integral is zero on nonmeasurable sections. -/
def tonelli : Prop := Specs.D11.Ch08.CompletedProduct.tonelli.{u,v}

/-- AN03-C04-04, scalar case. Both zero extensions from the sets of
integrable sections are measurable and integrable on the completed bases. -/
def fubini : Prop := Specs.D11.Ch08.CompletedProduct.fubini.{u,v}

end Specs.JointAnalysis.AN03.C04_04
