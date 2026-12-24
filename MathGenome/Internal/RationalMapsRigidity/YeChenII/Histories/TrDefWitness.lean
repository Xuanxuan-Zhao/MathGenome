import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrDefWitness
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.DegreeDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Dyn
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limitdefs

namespace YeChenII

@[inherit_doc TrDefWitnessSpec.WeakWitness]
def WeakWitness : TrDefWitnessSpec.WeakWitness_type :=
  TrDefWitnessSpec.WeakWitness

@[inherit_doc TrDefWitnessSpec.StrongWitness]
def StrongWitness : TrDefWitnessSpec.StrongWitness_type :=
  TrDefWitnessSpec.StrongWitness

@[inherit_doc TrDefWitnessSpec.WeakWitnessSequence]
def WeakWitnessSequence : TrDefWitnessSpec.WeakWitnessSequence_type :=
  TrDefWitnessSpec.WeakWitnessSequence

@[inherit_doc TrDefWitnessSpec.StrongWitnessSequence]
def StrongWitnessSequence : TrDefWitnessSpec.StrongWitnessSequence_type :=
  TrDefWitnessSpec.StrongWitnessSequence

@[inherit_doc TrDefWitnessSpec.leastAdmissibleWitnessConstant]
noncomputable def leastAdmissibleWitnessConstant :
    TrDefWitnessSpec.leastAdmissibleWitnessConstant_type :=
  TrDefWitnessSpec.leastAdmissibleWitnessConstant

/-- The least integer constant for an individual weak witness, with infinity
when there is no admissible integer. -/
noncomputable def leastWeakWitnessConstant : TrDefWitnessSpec.leastWeakWitnessConstant_type :=
  TrDefWitnessSpec.leastWeakWitnessConstant

/-- The least integer constant for an individual strong witness in the
prescribed units, with infinity when there is no admissible integer. -/
noncomputable def leastStrongWitnessConstant : TrDefWitnessSpec.leastStrongWitnessConstant_type :=
  TrDefWitnessSpec.leastStrongWitnessConstant

end YeChenII
