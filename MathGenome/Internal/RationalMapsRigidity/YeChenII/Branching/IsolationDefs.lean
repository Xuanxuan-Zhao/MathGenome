import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolationDefs

namespace YeChenII

noncomputable section

@[inherit_doc IsolationSpec.IsolatedUpTo]
def IsolatedUpTo : IsolationSpec.IsolatedUpTo_type :=
  IsolationSpec.IsolatedUpTo

@[inherit_doc IsolationSpec.physicalPrefix]
def physicalPrefix : IsolationSpec.PhysicalPrefix_type :=
  IsolationSpec.physicalPrefix

@[inherit_doc IsolationSpec.chartPrefixDomain]
def chartPrefixDomain : IsolationSpec.ChartPrefixDomain_type :=
  IsolationSpec.chartPrefixDomain

@[inherit_doc IsolationSpec.chartPrefix]
def chartPrefix : IsolationSpec.ChartPrefix_type :=
  IsolationSpec.chartPrefix

@[inherit_doc IsolationSpec.ChartReturnOn]
def ChartReturnOn : IsolationSpec.ChartReturnOn_type :=
  IsolationSpec.ChartReturnOn

@[inherit_doc IsolationSpec.ChartIdentityLimit]
def ChartIdentityLimit : IsolationSpec.ChartIdentityLimit_type :=
  IsolationSpec.ChartIdentityLimit

@[inherit_doc IsolationSpec.FixedIsolatedReturn]
def FixedIsolatedReturn : IsolationSpec.FixedIsolatedReturn_type :=
  IsolationSpec.FixedIsolatedReturn

@[inherit_doc IsolationSpec.SeparatedCriticalFamily]
def SeparatedCriticalFamily : IsolationSpec.SeparatedCriticalFamily_type :=
  IsolationSpec.SeparatedCriticalFamily

@[inherit_doc IsolationSpec.JointIsolatedReturn]
def JointIsolatedReturn : IsolationSpec.JointIsolatedReturn_type :=
  IsolationSpec.JointIsolatedReturn

@[inherit_doc IsolationSpec.PrefixDiametersShrink]
def PrefixDiametersShrink : IsolationSpec.PrefixDiametersShrink_type :=
  IsolationSpec.PrefixDiametersShrink

@[inherit_doc IsolationSpec.NormalizedReturnOn]
def NormalizedReturnOn : IsolationSpec.NormalizedReturnOn_type :=
  IsolationSpec.NormalizedReturnOn

@[inherit_doc IsolationSpec.JointNormalizedReturn]
def JointNormalizedReturn : IsolationSpec.JointNormalizedReturn_type :=
  IsolationSpec.JointNormalizedReturn

@[inherit_doc IsolationSpec.FixedNormalizedReturn]
def FixedNormalizedReturn : IsolationSpec.FixedIsolatedReturn_type :=
  IsolationSpec.FixedNormalizedReturn

@[inherit_doc IsolationSpec.PrefixDerivativeLowerBound]
def PrefixDerivativeLowerBound : IsolationSpec.PrefixDerivativeLowerBound_type :=
  IsolationSpec.PrefixDerivativeLowerBound

@[inherit_doc IsolationSpec.FixedMinimizedReturn]
def FixedMinimizedReturn : IsolationSpec.FixedIsolatedReturn_type :=
  IsolationSpec.FixedMinimizedReturn

@[inherit_doc IsolationSpec.JointMinimizedReturn]
def JointMinimizedReturn : IsolationSpec.JointNormalizedReturn_type :=
  IsolationSpec.JointMinimizedReturn

end
end YeChenII
