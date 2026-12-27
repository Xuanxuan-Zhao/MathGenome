import MathGenome.Internal.RealAnalysis.Specs.D11.Ch09.PushforwardComposition

universe u v w
namespace Specs.JointAnalysis.AN03.C04_09

def pushforward_apply : Prop :=
  Specs.D11.Ch09.Pushforward.pushforward_apply.{u,v}

def functoriality : Prop :=
  Specs.D11.Ch09.PushforwardComposition.functoriality.{u,v,w}

def transport_nonnegative : Prop :=
  Specs.D11.Ch09.TransportNonnegative.transport_nonnegative.{u,v}

def transport_integrable_iff : Prop :=
  Specs.D11.Ch09.TransportIntegrable.transport_integrable_iff.{u,v}

def transport_integral : Prop :=
  Specs.D11.Ch09.TransportIntegrable.transport_integral.{u,v}

end Specs.JointAnalysis.AN03.C04_09
