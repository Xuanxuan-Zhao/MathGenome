import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C04_09
import MathGenome.Internal.RealAnalysis.D11.Ch09.PushforwardComposition

universe u v w
namespace JointAnalysis.AN03.C04_09

theorem pushforward_apply : Specs.JointAnalysis.AN03.C04_09.pushforward_apply.{u,v} :=
  @D11.Ch09.Pushforward.pushforward_apply.{u,v}

theorem functoriality : Specs.JointAnalysis.AN03.C04_09.functoriality.{u,v,w} :=
  @D11.Ch09.PushforwardComposition.functoriality.{u,v,w}

theorem transport_nonnegative : Specs.JointAnalysis.AN03.C04_09.transport_nonnegative.{u,v} :=
  @D11.Ch09.TransportNonnegative.transport_nonnegative.{u,v}

theorem transport_integrable_iff : Specs.JointAnalysis.AN03.C04_09.transport_integrable_iff.{u,v} :=
  @D11.Ch09.TransportIntegrable.transport_integrable_iff.{u,v}

theorem transport_integral : Specs.JointAnalysis.AN03.C04_09.transport_integral.{u,v} :=
  @D11.Ch09.TransportIntegrable.transport_integral.{u,v}

end JointAnalysis.AN03.C04_09
