import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTACData

namespace A056.Transport.Curve

universe u

def IsACControl : Expected.controlType.{u} := @A056.Transport.IsACControl.{u}
def AC : Expected.acType.{u} := @A056.Transport.AC.{u}
def AC2 : Expected.acType.{u} := @A056.Transport.AC2.{u}
def LocallyAC : Expected.localType.{u} := @A056.Transport.LocallyAC.{u}
def HasMetricSpeed : Expected.hasSpeedType.{u} := @A056.Transport.HasMetricSpeed.{u}
noncomputable def metricSpeed : Expected.speedType.{u} := @A056.Transport.metricSpeed.{u}

end A056.Transport.Curve
