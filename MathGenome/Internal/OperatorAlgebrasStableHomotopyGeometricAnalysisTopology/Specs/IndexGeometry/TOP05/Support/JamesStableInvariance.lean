import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Triangles
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_Suspension

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open JointGeometry.CellularSpectrum.Suspension
namespace IndexGeometry.TOP05.JamesStableInvarianceSpec
open TriangleSpec

def result : Prop :=
  ∀ (X Y : BasedSpace.{0}) (hx : IsCGWH X) (hy : IsCGWH Y)
    [T2Space X] [T2Space Y], BasepointNDR X → BasepointNDR Y →
    ∀ f : BasedMap X Y, KTheoryFoundations.TopologyModelSpec.IsWeakEquivalence f.hom →
      IsIso (L.map (freeMap (X := ⟨X,hx⟩) (Y := ⟨Y,hy⟩) f))

end IndexGeometry.TOP05.JamesStableInvarianceSpec
