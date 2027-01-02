import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompactProduct

namespace IndexGeometry.GEO12.CompactProduct
open LinearMap LiftBundleGeometry Psi

def Spec.productTwistIndex : Prop :=
  ∀ (d : BundleData) (a : AdjointData d.A d.α)
    (ρ : Representation ℂ d.K.G (ker d.B)), KernelAction (B := d.B) d.L ρ →
    ∀ i : ℤ, Counts (U := ↥(ker d.B)) d.P d.A ρ a.op i →
      TwistIndex (U := ↥(ker d.B)) d.P d.A d.α ρ i

end IndexGeometry.GEO12.CompactProduct
