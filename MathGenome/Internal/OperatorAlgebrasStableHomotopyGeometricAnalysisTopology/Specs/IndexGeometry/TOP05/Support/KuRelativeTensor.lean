import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.KuTensor
noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open CategoryTheory.Limits
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.KuRelativeTensorSpec
open OrthogonalSpec ConfigurationSpec ConvolutionSpec AssemblySpec
open StableGrass BundleKSpec

open ConnectiveSpec
def externalType : Prop :=
  ∀ (a : Action) (v : IsSpectrum (diagram a)) (m : Mult a v),
    Models a → (∀ i j x y, atLabel (m.pair i j x y) = productAt x y) →
    (∀ n, 0 < n → JointTopology.Homotopy.HPi.Spec.weakEquivalence
      (adjoint ((spectrum a v).obj.structureMap n)).hom) →
    ∀ R t, Comparison R → Products.TensorRing t → External a v m R t

end IndexGeometry.TOP05.KuRelativeTensorSpec
