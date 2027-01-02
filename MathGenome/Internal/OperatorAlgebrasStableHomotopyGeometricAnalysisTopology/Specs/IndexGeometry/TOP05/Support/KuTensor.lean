import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ConnectiveK
noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open CategoryTheory.Limits
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.KuTensorSpec
open OrthogonalSpec ConfigurationSpec ConvolutionSpec AssemblySpec
open StableGrass BundleKSpec

open ConnectiveSpec
variable (a : Action) (v : IsSpectrum (diagram a))
def Unbased (m : Mult a v) (R : Test) (t : Products.Binary.{0}) : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y], FinCW X → FinCW Y →
    ∀ p q, BundleGroup.Pulls (ContinuousMap.fst : C(X × Y,X)) p →
      BundleGroup.Pulls (ContinuousMap.snd : C(X × Y,Y)) q →
    ∀ b c g k, R X b g → R Y c k →
      (∃ l, R (X × Y) (t _ (p b) (q c)) l ∧ Pairs a v m g k l ∅)

def unbasedType : Prop :=
  ∀ (a : Action) (v : IsSpectrum (diagram a)) (m : Mult a v),
    Models a → (∀ i j x y, atLabel (m.pair i j x y) = productAt x y) →
    ∀ R t, Comparison R → Products.TensorRing t → Unbased a v m R t

end IndexGeometry.TOP05.KuTensorSpec
