import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_1
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.FreudenthalSpec
open Spaces SpaceBridge

/-- Compactly generated interval loops, using the interval presentation
of the based circle from SpaceBridge.suspensionComparison. -/
def omegaSpace (Y : BasedSpace.{u}) : BasedSpace.{u} :=
  @based (loops Y) (TopologicalSpace.compactlyGenerated.{u} (loops Y)) (loops Y).point

def forget (Y : BasedSpace.{u}) : omegaSpace Y → loops Y := id

def statement : Prop :=
  ∀ (X : BasedSpace.{u}), IsCGWH X → Nonempty (basedCells X) →
    ∀ c : ℕ, connected c X.space →
    (∀ n : ℕ, ∃ s : pi (n+1) X →* pi (n+2) (suspension X),
      (∀ a : CubicalLoop (n+1) X, s (rawClass a) = rawClass (suspendLoop a)) ∧
      (n+1 ≤ 2*c → Function.Bijective s) ∧
      (n+1 = 2*c+1 → Function.Surjective s)) ∧
    ∃ η : Maps X (omegaSpace (suspension X)),
      (∀ x (t : I), asPath (forget _ (η x)) t = suspMk X t x) ∧
      PathConnectedSpace (omegaSpace (suspension X)) ∧
      connectedMap (2*c+1) η

end IndexGeometry.TOP05.FreudenthalSpec
