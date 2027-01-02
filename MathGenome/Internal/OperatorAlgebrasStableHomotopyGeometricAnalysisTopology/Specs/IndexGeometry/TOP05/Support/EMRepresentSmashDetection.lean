import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMRepresentLetters
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ProductsSmashComparison

open JointGeometry.Spectra.Specs P202Specs.RelativeSingularChains
namespace IndexGeometry.TOP05.EMSmashDetectionSpec
open EMRepresentSpec OrdinarySpec SmashSpec Spaces SpaceBridge
universe u v

def detect : Prop :=
  ∀ (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (p q : ℕ) (x y : H (smashProduct (K A p) (K B q)) C (p+q)),
    (∀ (a : A) (b : B) (f : BasedMap (LinearizeSpec.S p) (K A p))
      (g : BasedMap (LinearizeSpec.S q) (K B q)),
      EMLettersSpec.IsLetter a f → EMLettersSpec.IsLetter b g →
      ∀ s : BasedMap (smashProduct (LinearizeSpec.S p) (LinearizeSpec.S q))
        (smashProduct (K A p) (K B q)),
        (∀ z w, s (smashPoint _ _ z w) = smashPoint _ _ (f z) (g w)) →
        pullH s C (p+q) x = pullH s C (p+q) y) → x = y

def comparison : Prop :=
  ∀ (X Y : BasedSpace.{u}), Nonempty (Spaces.basedCells X) →
    Nonempty (Spaces.basedCells Y) →
    IsOpen (thick X).subspace ∧ IsOpen (thick Y).subspace ∧
    ∀ (k : Type v) [AddCommGroup k],
      isoOnGroups (relativeMap sing (down X)) k ∧
      isoOnGroups (relativeMap sing (down Y)) k ∧
      isoOnGroups (relativeMap sing (downProd X Y)) k ∧
      isoOnGroups (relativeMap sing (forgetK X Y)) k ∧
      isoOnGroups (relativeMap sing (collapse X Y)) k
end IndexGeometry.TOP05.EMSmashDetectionSpec
