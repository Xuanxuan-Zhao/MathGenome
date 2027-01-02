import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomPushoutGluing

open JointGeometry.Spectra.Specs JointTopology.Homotopy
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomGluing

def pointRetraction (X : BasedSpace.{0}) : Prop :=
  ∃ H : C(X × I,X × I), (∀ x, H (x,0) = (x,0)) ∧
    (∀ t, H (X.point,t) = (X.point,t)) ∧ ∀ x, (H x).1 = X.point ∨ (H x).2 = 0

def smashStatement : Prop :=
  ∀ {A B C D : Spaces.Objects.{0}} (f : BasedMap A.val B.val) (g : BasedMap C.val D.val)
    (h : BasedMap (smash A.val C.val) (smash B.val D.val)),
    (∀ x y, h (SpaceBridge.smashPoint A.val C.val x y) =
      SpaceBridge.smashPoint B.val D.val (f x) (g y)) →
    pointRetraction A.val → pointRetraction B.val → pointRetraction C.val → pointRetraction D.val →
    HPi.Spec.weakEquivalence f.hom → HPi.Spec.weakEquivalence g.hom →
    HPi.Spec.weakEquivalence h.hom

end IndexGeometry.TOP05.ThomGluing
