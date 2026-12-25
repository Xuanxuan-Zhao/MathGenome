import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeExcision

/-! CW pair models and connectivity for the actual reduced suspension maps. -/

open Set
open JointGeometry.Spectra.Specs JointGeometry.SpaceCofibers.Specs
open JointGeometry.RelativeExcision.Specs

universe u

namespace JointGeometry.RelativeExcision.SuspensionPairs.Specs

def suspendedPairModel : Prop :=
  ∀ {X : BasedCW.{u}} (A : BasedPair X) (k : ℕ),
    ∃ (Y : BasedCW.{u}) (B : BasedPair Y)
      (eX : Y.toBasedSpace ≃ₜ iteratedSuspension X.toBasedSpace k)
      (eA : subspace B ≃ₜ iteratedSuspension (subspace A) k)
      (eQ : quotient B ≃ₜ iteratedSuspension (quotient A) k),
      eX Y.point = (iteratedSuspension X.toBasedSpace k).point ∧
      eA (subspace B).point = (iteratedSuspension (subspace A) k).point ∧
      eQ (quotient B).point = (iteratedSuspension (quotient A) k).point ∧
      (∀ a, eX (inclusion B a) = iteratedSuspMap (inclusion A) k (eA a)) ∧
      (∀ y, eQ (quotientMap B y) = iteratedSuspMap (quotientMap A) k (eX y))

def suspendedPairConnectivity : Prop :=
  ∀ {X : BasedCW.{u}} (A : BasedPair X) (r s k : ℕ),
    2 ≤ r → 2 ≤ s → PairConnectedThrough (inclusion A) r →
    ConnectedThrough (subspace A) (s - 1) →
    PairConnectedThrough (iteratedSuspMap (inclusion A) k) (r + k) ∧
    ConnectedThrough (iteratedSuspension (subspace A) k) (s - 1 + k)

def highSuspensionConnectivity : Prop :=
  ∀ {X : BasedCW.{u}} (A : BasedPair X) (k : ℕ), 3 ≤ k →
    PairConnectedThrough (iteratedSuspMap (inclusion A) k) (k - 1) ∧
    ConnectedThrough (iteratedSuspension (subspace A) k) (k - 1)

end JointGeometry.RelativeExcision.SuspensionPairs.Specs
