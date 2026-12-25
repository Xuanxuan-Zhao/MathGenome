import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BO

namespace JointGeometry.BO.Stabilization.Specs

open JointGeometry.BO.Specs (UniversalModel IsStabilization)
open JointGeometry.UniversalBundle (BO)
open JointGeometry.Flags.Specs (whitneyValue)
open JointGeometry.CohomologyRing.Specs (F₂)
open P202Specs.CupProduct (hPullback)

/-- Adjoining a fixed trivial line preserves all the existing universal
Stiefel–Whitney classes and kills the new top class. -/
def stabilizationClassesType : Prop :=
  ∀ (m : ℕ) (B : UniversalModel m) (D : UniversalModel (m + 1)),
    ∃ s : C(BO (m + 1), BO (m + 2)), IsStabilization s ∧
      (∀ i ≤ m + 1, hPullback F₂ (TopCat.ofHom s) i (whitneyValue D.bundle i) =
        whitneyValue B.bundle i) ∧
      hPullback F₂ (TopCat.ofHom s) (m + 2) (whitneyValue D.bundle (m + 2)) = 0

end JointGeometry.BO.Stabilization.Specs
