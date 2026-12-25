import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BO

namespace JointGeometry.BO.OrderedFlagGeometry.Specs

open JointGeometry.BO.Specs
open JointGeometry.UniversalBundle (BO)
open JointGeometry.UniversalClassifying (OrderedFlags)
open JointGeometry.CohomologyRing.Specs (F₂)
open JointGeometry.Flags.Specs (whitneyValue)
open P202Specs.CupProduct (hPullback)

def orderedSplittingType : Prop :=
  ∀ {m : ℕ} (B : UniversalModel m) (L : UniversalModel 0)
    (p : C(OrderedFlags (m + 1), BO (m + 1))), IsFlagProjection p →
    HasOrderedSplitting B L p
      (fun i => hPullback F₂ (TopCat.ofHom (lineCoordinate (m + 1) i)) 1
        (whitneyValue L.bundle 1))

end JointGeometry.BO.OrderedFlagGeometry.Specs
