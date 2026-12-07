import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineAcyclicity
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.VanishingIdealAffineNeighborhoods

open AlgebraicGeometry CategoryTheory.Limits
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.VanishingIdealAffineNeighborhoods

universe u

namespace Specs.SchemeFoundations.SerreAffineness

/-- Serre's criterion for an arbitrary quasi-compact scheme. -/
def serreAffinenessType : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X],
    let Vanishes :=
      ∀ (F : X.Modules) [F.IsQuasicoherent] (q : ℕ), 0 < q →
        IsZero ((cohomologyValue (⊤ : X.Opens) q).obj F)
    (IsAffine X ↔ Vanishes) ∧ (Vanishes ↔ IdealCohomologyVanishes X)

end Specs.SchemeFoundations.SerreAffineness
