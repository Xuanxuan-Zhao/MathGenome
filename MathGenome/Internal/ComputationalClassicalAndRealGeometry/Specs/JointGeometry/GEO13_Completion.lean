import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RealAffine
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.RegularLocalRing.Defs

namespace Specs.JointGeometry.Completion

open IsLocalRing
open Specs.JointGeometry.RealAffine

universe u

abbrev completedLocalRingAtType :=
  ∀ {A : Type u} [CommRing A] [Algebra ℝ A], realPoints A → Type u

/-- The maximal-ideal completion of the local ring at the specified real point. -/
abbrev completedLocalRingAt : completedLocalRingAtType.{u} :=
  fun p => AdicCompletion (maximalIdeal (localRingAt p)) (localRingAt p)

noncomputable def completionAtRealPointType : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℝ A] [Algebra.FiniteType ℝ A]
    [IsDomain A] [IsIntegrallyClosed A] (p : realPoints A),
    let L := localRingAt p
    let C := completedLocalRingAt p
    letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℝ A
    IsLocalRing C ∧ IsNoetherianRing C ∧ IsDomain C ∧ IsIntegrallyClosed C ∧
      ringKrullDim C = ringKrullDim L ∧
      Module.finrank (ResidueField C) (CotangentSpace C) =
        Module.finrank (ResidueField L) (CotangentSpace L) ∧
      (IsRegularLocalRing C → IsRegularLocalRing L)

end Specs.JointGeometry.Completion
