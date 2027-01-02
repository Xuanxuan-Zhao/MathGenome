import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DeletedCharacter
import Mathlib.Analysis.CStarAlgebra.Classes

namespace Specs.IndexGeometry.AN10.Gn
open Banach
open scoped ZeroAtInfty
universe u

def unital : Prop :=
  ∀ (A : Type u) [CommCStarAlgebra A],
    letI := characterTopology A
    ∃ _ : CompactSpace (Character A),
      ∃ e : A ≃⋆ₐ[ℂ] C(Character A, ℂ),
        (∀ a χ, e a χ = transform A a χ) ∧ Isometry e

def nonunital : Prop :=
  ∀ (A : Type u) [NonUnitalCommCStarAlgebra A],
    letI := characterTopology A
    ∃ e : A ≃⋆ₐ[ℂ] C₀(Character A, ℂ),
      (∀ a χ, e a χ = transform A a χ) ∧ Isometry e

end Specs.IndexGeometry.AN10.Gn
