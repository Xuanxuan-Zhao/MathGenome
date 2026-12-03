import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-! The range and deformation retraction of the actual realized horn inclusion. -/

open CategoryTheory
open scoped Simplicial Topology

universe u

namespace KTheoryFoundations.RealizedHornSpec

open TopologyModelSpec

/-- A point of the standard simplex lies in the horn exactly when a coordinate
other than the distinguished coordinate vanishes. -/
def realizedHornCoordinates : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)),
    Set.range (SimplexCategory.toTopHomeo ⦋n + 1⦌ ∘
      (realization.map (SSet.horn.{u} (n + 1) i).ι).hom) =
      {t | ∃ j : Fin (n + 2), j ≠ i ∧ t.weights j = 0}

/-- The actual realized horn inclusion admits a left inverse and a homotopy
from the identity to the resulting retraction onto its range, relative to that range. -/
def realizedHornDeformationRetraction : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)),
    let f := (realization.map (SSet.horn.{u} (n + 1) i).ι).hom
    ∃ r : C(realization.obj (Δ[n + 1] : SSet.{u}),
        realization.obj (SSet.horn.{u} (n + 1) i : SSet.{u})),
      r.comp f = ContinuousMap.id _ ∧
      (ContinuousMap.id _).HomotopicRel (f.comp r) (Set.range f)

end KTheoryFoundations.RealizedHornSpec
