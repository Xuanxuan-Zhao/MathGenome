import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

/-! The singular realization counit on positive homotopy groups. -/

open CategoryTheory

universe u

namespace KTheoryFoundations.SingularCounitInjectivitySpec

open TopologyModelSpec

/-- Evaluation of the singular realization is injective on `π_(n+1)`
at every basepoint of the realization. -/
def singularRealization_piSucc_injective_at : Prop :=
  ∀ (Y : TopCat.{u}) (x : realization.obj (TopCat.toSSet.obj Y)) (n : ℕ),
    Function.Injective (piSuccMap n
      (⟨(sSetTopAdj.counit.app Y).hom, rfl⟩ : BasedMap x (sSetTopAdj.counit.app Y x)))

end KTheoryFoundations.SingularCounitInjectivitySpec
