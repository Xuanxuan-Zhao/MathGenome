import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.NondegenerateFaces
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

open CategoryTheory Opposite

universe u

namespace KTheoryFoundations.FaceSubdivisionSpec

open KTheoryFoundations.Topology TopologyModelSpec

/-- Every injective face of a nondegenerate simplex is nondegenerate. -/
def HasNondegenerateFaces (X : SSet.{u}) : Prop :=
  ∀ {m n : SimplexCategory} (f : m ⟶ n) [Mono f] (x : X.obj (op n)),
    x ∈ X.nonDegenerate n.len → X.map f.op x ∈ X.nonDegenerate m.len

/-- The barycentric subdivision by flags of face incidences, with its simplicial
comparison to the original realization. -/
def subdivision : Prop :=
  ∀ (X : SSet.{u}), HasNondegenerateFaces X →
    ∃ (l : nerve (NondegenerateFace X) ⟶ X)
      (e : realization.obj (nerve (NondegenerateFace X)) ≃ₜ realization.obj X),
      (⟨e, e.continuous⟩ : C(realization.obj (nerve (NondegenerateFace X)), realization.obj X)).Homotopic
        (realization.map l).hom

end KTheoryFoundations.FaceSubdivisionSpec
