import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CartanB

namespace FourVolumes.AN05.Expected

/-- At each point a finite row of global sections generates on a neighborhood.
Generation is expressed by local linear combinations of representatives. -/
def cartan : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X), IsStein A →
    ∀ F : Modules A.ring, coherent F →
      (∀ x : X, ∃ (n : ℕ) (s : Fin n → Sections F ⊤)
        (U : TopologicalSpace.Opens X) (h : U ≤ ⊤), x ∈ U ∧
        generates F (fun i => restrict F h (s i))) ∧ Godement.Acyclic (underlying F)

end FourVolumes.AN05.Expected
