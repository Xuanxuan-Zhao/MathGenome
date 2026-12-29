import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Frames

universe u
namespace FourVolumes.AN05.Expected

/-- Polyhedral reduction (AN-05, Lemma 9.6). Compactness of the new
closure is included in IsFrame. -/
def polyhedralReduction : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexSpace X) {n : ℕ}, 1 ≤ n → DimensionLE A n →
    ∀ {K P : Set X}, IsCompact K → K ⊆ P → IsFramed A P →
    ∃ (Q : Set X) (s : Fin n → Scalars A.ring ⊤),
      K ⊆ Q ∧ closure Q ⊆ P ∧ IsFrame A Q s

end FourVolumes.AN05.Expected
