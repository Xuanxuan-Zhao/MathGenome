import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Inclusions

open Set
open scoped Topology

noncomputable section
namespace FourVolumes.EQ02

variable {E : Type*} [NormedAddCommGroup E]

def InclusionClosedGraphOn (K : Set E) (F : E → Set E) : Prop :=
  IsClosed {p : K × E | p.2 ∈ F p.1}

def InclusionLocallyBoundedOn (K : Set E) (F : E → Set E) : Prop :=
  ∀ x ∈ K, ∃ R : ℝ, ∀ᶠ y in 𝓝[K] x, ∀ v ∈ F y, ‖v‖ ≤ R

namespace D03_08Spec

def closingGraph : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} {F : V → Set V}, CompactValuesOn K F →
    (InclusionUSCOn K F ↔ InclusionClosedGraphOn K F ∧ InclusionLocallyBoundedOn K F)

/-- Real inversion is defined to be zero at zero. -/
def reciprocalExample : Prop :=
  let F : ℝ → Set ℝ := fun x => {1 / x}
  CompactValuesOn univ F ∧ InclusionClosedGraphOn univ F ∧
    ¬ InclusionLocallyBoundedOn univ F ∧ ¬ InclusionUSCOn univ F

end D03_08Spec
end FourVolumes.EQ02
