import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_04

namespace FourVolumeAnalysis.AN17
open Set
local notation "Line" => EuclideanSpace ℝ (Fin 1)

/-- Example 9.9, with vectors on the Euclidean line identified by coordinate zero. -/
def falseCandidatesStatement : Prop :=
  let f : Line → ℝ := fun x => -|x 0|
  let F : Line → EReal := fun x => (f x : EReal)
  regularSubdiff univ isOpen_univ F 0 = ∅ ∧
  limitingSubdiff univ isOpen_univ F 0 = {p | p 0 ∈ ({-1, 1} : Set ℝ)} ∧
  (∃ hf : LocallyLipschitzOn univ f,
    let C := clarkeSubdiff univ isOpen_univ f hf 0 (mem_univ _)
    C = {p | p 0 ∈ Icc (-1 : ℝ) 1} ∧ 0 ∈ C) ∧
  ∀ x : Line, x ≠ 0 → f x < f 0

end FourVolumeAnalysis.AN17
