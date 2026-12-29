import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACCurves

open Set FourVolumes.EQ02

namespace Specs.FourVolumes.EQ02

def inwardFieldType : Prop :=
  let f : ℝ → ℝ := fun z => if z ≤ 0 then 1 else -1
  let g : ℝ → ℝ := fun z => if z = 0 then 0 else f z
  Antitone f ∧ Antitone g ∧
    ∀ (I : Set ℝ) (s : ℝ), s ∈ I → (∃ b ∈ I, s < b) → OrdConnected I →
      (¬ ∃ x, ACIVP univ (fun _ => f) I x s 0) ∧
      (¬ ∃ x, ClassicalIVP univ (fun _ => f) I x s 0) ∧
      ACIVP univ (fun _ => g) I (fun _ => 0) s 0 ∧
      ClassicalIVP univ (fun _ => g) I (fun _ => 0) s 0 ∧
      ∀ x, ACIVP univ (fun _ => g) I x s 0 → ∀ t ∈ I, s ≤ t → x t = 0

end Specs.FourVolumes.EQ02
