import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CompactMap

namespace Specs.FourVolumeAnalysis.AN17

universe u

def compactHomotopy_gap_pos : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] {U : Set X}
    {T : Set.Icc (0 : ℝ) 1 × ↥(closure U) → X}
    {A : Set (Set.Icc (0 : ℝ) 1 × ↥(closure U))},
    CompactHomotopy U T → IsClosed A → (∀ p ∈ A, p.2.val ≠ T p) →
    0 < ⨅ p : A, ‖p.val.2.val - T p.val‖ₑ

def compactMap_gap_pos : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] {U : Set X}
    {T : ↥(closure U) → X} {A : Set ↥(closure U)},
    CompactMap T → IsClosed A → (∀ x ∈ A, x.val ≠ T x) →
    0 < ⨅ x : A, ‖x.val.val - T x.val‖ₑ

end Specs.FourVolumeAnalysis.AN17
