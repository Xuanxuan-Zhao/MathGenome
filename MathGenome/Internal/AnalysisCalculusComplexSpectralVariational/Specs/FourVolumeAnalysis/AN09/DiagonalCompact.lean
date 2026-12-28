import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D04_01
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace FourVolumeAnalysis.AN09.Specs
open Filter
-- Coordinate i represents positive index i+1, as for singularSeqValue.
local notation "H" => lp (fun _ : ℕ => ℂ) 2

def diagonal_exists : Prop :=
  ∀ a : ℕ → ℂ, (∃ C : ℝ, ∀ i, ‖a i‖ ≤ C) →
    ∃ D : H →L[ℂ] H, ∀ (x : H) (i : ℕ), D x i = a i * x i

def diagonal_compact : Prop :=
  ∀ (a : ℕ → ℂ) (D : H →L[ℂ] H), (∀ (x : H) (i : ℕ), D x i = a i * x i) →
    Tendsto a atTop (nhds 0) → IsCompactOperator D

def diagonal_singularSeq : Prop :=
  ∀ (a : ℕ → ℝ) (D : H →L[ℂ] H), (∀ (x : H) (i : ℕ), D x i = (a i : ℂ) * x i) →
    (∀ i, 0 ≤ a i) → Antitone a → Tendsto a atTop (nhds 0) → singularSeqValue D = a

end FourVolumeAnalysis.AN09.Specs
