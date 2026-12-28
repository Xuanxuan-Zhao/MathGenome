import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C01_02
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fredholm.ApproximateSpectrumBoundary
import Mathlib.Analysis.Normed.Operator.Banach

namespace FourVolumeAnalysis.AN09
open Function Set
open ExpandedFA.Fredholm.ApproximateSpectrumBoundary

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def approximatePointSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  Specs.FourVolumeAnalysis.AN09.approximatePointSpectrum T

def pointSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  Specs.FourVolumeAnalysis.AN09.pointSpectrum T

def residualSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  Specs.FourVolumeAnalysis.AN09.residualSpectrum T

def continuousSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  Specs.FourVolumeAnalysis.AN09.continuousSpectrum T



theorem boundaryApproximation [CompleteSpace X] [Nontrivial X] (T : X →L[ℂ] X) :
    frontier (spectrum ℂ T) ⊆ approximatePointSpectrum T := by
  intro z hz
  exact (unit_sequence_rclike T z).mp (boundary_inclusion_rclike T hz)

theorem approximateIffNoLowerBound [CompleteSpace X] [Nontrivial X] (T : X →L[ℂ] X) (z : ℂ) :
    z ∈ approximatePointSpectrum T ↔
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖T x - z • x‖ := by
  unfold approximatePointSpectrum Specs.FourVolumeAnalysis.AN09.approximatePointSpectrum
  rw [mem_ofPred_eq, ← unit_sequence_rclike T z]
  apply not_iff_not.mp
  rw [not_not, not_approximate_iff_bound]
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨C⁻¹, inv_pos.mpr hC, fun x => (inv_mul_le_iff₀ hC).mpr (h x)⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c⁻¹, inv_pos.mpr hc, fun x => (le_inv_mul_iff₀ hc).mpr (h x)⟩

theorem closedRangeOfLowerBound [CompleteSpace X] [Nontrivial X] (T : X →L[ℂ] X) (z : ℂ)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖T x - z • x‖) :
    IsClosed (range (fun x => T x - z • x)) := by
  have hn := fun ha => (approximateIffNoLowerBound T z).mp ha h
  exact ((closed_range_complement_rclike T z).mp
    (fun ha => hn ((unit_sequence_rclike T z).mp ha))).2

theorem spectrumPartition [CompleteSpace X] [Nontrivial X] (T : X →L[ℂ] X) :
    spectrum ℂ T = pointSpectrum T ∪ residualSpectrum T ∪ continuousSpectrum T ∧
    Disjoint (pointSpectrum T) (residualSpectrum T) ∧
    Disjoint (pointSpectrum T) (continuousSpectrum T) ∧
    Disjoint (residualSpectrum T) (continuousSpectrum T) := by
  refine ⟨?_, disjoint_left.mpr (fun _ hp hr => hp hr.1),
    disjoint_left.mpr (fun _ hp hc => hp hc.1),
    disjoint_left.mpr (fun _ hr hc => hr.2 hc.2.1)⟩
  ext z
  let A := algebraMap ℂ (X →L[ℂ] X) z
  have swap : IsUnit (A - T) ↔ IsUnit (T - A) :=
    ⟨fun h => neg_sub A T ▸ h.neg, fun h => neg_sub T A ▸ h.neg⟩
  change (¬ IsUnit (A - T)) ↔ _
  rw [swap, ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · intro h
    by_cases hi : Injective (T - A)
    · by_cases hd : DenseRange (T - A)
      · exact Or.inr ⟨hi, hd, fun hs => h ⟨hi, hs⟩⟩
      · exact Or.inl (Or.inr ⟨hi, hd⟩)
    · exact Or.inl (Or.inl hi)
  · rintro ((hp | hr) | hc) hb
    · exact hp hb.1
    · exact hr.2 hb.2.denseRange
    · exact hc.2.2 hb.2

end FourVolumeAnalysis.AN09
