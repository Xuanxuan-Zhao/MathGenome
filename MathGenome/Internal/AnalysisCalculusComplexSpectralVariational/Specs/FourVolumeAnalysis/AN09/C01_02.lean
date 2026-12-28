import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Resolvent

namespace Specs.FourVolumeAnalysis.AN09
open Filter Function Set
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def spectralSetType : Type _ :=
  ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y], (Y →L[ℂ] Y) → Set ℂ

def approximatePointSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {z | ∃ x : ℕ → X, (∀ n, ‖x n‖ = 1) ∧
    Tendsto (fun n => T (x n) - z • x n) atTop (𝓝 0)}

def pointSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {z | ¬ Injective (fun x => T x - z • x)}

def residualSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {z | Injective (fun x => T x - z • x) ∧ ¬ DenseRange (fun x => T x - z • x)}

def continuousSpectrum (T : X →L[ℂ] X) : Set ℂ :=
  {z | Injective (fun x => T x - z • x) ∧ DenseRange (fun x => T x - z • x) ∧
    ¬ Surjective (fun x => T x - z • x)}

def boundaryApproximation : Prop :=
  ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [Nontrivial Y] (T : Y →L[ℂ] Y), frontier (spectrum ℂ T) ⊆ approximatePointSpectrum T

def approximateIffNoLowerBound : Prop :=
  ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [Nontrivial Y] (T : Y →L[ℂ] Y) (z : ℂ), z ∈ approximatePointSpectrum T ↔
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖T x - z • x‖

def closedRangeOfLowerBound : Prop :=
  ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [Nontrivial Y] (T : Y →L[ℂ] Y) (z : ℂ),
    (∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖T x - z • x‖) →
      IsClosed (range (fun x => T x - z • x))

def spectrumPartition : Prop :=
  ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [Nontrivial Y] (T : Y →L[ℂ] Y),
    spectrum ℂ T = pointSpectrum T ∪ residualSpectrum T ∪ continuousSpectrum T ∧
    Disjoint (pointSpectrum T) (residualSpectrum T) ∧
    Disjoint (pointSpectrum T) (continuousSpectrum T) ∧
    Disjoint (residualSpectrum T) (continuousSpectrum T)

end Specs.FourVolumeAnalysis.AN09
