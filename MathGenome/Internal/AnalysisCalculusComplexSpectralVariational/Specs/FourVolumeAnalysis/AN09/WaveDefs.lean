import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C05_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.HilbertAdjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure MeasureTheory Filter
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
open scoped Topology
namespace FourVolumeAnalysis.AN09.WaveSpec
open SymmetricSpec
universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem closed (A : Operator ℂ H H) (h : selfAdjoint A) : A.IsClosed := by
  rw [h.2]
  exact hilbertAdjoint_isClosed A h.1

abbrev realResolutionType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Operator ℂ H H), selfAdjoint A → ProjectionValuedMeasure ℝ H
def realResolutionValue : realResolutionType.{u} := fun {H} _ _ _ A h =>
  (selfadjoint_spectral H A h.1 (closed A h) h.2.symm).1.choose

abbrev acSpaceType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Operator ℂ H H), selfAdjoint A → Submodule ℂ H
def acSpaceValue : acSpaceType.{u} := fun A h =>
  ⨅ N : {N : Set ℝ // MeasurableSet N ∧ volume N = 0},
    (realResolutionValue A h N.val).ker

theorem acClosed (A : Operator ℂ H H) (h : selfAdjoint A) :
    IsClosed (acSpaceValue A h : Set H) := by
  unfold acSpaceValue
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun N => (realResolutionValue A h N.val).isClosed_ker

abbrev acProjectionType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Operator ℂ H H), selfAdjoint A → H →L[ℂ] H
def acProjectionValue : acProjectionType.{u} := fun A h =>
  letI := (acClosed A h).completeSpace_coe
  (acSpaceValue A h).starProjection

abbrev waveEvolutionType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Operator ℂ H H), selfAdjoint A → ℝ → H →L[ℂ] H
def waveEvolutionValue : waveEvolutionType.{u} := fun A h t =>
  (realResolutionValue A h).spectralIntegral (fun r => Complex.exp (Complex.I * t * r))

/-- True selects the outgoing (+) time direction, false the incoming (-) one. -/
abbrev waveTimeType := Bool → Filter ℝ
def waveTimeValue : waveTimeType := fun plus => if plus then atTop else atBot

abbrev HasWaveOperatorType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (plus : Bool) (A : Operator ℂ H H) (_ : selfAdjoint A)
    (A₀ : Operator ℂ K K), selfAdjoint A₀ → (K →L[ℂ] H) → (K →L[ℂ] H) → Prop
def HasWaveOperatorValue : HasWaveOperatorType.{u,v} := fun plus A h A₀ h₀ J W =>
  ∀ x, Tendsto (fun t => waveEvolutionValue A h t
    (J (waveEvolutionValue A₀ h₀ (-t) (acProjectionValue A₀ h₀ x))))
    (waveTimeValue plus) (𝓝 (W x))

abbrev WaveExistsType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (plus : Bool) (A : Operator ℂ H H) (_ : selfAdjoint A)
    (A₀ : Operator ℂ K K), selfAdjoint A₀ → (K →L[ℂ] H) → Prop
def WaveExistsValue : WaveExistsType.{u,v} := fun plus A h A₀ h₀ J =>
  ∃ W, HasWaveOperatorValue plus A h A₀ h₀ J W

abbrev HasOrdinaryWaveOperatorType := ∀ {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (plus : Bool) (A : Operator ℂ H H)
    (_ : selfAdjoint A) (A₀ : Operator ℂ H H), selfAdjoint A₀ → (H →L[ℂ] H) → Prop
def HasOrdinaryWaveOperatorValue : HasOrdinaryWaveOperatorType.{u} := fun plus A h A₀ h₀ =>
  HasWaveOperatorValue plus A h A₀ h₀ (ContinuousLinearMap.id ℂ _)

abbrev WaveCompleteType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A : Operator ℂ H H), selfAdjoint A → (K →L[ℂ] H) → Prop
def WaveCompleteValue : WaveCompleteType.{u,v} := fun A h W =>
  Set.range W = (acSpaceValue A h : Set _)

def resolutionLaw : Prop := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Operator ℂ H H) (h : selfAdjoint A),
    PVMSpec.pvmIntegralValue (realResolutionValue A h) Complex.ofReal = A

def acLaw : Prop := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Operator ℂ H H) (h : selfAdjoint A),
    IsClosed (acSpaceValue A h : Set H) ∧
    ∀ x, x ∈ acSpaceValue A h ↔ (realResolutionValue A h).diagonalMeasure x ≪ volume

end FourVolumeAnalysis.AN09.WaveSpec
