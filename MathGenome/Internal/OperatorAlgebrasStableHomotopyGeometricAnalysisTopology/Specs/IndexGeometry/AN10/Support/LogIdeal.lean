import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealDefs
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.PNat.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace IndexGeometry.AN10.LogIdeal.Spec
open Filter Topology
open scoped ENNReal
universe u

def muType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], (H →L[ℂ] H) → ℕ+ → ℝ

/-- On compact operators, AN-09 starts the decreasing, zero-padded list at zero. -/
abbrev mu : muType.{u} :=
  fun {_} _ _ _ T j => FourVolumeAnalysis.AN09.singularSeq T (j.val - 1)

def partialSumType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], (H →L[ℂ] H) → ℕ → ℝ
abbrev partialSum : partialSumType.{u} :=
  fun {_} _ _ _ T N => ∑ i ∈ Finset.range N, mu T ⟨i + 1, Nat.succ_pos i⟩

def normalizedSumType := muType.{u}
abbrev normalizedSum : normalizedSumType.{u} :=
  fun {_} _ _ _ T N => partialSum T N.val / Real.log (1 + (N.val : ℝ))

def MemLogIdealType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], (H →L[ℂ] H) → Prop
abbrev MemLogIdeal : MemLogIdealType.{u} :=
  fun {_} _ _ _ T => IsCompactOperator T ∧ BddAbove (Set.range (normalizedSum T))

def logNormType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H], (H →L[ℂ] H) → ℝ
/-- Real supremum, intended for members of the ideal. -/
abbrev logNorm : logNormType.{u} :=
  fun {_} _ _ _ T => ⨆ N, normalizedSum T N

abbrev BoundedSequenceType := Type
abbrev BoundedSequence : BoundedSequenceType := lp (fun _ : ℕ+ => ℂ) ∞

def doubleType := BoundedSequence → BoundedSequence
abbrev double : doubleType := fun a =>
  ⟨fun n => a (2 * n), memℓp_infty ((memℓp_infty_iff.mp a.property).mono (by
    rintro _ ⟨n, rfl⟩
    exact ⟨2 * n, rfl⟩))⟩

def IsGeneralizedLimitType := (BoundedSequence →ₗ[ℂ] ℂ) → Prop
/-- Positivity uses the nonnegative real ray in ℂ. -/
abbrev IsGeneralizedLimit : IsGeneralizedLimitType := fun ω =>
  (∀ a : BoundedSequence, (∀ n, (a n).im = 0 ∧ 0 ≤ (a n).re) →
    (ω a).im = 0 ∧ 0 ≤ (ω a).re) ∧
  (∀ (a : BoundedSequence) (z : ℂ), Tendsto (fun n => a n) atTop (𝓝 z) → ω a = z) ∧
  ∀ a : BoundedSequence, ω (double a) = ω a

end IndexGeometry.AN10.LogIdeal.Spec
