import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.TraceIdeals.TraceClassDefinitions
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

noncomputable section
open scoped ENNReal
universe u v
namespace FourVolumeAnalysis.AN09
namespace Specs

def singularSeqType :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    (H →L[ℂ] K) → ℕ → ℝ

/-- For compact A, the sequence begins at the largest singular value. -/
def singularSeqValue : singularSeqType.{u,v} :=
  fun {_H} _ _ _ {_K} _ _ _ A n => ExpandedFA.CompactSpectral.SingularApproximation.Spec.SingularValueValue A (n + 1)

def MemSchattenType :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    ℝ → (H →L[ℂ] K) → Prop

/-- Finite Schatten class with real exponent. -/
def MemSchattenValue : MemSchattenType.{u,v} :=
  fun {_H} _ _ _ {_K} _ _ _ p A => 1 ≤ p ∧ IsCompactOperator A ∧
    Summable (fun n => singularSeqValue A n ^ p)

def schattenNormType :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    ℝ → (H →L[ℂ] K) → ℝ

/-- Real norm for members of the finite Schatten class. -/
def schattenNormValue : schattenNormType.{u,v} :=
  fun {_H} _ _ _ {_K} _ _ _ p A => (∑' n, singularSeqValue A n ^ p) ^ (1 / p)

def singularPowerSumType :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    ℝ → (H →L[ℂ] K) → ℝ≥0∞

/-- Extended power sum for compact A and positive p, including p below one. -/
def singularPowerSumValue : singularPowerSumType.{u,v} :=
  fun {_H} _ _ _ {_K} _ _ _ p A => ∑' n, ENNReal.ofReal (singularSeqValue A n ^ p)

def schattenENormType :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    ℝ → (H →L[ℂ] K) → ℝ≥0∞

/-- Extended norm for compact A and real p ≥ 1. -/
def schattenENormValue : schattenENormType.{u,v} :=
  fun {_H} _ _ _ {_K} _ _ _ p A => singularPowerSumValue p A ^ (1 / p)

def MemSchattenInftyType :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    (H →L[ℂ] K) → Prop

/-- Every bounded operator belongs to the infinite endpoint. -/
def MemSchattenInftyValue : MemSchattenInftyType.{u,v} :=
  fun {H} _ _ _ {K} _ _ _ A => A ∈ (Set.univ : Set (H →L[ℂ] K))

def schattenInftyNormType :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    (H →L[ℂ] K) → ℝ

/-- Operator norm, also used on the compact subspace. -/
def schattenInftyNormValue : schattenInftyNormType.{u,v} :=
  fun {_H} _ _ _ {_K} _ _ _ A => ‖A‖

def MemCompactInftyType :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    (H →L[ℂ] K) → Prop

/-- Compact subspace at the infinite endpoint. -/
def MemCompactInftyValue : MemCompactInftyType.{u,v} :=
  fun {_H} _ _ _ {_K} _ _ _ A => IsCompactOperator A

def idealTraceType :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (H →L[ℂ] H) → ℂ

/-- Trace on S₁ using the chosen Hilbert basis and inner ℂ e (A e). -/
def idealTraceValue : idealTraceType.{u} :=
  fun {_H} _ _ _ A => ExpandedFA.TraceIdeals.TraceClassDefinitions.Spec.TraceValue A

end Specs
end FourVolumeAnalysis.AN09
