import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealDefs
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C03_05

namespace FourVolumeAnalysis.AN09.Specs
open ContinuousLinearMap Module.End Filter

def singularSeq_properties : Prop :=
  ∀ {H : Type*} {K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K), IsCompactOperator A →
    (∀ n, 0 ≤ singularSeqValue A n) ∧ Antitone (singularSeqValue A) ∧
    Tendsto (singularSeqValue A) atTop (nhds 0) ∧
    (∀ n, singularSeqValue A n = 0 ↔ A.toLinearMap.rank < ((n + 1 : ℕ) : Cardinal)) ∧
    (∀ n, 0 < singularSeqValue A n ↔ ((n + 1 : ℕ) : Cardinal) ≤ A.toLinearMap.rank)

def sqrtGram_eigenspace : Prop :=
  ∀ {H : Type*} {K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K) (s : ℝ), 0 < s →
    eigenspace (CFC.sqrt ((adjoint A).comp A)).toLinearMap (s : ℂ) =
      eigenspace ((adjoint A).comp A).toLinearMap ((s ^ 2 : ℝ) : ℂ)

def singularSeq_multiplicity : Prop :=
  ∀ {H : Type*} {K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K), IsCompactOperator A → ∀ s : ℝ, 0 < s →
    let B := (CFC.sqrt ((adjoint A).comp A)).toLinearMap
    FiniteDimensional ℂ (eigenspace B (s : ℂ)) ∧
    (HasEigenvalue B (s : ℂ) ↔ ∃ n, singularSeqValue A n = s) ∧
    {n | singularSeqValue A n = s}.Finite ∧
    {n | singularSeqValue A n = s}.ncard = Module.finrank ℂ (eigenspace B (s : ℂ))

def singularPairs : Prop :=
  ∀ {H : Type*} {K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K), IsCompactOperator A →
    ∃ (u : {n // 0 < singularSeqValue A n} → H) (v : {n // 0 < singularSeqValue A n} → K),
      Orthonormal ℂ u ∧ Orthonormal ℂ v ∧
      (∀ j, A (u j) = (singularSeqValue A j : ℂ) • v j) ∧
      (∀ j, adjoint A (v j) = (singularSeqValue A j : ℂ) • u j) ∧
      ∀ x, HasSum (fun j : {n // 0 < singularSeqValue A n} => ((singularSeqValue A j : ℂ) * inner ℂ (u j) x) • v j) (A x)

end FourVolumeAnalysis.AN09.Specs
