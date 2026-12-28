import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.SingularPairs

namespace FourVolumeAnalysis.AN09.Specs
open ContinuousLinearMap ExpandedFA.CompactSpectral

def singularSeq_best : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K), IsCompactOperator A → ∀ n : ℕ,
    singularSeqValue A n = SingularApproximation.Spec.ApproximationNumberValue A (n + 1)

def singularSeq_truncation : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K), IsCompactOperator A → ∀ n : ℕ,
    ∀ S : SingularExpansion.Spec.SingularSystem ℂ H K A,
    ∃ q : Finset S.Index, q.card ≤ n ∧ (q.card = n ∨ ∀ j, j ∈ q) ∧
      (∀ i ∈ q, ∀ j, j ∉ q → S.sigma j ≤ S.sigma i) ∧
      let F := SingularApproximation.Spec.TruncationValue A S q
      F.toLinearMap.rank < ((n + 1 : ℕ) : Cardinal) ∧
      ‖A - F‖ = singularSeqValue A n ∧
      (A.toLinearMap.rank < ((n + 1 : ℕ) : Cardinal) → F = A)

def singularSeq_zero : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K), IsCompactOperator A → singularSeqValue A 0 = ‖A‖

def singularSeq_lipschitz : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A D : H →L[ℂ] K), IsCompactOperator A → IsCompactOperator D → ∀ n,
    |singularSeqValue A n - singularSeqValue D n| ≤ ‖A - D‖

def singularSeq_adjoint : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K), IsCompactOperator A →
    IsCompactOperator (adjoint A) ∧ singularSeqValue (adjoint A) = singularSeqValue A

def singularSeq_ideal : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (A : H →L[ℂ] K) (B : K →L[ℂ] Y) (C : X →L[ℂ] H), IsCompactOperator A → ∀ n,
    singularSeqValue (B.comp (A.comp C)) n ≤ ‖B‖ * ‖C‖ * singularSeqValue A n

end FourVolumeAnalysis.AN09.Specs
