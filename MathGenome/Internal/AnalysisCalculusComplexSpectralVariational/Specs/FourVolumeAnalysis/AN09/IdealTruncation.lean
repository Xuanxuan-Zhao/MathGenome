import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D04_01

namespace FourVolumeAnalysis.AN09.Specs
open Filter ExpandedFA.CompactSpectral SingularApproximation.Spec

def idealTruncation : Prop :=
  ∀ {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : H →L[ℂ] K), IsCompactOperator A →
    ∀ (S : SingularExpansion.Spec.SingularSystem ℂ H K A) (q : ℕ → Finset S.Index),
    (∀ m, (q m).card ≤ m ∧ ((q m).card = m ∨ ∀ j, j ∈ q m) ∧
      ∀ i ∈ q m, ∀ j, j ∉ q m → S.sigma j ≤ S.sigma i) →
    let F := fun m => TruncationValue A S (q m)
    (∀ m, (F m).toLinearMap.rank < ((m + 1 : ℕ) : Cardinal) ∧
      IsCompactOperator (A - F m) ∧
      (∀ n, singularSeqValue (A - F m) n = singularSeqValue A (n + m)) ∧
      ∀ x, HasSum (fun j : {j // j ∉ q m} =>
        ((S.sigma j : ℂ) * inner ℂ (S.rightVector j) x) • S.leftVector j)
        ((A - F m) x)) ∧
    Tendsto F atTop (nhds A) ∧
    ∀ p : ℝ, MemSchattenValue p A →
      (∀ m, MemSchattenValue p (A - F m)) ∧
      Tendsto (fun m => schattenNormValue p (A - F m)) atTop (nhds 0)

end FourVolumeAnalysis.AN09.Specs
