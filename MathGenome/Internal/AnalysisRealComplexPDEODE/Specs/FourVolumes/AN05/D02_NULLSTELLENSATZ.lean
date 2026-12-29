import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Radical

open Filter Topology
namespace FourVolumes.AN05

abbrev OriginGerm (n : ℕ) := AnalyticSetGerm (0 : Cn n)

/-- The least upper bound is taken among analytic germs. -/
def BranchDecomposition {n : ℕ} (S : OriginGerm n) (B : Set (OriginGerm n)) : Prop :=
  B.Finite ∧ IsLUB B S ∧ (∀ T ∈ B, IrreducibleGerm T) ∧
  ∀ T ∈ B, ∀ U ∈ B, T ≤ U → T = U

namespace Expected

def localNullstellensatz : Prop :=
  ∀ {n : ℕ} (J : Ideal (Rn n)), ∃ S : OriginGerm n,
    IsZeroGermOf J S ∧ germVanishingIdeal S = J.radical

def germDCC : Prop := ∀ n : ℕ, WellFounded ((· < ·) : OriginGerm n → OriginGerm n → Prop)

def germPrimeCorrespondence : Prop :=
  (∀ {n : ℕ} (S : OriginGerm n), IrreducibleGerm S ↔ (germVanishingIdeal S).IsPrime) ∧
  ∀ {n : ℕ} (P : Ideal (Rn n)), P.IsPrime →
    ∃! S : OriginGerm n, IrreducibleGerm S ∧ IsZeroGermOf P S ∧ germVanishingIdeal S = P

def uniqueBranches : Prop :=
  ∀ {n : ℕ} (S : OriginGerm n),
    BranchDecomposition S {T | GermBranch S T} ∧
    ∀ B, BranchDecomposition S B → B = {T | GermBranch S T}

def connectedRegularRepresentatives : Prop :=
  ∀ {n : ℕ} (S : OriginGerm n), IrreducibleGerm S →
    ∃ d : ℕ, (∃ b : ProjectionBase (germVanishingIdeal S) d, Nonempty (ProjectionData b)) ∧
      GermDimension S d ∧
      ∀ N ∈ 𝓝 (0 : Cn n), ∃ U Z : Set (Cn n), (0 : Cn n) ∈ U ∧ U ⊆ N ∧
        IsAnalyticSubset U Z ∧ RepresentsGerm S Z ∧
        IsConnected {x | ∃ k, ReducedRegularAt Z x k} ∧
        Z ⊆ closure {x | ReducedRegularAt Z x d} ∧
        ∀ x k, ReducedRegularAt Z x k → k = d

end Expected
end FourVolumes.AN05
