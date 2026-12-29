import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.WeightedMapping

open TopologicalSpace Filter Topology MeasureTheory
namespace JointExpansions.AN19.LocalMapping
variable {n : ℕ} {U : Opens (E n)}

def DualAction (K : Kernel U) (A : DistributionSpace U →L[ℂ] DistributionSpace U) : Prop :=
  ∃ S : TestSpace U →L[ℂ] TestSpace U,
    (∀ u v, kernelAction K u v = testPairing (S v) u) ∧
    ∀ u v, A u v = u (S v)

/-- The full localized symbol includes the smoothing part of the kernel. -/
def Exact (K : Kernel U) (χ ψ : TestSpace U) (m : ℝ) (a : Sym n) : Prop :=
  IsSymbol Set.univ m a ∧ (∀ x ∉ tsupport χ, ∀ ξ, a (x,ξ) = 0) ∧
  ∀ u v : TestSpace (n := n) ⊤,
    kernelAction K (P102.U4.coefficientTestProduct ⟨u,u.contDiff.contDiffOn⟩ ψ)
      (P102.U4.coefficientTestProduct ⟨v,v.contDiff.contDiffOn⟩ χ) =
        testPairing (Op a u) v

namespace Expected
/-- Continuity for the topology defined by the local Sobolev seminorms. -/
def mapping : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {K : Kernel U}, IsProperPsi m K →
    (∃ A, DualAction K A) ∧ ∀ A, DualAction K A →
    (∀ s u, memLocalSobolev s u → memLocalSobolev (s-m) (A u)) ∧
    ∀ χ : TestSpace U, ∃ ψ : TestSpace U,
      (∀ z ∈ kernelSupport K, z.1 ∈ tsupport χ → ∀ᶠ y in 𝓝 z.2, ψ y = 1) ∧
      ∀ s : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u, memLocalSobolev s u →
        localSobolevSeminorm (s-m) χ (A u) ≤ C * localSobolevSeminorm s ψ u

/-- For any common compact input projection bound, choose both cutoffs once.
Only finitely many seminorms of the exact symbols of χ K ψ enter the bound. -/
def uniform : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (m : ℝ) (χ : TestSpace U)
    (D : Set (E n)), IsCompact D → D ⊆ U →
    ∃ ψ θ : TestSpace U, (∀ x ∈ D, ∀ᶠ y in 𝓝 x, ψ y = 1) ∧
      (∀ x ∈ tsupport ψ, ∀ᶠ y in 𝓝 x, θ y = 1) ∧
      ∀ s : ℝ, ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ K : Kernel U, IsProperPsi m K →
      (∀ z ∈ kernelSupport K, z.1 ∈ tsupport χ → z.2 ∈ D) →
      (∃ a, Exact K χ ψ m a) ∧
      ∀ A, DualAction K A → ∀ a, Exact K χ ψ m a → ∀ B : ℝ, 0 ≤ B →
      (∀ x ∈ tsupport χ, ∀ ξ, Bookkeeping.Bound N B m a (x,ξ)) →
      ∀ u, memLocalSobolev s u →
        MemLp (sobolevWeight (s-m) (localizedFourier (A u) χ)) 2 (euclideanVolume n) ∧
        localSobolevSeminorm (s-m) χ (A u) ≤ C * B * localSobolevSeminorm s θ u
end Expected
end JointExpansions.AN19.LocalMapping
