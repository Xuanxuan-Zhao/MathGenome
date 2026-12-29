import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GraphL2

open TopologicalSpace MeasureTheory Filter Topology
namespace JointExpansions.AN19.GraphWeight

variable {n r : ℕ} {X Y : Opens (E n)}

/-- A compact spatial cutoff covering the input projections of the phase patches. -/
def Covers (F : Bolker.Family Y X r) (ψ : TestSpace X) : Prop :=
  ∀ j, ∀ q ∈ tsupport (F.P j).a, ∀ᶠ x in 𝓝 q.1.2, ψ x = 1

/-- Transposition uses the bilinear test pairing in half-density coordinates. -/
def DualAction (F : Bolker.Family Y X r)
    (A : DistributionSpace X →L[ℂ] DistributionSpace Y) : Prop :=
  ∃ S : TestSpace Y →L[ℂ] TestSpace X,
    (∀ v u, FioLimits.pair (S v) u = ∑ j, phaseAction (F.P j).K u v) ∧
    ∀ u v, A u v = u (S v)

def Estimate (F : Bolker.Family Y X r) (m : ℝ)
    (A : DistributionSpace X →L[ℂ] DistributionSpace Y) : Prop :=
  ∀ (χ : TestSpace Y) (ψ : TestSpace X), Covers F ψ →
    ∀ s : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : DistributionSpace X,
      MemLp (sobolevWeight s (localizedFourier u ψ)) 2 (euclideanVolume n) →
      MemLp (sobolevWeight (s-m) (localizedFourier (A u) χ)) 2 (euclideanVolume n) ∧
      localSobolevSeminorm (s-m) χ (A u) ≤ C * localSobolevSeminorm s ψ u

def Expected.weighted : Prop :=
  ∀ {n r : ℕ} {X Y : Opens (E n)} (F : Bolker.Family Y X r)
    (C : Set (Bolker.Rel n n)) (m : ℝ), Bolker.Hyp F C m →
    (∃ ψ, Covers F ψ) ∧ (∃ A, DualAction F A) ∧
    ∀ A, DualAction F A → Estimate F m A

end JointExpansions.AN19.GraphWeight
