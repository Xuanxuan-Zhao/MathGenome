import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GraphWeight
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GraphSeparation

open TopologicalSpace Filter Topology MeasureTheory
namespace JointExpansions.AN19.GraphSobolev
variable {n r : ℕ} {X Y : Opens (E n)}

/-- The supported graph in Euclidean covector coordinates. The input sign
is already included in Bolker.lift. -/
def graph (F : Bolker.Family Y X r) :=
  {p : (E n × E n) × (E n × E n) |
    (Bolker.object p.1, Bolker.object p.2) ∈ Bolker.relevant F}

/-- Input projection through the kernel of the remainder I-B. -/
def CoversError (F : Bolker.Family Y X r) (R : Kernel X) (χ : TestSpace X) : Prop :=
  ∀ j, ∀ q ∈ tsupport (F.P j).a, ∀ x, (q.1.2,x) ∈ kernelSupport R →
    ∀ᶠ z in 𝓝 x, χ z = 1

def FiniteNorm (s : ℝ) (ψ : TestSpace X) (u : DistributionSpace X) : Prop :=
  MemLp (sobolevWeight s (localizedFourier u ψ)) 2 (euclideanVolume n)

/-- δ and ψ implement the compact spatial localizations of ATu and Bu.
The leading constant is independent of the negative norm order. -/
def Comparison (m : ℝ) (T : DistributionSpace X →L[ℂ] DistributionSpace Y)
    (A : DistributionSpace Y →L[ℂ] DistributionSpace Y)
    (R : DistributionSpace X →L[ℂ] DistributionSpace X)
    (δ : TestSpace Y) (ψ χ : TestSpace X) : Prop :=
  ∀ s : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, ∃ D : ℝ, 0 ≤ D ∧
    ∀ u, FiniteNorm s ψ (u - R u) → FiniteNorm (-L) χ u →
      FiniteNorm (s-m) δ (A (T u)) ∧
      localSobolevSeminorm (s-m) δ (A (T u)) ≤
        C * localSobolevSeminorm s ψ (u - R u) + D * localSobolevSeminorm (-L) χ u

def Expected.microlocal : Prop :=
  ∀ {n r : ℕ} {X Y : Opens (E n)} (F : Bolker.Family Y X r)
    (G : Set (Bolker.Rel n n)) (m : ℝ), Bolker.Hyp F G m →
    (∃ T, GraphWeight.DualAction F T) ∧
    ∀ T, GraphWeight.DualAction F T →
    ∀ (K : Kernel Y) (H : Kernel X), IsProperPsi 0 K → IsProperPsi 0 H →
    GraphSeparation.Separated K H (graph F) →
    ∀ A R, LocalMapping.DualAction K A → LocalMapping.DualAction H R →
    ∀ δ ψ χ, GraphWeight.Covers F ψ → CoversError F H χ → Comparison m T A R δ ψ χ

end JointExpansions.AN19.GraphSobolev
