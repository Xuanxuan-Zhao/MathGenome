import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_04
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.Neumann

noncomputable section
open P201Specs P201Specs.Neumann P201Specs.NormalTrace Set
namespace FourVolumes.EQ01.C03_05.Spec
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def connected : Prop := SolvabilityStatement ∧
  ∀ {m : ℕ} (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω)
    (D : TraceData Ω h) (f : Lp ℝ Ω 2) (g : HminusHalf Ω h) (u : H ℝ Ω 1),
      (IsSolution D f g u ↔ HasLaplacian Ω u (-f) ∧ Pairing D (hGradient u) (-f) g) ∧
      (IsSolution D f g u → ∀ c : ℝ, IsSolution D f g (u + constant Ω h c))

def stability : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)) (h : IsBoundedLipschitzOpen Ω),
    IsConnected (Ω : Set (Space (m+1))) →
    ∀ D : TraceData Ω h, ∃ C : ℝ, 0 < C ∧
      ∀ (f f' : Lp ℝ Ω 2) (g g' : HminusHalf Ω h) (u v : H ℝ Ω 1),
        IsSolution D f g u → IsSolution D f' g' v → mean Ω u = 0 → mean Ω v = 0 →
        ‖u - v‖ ≤ C * (‖f - f'‖ + ‖g - g'‖)

/-- Separate physical traces on each component. Even disjoint open components
with touching closures are allowed when traces are kept separate. -/
def unions : Prop := FiniteUnionStatement ∧
  ∀ {m k : ℕ} (Ω : Fin k → Domain (m+1)) (h : ∀ i, IsBoundedLipschitzOpen (Ω i))
    (_ : ∀ i, IsConnected (Ω i : Set (Space (m+1))))
    (_ : Pairwise fun i j => Disjoint (Ω i : Set (Space (m+1))) (Ω j : Set (Space (m+1))))
    (D : ∀ i, TraceData (Ω i) (h i))
    (f : ∀ i, Lp ℝ (Ω i) 2) (g : ∀ i, HminusHalf (Ω i) (h i)),
    (∀ (u : H ℝ (⨆ i, Ω i) 1) (us : ∀ i, H ℝ (Ω i) 1),
      (∀ i, RestrictsTo (⨆ i, Ω i) (Ω i) u (us i)) →
      (IsUnionSolution Ω h D f g u ↔ ∀ i, IsSolution (D i) (f i) (g i) (us i))) ∧
    (∀ us : ∀ i, H ℝ (Ω i) 1, ∃! u, ∀ i, RestrictsTo (⨆ i, Ω i) (Ω i) u (us i)) ∧
    ((∀ i, Compatible (D i) (f i) (g i)) →
      ∃! u, IsUnionSolution Ω h D f g u ∧ ∃ us : ∀ i, H ℝ (Ω i) 1,
        ∀ i, RestrictsTo (⨆ i, Ω i) (Ω i) u (us i) ∧ mean (Ω i) (us i) = 0)

end FourVolumes.EQ01.C03_05.Spec
