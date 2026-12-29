import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Majorants
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ScalarGuard
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FirstRecurrence

noncomputable section
open Filter Topology MvPowerSeries FourVolumes.EQ01.Series.Spec
open FourVolumes.EQ01.Majorants.Spec
namespace FourVolumes.EQ01.SeriesBound.Spec

variable {d N : ℕ}

def phase (L : ℝ) (y : Option (Fin d) → ℝ) := L * y none + ∑ j, y (some j)

def jet {K : Type} [RCLike K] (u : (Option (Fin d) → K) → Fin N → K) (y : Option (Fin d) → K) :
    Option (Fin d) ⊕ FirstJet d N → K :=
  Sum.elim y (Sum.elim (u y) (fun p => partialAt (some p.2) (fun z => u z p.1) y))

def Sums {K : Type} [RCLike K] {D : Type} [Fintype D] (a : Scalar D K) (y : D → K) (v : K) : Prop :=
  let b := fun α => coeff α a * ∏ j, y j ^ α j
  Summable (fun α => ‖b α‖) ∧ HasSum b v

/-- A single ball works for all systems, with the RHS on that ball evaluated
by the analytic representative given by its series. The original RHS agrees
as a germ and is used directly in FirstSolution. -/
def boundOver (K : Type) [RCLike K] : Prop :=
  ∀ (M R : ℝ) (N d : ℕ), 0 < M → 0 < R →
    ∃ (L : ℝ) (w : ℝ → ℝ) (r : ℝ), 1 ≤ L ∧ w 0 = 0 ∧ AnalyticAt ℝ w 0 ∧
      (∀ n : ℕ, 0 ≤ iteratedDeriv n w 0 / (n.factorial : ℝ)) ∧
      N * (d : ℝ) * deriv w 0 < R ∧
      (∀ᶠ s in 𝓝 (0 : ℝ),
        0 < 1 - (s + N * w s + N * (d : ℝ) * deriv w s) / R ∧
        L * deriv w s = M / (1 - (s + N * w s + N * (d : ℝ) * deriv w s) / R)) ∧
      0 < r ∧ ∀ (G : FirstRhs d N K), AnalyticAt K G 0 →
      (∀ i, Majorized (vectorTaylor 0 G i) (geometric _ M R)) →
      ∀ V, FirstFormal 0 G 0 V →
      (∀ i, Majorized (V i) (taylor 0 (w ∘ phase L))) ∧
      ∃ u, FirstSolution 0 G 0 u ∧ vectorTaylor 0 u = V ∧
        AnalyticOnNhd K u (Metric.ball 0 r) ∧
        ∀ y ∈ Metric.ball 0 r, (y none = 0 → u y = 0) ∧
          ∀ i, Sums (vectorTaylor 0 G i) (jet u y) (partialAt none (fun z => u z i) y) ∧
            ∀ α, Sums (mixedDiff α (V i)) y (mixedPartial α (fun z => u z i) y)

def boundType : Prop := boundOver ℝ

def complexBoundType : Prop := boundOver ℂ

end FourVolumes.EQ01.SeriesBound.Spec
