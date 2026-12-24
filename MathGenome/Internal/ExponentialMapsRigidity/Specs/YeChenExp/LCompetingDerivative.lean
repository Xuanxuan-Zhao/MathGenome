import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSelectedStretch
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLiftDerivative

noncomputable section

open Filter Set
open scoped Function Topology

namespace Specs.YeChenExp.LCompetingDerivative

open Limits Scales LEntries LCompetition L213 CAnnulusDef CReturnDef LRecordChart

/-- Completion of a competing boundary crossing for the selected lift of
§25. The input disks and lifts are the same ones used for the selected entry.
The bound holds simultaneously for all admissible competing labels and
source points, with the competing scale alone on its right-hand side. -/
def competitionCrossingDerivative_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : MeasureTheory.ProbabilityMeasure ℂ}
    {A : ℕ → ℕ} {b₀ : ℕ} (V : FreeUltrafilter),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    Tendsto A (freeFilter V) atTop →
    ∀ (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ b₀) (δ : ℕ → ℝ)
      (W : (j : ℕ × ℕ) → Fin (F j.1).M → Set ℂ)
      (N : ℝ) (R : Set ℂ) (J : (ℕ × ℕ) → ℂ → ℂ → ℂ),
    1 < N → StretchNeighborhood R → D12Complex.IsDomain R →
    (fun v : ℝ => (v : ℂ)) '' Icc 1 N ⊆ R →
    let g := jointFilter (freeFilter V) (freeFilter U)
    let f := Exp.f c
    let S := fun j => competitionSource (F j.1) (δ j.1) j.2
    let Φ := fun j i => competitionAnnulus (F j.1) i j.2 (W j i)
    let D := fun j i => competitionDisk (F j.1) i j.2 (W j i)
    let label := fun j => competitionLabel (F j.1) j.2 (W j)
    let T := fun j i => (F j.1).T i j.2
    let p := fun j i => (competitionReturns (F j.1) i j.2).1
    let q := fun j i => (competitionReturns (F j.1) i j.2).2
    let a := fun j i => (competitionLengths (F j.1) i).1
    let b := fun j i => (competitionLengths (F j.1) i).2
    let chart := fun j i => competitionChart (F j.1) i j.2
    (∀ᶠ j in g, ∀ i, Topology.IsEmbedding (annulusCylinderMap (Φ j i) (-3) 3)) →
    (∀ ε > (0 : ℝ), ∀ᶠ j in g, ∀ i, ∀ t : ℤ,
      ∀ y ∈ Icc 0 (annulusSliceHeight (p j i) (q j i) (a j i) (b j i) t),
        ‖annulusSliceCoordinate f (chart j i) univ (W j i) (p j i) (q j i)
          (a j i) (b j i) t (-1) y - ((-1 : ℂ) + (y : ℂ) * Complex.I)‖ < ε) →
    (∀ᶠ j in g, ∀ x ∈ S j, ∀ i, label j x = some i →
      J j x 1 = x ∧ Base.UnivalentOn R (J j x) ∧
      Base.UnivalentOn R ((f^[i.1 + T j i.2]) ∘ J j x)) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε > (0 : ℝ), ∀ᶠ j in g,
      ∀ x ∈ S j, ∀ i, label j x = some i → ∀ (l : ℕ) (u : Fin (F j.1).M),
        l + T j u ≤ i.1 + T j i.2 →
        (f^[l]) x ∉ D j u → (f^[l]) (J j x (N : ℂ)) ∈ D j u →
        ∃ (v : ℝ) (t : ℤ) (Z : ℂ),
          let m := l + T j u - annulusTime (p j u) (q j u) t
          let B := fun z => (f^[m]) (J j x z) / (r j.2 : ℂ)
          let w := (F j.1).w u
          let s := (F j.1).s u
          v ∈ Icc 1 N ∧ ‖Z‖ ≤ 4 ∧ |Z.re + 1| < ε ∧
          (f^[l]) (J j x (v : ℂ)) ∈ competitionBoundary (F j.1) u j.2 (W j u) ∧
          (f^[l]) (J j x (v : ℂ)) = annulusIterateChart f (chart j u) (p j u) (q j u) t Z ∧
          annulusTime (p j u) (q j u) t < T j u ∧
          1 ≤ m ∧ m ≤ i.1 + T j i.2 ∧ Base.UnivalentOn R B ∧
          B (v : ℂ) = w + (s : ℂ) * (w / (α : ℂ)) *
            recordChartIterate c (r j.2) s w (w / (α : ℂ)) (T j u) Z ∧
          ‖B (v : ℂ) - w‖ ≤ 6 * s ∧ ‖deriv B (v : ℂ)‖ ≤ K * s

end Specs.YeChenExp.LCompetingDerivative
