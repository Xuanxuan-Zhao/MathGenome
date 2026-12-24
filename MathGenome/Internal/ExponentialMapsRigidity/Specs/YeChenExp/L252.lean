import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSelectedStretch
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LMovingDisks

noncomputable section

open Filter Set
open scoped ENNReal Function Topology

namespace Specs.YeChenExp.L252

open Limits Scales LEntries LCompetition L213 CAnnulusDef CReturnDef LRecordChart

/-- Lemma 25.2. For a fixed stretch, the depth in a competing disk
entered during the stretch is eventually bounded uniformly over source
points, entry labels, and competing times and disk indices. -/
def competitionCrossingDepth_type : Prop :=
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
    (∀ L H : ℝ, L ≤ -3 → 3 ≤ H → ∀ᶠ j in g, ∀ i,
      Topology.IsEmbedding (annulusCylinderMap (Φ j i) L H) ∧
        IsAnnulusInwardSign L H (annulusInnerDisk (Φ j i)) 1) →
    (∀ L H : ℝ, L ≤ -3 → 3 ≤ H → ∀ ε > (0 : ℝ), ∀ᶠ j in g, ∀ i, ∀ t : ℤ,
      ∀ X ∈ Icc L H, ∀ y ∈ Icc 0 (annulusSliceHeight (p j i) (q j i) (a j i) (b j i) t),
        let Z := annulusSliceCoordinate f (chart j i) univ (W j i) (p j i) (q j i)
          (a j i) (b j i) t X y
        ‖Z - ((X : ℂ) + (y : ℂ) * Complex.I)‖ < ε ∧
          Φ j i X (↑(annulusBaseHeight (p j i) (q j i) (a j i) (b j i) t + y)) =
            annulusIterateChart f (chart j i) (p j i) (q j i) t Z) →
    (∀ X > (-1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ j in g, ∀ i,
      CDepth.SectionDepthBounds (Φ j i)
        (competitionCoordinate (F j.1) i j.2 (W j i)) (-1) X 1 ε) →
    (∀ᶠ j in g, ∀ x ∈ S j, ∀ i, label j x = some i →
      J j x 1 = x ∧ Base.UnivalentOn R (J j x) ∧
      Base.UnivalentOn R ((f^[i.1 + T j i.2]) ∘ J j x)) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in g,
      ∀ x ∈ S j, ∀ i, label j x = some i → ∀ (l : ℕ) (u : Fin (F j.1).M),
        l + T j u ≤ i.1 + T j i.2 →
        (f^[l]) x ∉ D j u → (f^[l]) (J j x (N : ℂ)) ∈ D j u →
        competitionDepth (F j.1) u j.2 (W j u) ((f^[l]) (J j x (N : ℂ))) ≤
          ENNReal.ofReal K

end Specs.YeChenExp.L252
