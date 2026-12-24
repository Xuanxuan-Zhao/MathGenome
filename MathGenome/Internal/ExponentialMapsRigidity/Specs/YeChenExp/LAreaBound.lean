import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecoverLabels

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Function

namespace Specs.YeChenExp.LAreaBound

open Limits Scales LEntries LCompetition L213

/-- The area estimate in §25.4. The families are fixed before the stretch
factor. The uniform lower estimate is expressed with every positive loss
`ε`, along the product filter. -/
def competitionAreaBound_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ}
    (V : FreeUltrafilter) {A : ℕ → ℕ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    (∀ h, 1 ≤ A h) → Tendsto A (freeFilter V) atTop →
    ∀ m : ℕ,
    let l := jointFilter (freeFilter V) (freeFilter U)
    let f := Exp.f c
    ∃ (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m) (δ : ℕ → ℝ)
      (W : (j : ℕ × ℕ) → Fin (F j.1).M → Set ℂ),
      let S := fun j => competitionSource (F j.1) (δ j.1) j.2
      let D := fun j i => competitionDisk (F j.1) i j.2 (W j i)
      let φ := fun j i => competitionCoordinate (F j.1) i j.2 (W j i)
      let ψ := fun j i =>
        (Geometry.normalizedRiemannPair (D j i)
          (competitionCenter (F j.1) i j.2 (W j i))).1
      let label := fun j => competitionLabel (F j.1) j.2 (W j)
      ∀ R : ℝ, E ⊆ Base.disk 0 R → ∀ N : ℝ, 1 < N →
        ∃ J : (ℕ × ℕ) → ℂ → ℂ → ℂ,
          let x' := fun j x => J j x (N : ℂ)
          (∀ H, StretchNeighborhood H → ∀ᶠ j in l, ∀ x ∈ S j, ∀ a,
            label j x = some a →
            J j x 1 = x ∧ Base.UnivalentOn H (J j x) ∧
            EqOn ((f^[a.1]) ∘ J j x)
              (CDepthDef.depthLogChart (φ j a.2) (ψ j a.2) ((f^[a.1]) x)) H ∧
            Base.UnivalentOn H ((f^[a.1 + (F j.1).T a.2 j.2]) ∘ J j x)) ∧
          (∀ᶠ j in l, x' j '' S j ⊆ Base.disk 0 (R + 1)) ∧
          (∀ ε > (0 : ℝ), ∀ᶠ j in l,
            NullMeasurableSet (x' j '' S j) Base.planeArea ∧
            ENNReal.ofReal (N - ε) * (Base.planeArea E / 2) ≤
              Base.planeArea (x' j '' S j) ∧
            Base.planeArea (x' j '' S j) ≤ ENNReal.ofReal (Real.pi * (R + 1) ^ 2)) ∧
          ENNReal.ofReal N * (Base.planeArea E / 2) ≤ ENNReal.ofReal (Real.pi * (R + 1) ^ 2)

end Specs.YeChenExp.LAreaBound
