import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L251
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCover
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L213

noncomputable section

open Filter Set
open scoped ENNReal Function Topology

namespace Specs.YeChenExp.LSelectedStretch

open Limits Scales LEntries LCompetition L213 CAnnulusDef CReturnDef

/-- The stretches of §25, on the source of the finite cover. The label
records the first entry and identifies the disk for the reverse lift. The
same representative is used on every prescribed rectangle. -/
def competitionSelectedStretch_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : MeasureTheory.ProbabilityMeasure ℂ}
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
      let d := fun j i => competitionDepth (F j.1) i j.2 (W j i)
      let label := fun j => competitionLabel (F j.1) j.2 (W j)
      (∀ j, MeasurableSet (S j)) ∧
      (∀ h i, (F h).w i ∈ entrySupport ν) ∧
      (∀ᶠ j in l, ∀ i,
        IsAnnulusRiemannCoordinate (D j i)
          (competitionCenter (F j.1) i j.2 (W j i)) (φ j i) (ψ j i)) ∧
      (∀ L R : ℝ, L ≤ -3 → 3 ≤ R → ∀ᶠ j in l, ∀ i,
        let Φ := competitionAnnulus (F j.1) i j.2 (W j i)
        Topology.IsEmbedding (annulusCylinderMap Φ L R) ∧
          IsAnnulusInwardSign L R (annulusInnerDisk Φ) 1) ∧
      (∀ L R : ℝ, L ≤ -3 → 3 ≤ R → ∀ ε > (0 : ℝ), ∀ᶠ j in l, ∀ i,
        let C := competitionChart (F j.1) i j.2
        let p := (competitionReturns (F j.1) i j.2).1
        let q := (competitionReturns (F j.1) i j.2).2
        let a := (competitionLengths (F j.1) i).1
        let b := (competitionLengths (F j.1) i).2
        ∀ t : ℤ, ∀ X ∈ Icc L R, ∀ v ∈ Icc 0 (annulusSliceHeight p q a b t),
          let Z := annulusSliceCoordinate f C univ (W j i) p q a b t X v
          ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
          competitionAnnulus (F j.1) i j.2 (W j i) X
              (↑(annulusBaseHeight p q a b t + v)) =
            annulusIterateChart f C p q t Z) ∧
      (∀ X > (-1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ j in l, ∀ i,
        CDepth.SectionDepthBounds (competitionAnnulus (F j.1) i j.2 (W j i))
          (φ j i) (-1) X 1 ε) ∧
      (∀ᶠ j in l, Base.planeArea E / 2 ≤ Base.planeArea (S j) ∧
        ∀ x ∈ S j, ∃ a, label j x = some a) ∧
      ∀ N : ℝ, 1 < N →
        ∃ (J P : (ℕ × ℕ) → ℂ → ℂ → ℂ),
          let x' := fun j x => J j x (N : ℂ)
          (∀ R, StretchNeighborhood R → ∀ᶠ j in l, ∀ x ∈ S j, ∀ a,
            label j x = some a →
            J j x 1 = x ∧ Base.UnivalentOn R (J j x) ∧
            EqOn ((f^[a.1]) ∘ J j x)
              (CDepthDef.depthLogChart (φ j a.2) (ψ j a.2) ((f^[a.1]) x)) R ∧
            Base.UnivalentOn R ((f^[a.1 + (F j.1).T a.2 j.2]) ∘ J j x)) ∧
          (∀ᶠ j in l, ∀ x ∈ S j, ∀ a, label j x = some a →
            let U₀ := (f^[a.1]) ⁻¹' (D j a.2)
            let G := φ j a.2 ∘ (f^[a.1])
            LocalRadialStretch N U₀ G (J j x) (P j x) x ∧
            P j x x = x' j x ∧
            Base.Jac (P j x) x = N * ‖deriv (J j x) (N : ℂ) / deriv (J j x) 1‖ ^ 2 ∧
            ReverseRadialRecovery N U₀ G (J j x) x) ∧
          (∀ ε > (0 : ℝ), ∀ᶠ j in l, ∀ x ∈ S j,
            ‖x' j x - x‖ < ε ∧ |Base.Jac (P j x) x - N| < ε ∧
            ‖deriv (J j x) (N : ℂ) / deriv (J j x) 1 - 1‖ < ε) ∧
          ∀ B : ℝ, ∀ᶠ j in l, ∀ x ∈ S j, ∀ a, label j x = some a →
            ENNReal.ofReal B < d j a.2 ((f^[a.1]) (x' j x))

end Specs.YeChenExp.LSelectedStretch
