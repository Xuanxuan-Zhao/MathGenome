import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LMovingDisks

open Filter Set
open scoped ENNReal Function

namespace Specs.YeChenExp.L251

open Limits Scales LEntries LCompetition CAnnulusDef

/-- Uniform divergence at the selected entries of the competing return disks.
The source and disk data are those of the fixed-accuracy covers and the
oriented embedded annuli. The threshold is uniform in both the point and
its selected label. -/
def competitionSelectedDepth_type : Prop :=
  ∀ {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m : ℕ} {A : ℕ → ℕ}
    (V : FreeUltrafilter) (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m)
    (δ : ℕ → ℝ) (W : (j : ℕ × ℕ) → Fin (F j.1).M → Set ℂ),
    IsScale U r → MeasurableSet E → Tendsto A (freeFilter V) atTop →
    c ≠ 0 → (∀ t z, Exp.PeriodicPoint c t z → Exp.Repelling c t z) →
    let l := jointFilter (freeFilter V) (freeFilter U)
    let f := Exp.f c
    let S := fun j => competitionSource (F j.1) (δ j.1) j.2
    let Φ := fun j i => competitionAnnulus (F j.1) i j.2 (W j i)
    let D := fun j i => annulusInnerDisk (Φ j i)
    (∀ᶠ j in l, ∀ x ∈ S j, ∀ k ≤ orbitFirstEntryTime c r α j.2 x +
        competitionMaxTime (F j.1) j.2,
      α - competitionMinScale (F j.1) / (A j.1 : ℝ) ≤ ‖(f^[k]) x‖ / r j.2) →
    (∀ᶠ j in l, ∀ i,
      (fun z : ℂ => (r j.2 : ℂ) * z) '' competitionBall (F j.1) i ⊆ D j i (-1)) →
    (∀ L R : ℝ, L ≤ -3 → 3 ≤ R → ∀ᶠ j in l, ∀ i,
      Topology.IsEmbedding (annulusCylinderMap (Φ j i) L R) ∧
      IsAnnulusInwardSign L R (D j i) 1) →
    (∀ L R : ℝ, L ≤ -3 → 3 ≤ R → ∀ ε > (0 : ℝ), ∀ᶠ k in l, ∀ i,
      let C := competitionChart (F k.1) i k.2
      let p := (competitionReturns (F k.1) i k.2).1
      let q := (competitionReturns (F k.1) i k.2).2
      let a := (competitionLengths (F k.1) i).1
      let b := (competitionLengths (F k.1) i).2
      ∀ j : ℤ, ∀ X ∈ Icc L R, ∀ v ∈ Icc 0 (annulusSliceHeight p q a b j),
        let Z := annulusSliceCoordinate f C univ (W k i) p q a b j X v
        ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
        Φ k i X (↑(annulusBaseHeight p q a b j + v)) = annulusIterateChart f C p q j Z) →
    (∀ X > (-1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ j in l, ∀ i,
      CDepth.SectionDepthBounds (Φ j i) (competitionCoordinate (F j.1) i j.2 (W j i))
        (-1) X 1 ε) →
    ∀ B : ℝ, ∀ᶠ j in l, ∀ x ∈ S j, ∀ a,
      competitionLabel (F j.1) j.2 (W j) x = some a →
      ENNReal.ofReal B < competitionDepth (F j.1) a.2 j.2 (W j a.2) ((f^[a.1]) x)

end Specs.YeChenExp.L251
