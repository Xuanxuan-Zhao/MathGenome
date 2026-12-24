import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LMovingCharts
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLiftData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDepth
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L242

/-! The oriented return disks of the finite covers in §25. -/

noncomputable section

open Filter Set
open scoped ENNReal Function Topology

namespace Specs.YeChenExp.LMovingDisks

open LCompetition CAnnulusDef CReturnDef

/-- In the radial coordinates, the ordered return times have fixed limiting
translation lengths along any selection from the finite covers. -/
def competitionOrientedReturns_type : Prop :=
  ∀ {c : ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m : ℕ}
    {A : ℕ → ℕ} (V : Limits.FreeUltrafilter)
    (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m)
    (i : (k : ℕ × ℕ) → Fin (F k.1).M),
    Tendsto A (Limits.freeFilter V) atTop →
    c ≠ 0 → (∀ t z, Exp.PeriodicPoint c t z → Exp.Repelling c t z) →
    let l := Limits.jointUltrafilter V.1 U.1
    let chart := fun k => competitionChart (F k.1) (i k) k.2
    let p := fun k => (competitionReturns (F k.1) (i k) k.2).1
    let q := fun k => (competitionReturns (F k.1) (i k) k.2).2
    let T := fun k => (F k.1).T (i k) k.2
    (∀ᶠ k in l.toFilter, returnTime (p k) (q k) = T k) ∧
    LLiftData.AffineLiftData l c (fun k => r k.2) chart p q
      (fun k => (F k.1).w (i k)) (fun k => (F k.1).w (i k) / (α : ℂ))
      (fun _ => 0) (fun k => (F k.1).s (i k)) ∧
    ∃ a b : ℝ,
      Tendsto (fun k => (competitionLengths (F k.1) (i k)).1) l.toFilter (𝓝 a) ∧
      Tendsto (fun k => (competitionLengths (F k.1) (i k)).2) l.toFilter (𝓝 b) ∧
      ReturnData l (Exp.f c) univ chart p q a b ∧
      L242.RecordInwardAnnuli l (Exp.f c) chart p q a b 1 ∧
      Tendsto (fun k => competitionHeight (F k.1) (i k) k.2 /
        returnHeight (p k) (q k) a b) l.toFilter (𝓝 1)

/-- One choice of branches serves the disk at section -1 and every enlargement
of the initial closed cylinder. The estimates are uniform over disk labels. -/
def competitionMovingDisks_type : Prop :=
  ∀ {c : ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m : ℕ}
    {A : ℕ → ℕ} (V : Limits.FreeUltrafilter)
    (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m),
    Tendsto A (Limits.freeFilter V) atTop →
    c ≠ 0 → (∀ t z, Exp.PeriodicPoint c t z → Exp.Repelling c t z) →
    let l := Limits.jointFilter (Limits.freeFilter V) (Limits.freeFilter U)
    let f := Exp.f c
    ∃ W : (k : ℕ × ℕ) → Fin (F k.1).M → Set ℂ,
      let Φ := fun k i => competitionAnnulus (F k.1) i k.2 (W k i)
      let D := fun k i => annulusInnerDisk (Φ k i)
      let center := fun k i => competitionCenter (F k.1) i k.2 (W k i)
      let φ := fun k i => competitionCoordinate (F k.1) i k.2 (W k i)
      (∀ᶠ k in l, ∀ i,
        (fun z : ℂ => (r k.2 : ℂ) * z) '' competitionBall (F k.1) i ⊆ D k i (-1) ∧
        0 ∉ closure (D k i (-1)) ∧
        IsAnnulusRiemannCoordinate (D k i (-1)) (center k i) (φ k i)
          (Geometry.normalizedRiemannPair (D k i (-1)) (center k i)).1) ∧
      (∀ L R : ℝ, L ≤ -3 → 3 ≤ R → ∀ᶠ k in l, ∀ i,
        Topology.IsEmbedding (annulusCylinderMap (Φ k i) L R) ∧
        IsAnnulusInwardSign L R (D k i) 1) ∧
      (∀ X ≥ (-1 : ℝ), ∀ᶠ k in l, ∀ i,
        let p := (competitionReturns (F k.1) i k.2).1
        let q := (competitionReturns (F k.1) i k.2).2
        center k i ∈ D k i X ∧ (f^[p]) (center k i) = center k i ∧
          (f^[returnGCD p q]) (center k i) = center k i ∧
          ∀ z ∈ D k i X, (f^[p]) z = z → z = center k i) ∧
      (∀ L R : ℝ, L ≤ -3 → 3 ≤ R → ∀ ε > (0 : ℝ),
        ∀ᶠ k in l, ∀ i,
          let C := competitionChart (F k.1) i k.2
          let p := (competitionReturns (F k.1) i k.2).1
          let q := (competitionReturns (F k.1) i k.2).2
          let a := (competitionLengths (F k.1) i).1
          let b := (competitionLengths (F k.1) i).2
          ∀ j : ℤ, ∀ X ∈ Icc L R, ∀ v ∈ Icc 0 (annulusSliceHeight p q a b j),
            let Z := annulusSliceCoordinate f C univ (W k i) p q a b j X v
            ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < ε ∧
            Φ k i X (↑(annulusBaseHeight p q a b j + v)) =
              annulusIterateChart f C p q j Z) ∧
      ∀ X > (-1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ k in l, ∀ i,
        CDepth.SectionDepthBounds (Φ k i) (φ k i) (-1) X 1 ε

end Specs.YeChenExp.LMovingDisks
