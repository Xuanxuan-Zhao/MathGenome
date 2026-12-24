import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCompetition

/-! Selection by return end time and the Borel partition in §25.2 and §25.4. -/

open Filter Set
open scoped Function

namespace Specs.YeChenExp.LOrder

open LCompetition LEntries Limits Scales

/-- Once the rescaled covering balls lie in the embedded return disks, the
entry rule gives a unique label on each source, with the stated end-time
and first-entry bounds. The set of sources is the disjoint union of its
Borel fibers indexed by the countable type `ℕ × Fin M`. -/
def competitionOrder_type : Prop :=
  ∀ {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m : ℕ} {A : ℕ → ℕ}
    (V : FreeUltrafilter) (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m)
    (δ : ℕ → ℝ) (W : (j : ℕ × ℕ) → Fin (F j.1).M → Set ℂ),
    IsScale U r → MeasurableSet E →
    let l := jointFilter (freeFilter V) (freeFilter U)
    let f := Exp.f c
    let D := fun j i => competitionDisk (F j.1) i j.2 (W j i)
    let T := fun j (i : Fin (F j.1).M) => (F j.1).T i j.2
    let S := fun j => competitionSource (F j.1) (δ j.1) j.2
    let fiber := fun j (a : ℕ × Fin (F j.1).M) =>
      {x ∈ S j | competitionLabel (F j.1) j.2 (W j) x = some a}
    (∀ᶠ j in l, ∀ i,
      Topology.IsEmbedding (competitionCylinder (F j.1) i j.2 (W j i)) ∧
      (fun z : ℂ => (r j.2 : ℂ) * z) '' competitionBall (F j.1) i ⊆ D j i) →
    ∀ᶠ j in l,
      (∀ x ∈ S j,
        let Q := orbitFirstEntryTime c r α j.2 x
        (∃ i, (f^[Q]) x ∈ D j i) ∧
        ∃! a : ℕ × Fin (F j.1).M, IsCompetitionEntry f (D j) (T j) x a) ∧
      (∀ x ∈ S j, ∀ a, competitionLabel (F j.1) j.2 (W j) x = some a →
        (f^[a.1]) x ∈ D j a.2 ∧
        a.1 + T j a.2 ≤ orbitFirstEntryTime c r α j.2 x + competitionMaxTime (F j.1) j.2 ∧
        (∀ k < a.1, (f^[k]) x ∉ D j a.2) ∧
        (∀ b, competitionEntryKey (T j) b < competitionEntryKey (T j) a →
          (f^[b.1]) x ∉ D j b.2 ∧ b.1 + T j b.2 ≤ a.1 + T j a.2 ∧
          Icc b.1 (b.1 + T j b.2) ⊆ Icc 0 (a.1 + T j a.2))) ∧
      (∀ a, MeasurableSet (fiber j a)) ∧
      (⋃ a, fiber j a) = S j ∧
      Pairwise (fun a b => Disjoint (fiber j a) (fiber j b))

end Specs.YeChenExp.LOrder
