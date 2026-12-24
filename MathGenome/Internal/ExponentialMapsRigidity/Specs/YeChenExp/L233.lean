import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordCommute

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Specs.YeChenExp.L233

open Base CPuzzleDef CWidthDef LEntries LMarkedBranches Limits Scales LRecordCommute

/-- Lemma 23.3. The inverse branch selected by the marked history and its
forward iterate converge to the identity on a common disk in width units. -/
def closestReturnWidth_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ (V : FreeUltrafilter) (l : ℕ × ℕ → ℕ) (u : ℕ × ℕ → ℝ),
      let F := jointFilter (freeFilter V) (freeFilter U)
      let Q n := orbitFirstEntryTime c r α n (x n)
      let a n := rescaledFirstEntry c r α n (x n)
      let Δ n j := ‖rescaledLagPoint c (x n) (r n) (Q n) j - a n‖
      let e (p : ℕ × ℕ) := relativeWidth c Γ (x p.2) (Q p.2) m (l p)
      (∀ h, (fun n => l (h, n)) ∈ effectiveTimes c U r ∧
        ∀ᶠ n in freeFilter U, 1 ≤ l (h, n) ∧ l (h, n) ≤ Q n ∧
          ∀ j, 1 ≤ j → j < l (h, n) → Δ n (l (h, n)) < Δ n j) →
      Tendsto (fun p => Δ p.2 (l p)) F (𝓝 0) →
      (∀ᶠ p in F, 0 < u p ∧ Δ p.2 (l p) ≤ u p ∧
        ∀ j, 1 ≤ j → j < l p → u p ≤ Δ p.2 j) →
      Tendsto (fun p => (Exp.b c (l p)).toReal / r p.2) F (𝓝 0) ∧
      Tendsto e F (𝓝 0) ∧ Tendsto (fun p => u p / e p) F (𝓝 0) ∧
      ∃ (ρ : ℕ → ℕ → ℝ) (h : ℕ → ℕ → ℂ → ℂ) (s : ℝ), 0 < s ∧
        let G (p : ℕ × ℕ) := recordInverse (r p.2) (e p) (a p.2) (h p.2) (l p)
        let A (p : ℕ × ℕ) := recordForward c (r p.2) (e p) (a p.2) (l p)
        (∀ᶠ n in freeFilter U, IsRelativeBranchHistory c Γ (x n) (Q n) m (ρ n) (h n)) ∧
        (∀ᶠ p in F, 0 < e p ∧ UnivalentOn (disk 0 s) (G p) ∧
          EqOn (A p ∘ G p) id (disk 0 s)) ∧
        CompactConvergesOn F (fun _ => disk 0 s) (disk 0 s) G id ∧
        CompactConvergesOn F (fun _ => disk 0 s) (disk 0 s) A id

end Specs.YeChenExp.L233
