import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L233

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Specs.YeChenExp.LRecordPair

open Base CPuzzleDef CWidthDef LEntries LMarkedBranches Limits Scales LRecordCommute

/-- The two normalized maps associated to one selected record, in units of its
own width. The inverse is selected by a branch history of the original segment. -/
def WidthReturn (c : ℂ) (Γ : Set ℂ) (U V : FreeUltrafilter) (r : ℕ → ℝ)
    (x : ℕ → ℂ) (Q : ℕ → ℕ) (a : ℕ → ℂ) (m : ℕ) (l : ℕ × ℕ → ℕ) : Prop :=
  let F := jointFilter (freeFilter V) (freeFilter U)
  let e (k : ℕ × ℕ) := relativeWidth c Γ (x k.2) (Q k.2) m (l k)
  ∃ (ρ : ℕ → ℕ → ℝ) (h : ℕ → ℕ → ℂ → ℂ) (d : ℝ), 0 < d ∧
    let G (k : ℕ × ℕ) := recordInverse (r k.2) (e k) (a k.2) (h k.2) (l k)
    let A (k : ℕ × ℕ) := recordForward c (r k.2) (e k) (a k.2) (l k)
    (∀ᶠ n in freeFilter U, IsRelativeBranchHistory c Γ (x n) (Q n) m (ρ n) (h n)) ∧
    (∀ᶠ k in F, 0 < e k ∧ UnivalentOn (disk 0 d) (G k) ∧
      EqOn (A k ∘ G k) id (disk 0 d)) ∧
    CompactConvergesOn F (fun _ => disk 0 d) (disk 0 d) G id ∧
    CompactConvergesOn F (fun _ => disk 0 d) (disk 0 d) A id

/-- The consecutive records and their inner distance scale in the first part
of Lemma 23.4. The reciprocal threshold is indexed by positive outer integers,
with one sufficiently large row repeated at the smaller indices. -/
def consecutiveReturnRecords_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ V : FreeUltrafilter,
      let F := jointFilter (freeFilter V) (freeFilter U)
      let Q n := orbitFirstEntryTime c r α n (x n)
      let a n := rescaledFirstEntry c r α n (x n)
      let Δ n j := ‖rescaledLagPoint c (x n) (r n) (Q n) j - a n‖
      ∃ H : ℕ, 1 ≤ H ∧
      let threshold (h : ℕ) := ((max 1 (max H h) : ℕ) : ℝ)⁻¹
      ∃ (p T : ℕ × ℕ → ℕ) (s : ℕ → ℝ),
        (∀ h < H, (∀ n, p (h, n) = p (H, n) ∧ T (h, n) = T (H, n)) ∧ s h = s H) ∧
        (∀ h, (fun n => p (h, n)) ∈ effectiveTimes c U r ∧
          (fun n => T (h, n)) ∈ effectiveTimes c U r ∧
          ∀ᶠ n in freeFilter U,
            1 ≤ p (h, n) ∧ p (h, n) < T (h, n) ∧ T (h, n) ≤ Q n ∧
            Δ n (T (h, n)) ≤ threshold h ∧
            (∀ j, 1 ≤ j → j < T (h, n) →
              threshold h < Δ n j ∧ Δ n (p (h, n)) ≤ Δ n j) ∧
            (∀ j, 1 ≤ j → j < p (h, n) → Δ n (p (h, n)) < Δ n j)) ∧
        (∀ h, 0 < s h ∧
          Tendsto (fun n => Δ n (p (h, n))) (freeFilter U) (𝓝 (s h)) ∧
          Tendsto (fun n => Δ n (p (h, n)) / s h) (freeFilter U) (𝓝 1)) ∧
        Tendsto s atTop (𝓝 0) ∧
        (let e (k : ℕ × ℕ) := relativeWidth c Γ (x k.2) (Q k.2) m (T k)
         Tendsto (fun k => (Exp.b c (T k)).toReal / r k.2) F (𝓝 0) ∧
         Tendsto e F (𝓝 0) ∧ Tendsto (fun k => s k.1 / e k) F (𝓝 0)) ∧
        WidthReturn c Γ U V r x Q a m p ∧ WidthReturn c Γ U V r x Q a m T ∧
        ∀ ε > (0 : ℝ), ∀ᶠ k in F, ∀ j, 1 ≤ j → j < T k →
          (1 - ε) * s k.1 ≤ Δ k.2 j

end Specs.YeChenExp.LRecordPair
