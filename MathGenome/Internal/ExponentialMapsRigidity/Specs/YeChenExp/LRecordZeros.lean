import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordCommute

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Specs.YeChenExp.LRecordZeros

open Base CPuzzleDef CWidthDef LEntries LMarkedBranches Limits Scales

open LRecordCommute

/-- With a nonidentity limit, the isolated fixed points are eventually simple,
are fixed individually by the earlier forward iterate, and cancel in the quotient. -/
def RecordZeroControl (F : Filter (ℕ × ℕ)) (s : ℝ)
    (G A : (ℕ × ℕ) → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
  ∃ (t : ℝ) (N : ℕ) (Z : (ℕ × ℕ) → Finset ℂ) (H : (ℕ × ℕ) → ℂ → ℂ),
    0 < t ∧ t < s ∧ 0 < N ∧ N = analyticOrderNatAt (fun z => g z - z) 0 ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) t, g z = z ↔ z = 0) ∧
    (∀ᶠ p in F, (Z p).card = N ∧
      (∀ z, z ∈ Z p ↔ z ∈ disk 0 t ∧ G p z = z) ∧
      (∀ z ∈ Z p, deriv (G p) z ≠ 1 ∧ A p z = z) ∧
      D12Complex.HolomorphicOn (disk 0 t) (H p) ∧
      ContinuousOn (H p) (Metric.closedBall 0 t) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) t, H p z * (G p z - z) = A p z - z)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ p in F, ∀ z ∈ Z p, ‖z‖ < ε) ∧
    TendstoUniformlyOn H (fun _ => 0) F (Metric.closedBall 0 t)

/-- The fixed-point and quotient step in the closest-return argument. -/
def closestReturnZeroControl_type : Prop :=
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
      ∃ (ρ : ℕ → ℕ → ℝ) (h : ℕ → ℕ → ℂ → ℂ)
        (d : ℕ × ℕ → ℕ) (R s M : ℝ) (g : ℂ → ℂ),
        0 < s ∧ s ≤ R ∧ 0 < M ∧
        let G (p : ℕ × ℕ) := recordInverse (r p.2) (e p) (a p.2) (h p.2)
        let A (p : ℕ × ℕ) := recordForward c (r p.2) (e p) (a p.2)
        (∀ᶠ n in freeFilter U, IsRelativeBranchHistory c Γ (x n) (Q n) m (ρ n) (h n)) ∧
        (∀ᶠ p in F, 0 < e p ∧ 1 ≤ d p ∧ d p < l p ∧
          UnivalentOn (disk 0 R) (G p (l p)) ∧
          ‖deriv (G p (l p)) 0‖ ≤ M ∧
          EqOn (A p (l p) ∘ G p (l p)) id (disk 0 R)) ∧
        Tendsto (fun p => G p (l p) 0) F (𝓝 0) ∧
        D12Complex.HolomorphicOn (disk 0 R) g ∧
        CompactConvergesOn F (fun _ => disk 0 R) (disk 0 R) (fun p => G p (l p)) g ∧
        CompactConvergesOn F (fun _ => disk 0 s) (disk 0 s) (fun p => G p (d p)) id ∧
        CompactConvergesOn F (fun _ => disk 0 s) (disk 0 s) (fun p => A p (d p)) id ∧
        (∀ᶠ p in F,
          EqOn (G p (l p)) (G p (l p - d p) ∘ G p (d p)) (disk 0 s) ∧
          EqOn (A p (d p) ∘ G p (l p)) (G p (l p - d p)) (disk 0 s) ∧
          EqOn (G p (l p) ∘ A p (d p)) (G p (l p - d p)) (disk 0 s)) ∧
        (¬ EqOn g id (disk 0 R) →
          RecordZeroControl F s (fun p => G p (l p)) (fun p => A p (d p)) g)

end Specs.YeChenExp.LRecordZeros
