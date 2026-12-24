import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSecondWidth
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSmallCrossing
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CRecognize

open Filter Function MeasureTheory Set
open scoped Asymptotics Topology
noncomputable section

namespace Specs.YeChenExp.LCommonShift

open Base CPuzzleDef CWidthDef LEntries Limits LMarkedBranches Scales

/-- The rescaled forward iterate at one index of the iterated limit. -/
def pairIterate (c : ℂ) (r : ℕ → ℝ) (p : ℕ × ℕ) (j : ℕ) : ℂ → ℂ :=
  rescaledIterate c r (fun _ => j) p.2

/-- Conjugation to the chart with center `w` and positive unit `e p`. -/
def widthChartMap (w : ℂ) (e : (ℕ × ℕ) → ℝ)
    (g : (ℕ × ℕ) → ℂ → ℂ) (p : ℕ × ℕ) (z : ℂ) : ℂ :=
  (g p (w + (e p : ℂ) * z) - w) / (e p : ℂ)

/-- A pair of active visits on the crossing, with its coherent branches in
the plane of unit `r`. Their common domain in that plane has radius `ρ * e`. -/
def CrossingBranches (c : ℂ) (Γ : Set ℂ) (r : ℕ → ℝ)
    (m : ℕ) (w : ℂ) (F : Filter (ℕ × ℕ)) (e : (ℕ × ℕ) → ℝ)
    (x : (ℕ × ℕ) → ℂ) (q I D : (ℕ × ℕ) → ℕ)
    (γ : (ℕ × ℕ) → ℕ → ℂ → ℂ) (ρ : ℝ) : Prop :=
  let W p := relativeWidth c Γ (x p) (q p) m
  let a p := rescaledLagPoint c (x p) (r p.2) (q p) 0
  (∀ᶠ p in F,
    1 ≤ I p ∧ 0 < D p ∧ I p + D p ≤ q p ∧
    PuzzleAdmissible c Γ (x p) (q p) m ∧
    PuzzleActive c Γ (x p) (q p) m (I p) ∧
    PuzzleActive c Γ (x p) (q p) m (I p + D p) ∧
    e p / 4 ≤ W p (I p) ∧ W p (I p) ≤ e p / 2 ∧
    e p / 4 ≤ W p (I p + D p) ∧ W p (I p + D p) ≤ e p / 2 ∧
    let B := disk w (ρ * e p)
    a p ∈ B ∧ γ p 0 = id ∧
    (∀ j ≤ I p + D p,
      UnivalentOn B (γ p j) ∧
      γ p j (a p) = rescaledLagPoint c (x p) (r p.2) (q p) j ∧
      MapsTo (fun z => (r p.2 : ℂ) * γ p j z) B
        (lagPiece c Γ (x p) (q p) m j) ∧
      ∀ t ≤ j, EqOn (pairIterate c r p (j - t) ∘ γ p j) (γ p t) B)) ∧
  Tendsto (fun p => (D p : ℝ) / (I p : ℝ)) F (𝓝 0) ∧
  CompactConvergesOn F (fun _ => disk 0 ρ) (disk 0 ρ)
    (widthChartMap w e (fun p => γ p (D p))) id ∧
  CompactConvergesOn F (fun _ => disk 0 ρ) (disk 0 ρ)
    (widthChartMap w e (fun p => pairIterate c r p (D p))) id

/-- Appendix F.5, from the two terminal width bounds through the common
short shift. The lag for the common domains and the common time difference
are the two independent minima. -/
def commonShift_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U V : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ (T : ℕ × ℕ → ℕ),
        let l := freeFilter U
        let F := jointFilter (freeFilter V) l
        let X (p : ℕ × ℕ) := x p.2
        let Q (p : ℕ × ℕ) := orbitFirstEntryTime c r α p.2 (X p)
        let W p := relativeWidth c Γ (X p) (Q p) m
        let e p := W p (T p)
        let a p := rescaledLagPoint c (X p) (r p.2) (Q p) 0
        (∀ h, (fun n => T (h, n)) ∈ effectiveTimes c U r ∧
          ∀ᶠ n in l, 1 ≤ T (h, n) ∧ T (h, n) ≤ Q (h, n)) →
        Tendsto e F (𝓝 0) →
        ∀ (q : ℕ × ℕ → ℕ) (x' : ℕ × ℕ → ℂ) (b : ℝ),
          (∀ p, x' p ∈ E) → 0 < b →
          let a' p := rescaledLagPoint c (x' p) (r p.2) (q p) 0
          let W' p := relativeWidth c Γ (x' p) (q p) m
          (fun p => a' p - w) =o[F] e →
          (∀ᶠ p in F, ∀ i ≤ q p, b * r p.2 ≤ ‖lagPoint c (x' p) (q p) i‖) →
          (∀ᶠ p in F, 0 < e p) ∧ (fun p => a p - w) =o[F] e ∧
          (fun p => W p (Q p)) =o[F] e ∧ (fun p => W' p (q p)) =o[F] e ∧
          (∀ᶠ p in F,
            (∀ i, 1 ≤ i → i ≤ Q p →
              min b (α / 2) * r p.2 ≤ ‖lagPoint c (X p) (Q p) i‖) ∧
            (∀ i, 1 ≤ i → i ≤ q p →
              min b (α / 2) * r p.2 ≤ ‖lagPoint c (x' p) (q p) i‖)) ∧
          ∃ (I₁ D₁ I₂ D₂ : (ℕ × ℕ) → ℕ)
            (γ γ' : (ℕ × ℕ) → ℕ → ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧
            CrossingBranches c Γ r m w F e X Q I₁ D₁ γ ρ ∧
            CrossingBranches c Γ r m w F e x' q I₂ D₂ γ' ρ ∧
            let k p := min (I₁ p) (I₂ p)
            let d p := min (D₁ p) (D₂ p)
            CompactConvergesOn F (fun _ => disk 0 ρ) (disk 0 ρ)
              (widthChartMap w e (fun p => pairIterate c r p (d p))) id ∧
            CompactConvergesOn F (fun _ => disk 0 ρ) (disk 0 ρ)
              (widthChartMap w e (fun p => γ p (d p))) id ∧
            ∀ᶠ p in F,
              0 < d p ∧ d p < k p ∧
              e p / 4 ≤ W p (k p) ∧ e p / 4 ≤ W' p (k p) ∧
              min (W p (k p)) (W' p (k p)) ≤ e p / 2 ∧
              let B := disk w (ρ * e p)
              (∀ j ≤ d p, EqOn (γ p j) (γ' p j) B) ∧
              ∀ j ≤ k p - d p,
                EqOn (γ p (j + d p)) (γ p j ∘ γ p (d p)) B ∧
                EqOn (γ' p (j + d p)) (γ' p j ∘ γ p (d p)) B

end Specs.YeChenExp.LCommonShift
