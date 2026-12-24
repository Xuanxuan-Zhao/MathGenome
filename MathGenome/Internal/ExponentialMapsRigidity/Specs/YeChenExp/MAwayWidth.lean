import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MInverseRadius
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CShift
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

open Filter Function
open scoped ENNReal Topology

namespace Specs.YeChenExp.MAwayWidth

open Base CInverse CPuzzleDef CHeightDef CWidthDef CEnergyDef Exp Julia MInverseRadius

/-- A segment staying a definite distance from the omitted value, with its
terminal mark outside the chosen puzzle boundary. -/
def AwaySegment (c : ℂ) (Γ : Set ℂ) (δ : ℝ) (z : ℂ) (n : ℕ) : Prop :=
  (f c)^[n] z ∉ Γ ∧ ∀ j ≤ n, δ ≤ ‖(f c)^[j] z‖

/-- Uniform bounds on the heights and the capped inverse radius at base depth zero. -/
def awayWidthBounds_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (δ : ℝ),
    PuzzleBoundary c Γ → CentralOrbitAvoids c Γ → 0 ∈ J c → 0 < δ →
    ∃ M κ : ℝ, 0 ≤ M ∧ 0 < κ ∧
      (∀ (z : ℂ) (n : ℕ), AwaySegment c Γ δ z n →
        (∀ i ≤ n, lagHeight c Γ z n 0 i ≤ ENNReal.ofReal M) ∧
        ENNReal.ofReal (min 1 (κ * additiveWidth c Γ z n 0 n)) ≤
          truncatedInverseRadius c n z) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (z : ℂ) (n : ℕ), AwaySegment c Γ δ z n →
        ∀ i, N ≤ i → i ≤ n → lagHeight c Γ z n 0 i ≤ ENNReal.ofReal ε)

/-- The entire band of widths between twice and four times the endpoint bound
has a preceding lag tending to infinity and asymptotic energy (6\log 2). -/
def AwayWidthCrossingOn (F : Filter ℕ) : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (δ C : ℝ),
    PuzzleBoundary c Γ → CentralOrbitAvoids c Γ → 0 ∈ J c → 0 < δ → 0 < C →
    ∀ (z : ℕ → ℂ) (n : ℕ → ℕ) (e : ℕ → ℝ),
    let W := fun k => additiveWidth c Γ (z k) (n k) 0
    (∀ᶠ k in F, AwaySegment c Γ δ (z k) (n k) ∧ 0 < e k ∧ e k ≤ C ∧
      W k (n k) ≤ C * e k) →
    Tendsto (fun k => W k 0 / e k) F atTop →
    ∃ a b : ℕ → ℕ,
      (∀ᶠ k in F, 1 ≤ a k ∧ a k ≤ b k ∧ b k < n k ∧
        4 * C * e k < W k (a k - 1) ∧
        ∀ i, (i ≤ n k ∧ 2 * C * e k ≤ W k i ∧ W k i ≤ 4 * C * e k) ↔
          i ∈ Finset.Icc (a k) (b k)) ∧
      Tendsto (fun k => a k - 1) F atTop ∧
      Tendsto (fun k => intervalEnergy c Γ (z k) (n k) 0 (a k) (b k))
        F (𝓝 (6 * Real.log 2))

/-- Width crossing along the given filter, with all eventual statements and
limits taken along that same filter. -/
def awayWidthCrossingAlong_type : Prop :=
  ∀ F : Filter ℕ, AwayWidthCrossingOn F

/-- The ordinary-limit width crossing. -/
def awayWidthCrossing_type : Prop := AwayWidthCrossingOn atTop

/-- Marked forward and inverse returns along a fixed filter at disk radius `r`.
The endpoint bound may be given in widths or in capped inverse radii. -/
def AwayWidthReturnsOn (F : Filter ℕ) (c : ℂ) (Γ : Set ℂ) (δ C r : ℝ) : Prop :=
  ∀ (z : ℕ → ℂ) (n : ℕ → ℕ) (e : ℕ → ℝ),
  let ξ := fun k => (f c)^[n k] (z k)
  let W := fun k => additiveWidth c Γ (z k) (n k) 0
  let s := fun k => (truncatedInverseRadius c (n k) (z k)).toReal
  (∀ᶠ k in F, AwaySegment c Γ δ (z k) (n k) ∧ 0 < e k ∧ e k ≤ C) →
  Tendsto (fun k => W k 0 / e k) F atTop →
  ((∀ᶠ k in F, W k (n k) ≤ C * e k) ∨
    (Tendsto s F (𝓝 0) ∧ ∀ᶠ k in F, s k ≤ C * e k)) →
  ∃ (d : ℕ → ℕ) (h : ℕ → ℂ → ℂ),
    (∀ᶠ k in F, 1 ≤ d k ∧ d k ≤ n k ∧
      IsLagInverse c (lagPiece c Γ (z k) (n k) 0 (d k)) (d k)
        ((f c)^[n k - d k] (z k)) (additiveTerminal (ξ k)) (r * e k) (h k)) ∧
    Tendsto (fun k => (d k : ℝ) / (n k : ℝ)) F (𝓝 0) ∧
    TendstoLocallyUniformlyOn
      (fun k v => ((f c)^[d k] (ξ k + (e k : ℂ) * v) - ξ k) / (e k : ℂ))
      id F (disk 0 r) ∧
    TendstoLocallyUniformlyOn
      (fun k v => (h k ((e k : ℂ) * v) - ξ k) / (e k : ℂ))
      id F (disk 0 r)

/-- The disk radius is uniform over histories and filters. A free ultrafilter
on the sequence index is included via its underlying filter refining `atTop`. -/
def awayWidthReturnAlong_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (δ C : ℝ),
    PuzzleBoundary c Γ → CentralOrbitAvoids c Γ → 0 ∈ J c → 0 < δ → 0 < C →
    ∃ r : ℝ, 0 < r ∧ ∀ F : Filter ℕ, F ≤ atTop → AwayWidthReturnsOn F c Γ δ C r

/-- The ordinary-limit marked return. -/
def awayWidthReturn_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (δ C : ℝ),
    PuzzleBoundary c Γ → CentralOrbitAvoids c Γ → 0 ∈ J c → 0 < δ → 0 < C →
    ∃ r : ℝ, 0 < r ∧ AwayWidthReturnsOn atTop c Γ δ C r

end Specs.YeChenExp.MAwayWidth
