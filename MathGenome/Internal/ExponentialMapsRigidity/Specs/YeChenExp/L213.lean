import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLiftNormalization
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLiftLocal

noncomputable section

open Filter Set
open scoped ContDiff ENNReal Function Topology

namespace Specs.YeChenExp.L213

open Base CDepthDef CReturnDef CPuzzleDef LLiftData LLiftNormalization
open CLiftLocal (horizontalStretch radialStretch)

/-- A neighborhood of the marked coordinate with compact closure in the right
half-plane. In particular this includes the prescribed open rectangles. -/
def StretchNeighborhood (R : Set ℂ) : Prop :=
  IsOpen R ∧ (1 : ℂ) ∈ R ∧ IsCompact (closure R) ∧ closure R ⊆ depthHalfPlane

/-- The endpoint map near the marked source point, with the disk and entry time
fixed. Its paths start at the nearby source points and project to their radial
segments in the disk. -/
def LocalRadialStretch (N : ℝ) (U : Set ℂ) (G J F : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ (W : Set ℂ) (K : ℂ → ℂ),
    (1 : ℂ) ∈ W ∧ J 1 = x ∧ D12Complex.BiholomorphicPair W (J '' W) J K ∧
    ContDiffOn ℝ ∞ F (J '' W) ∧
    ∀ y ∈ J '' W,
      F y = J (horizontalStretch N (K y)) ∧
      ∀ t ∈ Icc (1 : ℝ) N,
        J (horizontalStretch t (K y)) ∈ U ∧
        G (J (horizontalStretch t (K y))) = radialStretch t (G y)

/-- The reversed radial path has a unique continuous lift from its marked
endpoint. The parameter on the interval is traversed from N to 1. -/
def ReverseRadialRecovery (N : ℝ) (U : Set ℂ) (G J : ℂ → ℂ) (x : ℂ) : Prop :=
  let u := radialStretch N⁻¹ (G (J (N : ℂ)))
  G x = u ∧
    ∀ P : ℝ → ℂ, ContinuousOn P (Icc 1 N) → MapsTo P (Icc 1 N) U →
      P N = J (N : ℂ) →
      (∀ t ∈ Icc (1 : ℝ) N, G (P t) = radialStretch t u) →
      ∀ t ∈ Icc (1 : ℝ) N, P t = J (t : ℂ)

/-- The lifted stretch, with a common representative giving compatibility on
overlapping rectangles whenever the asserted lift properties hold. -/
def LiftedStretch {ι : Type} (l : Ultrafilter ι) (param : ℂ) (D : ι → Set ℂ)
    (φ ψ : ι → ℂ → ℂ) (H : ι → ℝ) (x z : ι → ℂ) (k T : ι → ℕ) : Prop :=
  let f := Exp.f param
  let Λ := fun i => depthLogChart (φ i) (ψ i) (z i)
  let δ := fun i => depthDelta (φ i) (z i)
  let U := fun i => (f^[k i]) ⁻¹' D i
  let G := fun i => φ i ∘ (f^[k i])
  Tendsto δ l.toFilter (𝓝 0) ∧
  (∀ᶠ i in l.toFilter, 0 < δ i ∧ Λ i 1 = z i) ∧
  ∃ J : ι → ℂ → ℂ,
    (∀ R, StretchNeighborhood R → ∀ᶠ i in l.toFilter,
      J i 1 = x i ∧ UnivalentOn R (J i) ∧
      EqOn ((f^[k i]) ∘ J i) (Λ i) R ∧ UnivalentOn R ((f^[k i + T i]) ∘ J i)) ∧
    ∀ N : ℝ, 1 < N →
      Tendsto (fun i => J i (N : ℂ) - x i) l.toFilter (𝓝 0) ∧
      ∃ F : ι → ℂ → ℂ,
        (∀ᶠ i in l.toFilter,
          depth (D i) (φ i) (H i) ((f^[k i]) (J i (N : ℂ))) =
            ENNReal.ofReal N * depth (D i) (φ i) (H i) (z i) ∧
          LocalRadialStretch N (U i) (G i) (J i) (F i) (x i) ∧
          F i (x i) = J i (N : ℂ) ∧
          Jac (F i) (x i) = N * ‖deriv (J i) (N : ℂ) / deriv (J i) 1‖ ^ 2 ∧
          ReverseRadialRecovery N (U i) (G i) (J i) (x i)) ∧
        Tendsto (fun i => Jac (F i) (x i)) l.toFilter (𝓝 N)

def parabolic_lifted_stretch_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {param : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ}
    {r : ι → ℝ} {chart : ι → ℂ → ℂ} {p q d k : ι → ℕ} {mark : ℂ}
    {P Pinv : ℂ → ℂ} {a b α γ X c₀ : ℝ} {U V : Set ℂ}
    {c x z : ι → ℂ} {φ ψ : ι → ℂ → ℂ} {κ : ℝ≥0∞},
    ParabolicLiftSetup l param μ r chart p q d mark P Pinv a b α γ X U V c φ ψ →
    PuzzleBoundary param Γ →
    let D := fun i => liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X
    FirstLiftEntryData l param μ E D r c₀ x z k →
    LiftDepthLimit l D φ (fun i => returnHeight (p i) (q i) a b) z a b κ →
    LiftedStretch l param D φ ψ (fun i => returnHeight (p i) (q i) a b) x z k (fun i => returnTime (p i) (q i))

def affine_lifted_stretch_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {param : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ}
    {r : ι → ℝ} {chart : ι → ℂ → ℂ} {p q k : ι → ℕ}
    {ζ ξ Z₀ : ι → ℂ} {s : ι → ℝ} {a b α γ X σ c₀ : ℝ} {U V : Set ℂ}
    {c x z : ι → ℂ} {φ ψ : ι → ℂ → ℂ} {κ : ℝ≥0∞},
    AffineLiftSetup l param μ r chart p q ζ ξ Z₀ s a b α γ X σ U V c φ ψ →
    PuzzleBoundary param Γ →
    let D := fun i => liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X
    FirstLiftEntryData l param μ E D r c₀ x z k →
    LiftDepthLimit l D φ (fun i => returnHeight (p i) (q i) a b) z a b κ →
    LiftedStretch l param D φ ψ (fun i => returnHeight (p i) (q i) a b) x z k (fun i => returnTime (p i) (q i))

end Specs.YeChenExp.L213
