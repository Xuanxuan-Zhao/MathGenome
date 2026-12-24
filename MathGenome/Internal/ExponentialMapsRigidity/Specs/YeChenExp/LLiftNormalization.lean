import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L212
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLogStep
import Mathlib.NumberTheory.Real.Irrational

noncomputable section

open Filter Set
open scoped ENNReal Function Topology

namespace Specs.YeChenExp.LLiftNormalization

open Base CDepthDef CLogStep CReturnDef CPuzzleDef Specs.YeChenExp.Field LLiftData Limits M162

/-- The positive limiting depth, with irrationality required at finite depth. -/
def LiftDepthLimit {ι : Type} (l : Ultrafilter ι) (D : ι → Set ℂ)
    (φ : ι → ℂ → ℂ) (H : ι → ℝ) (z : ι → ℂ) (a b : ℝ) (κ : ℝ≥0∞) : Prop :=
  0 < κ ∧ Tendsto (fun i => depth (D i) (φ i) (H i) (z i)) l.toFilter (𝓝 κ) ∧
    (κ ≠ ∞ → Irrational (a / b))

/-- The marked inverse lifts on an exhaustion by subdisks and their normalized
limits in the disk and logarithmic half-plane coordinates. -/
def LiftNormalization {ι : Type} (l : Ultrafilter ι) (param : ℂ) (μ : ℂ → ℂ)
    (φ ψ : ι → ℂ → ℂ) (x z : ι → ℂ) (k T : ι → ℕ) : Prop :=
  ∃ (s : ι → ℝ) (L : ι → ℂ → ℂ) (Q : ℂ → ℂ) (ω A B : ℂ),
    let O := fun i => Metric.ball (0 : ℂ) (s i)
    let Ψ := fun i => depthNormalizedChart (φ i) (ψ i) (z i)
    let C := fun i => logarithmicCayley (φ i) (z i)
    let g := fun i w => (L i w - x i) / deriv (L i) 0
    (∀ᶠ i in l.toFilter,
      0 < s i ∧ s i < 1 ∧ L i 0 = x i ∧ UnivalentOn (O i) (L i) ∧
      EqOn ((Exp.f param)^[k i] ∘ L i) (Ψ i) (O i) ∧
      UnivalentOn (O i) ((Exp.f param)^[k i + T i] ∘ L i)) ∧
    Tendsto s l.toFilter (𝓝 1) ∧ Tendsto (fun i => deriv (L i) 0) l.toFilter (𝓝 0) ∧
    UnivalentOn unitDisk Q ∧ Q 0 = 0 ∧ deriv Q 0 = 1 ∧ ‖ω‖ = 1 ∧
    Tendsto (fun i => μ (x i) * (starRingEnd ℂ (deriv (L i) 0) / deriv (L i) 0))
      l.toFilter (𝓝 ω) ∧
    CompactConvergesOn l.toFilter O unitDisk g Q ∧
    LocallyL1ConvergesOn l.toFilter (fun _ => unitDisk) unitDisk
      (fun i => pullback (Ψ i) μ) (fun w => ω * (starRingEnd ℂ (deriv Q w) / deriv Q w)) ∧
    Tendsto (fun i => depthRadius (φ i) (z i)) l.toFilter (𝓝 1) ∧
    Tendsto (fun i => depthDelta (φ i) (z i)) l.toFilter (𝓝 0) ∧
    (∀ᶠ i in l.toFilter, 0 < depthRadius (φ i) (z i) ∧ C i 1 = 0) ∧
    A ≠ 0 ∧ EqOn (Q ∘ depthCayley) (fun V => A * V + B) depthHalfPlane ∧
    ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ depthHalfPlane →
      (∀ᶠ i in l.toFilter, MapsTo (C i) K (O i)) ∧
      TendstoUniformlyOn (fun i => g i ∘ C i) (Q ∘ depthCayley) l.toFilter K ∧
      TendstoUniformlyOn (fun i => deriv (g i ∘ C i)) (deriv (Q ∘ depthCayley))
        l.toFilter K

def parabolic_lift_normalization_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {param : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ}
    {r : ι → ℝ} {chart : ι → ℂ → ℂ} {p q d k : ι → ℕ} {mark : ℂ}
    {P Pinv : ℂ → ℂ} {a b α γ X c₀ : ℝ} {U V : Set ℂ}
    {c x z : ι → ℂ} {φ ψ : ι → ℂ → ℂ} {κ : ℝ≥0∞},
    ParabolicLiftSetup l param μ r chart p q d mark P Pinv a b α γ X U V c φ ψ →
    PuzzleBoundary param Γ →
    let D := fun i => liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X
    FirstLiftEntryData l param μ E D r c₀ x z k →
    LiftDepthLimit l D φ (fun i => returnHeight (p i) (q i) a b) z a b κ →
    LiftNormalization l param μ φ ψ x z k (fun i => returnTime (p i) (q i))

def affine_lift_normalization_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {param : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ}
    {r : ι → ℝ} {chart : ι → ℂ → ℂ} {p q k : ι → ℕ}
    {ζ ξ Z₀ : ι → ℂ} {s : ι → ℝ} {a b α γ X σ c₀ : ℝ} {U V : Set ℂ}
    {c x z : ι → ℂ} {φ ψ : ι → ℂ → ℂ} {κ : ℝ≥0∞},
    AffineLiftSetup l param μ r chart p q ζ ξ Z₀ s a b α γ X σ U V c φ ψ →
    PuzzleBoundary param Γ →
    let D := fun i => liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X
    FirstLiftEntryData l param μ E D r c₀ x z k →
    LiftDepthLimit l D φ (fun i => returnHeight (p i) (q i) a b) z a b κ →
    LiftNormalization l param μ φ ψ x z k (fun i => returnTime (p i) (q i))

end Specs.YeChenExp.LLiftNormalization
