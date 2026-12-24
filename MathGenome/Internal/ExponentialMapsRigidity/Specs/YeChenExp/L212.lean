import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLiftData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M162

open Filter Set
open scoped ENNReal

namespace Specs.YeChenExp.L212

open CPuzzleDef LLiftData M162

/-- The inverse through the first-entry marks, on each fixed-radius ball. -/
def FirstEntryContinuation {ι : Type} (l : Ultrafilter ι) (param : ℂ)
    (D : ι → Set ℂ) (x z : ι → ℂ) (k : ι → ℕ) : Prop :=
  ∀ K : ℝ, ∀ᶠ i in l.toFilter, ∃ J, IsMarkedInverse param (k i)
    (Geometry.hyperbolicBall (D i) (z i) (ENNReal.ofReal K)) (z i) (x i) J

def parabolic_first_entry_continuation_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {param : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ}
    {r : ι → ℝ} {chart : ι → ℂ → ℂ} {p q d k : ι → ℕ} {mark : ℂ}
    {P Pinv : ℂ → ℂ} {a b α γ X c₀ : ℝ} {U V : Set ℂ}
    {c x z : ι → ℂ} {φ ψ : ι → ℂ → ℂ},
    ParabolicLiftSetup l param μ r chart p q d mark P Pinv a b α γ X U V c φ ψ →
    PuzzleBoundary param Γ →
    let D := fun i => liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X
    FirstLiftEntryData l param μ E D r c₀ x z k →
    FirstEntryContinuation l param D x z k

def affine_first_entry_continuation_type : Prop :=
  ∀ {ι : Type} {l : Ultrafilter ι} {param : ℂ} {μ : ℂ → ℂ} {Γ E : Set ℂ}
    {r : ι → ℝ} {chart : ι → ℂ → ℂ} {p q k : ι → ℕ}
    {ζ ξ Z₀ : ι → ℂ} {s : ι → ℝ} {a b α γ X σ c₀ : ℝ} {U V : Set ℂ}
    {c x z : ι → ℂ} {φ ψ : ι → ℂ → ℂ},
    AffineLiftSetup l param μ r chart p q ζ ξ Z₀ s a b α γ X σ U V c φ ψ →
    PuzzleBoundary param Γ →
    let D := fun i => liftDisk (Exp.f param) (chart i) U V (p i) (q i) a b X
    FirstLiftEntryData l param μ E D r c₀ x z k →
    FirstEntryContinuation l param D x z k

end Specs.YeChenExp.L212
