import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMaps
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMeasure

noncomputable section
open TopologicalSpace
open Filter
open scoped ContDiff ENNReal Topology
namespace A056.SmoothPushSpec

def cutoff : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q},
    CompactNormal T → ∀ U : Opens (E N), currentSupport T ⊆ U →
    ContDiffOn ℝ ∞ f U → ∃ χ, IsPushCutoff T f χ

def independent : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q}
    {χ ψ : E N → ℝ}, CompactNormal T → IsPushCutoff T f χ → IsPushCutoff T f ψ →
    smoothPushPairing T f χ = smoothPushPairing T f ψ

def push : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q}
    {χ : E N → ℝ}, CompactNormal T → IsPushCutoff T f χ →
    ∃ S, IsSmoothPush T f χ S ∧ CompactNormal S

def support : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q}
    {χ : E N → ℝ} {S}, CompactNormal T → IsSmoothPush T f χ S →
    currentSupport S ⊆ f '' currentSupport T

def boundary : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q}
    {χ : E N → ℝ} {S}, CompactNormal T → IsSmoothPush T f χ S →
    IsSmoothPush (currentBoundary T) f χ (currentBoundary S)

def mass : Prop :=
  ∀ {N q : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q}
    {χ : E N → ℝ} {S} {L : ℝ}, CompactNormal T → IsSmoothPush T f χ S →
    0 ≤ L → (∀ x ∈ currentSupport T, ‖fderiv ℝ f x‖ ≤ L) →
    currentMass S ≤ ENNReal.ofReal L ^ m.toNat * currentMass T

def composition : Prop :=
  ∀ {N q r : ℕ} {m : ℤ} {T : AmbientCurrent N m} {f : E N → E q} {g : E q → E r}
    {χ θ : E N → ℝ} {ψ : E q → ℝ} {S R}, CompactNormal T → IsSmoothPush T f χ S →
    IsSmoothPush S g ψ R → IsPushCutoff T (g ∘ f) θ →
    (∀ x ∈ currentSupport T, ∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ g y) → IsSmoothPush T (g ∘ f) θ R

def interval : Prop :=
  ∀ {N : ℕ} {m : ℤ} {T : AmbientCurrent N m}, CompactNormal T →
    ∃ P, IsIntervalProduct T P ∧ CompactNormal P ∧
      currentSupport P ⊆ {z | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ currentSupport T, timeSlice s x = z}

def interval_boundary : Prop :=
  ∀ {N : ℕ} {m : ℤ} {T : AmbientCurrent N m} {P}, CompactNormal T →
    IsIntervalProduct T P → ∀ {χ₀ χ₁ : E N → ℝ} {S₀ S₁},
    IsSmoothPush T (timeSlice 0) χ₀ S₀ → IsSmoothPush T (timeSlice 1) χ₁ S₁ →
    ∀ α : AmbientTest (N+1) m, P (formD ⊤ m α) = S₁ α - S₀ α -
      intervalPairing (currentBoundary T)
        (Eq.mpr (congrArg (AmbientTest (N+1)) (sub_add_cancel m 1)) α)

end A056.SmoothPushSpec
