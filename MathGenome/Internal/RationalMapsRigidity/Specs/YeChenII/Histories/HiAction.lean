import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coverdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs

open Set

namespace YeChenII.HiActionSpec

open HiRescaledSpec LimitSpec RatdefsSpec CoverdefsSpec DegreeDefsSpec

abbrev rescaledFiberDomain_type :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter}, RescaledHistory f u → ℝ → Set ℂ

/-- The component used for the fiber group in each of the two scales. -/
def rescaledFiberDomain_value : rescaledFiberDomain_type := fun h α =>
  match h.terminal with
  | .positiveScale => h.positiveComponent α
  | .smallerScale .. => h.kernel

abbrev affineFiberGroup_type := Set ℂ → (ℂ → ℂ) → Set (ℝ × ℂ)

/-- The real slope and complex intercept of each affine symmetry of the fiber map. -/
def affineFiberGroup_value : affineFiberGroup_type := fun C F =>
  {p | p.1 ≠ 0 ∧ (fun z : ℂ => (p.1 : ℂ) * z + p.2) '' C = C ∧
    EqOn F (fun z => F ((p.1 : ℂ) * z + p.2)) C}

def rescaledFiberGroup_geometry_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u} (α : ℝ),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    (h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀) →
    let C := rescaledFiberDomain_value h α
    let Γ := affineFiberGroup_value C h.F
    (∀ (a b : ℂ), a ≠ 0 → (fun z : ℂ => a * z + b) '' C = C →
      EqOn h.F (fun z => h.F (a * z + b)) C →
      ∃ s : ℝ, (s : ℂ) = a ∧ (s, b) ∈ Γ) ∧
    (1, 0) ∈ Γ ∧
    (∀ p ∈ Γ, ∀ q ∈ Γ, (p.1 * q.1, (p.1 : ℂ) * q.2 + p.2) ∈ Γ) ∧
    (∀ p ∈ Γ, (p.1⁻¹, -(p.1 : ℂ)⁻¹ * p.2) ∈ Γ) ∧
    IsDiscrete Γ ∧
    (∀ p ∈ Γ, ∀ z ∈ C,
      0 < planeCoveringRadius C z ∧
      |p.1| = planeCoveringRadius C ((p.1 : ℂ) * z + p.2) / planeCoveringRadius C z) ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ C →
      {p ∈ Γ | ∃ z ∈ K, (p.1 : ℂ) * z + p.2 ∈ K}.Finite)

def rescaledFiberGroup_fibers_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u} (α : ℝ),
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    (h.terminal = .positiveScale → ‖h.F 0‖ < α ∧ α < h.α₀) →
    let C := rescaledFiberDomain_value h α
    let Γ := affineFiberGroup_value C h.F
    (∀ z ∈ C, ∀ w ∈ C, h.F z = h.F w →
      (∃ p ∈ Γ, (p.1 : ℂ) * z + p.2 = w) ∧
      planeLocalDegree h.F z = planeLocalDegree h.F w) ∧
    (∀ z ∈ C, deriv h.F z = 0 ↔ ((-1 : ℝ), z + z) ∈ Γ)

end YeChenII.HiActionSpec
