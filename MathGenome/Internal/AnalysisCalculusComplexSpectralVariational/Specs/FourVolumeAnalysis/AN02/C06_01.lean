import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.Compact

open Filter Set Topology

namespace Specs.FourVolumeAnalysis.AN02

def compact_extrema : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ},
    IsCompact S → S.Nonempty → ContinuousOn f S →
    ∃ a ∈ S, ∃ b ∈ S, ∀ x ∈ S, f a ≤ f x ∧ f x ≤ f b

def interior_extremum_derivative : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {a : E} {A : E →L[ℝ] ℝ},
    IsOpen S → a ∈ S → HasFDerivAt f A a → IsLocalExtrOn f S a → A = 0

def feasible_curve_stationary : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {a : E} {A : E →L[ℝ] ℝ}
    {γ : ℝ → E} {v : E}, HasFDerivAt f A a → IsLocalExtrOn f S a →
    γ 0 = a → HasDerivAt γ v 0 → (∀ᶠ t in 𝓝 0, γ t ∈ S) → A v = 0

def feasible_right_curve_min : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {a : E} {A : E →L[ℝ] ℝ}
    {γ : ℝ → E} {v : E}, HasFDerivAt f A a → IsLocalMinOn f S a →
    γ 0 = a → HasDerivWithinAt γ v (Ici 0) 0 →
    (∀ᶠ t in 𝓝[Ici 0] 0, γ t ∈ S) → 0 ≤ A v

def feasible_right_curve_max : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {a : E} {A : E →L[ℝ] ℝ}
    {γ : ℝ → E} {v : E}, HasFDerivAt f A a → IsLocalMaxOn f S a →
    γ 0 = a → HasDerivWithinAt γ v (Ici 0) 0 →
    (∀ᶠ t in 𝓝[Ici 0] 0, γ t ∈ S) → A v ≤ 0

end Specs.FourVolumeAnalysis.AN02
