import MathGenome.Internal.RealAnalysis.D11.Ch18.RadonPredicates
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.RCLike.Basic

open Set MeasureTheory Filter
open scoped ENNReal Topology CompactlySupported ZeroAtInfty
universe u v

namespace Specs.JointAnalysis.AN03.Radon

def radon_iff : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (μ : @Measure X (borel X)), D11.Ch18.isRadon μ ↔
    (∀ K, IsCompact K → μ K < ∞) ∧
    (∀ E, MeasurableSet[borel X] E →
      μ E = ⨅ (U : Set X) (_ : E ⊆ U) (_ : IsOpen U), μ U) ∧
    (∀ U, IsOpen U → μ U = ⨆ (K : Set X) (_ : K ⊆ U) (_ : IsCompact K), μ K)

def cc_iff : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {𝕂 : Type v} [RCLike 𝕂] (f : X → 𝕂),
    (∃ g : C_c(X, 𝕂), ⇑g = f) ↔ Continuous f ∧ IsCompact (closure {x | f x ≠ 0})

def vanishes_iff : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {𝕂 : Type v} [RCLike 𝕂] (f : X → 𝕂),
    Continuous f → (Tendsto f (cocompact X) (𝓝 0) ↔
      ∀ t : ℝ, 0 < t → IsCompact {x | t ≤ ‖f x‖})

def c0_iff : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {𝕂 : Type v} [RCLike 𝕂] (f : X → 𝕂),
    (∃ g : C₀(X, 𝕂), ⇑g = f) ↔ Continuous f ∧
      ∀ t : ℝ, 0 < t → IsCompact {x | t ≤ ‖f x‖}

def c0_complete : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {𝕂 : Type v} [RCLike 𝕂], CompleteSpace C₀(X, 𝕂)

def c0_norm : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {𝕂 : Type v} [RCLike 𝕂] (f : C₀(X, 𝕂)),
    ‖f‖ = ⨆ x, ‖f x‖

def ccSupNormType :=
  ∀ {X : Type u} [TopologicalSpace X] {𝕂 : Type v} [RCLike 𝕂], C_c(X, 𝕂) → ℝ

noncomputable def ccSupNormValue {X : Type u} [TopologicalSpace X]
    {𝕂 : Type v} [RCLike 𝕂] (f : C_c(X, 𝕂)) : ℝ := ‖(f : C₀(X, 𝕂))‖

def cc_norm : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {𝕂 : Type v} [RCLike 𝕂] (f : C_c(X, 𝕂)),
    ccSupNormValue f = ⨆ x, ‖f x‖

end Specs.JointAnalysis.AN03.Radon
