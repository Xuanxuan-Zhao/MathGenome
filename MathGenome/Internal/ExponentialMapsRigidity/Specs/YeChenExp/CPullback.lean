import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits

open Filter Set MeasureTheory

namespace Specs.YeChenExp.CPullback

open Specs.YeChenExp.Base (planeArea UnivalentOn)
open Specs.YeChenExp.Field (LocallyL1ConvergesOn pullback)
open Specs.YeChenExp.Limits (HolomorphicConvergesOn)

/-- Compact-local continuity of coefficient pullback, including the critical
points of a nonconstant holomorphic limit. -/
def pullback_locallyL1_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) [l.NeBot] (O W : ι → Set ℂ) (D V : Set ℂ)
    (G : ι → ℂ → ℂ) (g : ℂ → ℂ) (ν : ι → ℂ → ℂ) (μ : ℂ → ℂ),
    D12Complex.IsDomain D → (∃ x ∈ D, ∃ y ∈ D, g x ≠ g y) →
    HolomorphicConvergesOn l O D G g →
    IsOpen V → MapsTo g D V →
    LocallyL1ConvergesOn l W V ν μ →
    (∀ᶠ i in l, ∀ᵐ w ∂planeArea.restrict (W i), ‖ν i w‖ ≤ 1) →
    LocallyL1ConvergesOn l O D (fun i => pullback (G i) (ν i)) (pullback g μ)

/-- For a locally conformal limit, local L¹ convergence alone suffices. This
includes the case of a continuous limiting coefficient. -/
def pullback_locallyL1_of_conformal_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) [l.NeBot] (O W : ι → Set ℂ) (D V : Set ℂ)
    (G : ι → ℂ → ℂ) (g : ℂ → ℂ) (ν : ι → ℂ → ℂ) (μ : ℂ → ℂ),
    HolomorphicConvergesOn l O D G g →
    (∀ z ∈ D, deriv g z ≠ 0) → IsOpen V → MapsTo g D V →
    LocallyL1ConvergesOn l W V ν μ →
    LocallyL1ConvergesOn l O D (fun i => pullback (G i) (ν i)) (pullback g μ)

/-- Coefficients pulled back by the persisting inverse branches converge on
the fixed disk of those branches. -/
def inverse_pullback_locallyL1_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) [l.NeBot] (O W : ι → Set ℂ) (D V : Set ℂ)
    (G : ι → ℂ → ℂ) (g : ℂ → ℂ) (ν : ι → ℂ → ℂ) (μ : ℂ → ℂ) (z : ℂ),
    HolomorphicConvergesOn l O D G g → z ∈ D → deriv g z ≠ 0 →
    IsOpen V → z ∈ V → LocallyL1ConvergesOn l W V ν μ →
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ Metric.closedBall z r ⊆ D ∩ V ∧
    ∃ (k : ℂ → ℂ) (K : ι → ℂ → ℂ),
      UnivalentOn (Metric.ball z r) g ∧
      MapsTo k (Metric.ball (g z) s) (Metric.ball z r) ∧
      RightInvOn k g (Metric.ball (g z) s) ∧ k (g z) = z ∧
      (∀ᶠ i in l, Metric.closedBall z r ⊆ O i ∧ UnivalentOn (Metric.ball z r) (G i) ∧
        MapsTo (K i) (Metric.ball (g z) s) (Metric.ball z r) ∧
        RightInvOn (K i) (G i) (Metric.ball (g z) s)) ∧
      HolomorphicConvergesOn l (fun _ => Metric.ball (g z) s) (Metric.ball (g z) s) K k ∧
      LocallyL1ConvergesOn l (fun _ => Metric.ball (g z) s) (Metric.ball (g z) s)
        (fun i => pullback (K i) (ν i)) (pullback k μ)

/-- The pullback equation in a conformal chart is equivalent to the target
equation modulo planar null sets. A locally conformal coordinate change is
covered by restricting to its biholomorphic charts. -/
def coordinate_invariance_type : Prop :=
  ∀ (U V : Set ℂ) (h k f g μ : ℂ → ℂ),
    D12Complex.BiholomorphicPair U V h k →
    D12Complex.HolomorphicOn U f → MapsTo f U U →
    D12Complex.HolomorphicOn V g → MapsTo g V V →
    EqOn (h ∘ f) (g ∘ h) U →
    (pullback g μ =ᵐ[planeArea.restrict V] μ ↔
      pullback f (pullback h μ) =ᵐ[planeArea.restrict U] pullback h μ)

/-- Invariance equations on the approximating domains pass to the limit
where both the coefficients and their pullbacks converge locally in L¹. -/
def ae_invariance_of_locallyL1_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) [l.NeBot] (O W : ι → Set ℂ) (D V : Set ℂ)
    (G : ι → ℂ → ℂ) (g : ℂ → ℂ) (ν : ι → ℂ → ℂ) (μ : ℂ → ℂ),
    IsOpen D → D ⊆ V →
    LocallyL1ConvergesOn l W V ν μ →
    LocallyL1ConvergesOn l O D (fun i => pullback (G i) (ν i)) (pullback g μ) →
    (∀ᶠ i in l, pullback (G i) (ν i) =ᵐ[planeArea.restrict (O i ∩ W i)] ν i) →
    pullback g μ =ᵐ[planeArea.restrict D] μ

end Specs.YeChenExp.CPullback
