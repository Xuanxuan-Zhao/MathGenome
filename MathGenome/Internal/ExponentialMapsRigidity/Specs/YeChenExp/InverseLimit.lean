import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Limits
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Filter Set
open scoped Topology
open Specs.YeChenExp.Base (UnivalentOn)
open Specs.YeChenExp.Limits (HolomorphicConvergesOn CompactConvergesOn)

namespace Specs.YeChenExp.InverseLimit

/-- A regular inverse branch persists on a fixed target disk, with its image in an
arbitrarily small source neighborhood and with convergence of all complex derivatives. -/
def regularInverseGermConvergence_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) [l.NeBot] (O : ι → Set ℂ) (D : Set ℂ)
    (f : ι → ℂ → ℂ) (F : ℂ → ℂ) (z : ℂ) (N : Set ℂ),
    HolomorphicConvergesOn l O D f F → z ∈ D → deriv F z ≠ 0 →
    IsOpen N → z ∈ N →
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ Metric.closedBall z r ⊆ D ∩ N ∧
    ∃ (g : ℂ → ℂ) (G : ι → ℂ → ℂ),
      UnivalentOn (Metric.ball z r) F ∧
      MapsTo g (Metric.ball (F z) s) (Metric.ball z r) ∧
      RightInvOn g F (Metric.ball (F z) s) ∧
      g (F z) = z ∧
      (∀ᶠ i in l, Metric.closedBall z r ⊆ O i ∧ UnivalentOn (Metric.ball z r) (f i) ∧
        MapsTo (G i) (Metric.ball (F z) s) (Metric.ball z r) ∧
        RightInvOn (G i) (f i) (Metric.ball (F z) s)) ∧
      HolomorphicConvergesOn l (fun _ => Metric.ball (F z) s) (Metric.ball (F z) s) G g ∧
      (∀ k : ℕ, CompactConvergesOn l (fun _ => Metric.ball (F z) s) (Metric.ball (F z) s)
        (fun i => iteratedDeriv k (G i)) (iteratedDeriv k g))

/-- Compact-open convergence can be evaluated at converging targets. If the targets
are images of converging source marks, the inverse branches recover those marks. -/
def markedInverseGermConvergence_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) [l.NeBot] (O : ι → Set ℂ) (D : Set ℂ)
    (f : ι → ℂ → ℂ) (F : ℂ → ℂ) (z : ℂ) (x y : ι → ℂ),
    HolomorphicConvergesOn l O D f F → z ∈ D → deriv F z ≠ 0 →
    Tendsto x l (𝓝 z) → Tendsto y l (𝓝 (F z)) →
    ∃ s : ℝ, 0 < s ∧ ∃ (g : ℂ → ℂ) (G : ι → ℂ → ℂ),
      g (F z) = z ∧
      HolomorphicConvergesOn l (fun _ => Metric.ball (F z) s) (Metric.ball (F z) s) G g ∧
      Tendsto (fun i => f i (x i)) l (𝓝 (F z)) ∧
      (∀ᶠ i in l, RightInvOn (G i) (f i) (Metric.ball (F z) s) ∧
        y i ∈ Metric.ball (F z) s ∧ f i (x i) ∈ Metric.ball (F z) s ∧
        G i (f i (x i)) = x i) ∧
      ∀ k : ℕ, Tendsto (fun i => iteratedDeriv k (G i) (y i)) l (𝓝 (iteratedDeriv k g (F z)))

/-- Every compact source set has a common open neighborhood on which the approximants
are eventually univalent. -/
def eventually_univalent_near_compact_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) [l.NeBot] (O : ι → Set ℂ) (D : Set ℂ)
    (f : ι → ℂ → ℂ) (F : ℂ → ℂ),
    HolomorphicConvergesOn l O D f F → InjOn F D →
    ∀ K : Set ℂ, IsCompact K → K ⊆ D →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ D ∧
        ∀ᶠ i in l, V ⊆ O i ∧ UnivalentOn V (f i)

/-- Inverses on varying univalent pieces exhaust the limiting image on compacta,
and their derivatives converge on every compact test set. -/
def inverseOnCompacta_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) [l.NeBot] (O : ι → Set ℂ) (D : Set ℂ)
    (f : ι → ℂ → ℂ) (F : ℂ → ℂ),
    HolomorphicConvergesOn l O D f F → InjOn F D →
    ∃ (V : ι → Set ℂ) (g : ℂ → ℂ) (G : ι → ℂ → ℂ),
      (∀ i, V i ⊆ O i ∩ D) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ D → ∀ᶠ i in l, K ⊆ V i) ∧
      D12Complex.BiholomorphicPair D (F '' D) F g ∧
      (∀ᶠ i in l, D12Complex.BiholomorphicPair (V i) (f i '' V i) (f i) (G i)) ∧
      HolomorphicConvergesOn l (fun i => f i '' V i) (F '' D) G g ∧
      ∀ k : ℕ, CompactConvergesOn l (fun i => f i '' V i) (F '' D)
        (fun i => iteratedDeriv k (G i)) (iteratedDeriv k g)

end Specs.YeChenExp.InverseLimit
