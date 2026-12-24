import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegular
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Scales
import Mathlib.Topology.DerivedSet

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.MCircleAnalyticExtension

open Geometry (PlaneHolomorphicCover)
open Limits (FreeUltrafilter freeFilter HolomorphicConvergesOn)
open MRegime (MRegime)
open MRegular (regularLocus)
open Scales (IsScale rescaledIterate)

/-- Extension across the frontier of the covering where cluster values in its base
are excluded. -/
def rescaledIterate_holomorphic_extension_of_no_cluster_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {i : ℕ → ℕ}
    {W X A : Set ℂ} {H : ℂ → ℂ} {v : ℂ},
    MRegime c μ → IsScale U r →
    (∀ᶠ n in freeFilter U, 0 < i n) →
    IsOpen W → IsOpen A → IsPreconnected A →
    (A ∩ W).Nonempty → A ⊆ regularLocus U r μ →
    PlaneHolomorphicCover W X H →
    HolomorphicConvergesOn (freeFilter U) (fun _ => univ) W (rescaledIterate c r i) H →
    v ∈ X → Xᶜ.Countable →
    (∀ p ∈ frontier W ∩ A, ∀ w ∈ X, ∀ t : ℕ → ℂ,
      (∀ n, t n ∈ W) → Tendsto t atTop (𝓝 p) → ¬ Tendsto (H ∘ t) atTop (𝓝 w)) →
    ∃ K, HolomorphicConvergesOn (freeFilter U) (fun _ => univ) (W ∪ A)
      (rescaledIterate c r i) K ∧ EqOn K H W ∧
      MapsTo K A (regularLocus U r μ) ∧
      (∀ x ∈ A, K x ≠ 0) ∧
      (∀ x ∈ A, K x ∈ X ↔ x ∈ W) ∧ (A \ W).Countable ∧ IsOpen (K '' A)

/-- If the extended image meets the closed countable omitted set, it contains an
isolated point of that set with a preimage outside the original domain. -/
def isolated_omitted_value_of_not_subset_type : Prop :=
  ∀ {A W S : Set ℂ} {K : ℂ → ℂ},
    IsClosed S → S.Countable → IsOpen (K '' A) →
    (∀ x ∈ A, K x ∉ S ↔ x ∈ W) → ¬ A ⊆ W →
    ∃ x ∈ A, x ∉ W ∧ K x ∈ S ∧ ¬ AccPt (K x) (𝓟 S)

end Specs.YeChenExp.MCircleAnalyticExtension
