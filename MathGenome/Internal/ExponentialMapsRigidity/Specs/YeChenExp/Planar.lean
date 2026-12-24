import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Set D12Complex
open Specs.YeChenExp.Base (Sphere)

namespace Specs.YeChenExp.Planar

/-- The complement is taken in the sphere, even for the whole plane. -/
def simplyConnected_iff_sphericalComplement_connected_type : Prop :=
  ∀ U : Set ℂ, IsDomain U →
    (SimplyConnectedSpace U ↔ IsConnected (sphereFinite '' U)ᶜ)

/-- A holomorphic logarithm of a zero-free holomorphic function on a simply connected domain. -/
def exists_holomorphicLog_type : Prop :=
  ∀ U : Set ℂ, IsDomain U → SimplyConnectedSpace U →
    ∀ f : ℂ → ℂ, HolomorphicOn U f → (∀ z ∈ U, f z ≠ 0) →
      ∃ L : ℂ → ℂ, HolomorphicOn U L ∧ ∀ z ∈ U, Complex.exp (L z) = f z

/-- Every complementary component of a spherical continuum is an open simply connected set. -/
def spherical_continuum_component_type : Prop :=
  ∀ E : Set Sphere, IsCompact E → IsConnected E → ∀ p ∈ Eᶜ,
    IsOpen (connectedComponentIn Eᶜ p) ∧
      SimplyConnectedSpace (connectedComponentIn Eᶜ p)

/-- The plane version when the continuum contains infinity, as for the high bands. -/
def spherical_continuum_planeComponent_type : Prop :=
  ∀ E : Set Sphere, IsCompact E → IsConnected E → sphereInfty ∈ E →
    ∀ z ∈ sphereFinite ⁻¹' Eᶜ,
      IsDomain (connectedComponentIn (sphereFinite ⁻¹' Eᶜ) z) ∧
        SimplyConnectedSpace (connectedComponentIn (sphereFinite ⁻¹' Eᶜ) z)

/-- A decreasing sequence of nonempty compact connected sets has a compact connected intersection. -/
def nested_compact_connected_intersection_type : Prop :=
  ∀ K : ℕ → Set Sphere, Antitone K → (∀ n, IsCompact (K n)) →
    (∀ n, IsConnected (K n)) → IsCompact (⋂ n, K n) ∧ IsConnected (⋂ n, K n)

/-- The union at the increasing end of a nested sequence of simply connected domains. -/
def increasing_domain_union_type : Prop :=
  ∀ U : ℕ → Set ℂ, Monotone U → (∀ n, IsDomain (U n)) →
    (∀ n, SimplyConnectedSpace (U n)) →
      IsDomain (⋃ n, U n) ∧ SimplyConnectedSpace (⋃ n, U n)

/-- The component at a common interior mark at the decreasing end of such a sequence. -/
def decreasing_domain_component_type : Prop :=
  ∀ U : ℕ → Set ℂ, Antitone U → (∀ n, IsDomain (U n)) →
    (∀ n, SimplyConnectedSpace (U n)) → ∀ z ∈ interior (⋂ n, U n),
      IsDomain (connectedComponentIn (interior (⋂ n, U n)) z) ∧
        SimplyConnectedSpace (connectedComponentIn (interior (⋂ n, U n)) z)

end Specs.YeChenExp.Planar
