import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.OpenLoop
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PathSurface

namespace Specs.YeChenExp.CoverTower

open Set Function
open Base (Sphere)
open Geometry (HolomorphicInChartsOn SphereHolomorphicCover sphereCharts)
open OpenLoop (HasThreeOmissions)
open PathSurface (Surface charts projection basepoint CoordinateDisk sheet)

/-- Pointed sphere domains, their bonding covers, and the compatible maps from
the homotopy-class surface. The endpoint maps take values in the given domains. -/
structure Tower (U : Set Sphere) (u : U) where
  domain : ℕ → Set Sphere
  mark : ℕ → Sphere
  bond : ℕ → Sphere → Sphere
  endpoint : ℕ → Surface u → Sphere
  domain_zero : domain 0 = U
  endpoint_zero : endpoint 0 = Subtype.val ∘ projection
  isOpen_domain : ∀ n, IsOpen (domain n)
  isConnected_domain : ∀ n, IsConnected (domain n)
  omissions : ∀ n, HasThreeOmissions (domain n)
  covering : ∀ n, SphereHolomorphicCover (domain (n + 1)) (domain n) (bond n)
  endpoint_holomorphic : ∀ n, HolomorphicInChartsOn (charts u) sphereCharts univ (endpoint n)
  endpoint_mapsTo : ∀ n, MapsTo (endpoint n) univ (domain n)
  endpoint_mark : ∀ n, endpoint n (basepoint u) = mark n
  compatible : ∀ n, bond n ∘ endpoint (n + 1) = endpoint n

abbrev Tower_type := (U : Set Sphere) → U → Type
abbrev tower : Tower_type := Tower

/-- The endpoint maps are injective on every coordinate-disk sheet. Any pair of
distinct points has fixed open neighborhoods whose images under the endpoint
maps are disjoint at every sufficiently large level. -/
def coverTower_type : Prop :=
  ∀ (U : Set Sphere), IsOpen U → IsConnected U → HasThreeOmissions U →
    ∀ u : U, ∃ T : Tower U u,
      (∀ n (D : CoordinateDisk U) (y : U) (a : Path.Homotopic.Quotient u y),
        y ∈ D.carrier → InjOn (T.endpoint n) (sheet a D.carrier)) ∧
      ∀ x y : Surface u, x ≠ y →
        ∃ (A B : Set (Surface u)) (N : ℕ),
          IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ y ∈ B ∧
          ∀ n ≥ N, Disjoint (T.endpoint n '' A) (T.endpoint n '' B)

end Specs.YeChenExp.CoverTower
