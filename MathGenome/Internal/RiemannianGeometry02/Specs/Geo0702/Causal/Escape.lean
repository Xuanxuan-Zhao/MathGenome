import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CompactLength
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimeFunctions

set_option autoImplicit false

namespace Specs.Geo0702.Causal.Escape

open SmoothManifolds.AtlasData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.TimeFunctions
open Set

universe u

/-- The tail starts at a parameter of the original interval, whose upper
endpoint may be attained, omitted, or infinite. The extension matches
the entire original curve as an initial part up to increasing reparameterization. -/
def FutureExtensionOfCompactTail : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (c : ℝ → M) (I : Set ℝ), IsFutureCausalOnInterval X.timeOrientation c I →
    ∀ (a : ℝ), a ∈ I → ∀ K : Set M, IsCompact K → MapsTo c (I ∩ Ici a) K →
      HasFutureCausalExtension X c I

/-- The past version allows an arbitrary lower endpoint and a constant tail. -/
def PastExtensionOfCompactTail : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (c : ℝ → M) (I : Set ℝ), IsFutureCausalOnInterval X.timeOrientation c I →
    ∀ (a : ℝ), a ∈ I → ∀ K : Set M, IsCompact K → MapsTo c (I ∩ Iic a) K →
      HasPastCausalExtension X c I

end Specs.Geo0702.Causal.Escape
