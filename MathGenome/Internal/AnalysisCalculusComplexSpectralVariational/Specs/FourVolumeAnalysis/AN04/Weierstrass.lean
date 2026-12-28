import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch22.WeierstrassEquations

open Filter
open scoped Topology
namespace Specs.FourVolumeAnalysis.AN04.Weierstrass
open Specs.D12Complex.Ch22.WeierstrassSeries
open Specs.D12Complex.Ch22.WeierstrassEquations (g₂ g₃)

/-- The all-lattice series includes the isolated term at zero. The compact
majorant is required for this whole family, including that term. -/
def properties (a b : ℂ) : Prop :=
  let L := lattice a b
  let f := weierstrassP a b
  (∀ z : ℂ, f z = 1 / z ^ 2 +
    ∑' l : {l : L // l ≠ 0}, (1 / (z - (l.1 : ℂ)) ^ 2 - 1 / (l.1 : ℂ) ^ 2)) ∧
  (∀ K : Set ℂ, IsCompact K → K ⊆ (L : Set ℂ)ᶜ →
    ∃ u : L → ℝ, Summable u ∧ ∀ l : L, ∀ z ∈ K,
      ‖1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2‖ ≤ u l) ∧
  Meromorphic f ∧ Meromorphic (deriv f) ∧
  (∀ z ∉ L, AnalyticAt ℂ f z ∧ AnalyticAt ℂ (deriv f) z) ∧
  (∀ z ∈ L, (∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
    f =ᶠ[𝓝[≠] z] (fun w => 1 / (w - z) ^ 2 + g w)) ∧
    meromorphicOrderAt f z = -2 ∧ meromorphicOrderAt (deriv f) z = -3) ∧
  (∀ z, f (-z) = f z ∧ deriv f (-z) = -deriv f z) ∧
  (∀ z t, t ∈ L → f (z + t) = f z ∧ deriv f (z + t) = deriv f z) ∧
  (∀ t : ℂ, (∀ x : ℂ, (fun z => f (z + t)) =ᶠ[𝓝[≠] x] f) ↔ t ∈ L) ∧
  (Summable (fun l : {l : L // l ≠ 0} => ‖1 / (l.1 : ℂ) ^ 4‖) ∧
   Summable (fun l : {l : L // l ≠ 0} => ‖1 / (l.1 : ℂ) ^ 6‖)) ∧
  ∀ z ∉ L, deriv f z ^ 2 = 4 * f z ^ 3 - g₂ a b * f z - g₃ a b

def elliptic_series : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a, b] → properties a b

end Specs.FourVolumeAnalysis.AN04.Weierstrass
