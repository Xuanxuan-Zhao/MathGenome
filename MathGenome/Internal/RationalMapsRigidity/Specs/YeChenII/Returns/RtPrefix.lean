import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRadiusDef
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolationDefs

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.RtPrefixSpec

open DiskSpec (disk sphereFinite sphereInfty finiteChart sphereSphericalDeriv)
open DegreeDefsSpec (criticalSet)
open RatdefsSpec (Rat ratIterate)
open RtRadiusDefSpec (iterateUnivalenceRadius)
open IsolationSpec (IsolatedUpTo)

/-- The affine coordinate with physical center p and positive radius R. -/
def affineChart (p : ℂ) (R : ℝ) (z : ℂ) : DiskSpec.S :=
  sphereFinite (p + (R : ℂ) * z)

/-- The coordinate iterate, evaluated only where the physical image is finite. -/
def affinePrefix {d : ℕ} (f : Rat d) (p : ℂ) (R : ℝ) (a : ℕ) (z : ℂ) : ℂ :=
  (finiteChart (ratIterate f a (affineChart p R z)) - p) / (R : ℂ)

/-- Local uniform identity returns in the maximal affine univalence scale
exclude trapping and give uniform control of prefixes returning near zero.
The modulus conclusion gives convergence at the center for all varying
prefixes and starting points tending to zero with images tending to zero.
The filter can be the selected free ultrafilter on the original indices. -/
def AffineReturnPrefixesOn (l : Filter ℕ) : Prop :=
  ∀ {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    (hi : sphereInfty ∈ criticalSet univ f.val)
    (h : ℕ → ℕ) (hh : ∀ n, 1 ≤ h n) (p : ℕ → ℂ) (s : ℝ),
    let R := fun n => iterateUnivalenceRadius f (h n) hd hi (hh n) (p n)
    let P := fun n => affineChart (p n) (R n)
    let M := fun n => affinePrefix f (p n) (R n)
    Tendsto h l atTop → (∀ᶠ n in l, 0 < R n) → 0 < s →
    TendstoLocallyUniformlyOn (fun n => M n (h n)) id l (disk 0 s) →
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r < s ∧
      TendstoUniformlyOn (fun n z => sphereSphericalDeriv (ratIterate f (h n)) (P n z))
        (fun _ => 1) l (Metric.closedBall 0 r) ∧
      (∀ᶠ n in l, ∀ (a : ℕ) (b : ℂ) (u : ℝ), 0 < a → 0 < u →
        Metric.closedBall b u ⊆ Metric.closedBall 0 r →
        ¬ MapsTo (ratIterate f a) (P n '' Metric.closedBall b u) (P n '' disk b u)) ∧
      (∃ δ c C : ℝ, 0 < δ ∧ δ < r ∧ 0 < c ∧
        ∀ᶠ n in l, ∀ (a : ℕ), 0 < a → a < h n →
          ∀ v ∈ disk 0 δ, M n a v ∈ disk 0 δ →
            c ≤ ‖deriv (M n a) v‖ ∧ ‖deriv (M n a) v‖ ≤ C ∧
            c ≤ ‖deriv (M n (h n - a)) (M n a v)‖ ∧
            ‖deriv (M n (h n - a)) (M n a v)‖ ≤ C ∧
            ‖M n a 0‖ ≤ ‖M n a v‖ + C * ‖v‖) ∧
      (∀ γ > (0 : ℝ), ∃ δ : ℝ, 0 < δ ∧ δ < r ∧
        ∀ᶠ n in l, ∀ t : ℕ, 1 ≤ t → t ≤ h n →
          (∀ a : ℕ, 0 < a → a < t → γ ≤ ‖M n a 0‖) →
          IsolatedUpTo f.val t (P n '' disk 0 δ))

/-- The same estimates for any choice of filter on the original indices. -/
def affineReturnPrefixesAlong_type : Prop := ∀ l : Filter ℕ, AffineReturnPrefixesOn l

/-- The ordinary-sequence form of the affine prefix estimates. -/
def affineReturnPrefixes_type : Prop := AffineReturnPrefixesOn atTop

end YeChenII.RtPrefixSpec
