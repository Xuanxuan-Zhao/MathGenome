import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolationDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRadiusDef
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTwo

open Filter Set

namespace YeChenII.RtAffineIsolationSpec

open DiskSpec (S disk)
open IsolationSpec (IsolatedUpTo)
open LimitSpec (FreeUltrafilter TendstoLocallyUniformlyOn)
open RtTwoSpec (AffineReturnMap FixedReturnSetup SuccessiveReturnSetup fixedReturnFilter
  successiveReturnFilter returnChart normalizedReturn normalizedReturnDomain)

noncomputable section

/-- Compact convergence of the affine conjugates, including eventual finiteness. -/
def AffineIdentityLimit {ι : Type} (l : Filter ι) (f : ι → S → S) (h : ι → ℕ)
    (w s : ι → ℂ) (U : Set ℂ) : Prop :=
  TendstoLocallyUniformlyOn l dist
    (fun i => normalizedReturnDomain (f i) (h i) (w i) (s i))
    (fun i => normalizedReturn (f i) (h i) (w i) (s i)) U id

/-- The radius in units of the affine scale. Time zero can be assigned any
value since the return times in the applications are eventually positive. -/
def radiusInChart (f : AffineReturnMap) (h : ℕ) (w s : ℂ) : ℝ :=
  if hh : 1 ≤ h then
    RtRadiusDefSpec.iterateUnivalenceRadius f.map h f.degree_ge_two f.infinity_critical hh w / ‖s‖
  else 0

/-- The input return converges on a fixed neighborhood, and a fixed centered
disk is isolated through the strict prefixes of the return. -/
def LocalAffineIsolation {ι : Type} (l : Filter ι) (f : ι → S → S) (h : ι → ℕ)
    (w s : ι → ℂ) : Prop :=
  ∃ R > (0 : ℝ), ∃ r > (0 : ℝ),
    AffineIdentityLimit l f h w s (disk 0 R) ∧
    ∀ᶠ i in l, IsolatedUpTo (f i) (h i) (returnChart (w i) (s i) '' disk 0 r)

/-- The plane conclusion and divergence of the affine univalence radius. -/
def AffineIsolationConclusion {ι : Type} (l : Filter ι) (f : ι → AffineReturnMap)
    (h : ι → ℕ) (w s : ι → ℂ) : Prop :=
  AffineIdentityLimit l (fun i => (f i).map.val) h w s univ ∧
    Tendsto (fun i => radiusInChart (f i) (h i) (w i) (s i)) l atTop

def rtAffineIsolation_type : Prop :=
  ∀ (f : ℕ → AffineReturnMap) (outer inner : FreeUltrafilter)
    (h : ℕ → ℕ → ℕ) (w s : ℕ × ℕ → ℂ),
    SuccessiveReturnSetup f outer inner h →
    LocalAffineIsolation (successiveReturnFilter outer inner)
      (fun i => (f i.1).map.val) (fun i => h i.1 i.2) w s →
    AffineIsolationConclusion (successiveReturnFilter outer inner)
      (fun i => f i.1) (fun i => h i.1 i.2) w s

def rtAffineIsolationFixed_type : Prop :=
  ∀ (f : AffineReturnMap) (u : Option FreeUltrafilter) (h : ℕ → ℕ) (w s : ℕ → ℂ),
    FixedReturnSetup f u h →
    LocalAffineIsolation (fixedReturnFilter u) (fun _ => f.map.val) h w s →
    AffineIsolationConclusion (fixedReturnFilter u) (fun _ => f) h w s

/-- After applying isolation at the shifted center, the resulting plane limit
and radius divergence also hold at the original center in the same units.
This transfer works for either limit convention. -/
def rtAffineIsolationRecenter_type : Prop :=
  ∀ {ι : Type} (l : Filter ι) (f : ι → AffineReturnMap) (h : ι → ℕ) (w s t : ι → ℂ),
    (∃ C : ℝ, ∀ᶠ i in l, ‖t i‖ ≤ C) →
    AffineIsolationConclusion l f h (fun i => w i + s i * t i) s →
    AffineIsolationConclusion l f h w s

end

end YeChenII.RtAffineIsolationSpec
