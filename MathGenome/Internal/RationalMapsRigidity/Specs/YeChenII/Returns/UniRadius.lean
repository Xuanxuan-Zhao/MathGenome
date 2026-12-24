import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRadiusDef

namespace YeChenII.UniRadiusSpec

open DiskSpec (disk finiteChart sphereFinite sphereInfty UnivalentOn)
open DegreeDefsSpec (criticalSet)
open RatdefsSpec (Rat ratIterate)
open RtRadiusDefSpec (iterateUnivalenceRadii iterateUnivalenceRadius)

def exists_finite_critical_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∃ c : ℂ, sphereFinite c ∈ criticalSet Set.univ f.val

def iterateUnivalenceRadii_bddAbove_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ), 2 ≤ d → 1 ≤ h →
    ∀ z : ℂ, BddAbove (iterateUnivalenceRadii f h z)

def iterateUnivalenceRadius_nonneg_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ) (hd : 2 ≤ d)
    (hinfty : sphereInfty ∈ criticalSet Set.univ f.val) (hh : 1 ≤ h) (z : ℂ),
    0 ≤ iterateUnivalenceRadius f h hd hinfty hh z

def iterateUnivalenceRadius_pos_iff_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ) (hd : 2 ≤ d)
    (hinfty : sphereInfty ∈ criticalSet Set.univ f.val) (hh : 1 ≤ h) (z : ℂ),
    0 < iterateUnivalenceRadius f h hd hinfty hh z ↔
      ratIterate f h (sphereFinite z) ≠ sphereInfty ∧
      sphereFinite z ∉ criticalSet Set.univ (ratIterate f h)

def iterateUnivalenceRadius_le_dist_critical_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ) (hd : 2 ≤ d)
    (hinfty : sphereInfty ∈ criticalSet Set.univ f.val) (hh : 1 ≤ h) (z c : ℂ),
    sphereFinite c ∈ criticalSet Set.univ f.val →
      iterateUnivalenceRadius f h hd hinfty hh z ≤ dist z c

def iterateUnivalenceRadius_lipschitz_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ) (hd : 2 ≤ d)
    (hinfty : sphereInfty ∈ criticalSet Set.univ f.val) (hh : 1 ≤ h),
    LipschitzWith 1 (iterateUnivalenceRadius f h hd hinfty hh)

def ratIterate_prefix_univalent_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ)
    (_hinfty : sphereInfty ∈ criticalSet Set.univ f.val)
    (z : ℂ) (r : ℝ), r ∈ iterateUnivalenceRadii f h z →
    ∀ a : ℕ, a ≤ h →
      Set.MapsTo (ratIterate f a ∘ sphereFinite) (disk z r) finiteChart.source ∧
      UnivalentOn (disk z r) (finiteChart ∘ ratIterate f a ∘ sphereFinite)

def iterateUnivalenceRadius_prefix_univalent_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ) (hd : 2 ≤ d)
    (hinfty : sphereInfty ∈ criticalSet Set.univ f.val) (hh : 1 ≤ h) (z : ℂ),
    let r := iterateUnivalenceRadius f h hd hinfty hh z
    0 < r → ∀ a : ℕ, a ≤ h →
      Set.MapsTo (ratIterate f a ∘ sphereFinite) (disk z r) finiteChart.source ∧
      UnivalentOn (disk z r) (finiteChart ∘ ratIterate f a ∘ sphereFinite)

end YeChenII.UniRadiusSpec
