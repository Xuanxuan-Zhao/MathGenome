import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.CompactConvergence

open Set Filter Metric
open scoped Topology

namespace YeChenII.HiPatchesSpec

open DiskSpec HiRescaledSpec LimitSpec RatdefsSpec CompactConvergenceSpec

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter}

/-- Deleting a relatively closed discrete subset of a plane domain leaves paths
between every pair of remaining points. -/
def joinedIn_diff_discrete_type : Prop :=
  ∀ {U E : Set ℂ}, IsDomain U → E ⊆ U → IsOpen (U \ E) →
    (∀ e ∈ E, ∃ r > 0, ball e r ∩ E ⊆ {e}) →
    ∀ x ∈ U \ E, ∀ y ∈ U \ E, JoinedIn (U \ E) x y

def regularSource (h : RescaledHistory f u) : Set ℂ :=
  {z ∈ h.kernel | deriv h.F z ≠ 0}

/-- Source kernel, positive chart scales and raw convergence of the actual full
iterates on their finite domains, in either terminal scale setting. -/
def HasRescaledPatchConvergence (h : RescaledHistory f u) : Prop :=
  HasRescaledKernel h ∧
    (∀ᶠ n in freeFilter u, 0 < h.sourceScale n ∧
      match h.terminal with
      | .positiveScale => 0 < h.r n
      | .smallerScale _ _ _ s _ => 0 < s n) ∧
    TendstoLocallyUniformlyOn (freeFilter u) dist
      (h.prefixDomain 0) (h.prefix 0) h.kernel h.F

/-- The actual full iterates in the terminal chart converge holomorphically. -/
def rescaledFullHolomorphicConvergence_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    HasRescaledPatchConvergence h →
    HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (h.prefixDomain 0) (h.prefix 0) h.kernel h.F

/-- The finite limit of the full iterates gives the shared zero-lag predicate. -/
def rescaledZeroLagLimit_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    HasRescaledPatchConvergence h → HasRescaledPrefixLimit (RescaledLag.zero h) h.F

def rescaledRegularSource_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    HasRescaledPatchConvergence h → (∃ z ∈ h.kernel, ∃ w ∈ h.kernel, h.F z ≠ h.F w) →
    IsOpen (regularSource h) ∧ IsPathConnected (regularSource h)

/-- A disk has a regular closed enlargement on which the actual full map is
eventually finite and univalent. All physical prefixes and their compositions
with the spherical extension of the inverse terminal chart are univalent on
the same open enlargement. -/
def IsRescaledRegularDisk (h : RescaledHistory f u) (D : ℂ × ℝ) : Prop :=
  0 < D.2 ∧ ∃ R > D.2, closedBall D.1 R ⊆ regularSource h ∧
    ∀ᶠ n in freeFilter u,
      closedBall D.1 R ⊆ h.prefixDomain 0 n ∧
      UnivalentOn (ball D.1 R) (h.prefix 0 n) ∧
      ∃ T : S → S, SphereHolomorphicOn univ T ∧ Function.Injective T ∧
        (∀ z, T (h.terminalChart n z) = sphereFinite z) ∧
        ∀ j ≤ (h.levels.history n).length,
          PlaneSphereUnivalentOn (ball D.1 R) (h.physicalPrefix j n) ∧
          PlaneSphereUnivalentOn (ball D.1 R) (T ∘ h.physicalPrefix j n)

def rescaledRegularDisk_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    HasRescaledPatchConvergence h →
    ∀ z ∈ regularSource h, ∃ δ > 0, ∀ r, 0 < r → r < δ →
      IsRescaledRegularDisk h (z, r)

def diskInterior (D : ℂ × ℝ) : Set ℂ := ball D.1 D.2

def diskOverlap (D E : ℂ × ℝ) : Prop :=
  (diskInterior D ∩ diskInterior E).Nonempty

/-- Each list in the finite cover starts with a disk containing the basepoint.
Successive interiors overlap and the terminal interiors cover the compact set. -/
def rescaledRegularDiskChains_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    HasRescaledPatchConvergence h →
    (∃ z ∈ h.kernel, ∃ w ∈ h.kernel, h.F z ≠ h.F w) →
    ∀ b ∈ regularSource h, ∀ K : Set ℂ, IsCompact K → K ⊆ regularSource h →
      ∃ C : Finset (List (ℂ × ℝ) × (ℂ × ℝ)),
        (∀ c ∈ C, let L := c.1 ++ [c.2]
          (∀ D ∈ L, IsRescaledRegularDisk h D) ∧ L.IsChain diskOverlap ∧
            ∃ D, L.head? = some D ∧ b ∈ diskInterior D) ∧
        K ⊆ ⋃ c ∈ C, diskInterior c.2

end YeChenII.HiPatchesSpec
