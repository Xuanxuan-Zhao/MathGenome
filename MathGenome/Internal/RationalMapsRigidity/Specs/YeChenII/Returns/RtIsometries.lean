import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtAffineIsolation
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtPrefix

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.RtIsometriesSpec

open DiskSpec (disk sphereInfty)
open DegreeDefsSpec (criticalSet)
open IsolationSpec (IsolatedUpTo)
open LimitSpec (FreeUltrafilter freeFilter)
open RatdefsSpec (Rat)
open RtAffineIsolationSpec (AffineIdentityLimit)
open RtPrefixSpec (affinePrefix)
open RtRadiusDefSpec (iterateUnivalenceRadius)
open RtTwoSpec (fixedReturnFilter normalizedReturn normalizedReturnDomain returnChart returnStep)

/-- Fixed-map data at the maximal affine univalence scale. -/
structure NearestReturnData where
  degree : ℕ
  f : Rat degree
  degree_ge_two : 2 ≤ degree
  infinity_critical : sphereInfty ∈ criticalSet univ f.val
  h : ℕ → ℕ
  h_pos : ∀ n, 1 ≤ h n
  p : ℕ → ℂ
  k : ℕ → ℕ

def NearestReturnData.radius (A : NearestReturnData) (n : ℕ) : ℝ :=
  iterateUnivalenceRadius A.f (A.h n) A.degree_ge_two A.infinity_critical (A.h_pos n) (A.p n)

def NearestReturnData.step (A : NearestReturnData) (n : ℕ) : ℂ :=
  returnStep A.f.val (A.k n) (A.p n)

def NearestReturnData.prefix (A : NearestReturnData) (n a : ℕ) : ℂ → ℂ :=
  normalizedReturn A.f.val a (A.p n) (A.step n)

def NearestReturnData.prefixDomain (A : NearestReturnData) (n a : ℕ) : Set ℂ :=
  normalizedReturnDomain A.f.val a (A.p n) (A.step n)

structure NearestReturnHypotheses (A : NearestReturnData) (l : Filter ℕ) (s : ℝ) : Prop where
  time : Tendsto A.h l atTop
  radius_pos : ∀ᶠ n in l, 0 < A.radius n
  neighborhood_pos : 0 < s
  identity : AffineIdentityLimit l (fun _ => A.f.val) A.h A.p
    (fun n => (A.radius n : ℂ)) (disk 0 s)
  minimizing_time : ∀ᶠ n in l, 0 < A.k n ∧ A.k n < A.h n ∧
    0 < ‖A.step n‖ ∧
    ∀ a : ℕ, 0 < a → a < A.h n → ‖A.step n‖ ≤ ‖returnStep A.f.val a (A.p n)‖
  long_displacement : LimitSpec.ScaleIsLittleO l
    (fun n => returnStep A.f.val (A.h n) (A.p n)) (fun n => ‖A.step n‖)

/-- No fixed subdisk compactly contained in the identity neighborhood is
isolated through the strict prefixes of the return. -/
def rtNoIsolatedDisk_type : Prop :=
  ∀ (A : NearestReturnData) (u : Option FreeUltrafilter) (s : ℝ),
    NearestReturnHypotheses A (fixedReturnFilter u) s →
    ∀ (b : ℂ) (r : ℝ), 0 < r → ‖b‖ + r < s →
      ∀ᶠ n in fixedReturnFilter u,
        ¬ IsolatedUpTo A.f.val (A.h n)
          (returnChart (A.p n) (A.radius n : ℂ) '' disk b r)

/-- The earlier displacement is negligible in the maximal univalence units,
and the long return tends to the identity in the earlier displacement units. -/
def rtDisplacementScale_type : Prop :=
  ∀ (A : NearestReturnData) (u : Option FreeUltrafilter) (s : ℝ),
    NearestReturnHypotheses A (fixedReturnFilter u) s →
    LimitSpec.ScaleIsLittleO (fixedReturnFilter u) A.step A.radius ∧
    AffineIdentityLimit (fixedReturnFilter u) (fun _ => A.f.val) A.h A.p A.step univ

/-- In any free-ultrafilter selection on which a varying proper prefix takes
bounded inputs to bounded outputs, that prefix and its complement converge
on plane compacta to mutually inverse Euclidean isometries. -/
def rtPrefixIsometries_type : Prop :=
  ∀ (A : NearestReturnData) (u : Option FreeUltrafilter) (s : ℝ),
    NearestReturnHypotheses A (fixedReturnFilter u) s →
    ∀ (v : FreeUltrafilter), freeFilter v ≤ fixedReturnFilter u →
    ∀ (a : ℕ → ℕ) (z : ℕ → ℂ),
      (∀ᶠ n in freeFilter v, 0 < a n ∧ a n < A.h n) →
      (∃ C : ℝ, ∀ᶠ n in freeFilter v,
        z n ∈ A.prefixDomain n (a n) ∧ ‖z n‖ ≤ C ∧ ‖A.prefix n (a n) (z n)‖ ≤ C) →
      ∃ α β : ℂ, ‖α‖ = 1 ∧
        LimitSpec.TendstoLocallyUniformlyOn (freeFilter v) dist
          (fun n => A.prefixDomain n (a n)) (fun n => A.prefix n (a n))
          univ (fun w => α * w + β) ∧
        LimitSpec.TendstoLocallyUniformlyOn (freeFilter v) dist
          (fun n => A.prefixDomain n (A.h n - a n)) (fun n => A.prefix n (A.h n - a n))
          univ (fun w => (w - β) / α)

end YeChenII.RtIsometriesSpec
