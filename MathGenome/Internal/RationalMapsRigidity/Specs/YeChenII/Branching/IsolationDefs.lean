import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Ratdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs

open Filter
open scoped Topology

namespace YeChenII.IsolationSpec

open DiskSpec (S UnitPhase A disk sphericalDist sphericalDiam
  planeSphericalDeriv PlaneSphereUnivalentOn HolomorphicOn)
open DegreeDefsSpec (criticalSet)
open RatdefsSpec (Rat)
open LimitSpec (FreeUltrafilter freeFilter jointFilter ordinaryFilter InnerTendsto
  TendstoLocallyUniformlyOn compDomain chartInverse)
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

abbrev IsolatedUpTo_type := (S → S) → ℕ → Set S → Prop

/-- Disjointness of the images at times 0 through h−1. At time h = 1 the
condition on pairs is vacuous. -/
def IsolatedUpTo : IsolatedUpTo_type := fun f h D =>
  0 < h ∧ ∀ i j : ℕ, i < j → j < h → Disjoint ((f^[i]) '' D) ((f^[j]) '' D)

abbrev PhysicalPrefix_type := (S → S) → (ℂ → S) → ℕ → ℂ → S

/-- The physical prefix Hᵢ before expressing its values in the source chart. -/
def physicalPrefix : PhysicalPrefix_type := fun f P i => (f^[i]) ∘ P

abbrev ChartPrefixDomain_type := (S → S) → (ℂ → S) → Set ℂ → ℕ → Set ℂ

/-- The inputs at which the prefix and the restricted chart inverse are defined. -/
def chartPrefixDomain : ChartPrefixDomain_type := fun f P V i =>
  compDomain V (physicalPrefix f P i) (P '' V)

abbrev ChartPrefix_type := (S → S) → (ℂ → S) → Set ℂ → ℕ → ℂ → ℂ

/-- The coordinate prefix Mᵢ = P⁻¹ Hᵢ, used only on its stated domain. -/
def chartPrefix : ChartPrefix_type := fun f P V i =>
  chartInverse V P ∘ physicalPrefix f P i

abbrev ChartReturnOn_type :=
  (S → S) → ℕ → (ℂ → S) → (ℂ → ℂ) → Set ℂ → Set ℂ → Prop

/-- The equation fʰP = PM on U, with both arguments of P in its domain V. -/
def ChartReturnOn : ChartReturnOn_type := fun f h P M V U =>
  U ⊆ V ∧ Set.MapsTo M U V ∧ Set.EqOn (physicalPrefix f P h) (P ∘ M) U

abbrev ChartIdentityLimit_type := {ι : Type} → Filter ι →
  (ι → S → S) → (ι → ℕ) → (ι → ℂ → S) → (ι → Set ℂ) → Set ℂ → Prop

/-- Local uniform convergence of the coordinate return on U. Taking U = univ
expresses the plane-compact conclusion with eventual finiteness in the chart. -/
def ChartIdentityLimit : ChartIdentityLimit_type := fun l f h P V U =>
  TendstoLocallyUniformlyOn l (dist : ℂ → ℂ → ℝ)
    (fun a => chartPrefixDomain (f a) (P a) (V a) (h a))
    (fun a => chartPrefix (f a) (P a) (V a) (h a)) U id

abbrev FixedIsolatedReturn_type := {d : ℕ} → Rat d → (ℕ → ℕ) →
  (ℕ → SphereCoordinate) → (ℕ → UnitPhase) → (ℕ → S) → (ℕ → ℝ) → ℝ → ℝ → Prop

/-- Starting hypotheses of Lemma 4.4 for the spherical charts A(y,s).
The coordinate and phase arguments give the local rotation choices. The disk
of convergence has radius R and the disk of isolation has radius δ. -/
def FixedIsolatedReturn : FixedIsolatedReturn_type := fun {d} f h c phase y s R δ =>
  let P := fun n => A (c n) (phase n) (y n) (s n)
  2 ≤ d ∧ 0 < R ∧ 0 < δ ∧ Tendsto s ordinaryFilter (𝓝 0) ∧
  (∀ᶠ n in ordinaryFilter,
    y n ∈ (sphereCoordinate (c n)).source ∧ 0 < s n ∧
    ChartReturnOn f.val (h n) (P n) (chartPrefix f.val (P n) Set.univ (h n))
      Set.univ (disk 0 R) ∧
    IsolatedUpTo f.val (h n) (P n '' disk 0 δ)) ∧
  ChartIdentityLimit ordinaryFilter (fun _ => f.val) h P (fun _ => Set.univ) (disk 0 R)

abbrev SeparatedCriticalFamily_type := (d : ℕ → ℕ) → (∀ l, Rat (d l)) → Prop

/-- The degree bounds and the uniform separation of a critical pair in Lemma 4.5. -/
def SeparatedCriticalFamily : SeparatedCriticalFamily_type := fun d f =>
  (∃ D : ℕ, ∀ l, 2 ≤ d l ∧ d l ≤ D) ∧
  ∃ η > (0 : ℝ), ∀ l, ∃ p ∈ criticalSet Set.univ (f l).val,
    ∃ q ∈ criticalSet Set.univ (f l).val, η ≤ sphericalDist p q

abbrev JointIsolatedReturn_type := (d : ℕ → ℕ) → (∀ l, Rat (d l)) →
  FreeUltrafilter → FreeUltrafilter → (ℕ × ℕ → ℕ) → (ℕ × ℕ → ℂ → S) →
  (ℕ × ℕ → ℂ → ℂ) → ℝ → ℝ → ℝ → Prop

/-- Starting hypotheses of Lemma 4.5 for a physical chart P on the fixed disk
of radius R. The equation holds on the return disk of radius r, and isolation
on the subdisk of radius δ. Restricting the return disk leaves room for M
to take values in the chart. The map fₗ is fixed in each inner limit. -/
def JointIsolatedReturn : JointIsolatedReturn_type := fun d f outer inner h P M R r δ =>
  let l := jointFilter (freeFilter outer) (freeFilter inner)
  SeparatedCriticalFamily d f ∧ 0 < δ ∧ δ ≤ r ∧ r < R ∧
  (∀ᶠ a in freeFilter outer,
    Tendsto (fun n => h (a, n)) (freeFilter inner) atTop) ∧
  (∀ᶠ a in l,
    PlaneSphereUnivalentOn (disk 0 R) (P a) ∧ HolomorphicOn (disk 0 r) (M a) ∧
    ChartReturnOn (f a.1).val (h a) (P a) (M a) (disk 0 R) (disk 0 r) ∧
    IsolatedUpTo (f a.1).val (h a) (P a '' disk 0 δ)) ∧
  TendstoLocallyUniformlyOn l (dist : ℂ → ℂ → ℝ)
    (fun _ => disk 0 r) M (disk 0 r) id

abbrev PrefixDiametersShrink_type := {ι : Type} → Filter ι → (ι → S → S) →
  (ι → ℕ) → (ι → ℂ → S) → Set ℂ → Prop

/-- Uniform spherical shrinkage over all the strict prefixes, even when
the number of prefixes varies with the index. -/
def PrefixDiametersShrink : PrefixDiametersShrink_type := fun l f h P Δ =>
  ∀ ε > (0 : ℝ), ∀ᶠ a in l, ∀ i < h a,
    sphericalDiam (physicalPrefix (f a) (P a) i '' Δ) < ε

abbrev NormalizedReturnOn_type := {ι : Type} → Filter ι →
  (ι → S → S) → (ι → ℕ) → (ι → SphereCoordinate) → (ι → UnitPhase) →
  (ι → S) → (ι → ℝ) → ℝ → ℝ → Prop

/-- Common normalized-chart conditions. The isolation disk Δ has radius δ.
Its closure lies in the disk of convergence of radius R. -/
def NormalizedReturnOn : NormalizedReturnOn_type := fun l f h c phase y s R δ =>
  let P := fun a => A (c a) (phase a) (y a) (s a)
  0 < δ ∧ δ < R ∧
  (∀ᶠ a in l,
    y a ∈ (sphereCoordinate (c a)).source ∧ 0 < s a ∧
    ChartReturnOn (f a) (h a) (P a) (chartPrefix (f a) (P a) Set.univ (h a))
      Set.univ (disk 0 R) ∧
    IsolatedUpTo (f a) (h a) (P a '' disk 0 δ)) ∧
  ChartIdentityLimit l f h P (fun _ => Set.univ) (disk 0 R)

abbrev JointNormalizedReturn_type := (d : ℕ → ℕ) → (∀ l, Rat (d l)) →
  FreeUltrafilter → FreeUltrafilter → (ℕ × ℕ → ℕ) → (ℕ × ℕ → SphereCoordinate) →
  (ℕ × ℕ → UnitPhase) → (ℕ × ℕ → S) → (ℕ × ℕ → ℝ) → ℝ → ℝ → Prop

/-- The normalized starting data for the remaining two-index argument.
Shrinkage of the scale and of the prefix images is an inner limit for
outer-many indices. -/
def JointNormalizedReturn : JointNormalizedReturn_type :=
  fun d f outer inner h c phase y s R δ =>
    let L := freeFilter outer
    let N := freeFilter inner
    let F := fun a : ℕ × ℕ => (f a.1).val
    SeparatedCriticalFamily d f ∧
    (∀ᶠ a in L, Tendsto (fun n => h (a, n)) N atTop) ∧
    NormalizedReturnOn (jointFilter L N) F h c phase y s R δ ∧
    InnerTendsto L N (fun a n => s (a, n)) 0 ∧
    ∀ᶠ a in L, PrefixDiametersShrink N (fun _ => (f a).val) (fun n => h (a, n))
      (fun n => A (c (a, n)) (phase (a, n)) (y (a, n)) (s (a, n))) (disk 0 δ)

/-- The normalized starting data in the one-index argument. -/
def FixedNormalizedReturn : FixedIsolatedReturn_type := fun {d} f h c phase y s R δ =>
  2 ≤ d ∧ Tendsto s ordinaryFilter (𝓝 0) ∧
  NormalizedReturnOn ordinaryFilter (fun _ => f.val) h c phase y s R δ ∧
  PrefixDiametersShrink ordinaryFilter (fun _ => f.val) h
    (fun n => A (c n) (phase n) (y n) (s n)) (disk 0 δ)

abbrev PrefixDerivativeLowerBound_type := {ι : Type} → Filter ι →
  (ι → S → S) → (ι → ℕ) → (ι → ℂ → S) → (ι → ℝ) → Prop

/-- The additional estimate after changing the initial point. The spherical
derivative uses the Euclidean metric on the source plane. -/
def PrefixDerivativeLowerBound : PrefixDerivativeLowerBound_type := fun l f h P s =>
  ∀ᶠ a in l, ∀ i < h a, s a / 2 ≤ planeSphericalDeriv (physicalPrefix (f a) (P a) i) 0

/-- Minimized data for the ordinary fixed-map argument. -/
def FixedMinimizedReturn : FixedIsolatedReturn_type := fun f h c phase y s R δ =>
  FixedNormalizedReturn f h c phase y s R δ ∧
  PrefixDerivativeLowerBound ordinaryFilter (fun _ => f.val) h
    (fun n => A (c n) (phase n) (y n) (s n)) s

/-- Minimized data for the two-index argument. -/
def JointMinimizedReturn : JointNormalizedReturn_type :=
  fun d f outer inner h c phase y s R δ =>
    JointNormalizedReturn d f outer inner h c phase y s R δ ∧
    PrefixDerivativeLowerBound (jointFilter (freeFilter outer) (freeFilter inner))
      (fun a => (f a.1).val) h (fun a => A (c a) (phase a) (y a) (s a)) s

end
end YeChenII.IsolationSpec
