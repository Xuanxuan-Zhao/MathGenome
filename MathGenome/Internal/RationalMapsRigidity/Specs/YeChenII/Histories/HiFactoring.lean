import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.CompactConvergence

open Filter Set Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.HiFactoringSpec

open DiskSpec CoverdefsSpec KerneldefsSpec LimitSpec RatdefsSpec
open HiRescaledSpec

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter}


def lagCenter {h : RescaledHistory f u} (i : RescaledLagSequence h) (n : ℕ) : S :=
  let t := h.levels.history n
  ratIterate f (t.length - i.val n) t.source

def lagLevel {h : RescaledHistory f u} (i : RescaledLagSequence h) (n : ℕ) : Set S :=
  (h.levels.history n).level (i.val n)

def lagRadius {h : RescaledHistory f u} (i : RescaledLagSequence h) (n : ℕ) : ℝ :=
  coveringRadius (lagLevel i n) (lagCenter i n)

def lagChart {h : RescaledHistory f u} (i : RescaledLagSequence h)
    (c : SphereCoordinate) (p : UnitPhase) (n : ℕ) : ℂ → S :=
  A c p (lagCenter i n) (lagRadius i n)

abbrev IsLagKernel_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  {h : RescaledHistory f u} → RescaledLagSequence h → SphereCoordinate → UnitPhase → Set S → Prop

/-- A pointed kernel for the actual lag levels in the charts at their marked points. -/
def IsLagKernel : IsLagKernel_type := fun {_ _ u _} i c p E =>
  IsClosed E ∧ sphereFinite 0 ∉ E ∧
  TendstoSphericalHausdorff (freeFilter u)
    (fun n => scaledComplement c p (lagCenter i n) (lagRadius i n) (lagLevel i n)) E

abbrev HasIterateChartLimit_type := {d : ℕ} → Rat d → FreeUltrafilter → (ℕ → ℕ) →
  (ℕ → ℂ → S) → (ℕ → Set S) → (ℕ → ℂ → S) → Set ℂ → (ℂ → ℂ) → Prop

/-- The coordinate expression for an iterate, with its domain restricted to
points in the input level whose images belong to the output chart. -/
def HasIterateChartLimit : HasIterateChartLimit_type := fun {_} f u k P U Q B g =>
  HolomorphicOn B g ∧
  TendstoLocallyUniformlyOn (freeFilter u) dist
    (fun n => P n ⁻¹' U n ∩ (ratIterate f (k n) ∘ P n) ⁻¹' range (Q n))
    (fun n => chartInverse univ (Q n) ∘ ratIterate f (k n) ∘ P n) B g

/-- The lag marks have a limit in a common chart along the given ultrafilter. -/
def lagChartChoice_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (i : RescaledLagSequence h),
    ∃ (c : SphereCoordinate) (x : S), x ∈ (sphereCoordinate c).source ∧
      Tendsto (lagCenter i) (freeFilter u) (𝓝 x)

def historyFactors_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (h : RescaledHistory f u)
    (i : RescaledLagSequence h) (c : SphereCoordinate) (p : UnitPhase),
    IsPositiveRescaledHistory h →
    (∀ᶠ n in freeFilter u, 0 < i.val n) →
    (∃ x ∈ (sphereCoordinate c).source, Tendsto (lagCenter i) (freeFilter u) (𝓝 x)) →
    ∃ (E : Set S) (g H : ℂ → ℂ),
      IsLagKernel i c p E ∧
      HasIterateChartLimit f u (fun n => (h.levels.history n).length - i.val n)
        h.sourceChart (fun n => (h.levels.history n).level (h.levels.history n).length)
        (lagChart i c p) h.kernel g ∧
      HasIterateChartLimit f u i.val (lagChart i c p) (lagLevel i)
        h.terminalChart (pointedKernel E) H ∧
      MapsTo g h.kernel (pointedKernel E) ∧
      (∃ z ∈ h.kernel, ∃ w ∈ h.kernel, g z ≠ g w) ∧
      (∃ z ∈ pointedKernel E, ∃ w ∈ pointedKernel E, H z ≠ H w) ∧
      EqOn h.F (H ∘ g) h.kernel

def historyInterveningFactor_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} (h : RescaledHistory f u)
    (i j : RescaledLagSequence h) (ci cj : SphereCoordinate) (pi pj : UnitPhase)
    (Ei Ej : Set S) (gi gj : ℂ → ℂ),
    IsPositiveRescaledHistory h →
    (∀ᶠ n in freeFilter u, 0 < i.val n ∧ i.val n < j.val n) →
    (∃ x ∈ (sphereCoordinate ci).source, Tendsto (lagCenter i) (freeFilter u) (𝓝 x)) →
    (∃ x ∈ (sphereCoordinate cj).source, Tendsto (lagCenter j) (freeFilter u) (𝓝 x)) →
    IsLagKernel i ci pi Ei → IsLagKernel j cj pj Ej →
    HasIterateChartLimit f u (fun n => (h.levels.history n).length - i.val n)
      h.sourceChart (fun n => (h.levels.history n).level (h.levels.history n).length)
      (lagChart i ci pi) h.kernel gi →
    HasIterateChartLimit f u (fun n => (h.levels.history n).length - j.val n)
      h.sourceChart (fun n => (h.levels.history n).level (h.levels.history n).length)
      (lagChart j cj pj) h.kernel gj →
    MapsTo gj h.kernel (pointedKernel Ej) →
    (∃ z ∈ h.kernel, ∃ w ∈ h.kernel, gi z ≠ gi w) →
    ∃ K : ℂ → ℂ,
      HasIterateChartLimit f u (fun n => j.val n - i.val n)
        (lagChart j cj pj) (lagLevel j) (lagChart i ci pi) (pointedKernel Ej) K ∧
      MapsTo K (pointedKernel Ej) (pointedKernel Ei) ∧
      (∃ z ∈ pointedKernel Ej, ∃ w ∈ pointedKernel Ej, K z ≠ K w) ∧
      EqOn (K ∘ gj) gi h.kernel

end YeChenII.HiFactoringSpec
