import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtIdentityData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs

open Filter Set
open scoped Topology

noncomputable section

namespace YeChenII.RtMarkedSpec

open DiskSpec RatdefsSpec DegreeDefsSpec CoefficientSpec RtIdentityDataSpec
open D12Complex.Mobius (Coefficients Regular mobiusMap)

/-- Eventual univalence near the smaller closed disk, simultaneous omission of
all critical points by every strict prefix, and convergence of the derivative error. -/
def identityReturnPrefixes_type : Prop :=
  ∀ {degree : ℕ} (hd : 2 ≤ degree) (f : Rat degree) (μ : SphereCoefficient univ)
    (l : Filter ℕ) (U : ℕ → Set ℂ) (Y : ℕ → ℂ → S) (h : ℕ → ℕ)
    (V : Set ℂ) (ν : PlaneCoefficient V) (c : ℂ) (R : ℝ),
    LocalIdentityReturn hd f μ l U Y h V ν → IsIdentityReturnDisk V c R →
    (∃ R' > R, ∀ᶠ n in l,
      disk c R' ⊆ identityReturnDomain f (U n) (Y n) (h n) ∧
      UnivalentOn (disk c R') (identityReturnMap f (U n) (Y n) (h n)) ∧
      ∀ j < h n, PlaneSphereUnivalentOn (disk c R') (ratIterate f j ∘ Y n) ∧
        Disjoint ((ratIterate f j ∘ Y n) '' disk c R') (criticalSet univ f.val)) ∧
    Tendsto (fun n => sSup ((fun z =>
      ‖deriv (identityReturnMap f (U n) (Y n) (h n)) z - 1‖) ''
        Metric.closedBall c R)) l (𝓝 0)

/-- Good points in the half disk for a continuous unit representative of the
regular coefficient, with tolerance tending to zero. -/
def identityReturnGoodCenters_type : Prop :=
  ∀ {degree : ℕ} (hd : 2 ≤ degree) (f : Rat degree) (μ : SphereCoefficient univ)
    (l : Filter ℕ) (U : ℕ → Set ℂ) (Y : ℕ → ℂ → S) (h : ℕ → ℕ)
    (V : Set ℂ) (ν : PlaneCoefficient V) (c : ℂ) (R : ℝ),
    l ≤ atTop →
    LocalIdentityReturn hd f μ l U Y h V ν → IsIdentityReturnDisk V c R →
    ∃ (ω : ℂ → ℂ) (z₀ : ℕ → ℂ) (tol : ℕ → ℝ),
      ContinuousOn ω V ∧ (∀ z ∈ V, ‖ω z‖ = 1) ∧
      (ν : ℂ → ℂ) =ᵐ[planeArea.restrict V] ω ∧ Tendsto tol l (𝓝 0) ∧
      ∀ᶠ n in l, 0 < tol n ∧ IsIdentityReturnCenter f μ (Y n) ω (tol n) c R (z₀ n) ∧
        MeasureTheory.IntegrableOn (planeSphereBeltramiPull (Y n) μ) (disk c R) planeArea

/-- After the physical mark converges, a fixed Möbius coordinate sends a
critical point distinct from its limit to infinity and gives a uniform derivative bound. -/
def identityReturnPhysicalChart_type : Prop :=
  ∀ {degree : ℕ} (hd : 2 ≤ degree) (f : Rat degree) (l : Filter ℕ)
    (Y : ℕ → ℂ → S) (z₀ : ℕ → ℂ) (c : ℂ) (R : ℝ) (x₀ : S),
    0 < R →
    Tendsto (fun n => Y n (z₀ n)) l (𝓝 x₀) →
    (∀ᶠ n in l, z₀ n ∈ disk c (R / 2) ∧ PlaneSphereUnivalentOn (disk c R) (Y n) ∧
      Disjoint (Y n '' disk c R) (criticalSet univ f.val)) →
    ∃ (p : S) (A : Coefficients) (C : ℝ),
      p ∈ criticalSet univ f.val ∧ p ≠ x₀ ∧ Regular A ∧ mobiusMap A p = sphereInfty ∧
      Tendsto (fun n => finiteChart (mobiusMap A (Y n (z₀ n)))) l
        (𝓝 (finiteChart (mobiusMap A x₀))) ∧
      ∀ᶠ n in l, ‖deriv (finiteChart ∘ mobiusMap A ∘ Y n) (z₀ n)‖ ≤ C

/-- Goodness at every smaller radius gives the strong local limit in the
rescaled charts for every vanishing positive scale. -/
def identityReturnGoodZoom_type : Prop :=
  ∀ {degree : ℕ} (f : Rat degree) (μ : SphereCoefficient univ) (l : Filter ℕ)
    (Y : ℕ → ℂ → S) (ω : ℂ → ℂ) (z₀ : ℕ → ℂ) (tol : ℕ → ℝ)
    (c : ℂ) (R : ℝ) (z₀lim : ℂ),
    0 < R → z₀lim ∈ disk c R → ContinuousOn ω (disk c R) →
    (∀ z ∈ disk c R, ‖ω z‖ = 1) →
    Tendsto z₀ l (𝓝 z₀lim) → Tendsto tol l (𝓝 0) →
    (∀ᶠ n in l, PlaneSphereUnivalentOn (disk c R) (Y n) ∧
      IsIdentityReturnCenter f μ (Y n) ω (tol n) c R (z₀ n) ∧
      MeasureTheory.IntegrableOn (planeSphereBeltramiPull (Y n) μ) (disk c R) planeArea) →
    ‖ω z₀lim‖ = 1 ∧
    ∀ s : ℕ → ℝ, (∀ᶠ n in l, 0 < s n) → Tendsto s l (𝓝 0) →
      CoefficientTendstoLocallyL1 l
        (fun n => (fun u : ℂ => z₀ n + (s n : ℂ) * u) ⁻¹' disk c R)
        (fun n => planeSphereBeltramiPull (fun u => Y n (z₀ n + (s n : ℂ) * u)) μ)
        univ (fun _ => ω z₀lim)

/-- Existence of the finite minimum and bounds for its nonzero displacement and
shrinking scale, using the derivative convergence of the prefix result. -/
def identityReturnMinimum_type : Prop :=
  ∀ {degree : ℕ} (hd : 2 ≤ degree) (f : Rat degree) (μ : SphereCoefficient univ)
    (l : Filter ℕ) (U : ℕ → Set ℂ) (Y : ℕ → ℂ → S) (h : ℕ → ℕ)
    (V : Set ℂ) (ν : PlaneCoefficient V) (c : ℂ) (R : ℝ) (z₀ : ℕ → ℂ),
    let D := Metric.closedBall c R
    let displacement n j := identityReturnDisplacement f (U n) (Y n) (z₀ n) j
    let ε n := identityReturnEpsilon f (U n) (Y n) D (z₀ n) (h n)
    let ρ n p := identityReturnScale f (U n) (Y n) D (z₀ n) (h n) p
    LocalIdentityReturn hd f μ l U Y h V ν → IsIdentityReturnDisk V c R →
    (∀ᶠ n in l, z₀ n ∈ disk c (R / 2) ∧ ¬ DynSpec.IsPeriodic f (Y n (z₀ n))) →
    Tendsto (fun n => sSup ((fun z =>
      ‖deriv (identityReturnMap f (U n) (Y n) (h n)) z - 1‖) '' D)) l (𝓝 0) →
    ∃ p : ℕ → ℕ,
      (∀ᶠ n in l, IsMinimizingIdentityReturn f (U n) (Y n) D (z₀ n) (h n) (p n) ∧
        0 < ‖displacement n (p n)‖ ∧ ‖displacement n (p n)‖ ≤ ‖displacement n (h n)‖ ∧
        ‖displacement n (h n)‖ ≤ ε n ^ 2 ∧ 0 < ρ n (p n) ∧
        ρ n (p n) ≤ ε n * Real.sqrt (ε n)) ∧
      Tendsto ε l (𝓝 0) ∧ Tendsto (fun n => ρ n (p n)) l (𝓝 0)

/-- Simultaneous compact selection of the parameter mark, the physical mark,
and the unit direction of the minimizing displacement. -/
def identityReturnSelect_type : Prop :=
  ∀ (l : Filter ℕ) [l.NeBot] (c : ℂ) (R : ℝ) (z₀ d : ℕ → ℂ) (x : ℕ → S),
    (∀ᶠ n in l, z₀ n ∈ disk c (R / 2) ∧ d n ≠ 0) →
    ∃ (l' : Filter ℕ) (z₀lim : ℂ) (x₀ : S) (v : ℂ),
      l'.NeBot ∧ l' ≤ l ∧ z₀lim ∈ Metric.closedBall c (R / 2) ∧ ‖v‖ = 1 ∧
      Tendsto z₀ l' (𝓝 z₀lim) ∧ Tendsto x l' (𝓝 x₀) ∧
      Tendsto (fun n => d n / (‖d n‖ : ℂ)) l' (𝓝 v)

end YeChenII.RtMarkedSpec
