import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTwo
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRadiusDef
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace YeChenII.RtCylDataSpec

open DiskSpec (S sphereFinite finiteChart HolomorphicOn)
open RtTwoSpec (AffineReturnMap ReturnTimes normalizedReturn normalizedReturnDomain)

/-- The affine map, positive short and long times, and initial center at one index. -/
structure CylinderReturn where
  affineMap : AffineReturnMap
  h : ℕ
  k : ℕ
  times : ReturnTimes h k
  p : ℂ

namespace CylinderReturn

def iterate (r : CylinderReturn) (a : ℕ) (z : ℂ) : S :=
  (r.affineMap.map.val^[a]) (sphereFinite z)

def finiteIterate (r : CylinderReturn) (a : ℕ) (z : ℂ) : ℂ :=
  finiteChart (r.iterate a z)

def displacement (r : CylinderReturn) (z : ℂ) : ℂ :=
  r.finiteIterate r.k z - z

def radius (r : CylinderReturn) (z : ℂ) : ℝ :=
  RtRadiusDefSpec.iterateUnivalenceRadius r.affineMap.map r.h
    r.affineMap.degree_ge_two r.affineMap.infinity_critical
    (Nat.succ_le_of_lt (lt_trans r.times.1 r.times.2)) z

end CylinderReturn

/-- The two normalized convergences and the primitive earlier-displacement
bound. Use the fixed or successive filter and map setup from `RtTwoSpec`. -/
def CylinderInput {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn) : Prop :=
  RtTwoSpec.TwoReturnConvergence l (fun i => (r i).affineMap.map.val)
    (fun i => (r i).h) (fun i => (r i).k) (fun i => (r i).p) ∧
  (∀ᶠ i in l, RtTwoSpec.EarlierReturnDisplacement (r i).affineMap.map.val
    (r i).h (r i).k (r i).p)

/-- The two directions of a time or height interval. -/
inductive CylinderEnd
  | lower
  | upper

/-- Extended real endpoints allow unbounded intervals. The times and heights
inside the interval are real. -/
structure CylinderInterval where
  lower : EReal
  upper : EReal

namespace CylinderInterval

def interior (J : CylinderInterval) : Set ℝ :=
  {x | J.lower < (x : EReal) ∧ (x : EReal) < J.upper}

/-- Include every finite endpoint of an interval containing zero. -/
def withEnds (J : CylinderInterval) : Set ℝ :=
  {x | J.lower ≤ (x : EReal) ∧ (x : EReal) ≤ J.upper}

def endpoint (J : CylinderInterval) (s : CylinderEnd) : EReal :=
  match s with
  | .lower => J.lower
  | .upper => J.upper

def infinite (J : CylinderInterval) (s : CylinderEnd) : Prop :=
  match s with
  | .lower => J.lower = ⊥
  | .upper => J.upper = ⊤

/-- Take the limit along the interval, using the ordinary filter at infinity. -/
def atInfiniteEnd (J : CylinderInterval) (s : CylinderEnd) : Filter ℝ :=
  (match s with | .lower => atBot | .upper => atTop) ⊓ 𝓟 J.interior

/-- The straight strip with the given extra margin at each finite end. -/
def strip (J : CylinderInterval) (margin : ℝ) : Set ℂ :=
  {z | J.lower < ((z.im + margin : ℝ) : EReal) ∧
    ((z.im - margin : ℝ) : EReal) < J.upper}

end CylinderInterval

structure CylinderTrajectory where
  time : CylinderInterval
  w : ℝ → ℂ

namespace CylinderTrajectory

def d (T : CylinderTrajectory) (r : CylinderReturn) (t : ℝ) : ℂ :=
  r.displacement (T.w t)

end CylinderTrajectory

/-- The initial condition and the real-time ODE on the open time interval. -/
def CylinderODE (r : CylinderReturn) (T : CylinderTrajectory) : Prop :=
  0 ∈ T.time.interior ∧ T.w 0 = r.p ∧
  ∀ t ∈ T.time.interior,
    r.iterate r.k (T.w t) ∈ finiteChart.source ∧
      HasDerivAt T.w (Complex.I * T.d r t) t

/-- The strict stopping tests. A common strict upper bound on the closed
radius-100 disk expresses the strict bound on its maximum. -/
def CylinderStopTests (r : CylinderReturn) (α τ : ℝ) (w : ℂ) : Prop :=
  let d := r.displacement w
  r.iterate r.k w ∈ finiteChart.source ∧ d ≠ 0 ∧
    ‖d‖ < α * r.radius w ∧
    DifferentiableAt ℂ r.displacement w ∧ ‖deriv r.displacement w‖ < α ∧
    ∃ b < τ * ‖d‖, ∀ u ∈ closedBall (0 : ℂ) 100,
      r.iterate r.h (w + d * u) ∈ finiteChart.source ∧
        ‖r.finiteIterate r.h (w + d * u) - (w + d * u)‖ ≤ b

/-- The weak long-return stopping bound on the entire radius-100 disk. -/
def CylinderStopLongReturnBound (r : CylinderReturn) (τ : ℝ) (w : ℂ) : Prop :=
  let d := r.displacement w
  ∀ u ∈ closedBall (0 : ℂ) 100,
    r.iterate r.h (w + d * u) ∈ finiteChart.source ∧
      ‖r.finiteIterate r.h (w + d * u) - (w + d * u)‖ ≤ τ * ‖d‖

/-- A solution on the maximal interval through zero satisfying the strict tests. -/
def StoppedCylinderCurve (r : CylinderReturn) (α τ : ℝ) (T : CylinderTrajectory) : Prop :=
  CylinderODE r T ∧
  (∀ t ∈ T.time.interior, CylinderStopTests r α τ (T.w t)) ∧
  ∀ U : CylinderTrajectory, CylinderODE r U →
    (∀ t ∈ U.time.interior, CylinderStopTests r α τ (U.w t)) →
    T.time.interior ⊆ U.time.interior → EqOn T.w U.w T.time.interior →
    U.time.interior ⊆ T.time.interior

/-- A finite stop has a finite limit and nonzero displacement, with the weak
tests and at least one saturated test. -/
def CylinderStopEndpoints (r : CylinderReturn) (α τ : ℝ) (T : CylinderTrajectory) : Prop :=
  ∀ (s : CylinderEnd) (e : ℝ), T.time.endpoint s = (e : EReal) →
    let w := T.w e
    let d := T.d r e
    Tendsto T.w (𝓝[T.time.interior] e) (𝓝 w) ∧
    r.iterate r.k w ∈ finiteChart.source ∧ d ≠ 0 ∧ 0 < r.radius w ∧
    ‖d‖ ≤ α * r.radius w ∧
    DifferentiableAt ℂ r.displacement w ∧ ‖deriv r.displacement w‖ ≤ α ∧
    CylinderStopLongReturnBound r τ w ∧
    (‖d‖ = α * r.radius w ∨ ‖deriv r.displacement w‖ = α ∨
      ∃ u ∈ closedBall (0 : ℂ) 100,
        ‖r.finiteIterate r.h (w + d * u) - (w + d * u)‖ = τ * ‖d‖)

/-- Cylinder data at one index. The part of each function used in the
construction is specified by the predicates below. -/
structure CylinderData where
  trajectory : CylinderTrajectory
  heights : CylinderInterval
  x₀ : ℝ → ℝ
  heightAtTime : ℝ → ℝ
  timeAtHeight : ℝ → ℝ
  windowDomain : Set ℂ
  W : ℂ → ℂ
  Δ : ℂ → ℂ
  τ : ℝ
  capHeight : CylinderEnd → ℝ
  endPoint : CylinderEnd → ℂ

namespace CylinderData

def graph (C : CylinderData) (y : ℝ) : ℂ :=
  (C.x₀ y : ℂ) + (y : ℂ) * Complex.I

def center (C : CylinderData) (y : ℝ) : ℂ :=
  C.W (C.graph y)

def step (C : CylinderData) (r : CylinderReturn) (y : ℝ) : ℂ :=
  r.displacement (C.center y)

def chart (C : CylinderData) (r : CylinderReturn) (y : ℝ) (u : ℂ) : ℂ :=
  C.center y + C.step r y * u

def inverseChart (C : CylinderData) (r : CylinderReturn) (y : ℝ) (z : ℂ) : ℂ :=
  (z - C.center y) / C.step r y

def lift (C : CylinderData) (z : ℂ) : ℂ :=
  z + C.Δ z

/-- Cap a finite end at its chosen height and retain an infinite end. -/
def truncatedHeights (C : CylinderData) : CylinderInterval where
  lower := if C.heights.lower = ⊥ then ⊥ else (C.capHeight .lower : EReal)
  upper := if C.heights.upper = ⊤ then ⊤ else (C.capHeight .upper : EReal)

end CylinderData

/-- The smooth graph and its increasing change of variable, with the same
physical trajectory at every height, including at finite endpoints. -/
def CylinderGraph (r : CylinderReturn) (C : CylinderData) : Prop :=
  let T := C.trajectory
  let J := C.heights
  CylinderODE r T ∧ 0 ∈ J.interior ∧ C.x₀ 0 = 0 ∧
  ContDiffOn ℝ ∞ C.x₀ J.withEnds ∧
  C.heightAtTime 0 = 0 ∧
  ContDiffOn ℝ 1 C.heightAtTime T.time.withEnds ∧
  StrictMonoOn C.heightAtTime T.time.withEnds ∧
  BijOn C.heightAtTime T.time.interior J.interior ∧
  BijOn C.heightAtTime T.time.withEnds J.withEnds ∧
  InvOn C.timeAtHeight C.heightAtTime T.time.withEnds J.withEnds ∧
  ContinuousOn T.w T.time.withEnds ∧
  C.center 0 = r.p ∧
  ∀ y ∈ J.withEnds, C.center y = T.w (C.timeAtHeight y) ∧
    r.iterate r.k (C.center y) ∈ finiteChart.source ∧ C.step r y ≠ 0

/-- Holomorphicity on a common neighborhood and injectivity on each
individual closed graph disk. -/
def CylinderWindowsOn (C : CylinderData) (radius : ℝ) : Prop :=
  HolomorphicOn C.windowDomain C.W ∧
    ∀ y ∈ C.heights.withEnds, closedBall (C.graph y) radius ⊆ C.windowDomain ∧
      InjOn C.W (closedBall (C.graph y) radius)

/-- Error in the window value and in its complex derivative in physical units. -/
def CylinderWindowValueBound (r : CylinderReturn) (C : CylinderData) (radius ε : ℝ) : Prop :=
  ∀ y ∈ C.heights.withEnds, ∀ u ∈ closedBall (0 : ℂ) radius,
    ‖C.inverseChart r y (C.W (C.graph y + u)) - u‖ ≤ ε

def CylinderWindowDerivativeBound (r : CylinderReturn) (C : CylinderData) (radius ε : ℝ) : Prop :=
  ∀ y ∈ C.heights.withEnds, ∀ u ∈ closedBall (0 : ℂ) radius,
    ‖deriv C.W (C.graph y + u) / C.step r y - 1‖ ≤ ε

def CylinderTranslation (r : CylinderReturn) (C : CylinderData) (radius : ℝ) : Prop :=
  ∀ y ∈ C.heights.withEnds, ∀ z ∈ ball (C.graph y) radius,
    z ∈ C.windowDomain ∧ z + 1 ∈ C.windowDomain ∧
      r.iterate r.k (C.W z) = sphereFinite (C.W (z + 1))

/-- Fixed-error windows before the upgrade to vanishing errors. -/
def FixedCylinderWindows (r : CylinderReturn) (C : CylinderData) (ε : ℝ) : Prop :=
  CylinderWindowsOn C 10 ∧ CylinderWindowValueBound r C 10 ε ∧
    CylinderWindowDerivativeBound r C 10 ε ∧ CylinderTranslation r C 9 ∧
    ∀ y ∈ C.heights.withEnds, |derivWithin C.x₀ C.heights.withEnds y| < 1 / 10

/-- The periodic lift and its displacement bound on the strip with margin four. -/
def CylinderLiftOnStrip (C : CylinderData) : Prop :=
  HolomorphicOn (C.heights.strip 4) C.lift ∧
    (∀ z ∈ C.heights.strip 4, C.Δ (z + 1) = C.Δ z) ∧
    ∀ z ∈ C.heights.strip 4, ‖C.Δ z‖ ≤ 2 * C.τ

def CylinderLiftDerivativeBound (C : CylinderData) (K : ℝ) : Prop :=
  ∀ z ∈ C.heights.strip 3, ‖deriv C.Δ z‖ ≤ K * C.τ

/-- The three conjugacy equations on every open radius-four window. -/
def CylinderLiftEquations (r : CylinderReturn) (C : CylinderData) : Prop :=
  CylinderTranslation r C 4 ∧
    ∀ y ∈ C.heights.withEnds, ∀ z ∈ ball (C.graph y) 4,
      z ∈ C.heights.strip 4 ∧ C.lift z ∈ C.windowDomain ∧
      C.lift z - 1 ∈ C.windowDomain ∧
      r.iterate r.h (C.W z) = sphereFinite (C.W (C.lift z)) ∧
      r.iterate (r.h - r.k) (C.W z) = sphereFinite (C.W (C.lift z - 1))

def CylinderLongReturnBound (r : CylinderReturn) (C : CylinderData) : Prop :=
  ∀ y ∈ C.heights.withEnds,
    r.iterate r.h (C.center y) ∈ finiteChart.source ∧
    ‖r.finiteIterate r.h (C.center y) - C.center y‖ ≤ C.τ * ‖C.step r y‖

def CylinderEarlierReturnMargin (r : CylinderReturn) (C : CylinderData) (δ : ℝ) : Prop :=
  ∀ y ∈ C.heights.withEnds, ∀ a : ℕ, 0 < a → a < r.h →
    r.iterate a (C.center y) ∈ finiteChart.source ∧
    δ * ‖C.step r y‖ ≤ ‖r.finiteIterate a (C.center y) - C.center y‖

/-- Convergence on plane compacta uniformly over the whole graph. -/
def CylinderReturnConvergence {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn)
    (C : ι → CylinderData) (a : ι → ℕ) (target : ℂ → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K →
    (∀ᶠ i in l, ∀ y ∈ (C i).heights.withEnds,
      K ⊆ normalizedReturnDomain (r i).affineMap.map.val (a i)
        ((C i).center y) ((C i).step (r i) y)) ∧
    ∀ ε > 0, ∀ᶠ i in l, ∀ y ∈ (C i).heights.withEnds, ∀ u ∈ K,
      ‖normalizedReturn (r i).affineMap.map.val (a i)
        ((C i).center y) ((C i).step (r i) y) u - target u‖ < ε

/-- The two improved quantities used to upgrade the fixed-error windows. -/
def ImprovedCylinderBounds {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn)
    (C : ι → CylinderData) : Prop :=
  (∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ y ∈ (C i).heights.withEnds,
    0 < (r i).radius ((C i).center y) ∧
      ‖(C i).step (r i) y‖ / (r i).radius ((C i).center y) < ε) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ y ∈ (C i).heights.withEnds,
    ‖deriv (r i).displacement ((C i).center y)‖ < ε)

/-- At bounded heights, normalize by the initial center and initial step.
Include the full closed radius-eight window for values and first derivatives,
and all higher derivatives on compact subdisks of the window. -/
def CylinderBoundedHeightConvergence {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn)
    (C : ι → CylinderData) : Prop :=
  ∀ H ≥ (0 : ℝ), ∀ n : ℕ, ∀ R : ℝ, (if n ≤ 1 then R ≤ 8 else R < 8) →
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ y ∈ (C i).heights.withEnds, |y| ≤ H →
      ∀ z ∈ closedBall ((C i).graph y) R,
        ‖iteratedDeriv n (fun v => ((C i).W v - (r i).p) / (r i).displacement (r i).p) z -
          iteratedDeriv n (id : ℂ → ℂ) z‖ < ε

/-- The pointwise cap lower bound with the cap between one and two units inward. -/
def CylinderCaps (C : CylinderData) (m : ℝ) : Prop :=
  0 < m ∧
  ∀ (s : CylinderEnd) (e : ℝ), C.heights.endpoint s = (e : EReal) →
    let y := C.capHeight s
    (match s with
      | .lower => y - e ∈ Icc (1 : ℝ) 2
      | .upper => e - y ∈ Icc (1 : ℝ) 2) ∧
    y ∈ C.heights.interior ∧
    ∀ x : ℝ, m ≤ ‖C.Δ ((x : ℂ) + (y : ℂ) * Complex.I)‖

/-- At an infinite end use a separate ordinary limit for each actual index. -/
def CylinderInfiniteEnds (r : CylinderReturn) (C : CylinderData) : Prop :=
  ∀ s : CylinderEnd, C.heights.infinite s →
    let p := C.endPoint s
    Tendsto C.center (C.heights.atInfiniteEnd s) (𝓝 p) ∧
    r.iterate r.h p = sphereFinite p ∧ r.iterate r.k p = sphereFinite p

/-- Check multipliers on the strip, and exact physical period on a
representative in the horizontal unit interval at the graph. -/
def CylinderZeros (r : CylinderReturn) (C : CylinderData) : Prop :=
  ∀ z : ℂ, z.im ∈ C.heights.interior → C.Δ z = 0 →
    deriv C.lift z ≠ 1 ∧ 1 ≤ ‖deriv C.lift z‖ ∧
    ∃ j : ℤ, let v := z + (j : ℂ)
      0 ≤ v.re - C.x₀ z.im ∧ v.re - C.x₀ z.im < 1 ∧
      Function.minimalPeriod r.affineMap.map.val (sphereFinite (C.W v)) = r.h

/-- The conclusions of Proposition 6.1(i), together with the diverging heights
and the uniform errors of its graph and change of variable. -/
def CylinderPartOne {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn)
    (C : ι → CylinderData) : Prop :=
  (∀ᶠ i in l, 0 < (C i).τ ∧ CylinderGraph (r i) (C i) ∧ CylinderWindowsOn (C i) 8 ∧
    CylinderLongReturnBound (r i) (C i) ∧ CylinderLiftOnStrip (C i) ∧
    CylinderLiftEquations (r i) (C i)) ∧
  Tendsto (fun i => (C i).τ) l (𝓝 0) ∧
  Tendsto (fun i => (C i).heights.lower) l (𝓝 ⊥) ∧
  Tendsto (fun i => (C i).heights.upper) l (𝓝 ⊤) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ y ∈ (C i).heights.withEnds,
    |derivWithin (C i).x₀ (C i).heights.withEnds y| < ε) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ t ∈ (C i).trajectory.time.withEnds,
    |derivWithin (C i).heightAtTime (C i).trajectory.time.withEnds t - 1| < ε) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ i in l, CylinderWindowValueBound (r i) (C i) 8 ε) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ i in l, CylinderWindowDerivativeBound (r i) (C i) 8 ε) ∧
  CylinderReturnConvergence l r C (fun i => (r i).h) id ∧
  CylinderReturnConvergence l r C (fun i => (r i).k) (fun u => u + 1) ∧
  (∃ δ > (0 : ℝ), ∀ᶠ i in l, CylinderEarlierReturnMargin (r i) (C i) δ) ∧
  (∃ K > (0 : ℝ), ∀ᶠ i in l, CylinderLiftDerivativeBound (C i) K) ∧
  CylinderBoundedHeightConvergence l r C

/-- The finite and infinite end conclusions, the cap comparison, and the
conclusions for zeros, with the same data as in part (i). -/
def CylinderPartTwo {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn)
    (θ : ι → ℝ) (mStar : ℝ → ℝ) (C : ι → CylinderData) : Prop :=
  (∀ᶠ i in l, (∃ s : CylinderEnd, ∃ y : ℝ, (C i).heights.endpoint s = (y : EReal)) ∧
    CylinderCaps (C i) (mStar (C i).τ) ∧ CylinderInfiniteEnds (r i) (C i) ∧
    CylinderZeros (r i) (C i)) ∧
  LimitSpec.ScaleIsLittleO l θ (fun i => mStar (C i).τ)

/-- The full Proposition 6.1 output at a prescribed θ, independently of
how the graph, lift, and caps were constructed. -/
def CylinderOutput {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn)
    (θ : ι → ℝ) (mStar : ℝ → ℝ) (C : ι → CylinderData) : Prop :=
  CylinderPartOne l r C ∧ CylinderPartTwo l r θ mStar C

section BindingTypes

abbrev CylinderReturn_type := type_of% (@CylinderReturn)
abbrev CylinderReturn_value : CylinderReturn_type := CylinderReturn
abbrev CylinderReturn.iterate_type := type_of% (@CylinderReturn.iterate)
abbrev CylinderReturn.finiteIterate_type := type_of% (@CylinderReturn.finiteIterate)
abbrev CylinderReturn.displacement_type := type_of% (@CylinderReturn.displacement)
abbrev CylinderReturn.radius_type := type_of% (@CylinderReturn.radius)
abbrev CylinderInput_type := type_of% (@CylinderInput)
abbrev CylinderEnd_type := type_of% (@CylinderEnd)
abbrev CylinderEnd_value : CylinderEnd_type := CylinderEnd
abbrev CylinderInterval_type := type_of% (@CylinderInterval)
abbrev CylinderInterval_value : CylinderInterval_type := CylinderInterval
abbrev CylinderInterval.interior_type := type_of% (@CylinderInterval.interior)
abbrev CylinderInterval.withEnds_type := type_of% (@CylinderInterval.withEnds)
abbrev CylinderInterval.endpoint_type := type_of% (@CylinderInterval.endpoint)
abbrev CylinderInterval.infinite_type := type_of% (@CylinderInterval.infinite)
abbrev CylinderInterval.atInfiniteEnd_type := type_of% (@CylinderInterval.atInfiniteEnd)
abbrev CylinderInterval.strip_type := type_of% (@CylinderInterval.strip)
abbrev CylinderTrajectory_type := type_of% (@CylinderTrajectory)
abbrev CylinderTrajectory_value : CylinderTrajectory_type := CylinderTrajectory
abbrev CylinderTrajectory.d_type := type_of% (@CylinderTrajectory.d)
abbrev CylinderODE_type := type_of% (@CylinderODE)
abbrev CylinderStopTests_type := type_of% (@CylinderStopTests)
abbrev CylinderStopLongReturnBound_type := type_of% (@CylinderStopLongReturnBound)
abbrev StoppedCylinderCurve_type := type_of% (@StoppedCylinderCurve)
abbrev CylinderStopEndpoints_type := type_of% (@CylinderStopEndpoints)
abbrev CylinderData_type := type_of% (@CylinderData)
abbrev CylinderData_value : CylinderData_type := CylinderData
abbrev CylinderData.graph_type := type_of% (@CylinderData.graph)
abbrev CylinderData.center_type := type_of% (@CylinderData.center)
abbrev CylinderData.step_type := type_of% (@CylinderData.step)
abbrev CylinderData.chart_type := type_of% (@CylinderData.chart)
abbrev CylinderData.inverseChart_type := type_of% (@CylinderData.inverseChart)
abbrev CylinderData.lift_type := type_of% (@CylinderData.lift)
abbrev CylinderData.truncatedHeights_type := type_of% (@CylinderData.truncatedHeights)
abbrev CylinderGraph_type := type_of% (@CylinderGraph)
abbrev CylinderWindowsOn_type := type_of% (@CylinderWindowsOn)
abbrev CylinderWindowValueBound_type := type_of% (@CylinderWindowValueBound)
abbrev CylinderWindowDerivativeBound_type := type_of% (@CylinderWindowDerivativeBound)
abbrev CylinderTranslation_type := type_of% (@CylinderTranslation)
abbrev FixedCylinderWindows_type := type_of% (@FixedCylinderWindows)
abbrev CylinderLiftOnStrip_type := type_of% (@CylinderLiftOnStrip)
abbrev CylinderLiftDerivativeBound_type := type_of% (@CylinderLiftDerivativeBound)
abbrev CylinderLiftEquations_type := type_of% (@CylinderLiftEquations)
abbrev CylinderLongReturnBound_type := type_of% (@CylinderLongReturnBound)
abbrev CylinderEarlierReturnMargin_type := type_of% (@CylinderEarlierReturnMargin)
abbrev CylinderReturnConvergence_type := type_of% (@CylinderReturnConvergence)
abbrev ImprovedCylinderBounds_type := type_of% (@ImprovedCylinderBounds)
abbrev CylinderBoundedHeightConvergence_type := type_of% (@CylinderBoundedHeightConvergence)
abbrev CylinderCaps_type := type_of% (@CylinderCaps)
abbrev CylinderInfiniteEnds_type := type_of% (@CylinderInfiniteEnds)
abbrev CylinderZeros_type := type_of% (@CylinderZeros)
abbrev CylinderPartOne_type := type_of% (@CylinderPartOne)
abbrev CylinderPartTwo_type := type_of% (@CylinderPartTwo)
abbrev CylinderOutput_type := type_of% (@CylinderOutput)

end BindingTypes

end YeChenII.RtCylDataSpec
