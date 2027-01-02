import Mathlib.Analysis.InnerProductSpace.Positive
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set Filter Topology
namespace IndexGeometry.GEO12.Parabolic

/-- Frozen spatial directions. In coordinates take lines in the columns of
a square root of the principal matrix and a line in the drift direction.
Curved paths allow the connection terms to be included in the acceleration. -/
structure Directions (X : Type) [TopologicalSpace X] (x : X) where
  n : ℕ
  path : Fin n → ℝ → X
  drift : ℝ → X
  base : ∀ i, path i 0 = x
  start : drift 0 = x
  cont : ∀ i, ContinuousAt (path i) 0
  continuous : ContinuousAt drift 0

variable {X : Type} [TopologicalSpace X] {x : X}
abbrev Field (X : Type) [TopologicalSpace X] := ℝ → (x : X) → Directions X x
def Regular (D : Directions X x) (f : X → ℝ) : Prop :=
  DifferentiableAt ℝ (f ∘ D.drift) 0 ∧ ∀ i,
    (∀ᶠ z in 𝓝 (0 : ℝ), DifferentiableAt ℝ (f ∘ D.path i) z) ∧
    DifferentiableAt ℝ (deriv (f ∘ D.path i)) 0

def L (D : Directions X x) (f : X → ℝ) :=
  deriv (f ∘ D.drift) 0 + ∑ i, deriv (deriv (f ∘ D.path i)) 0

def energy (D : Directions X x) (f : X → ℝ) :=
  ∑ i, (deriv (f ∘ D.path i) 0)^2

def Super (A : Field X) (c u : ℝ → X → ℝ) (t : ℝ) (x : X) : Prop :=
  Regular (A t x) (u t) ∧ ∃ d, HasDerivWithinAt (fun s => u s x) d (Iio t) t ∧
    L (A t x) (u t) + c t x * u t x ≤ d

/-- Local uniform ellipticity tested on squared coordinate distances ρ from
nearby centres. In a chart, Lρ = 2 tr a + 2 b·(z-y) and
energy ρ = 4 (z-y)ᵀ a (z-y). Only these two bounds are needed. -/
def Elliptic (A : Field X) (c : ℝ → X → ℝ) (U : Set X) (a b : ℝ) :=
  ∀ x ∈ U, ∀ᶠ y in 𝓝 x, ∃ (K : Set X) (ρ : X → ℝ) (R B lam : ℝ),
    IsCompact K ∧ K ⊆ U ∧ y ∈ K ∧ x ∈ K ∧ ContinuousOn ρ K ∧ ρ y = 0 ∧
    (∀ z ∈ K, z ≠ y → 0 < ρ z) ∧ ρ x < R ∧ 0 < lam ∧
    ∀ z ∈ K, ρ z < R → K ∈ 𝓝 z ∧ ∀ t ∈ Ioc a b,
      Regular (A t z) ρ ∧ L (A t z) ρ ≤ B ∧
      lam * ρ z ≤ energy (A t z) ρ ∧ |c t z| ≤ B

/-- Apply to the difference supersolution minus subsolution. -/
def comparisonSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (K : Set X) (a b C : ℝ)
    (A : Field X) (c u : ℝ → X → ℝ), IsCompact K →
    ContinuousOn (Function.uncurry u) (Icc a b ×ˢ K) →
    (∀ x ∈ K, 0 ≤ u a x) →
    (∀ t ∈ Ioc a b, ∀ x ∈ K, u t x < 0 → K ∈ 𝓝 x ∧ c t x ≤ C ∧ Super A c u t x) →
    ∀ t ∈ Icc a b, ∀ x ∈ K, 0 ≤ u t x

def strongSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (U : Set X) (a b : ℝ)
    (A : Field X) (c u : ℝ → X → ℝ), IsPreconnected U → Elliptic A c U a b →
    ContinuousOn (Function.uncurry u) (Icc a b ×ˢ U) →
    (∀ t ∈ Icc a b, ∀ x ∈ U, 0 ≤ u t x) →
    (∀ t ∈ Ioc a b, ∀ x ∈ U, Super A c u t x) →
    ∀ t ∈ Ioc a b, ∀ x ∈ U, u t x = 0 → ∀ s ∈ Icc a t, ∀ y ∈ U, u s y = 0

/-- Right Dini bounds in strict test-slope form. The compact space may carry
any evolving metric. m and M are the attained spatial extrema. -/
def extremaSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] (u d : ℝ → X → ℝ)
    (t b : ℝ) (m M : ℝ → ℝ), t < b →
    ContinuousOn (Function.uncurry u) (Icc t b ×ˢ univ) →
    ContinuousOn (Function.uncurry d) (Icc t b ×ˢ univ) →
    (∀ s ∈ Ioo t b, ∀ x, HasDerivAt (fun r => u r x) (d s x) s) →
    (∀ s ∈ Icc t b, (∀ x, m s ≤ u s x ∧ u s x ≤ M s) ∧
      (∃ x, u s x = m s) ∧ (∃ x, u s x = M s)) →
    (∀ k : ℝ, (∀ x, u t x = m t → k < d t x) →
      ∀ᶠ s in 𝓝[>] t, m t + k * (s-t) ≤ m s) ∧
    (∀ k : ℝ, (∀ x, u t x = M t → d t x < k) →
      ∀ᶠ s in 𝓝[>] t, M s ≤ M t + k * (s-t))

abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Principal (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def contract {n : ℕ} (A : Principal n) (H : Coord n → Coord n → ℝ) :=
  ∑ i, ∑ j, A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

def operator {n : ℕ} (A : Principal n) (v : Coord n) (f : Coord n → ℝ) (p : Coord n) :=
  fderiv ℝ f p v + contract A (fun w z => fderiv ℝ (fderiv ℝ f) p w z)

/-- Nondivergence form in local coordinates. The drift includes any
first order terms from the connection. -/
def CoordSuper {n : ℕ} (e : OpenPartialHomeomorph X (Coord n))
    (A : Principal n) (v : Coord n) (c : ℝ) (u : ℝ → X → ℝ) (t : ℝ) (x : X) :=
  ContDiffAt ℝ 2 (u t ∘ e.symm) (e x) ∧
  ∃ d, HasDerivWithinAt (fun s => u s x) d (Iio t) t ∧
    operator A v (u t ∘ e.symm) (e x) + c * u t x ≤ d

def matrixComparisonSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (K : Set X) (a b C : ℝ)
    (c u : ℝ → X → ℝ), IsCompact K →
    ContinuousOn (Function.uncurry u) (Icc a b ×ˢ K) →
    (∀ x ∈ K, 0 ≤ u a x) →
    (∀ t ∈ Ioc a b, ∀ x ∈ K, u t x < 0 → K ∈ 𝓝 x ∧ c t x ≤ C ∧
      ∃ (n : ℕ) (e : OpenPartialHomeomorph X (Coord n)) (A : Principal n) (v : Coord n),
        x ∈ e.source ∧ A.PosSemidef ∧ CoordSuper e A v (c t x) u t x) →
    ∀ t ∈ Icc a b, ∀ x ∈ K, 0 ≤ u t x

/-- Local uniform lower bound on the quadratic form and upper bound on
the trace. Coefficients can be chosen pointwise in each chart. -/
def UniformSuper (U : Set X) (a b : ℝ) (c u : ℝ → X → ℝ) :=
  ∀ x ∈ U, ∃ (n : ℕ) (e : OpenPartialHomeomorph X (Coord n)) (l B : ℝ),
    x ∈ e.source ∧ e.source ⊆ U ∧ 0 < l ∧
    ∀ z ∈ e.source, ∀ t ∈ Ioc a b, |c t z| ≤ B ∧
      ∃ (A : Principal n) (v : Coord n), A.PosSemidef ∧
        (∀ w : Coord n, l * ‖w‖^2 ≤ ∑ i, ∑ j, A i j * (w i * w j)) ∧
        (∑ i, A i i) ≤ B ∧ ‖v‖ ≤ B ∧ CoordSuper e A v (c t z) u t z

def matrixStrongSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (U : Set X) (a b : ℝ)
    (c u : ℝ → X → ℝ), IsPreconnected U → UniformSuper U a b c u →
    ContinuousOn (Function.uncurry u) (Icc a b ×ˢ U) →
    (∀ t ∈ Icc a b, ∀ x ∈ U, 0 ≤ u t x) →
    ∀ t ∈ Ioc a b, ∀ x ∈ U, u t x = 0 → ∀ s ∈ Icc a t, ∀ y ∈ U, u s y = 0
end IndexGeometry.GEO12.Parabolic
