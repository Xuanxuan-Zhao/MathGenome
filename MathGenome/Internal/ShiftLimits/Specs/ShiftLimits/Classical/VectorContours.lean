import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApHilbert
import Mathlib.MeasureTheory.Function.L2Space

open Complex Filter Metric Set MeasureTheory
open scoped Topology NNReal ENNReal Interval ComplexConjugate

namespace ShiftLimits.Classical.VectorContours.Specs

open OrdinaryV89.ApHilbertSpec (WeakHolomorphic heightPower cutoffMean meanJet
  heightLaplacian forcing)

universe u v

/-- Uniform convergence over tagged partitions of the circle parameter interval. -/
def CircleSums : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  ∀ {F : ℂ → H} {U : Set ℂ} {a : ℂ} {r : ℝ},
    0 ≤ r → sphere a r ⊆ U → ContinuousOn F U →
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (t τ : ℕ → ℝ),
      Monotone t → t 0 = 0 → t n = 2 * Real.pi →
      (∀ j < n, τ j ∈ Icc (t j) (t (j + 1)) ∧ t (j + 1) - t j < δ) →
      ‖(∑ j ∈ Finset.range n, (t (j + 1) - t j) •
        (deriv (circleMap a r) (τ j) • F (circleMap a r (τ j)))) -
          (∮ w in C(a, r), F w)‖ < ε

/-- Contour sums with complex increments of the circle itself. -/
def CircleChordSums : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  ∀ {F : ℂ → H} {a : ℂ} {r : ℝ}, 0 ≤ r → ContinuousOn F (sphere a r) →
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (t τ : ℕ → ℝ),
      Monotone t → t 0 = 0 → t n = 2 * Real.pi →
      (∀ j < n, τ j ∈ Icc (t j) (t (j + 1)) ∧ t (j + 1) - t j < δ) →
      ‖(∑ j ∈ Finset.range n, (circleMap a r (t (j + 1)) - circleMap a r (t j)) •
        F (circleMap a r (τ j))) - (∮ w in C(a, r), F w)‖ < ε

/-- Weak holomorphy uses the test vector in the first slot of the inner product. -/
def CauchyTaylor : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  ∀ {F : ℂ → H} {U : Set ℂ}, IsOpen U → ContinuousOn F U →
    (∀ h : H, DifferentiableOn ℂ (fun z ↦ inner ℂ h (F z)) U) →
    DifferentiableOn ℂ F U ∧
    ∀ (a : ℂ) (r : ℝ≥0), 0 < r → closedBall a r ⊆ U →
      (∀ z ∈ ball a r, F z =
        (2 * (Real.pi : ℂ) * I)⁻¹ • (∮ w in C(a, r), (w - z)⁻¹ • F w)) ∧
      HasFPowerSeriesOnBall F (cauchyPowerSeries F a r) a r ∧
      (∀ z ∈ ball a r, HasSum (fun j ↦ (z - a)^j •
        cauchyPowerSeries F a r j (fun _ ↦ 1)) (F z)) ∧
      ∃ w₀ ∈ sphere a r, (∀ w ∈ sphere a r, ‖F w‖ ≤ ‖F w₀‖) ∧
        ∀ j, ‖cauchyPowerSeries F a r j (fun _ ↦ 1)‖ ≤ ‖F w₀‖ / (r : ℝ) ^ j

/-- The coefficients are indexed by their degree in the cleared series.
The original series has degrees beginning at `-m`. -/
def LaurentExpansion {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F G : ℂ → H) (a : ℂ) (r : ℝ) (m : ℕ) : Prop :=
  ∃ c : ℕ → H,
    (∀ z ∈ ball a r, z ≠ a →
      HasSum (fun j : ℕ ↦ (z - a) ^ ((j : ℤ) - (m : ℤ)) • c j) (F z)) ∧
    ∃ w₀ ∈ sphere a r, (∀ w ∈ sphere a r, ‖G w‖ ≤ ‖G w₀‖) ∧
      ∀ j, ‖c j‖ ≤ ‖G w₀‖ / r ^ j

def Laurent : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  ∀ {F G : ℂ → H} {U : Set ℂ} {a : ℂ} {m : ℕ},
    IsOpen U → a ∈ U → ContinuousOn G U → WeakHolomorphic F (U \ {a}) →
    EqOn G (fun z ↦ (z - a)^m • F z) (U \ {a}) →
    ∀ (r : ℝ≥0), 0 < r → closedBall a r ⊆ U → LaurentExpansion F G a r m

def BoundedLinearImages : Prop :=
  ∀ (E : Type u) (K : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K],
  ∀ (L : E →L[ℂ] K),
    (∀ {F : ℂ → E} {a : ℂ} {r : ℝ}, CircleIntegrable F a r →
      L (∮ w in C(a, r), F w) = ∮ w in C(a, r), L (F w)) ∧
    (∀ {ι : Type} {b : ι → ℂ} {c : ι → E} {w : E}, HasSum (fun j ↦ b j • c j) w →
      HasSum (fun j ↦ b j • L (c j)) (L w) ∧ ∀ j, ‖L (c j)‖ ≤ ‖L‖ * ‖c j‖) ∧
    (∀ {F : ℂ → E} {U : Set ℂ}, DifferentiableOn ℂ F U → DifferentiableOn ℂ (L ∘ F) U) ∧
    ∀ {F : ℂ → E} {a : ℂ} {m : ℕ}, AnalyticAt ℂ (fun z ↦ (z - a)^m • F z) a →
      AnalyticAt ℂ (fun z ↦ (z - a)^m • L (F z)) a

def MappedWeakHolomorphic : Prop :=
  ∀ (H : Type u) (K : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
  ∀ (L : H →L[ℂ] K) {F : ℂ → H} {U : Set ℂ},
    IsOpen U → ContinuousOn F U → WeakHolomorphic F U →
    ContinuousOn (L ∘ F) U ∧ WeakHolomorphic (L ∘ F) U

def CompanionPairing : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (h F : Lp ℂ 2 μ),
    inner ℂ h F = ∫ x, F x * conj (h x) ∂μ

/-- A cutoff height power is entire in the exponent in the strip supremum norm. -/
def AnalyticHeightStrip : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X],
  ∀ (y : C(X, ℝ)) (hy : ∀ x, 0 < y x) (w : C(X, ℂ)),
    (∀ s x, heightPower y hy s x = (y x : ℂ)^s) ∧
    (∀ s₀ : ℂ, AnalyticAt ℂ (fun s ↦ w * heightPower y hy s) s₀) ∧
    ∀ {A : ℂ → ℂ} {s₀ : ℂ}, MeromorphicAt A s₀ →
      MeromorphicAt (fun s ↦ A s • (w * heightPower y hy s)) s₀

/-- A finite sum of cutoff powers with meromorphic coefficients has a common
pole clearing in supremum norm and a Laurent expansion in the strip L² norm. -/
def FiniteHeightStrip : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ],
  ∀ (y : C(X, ℝ)) (hy : ∀ x, 0 < y x) (N : ℕ) (w : Fin N → C(X, ℂ))
    (A e : Fin N → ℂ → ℂ) (s₀ : ℂ),
    (∀ i, MeromorphicAt (A i) s₀) → (∀ i, AnalyticAt ℂ (e i) s₀) →
    let V := fun s ↦ ∑ i, A i s • (w i * heightPower y hy (e i s))
    let F := fun s ↦ ContinuousMap.toLp 2 μ ℂ (V s)
    ∃ m : ℕ, AnalyticAt ℂ (fun s ↦ (s - s₀)^m • V s) s₀ ∧
      ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R →
        LaurentExpansion F (fun s ↦ (s - s₀)^m • F s) s₀ r m

/-- The continuous strip representatives of the mean, its spatial derivatives
and the cutoff forcing agree pointwise with the original height formulas. -/
def CutoffJetValues : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X],
  ∀ (y : C(X, ℝ)) (hy : ∀ x, 0 < y x) (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ)
    (A B : ℂ → ℂ) (s : ℂ) (x : X),
    let v := cutoffMean χ A B s
    meanJet y hy χ hχ A B s 0 x = v (y x) ∧
    meanJet y hy χ hχ A B s 1 x = deriv v (y x) ∧
    meanJet y hy χ hχ A B s 2 x = deriv (deriv v) (y x) ∧
    forcing y hy χ hχ A B s x = -(heightLaplacian v (y x) - s * (2 - s) * v (y x))

def ForcingSupport : Prop :=
  ∀ (T : ℝ) (χ : ℝ → ℂ) (A B : ℂ → ℂ),
    0 < T → EqOn χ 0 (Iio T) → EqOn χ 1 (Ioi (2*T)) →
    ∀ (s : ℂ) (y : ℝ), 0 < y → y ∉ Icc T (2*T) →
      heightLaplacian (cutoffMean χ A B s) y = s * (2 - s) * cutoffMean χ A B s y

/-- A common pole clearing for the mean and its first two height derivatives
in supremum norm and for the mean and forcing in the strip L² norm. -/
def StripLaurent : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ],
  ∀ (y : C(X, ℝ)) (hy : ∀ x, 0 < y x) (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ)
    (A B : ℂ → ℂ) (s₀ : ℂ), MeromorphicAt A s₀ → MeromorphicAt B s₀ →
    let J := meanJet y hy χ hχ A B
    let V := fun s ↦ ContinuousMap.toLp 2 μ ℂ (J s 0)
    let B₀ := fun s ↦ ContinuousMap.toLp 2 μ ℂ (forcing y hy χ hχ A B s)
    ∃ m : ℕ,
      (∃ (p : FormalMultilinearSeries ℂ ℂ (Fin 3 → C(X, ℂ))) (r : ℝ≥0∞),
        HasFPowerSeriesOnBall (fun s ↦ (s - s₀)^m • J s) p s₀ r ∧
        ∀ ρ : ℝ≥0, (ρ : ℝ≥0∞) < r →
          TendstoUniformlyOn (fun n s ↦ p.partialSum n (s - s₀))
            (fun s ↦ (s - s₀)^m • J s) atTop (ball s₀ ρ)) ∧
      AnalyticAt ℂ (fun s ↦ (s - s₀)^m • V s) s₀ ∧
      AnalyticAt ℂ (fun s ↦ (s - s₀)^m • B₀ s) s₀ ∧
      ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R →
        LaurentExpansion V (fun s ↦ (s - s₀)^m • V s) s₀ r m ∧
        LaurentExpansion B₀ (fun s ↦ (s - s₀)^m • B₀ s) s₀ r m

def OperatorComplete : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    CompleteSpace (H →L[ℂ] H)

def NeumannSeries : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (c : ℝ), ‖A‖ ≤ c → c < 1 →
    let S := ∑' j : ℕ, A ^ j
    HasSum (fun j : ℕ ↦ A ^ j) S ∧ (1 - A) * S = 1 ∧ S * (1 - A) = 1 ∧
      ∀ n : ℕ, ‖S - ∑ j ∈ Finset.range n, A ^ j‖ ≤ c ^ n / (1 - c)

end ShiftLimits.Classical.VectorContours.Specs
