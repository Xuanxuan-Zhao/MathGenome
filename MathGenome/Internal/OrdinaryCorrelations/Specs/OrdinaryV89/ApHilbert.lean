import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Analytic.Linear

import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

open Complex Filter Metric Set
open scoped Topology NNReal ENNReal Interval
open MeasureTheory

namespace OrdinaryV89.ApHilbertSpec

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The test vector lies in the conjugate-linear slot. -/
def WeakHolomorphic (F : ℂ → H) (U : Set ℂ) : Prop :=
  ∀ h : H, DifferentiableOn ℂ (fun z ↦ inner ℂ h (F z)) U

def vectorTaylor : Prop :=
  ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  ∀ {F : ℂ → H} {U : Set ℂ}, IsOpen U → ContinuousOn F U → WeakHolomorphic F U →
    DifferentiableOn ℂ F U ∧
    ∀ (a : ℂ) (r : ℝ≥0), 0 < r → closedBall a r ⊆ U →
      (∀ z ∈ ball a r, F z =
        (2 * (Real.pi : ℂ) * I)⁻¹ • (∮ w in C(a, r), (w - z)⁻¹ • F w)) ∧
      HasFPowerSeriesOnBall F (cauchyPowerSeries F a r) a r ∧
      (∀ z ∈ ball a r, HasSum (fun j ↦ (z - a)^j •
        cauchyPowerSeries F a r j (fun _ ↦ 1)) (F z)) ∧
      ∃ w₀ ∈ sphere a r, (∀ w ∈ sphere a r, ‖F w‖ ≤ ‖F w₀‖) ∧
        ∀ j, ‖cauchyPowerSeries F a r j (fun _ ↦ 1)‖ ≤ ‖F w₀‖ / (r : ℝ) ^ j

/-- The exponent in the Laurent series is indexed by `j : ℕ` as `j - m : ℤ`. -/
def vectorLaurent : Prop :=
  ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
  ∀ {F G : ℂ → H} {U : Set ℂ} {a : ℂ} {m : ℕ},
    IsOpen U → a ∈ U → ContinuousOn G U → WeakHolomorphic G U →
    EqOn G (fun z ↦ (z - a) ^ m • F z) (U \ {a}) →
    ∀ (r : ℝ≥0), 0 < r → closedBall a r ⊆ U →
      ∃ c : ℕ → H,
        (∀ z ∈ ball a r, z ≠ a →
          HasSum (fun j : ℕ ↦ (z - a) ^ ((j : ℤ) - (m : ℤ)) • c j) (F z)) ∧
        ∃ w₀ ∈ sphere a r, (∀ w ∈ sphere a r, ‖G w‖ ≤ ‖G w₀‖) ∧
          ∀ j, ‖c j‖ ≤ ‖G w₀‖ / (r : ℝ) ^ j

end Hilbert

/-- Commutation with the circle integral and with norm sums, including Laurent sums. -/
def boundedLinearImages : Prop :=
  ∀ (E : Type*) (K : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [CompleteSpace K],
  ∀ (L : E →L[ℂ] K),
    (∀ {f : ℂ → E} {a : ℂ} {r : ℝ}, CircleIntegrable f a r →
      L (∮ w in C(a, r), f w) = ∮ w in C(a, r), L (f w)) ∧
    (∀ {ι : Type} {b : ι → ℂ} {c : ι → E} {v : E}, HasSum (fun j ↦ b j • c j) v →
      HasSum (fun j ↦ b j • L (c j)) (L v) ∧ ∀ j, ‖L (c j)‖ ≤ ‖L‖ * ‖c j‖) ∧
    (∀ {f : ℂ → E} {U : Set ℂ}, DifferentiableOn ℂ f U → DifferentiableOn ℂ (L ∘ f) U) ∧
    ∀ {f : ℂ → E} {a : ℂ} {m : ℕ}, AnalyticAt ℂ (fun z ↦ (z - a)^m • f z) a →
      AnalyticAt ℂ (fun z ↦ (z - a)^m • L (f z)) a

/-- Norm convergence over all tagged partitions as their mesh tends to zero. -/
def circleRiemannSums : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E],
  ∀ {f : ℂ → E} {a : ℂ} {r : ℝ}, 0 ≤ r → ContinuousOn f (sphere a r) →
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (t τ : ℕ → ℝ),
      Monotone t → t 0 = 0 → t n = 2 * Real.pi →
      (∀ j < n, τ j ∈ Icc (t j) (t (j + 1)) ∧ t (j + 1) - t j < δ) →
      ‖(∑ j ∈ Finset.range n, (t (j + 1) - t j) •
        (deriv (circleMap a r) (τ j) • f (circleMap a r (τ j)))) -
          (∮ w in C(a, r), f w)‖ < ε

section Strip

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The complex height power on a compact strip of positive heights. -/
noncomputable def heightPower (y : C(X, ℝ)) (hy : ∀ x, 0 < y x) (s : ℂ) : C(X, ℂ) :=
  ⟨fun x ↦ Complex.exp ((Real.log (y x) : ℂ) * s),
    ((Complex.continuous_ofReal.comp (y.continuous.log (fun x ↦ (hy x).ne'))).mul
      continuous_const).cexp⟩

/-- Values and the first two height derivatives of a cutoff power, restricted to the strip. -/
noncomputable def cutoffJet (y : C(X, ℝ)) (hy : ∀ x, 0 < y x)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ) (s : ℂ) : Fin 3 → C(X, ℂ) :=
  let c₀ : C(X, ℂ) := ⟨χ ∘ y, hχ.continuous.comp y.continuous⟩
  let c₁ : C(X, ℂ) := ⟨deriv χ ∘ y, (hχ.continuous_deriv (by norm_num)).comp y.continuous⟩
  let c₂ : C(X, ℂ) := ⟨deriv (deriv χ) ∘ y,
    (hχ.deriv'.continuous_deriv (le_refl 1)).comp y.continuous⟩
  ![c₀ * heightPower y hy s,
    c₁ * heightPower y hy s + s • (c₀ * heightPower y hy (s - 1)),
    c₂ * heightPower y hy s + (2 * s) • (c₁ * heightPower y hy (s - 1)) +
      (s * (s - 1)) • (c₀ * heightPower y hy (s - 2))]

/-- The combined cutoff means on an end, with their first two height derivatives. -/
noncomputable def meanJet (y : C(X, ℝ)) (hy : ∀ x, 0 < y x)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ) (A B : ℂ → ℂ) (s : ℂ) : Fin 3 → C(X, ℂ) :=
  A s • cutoffJet y hy χ hχ s + B s • cutoffJet y hy χ hχ (2 - s)

/-- The height part of the positive hyperbolic Laplacian in dimension three. -/
noncomputable def heightLaplacian (v : ℝ → ℂ) (u : ℝ) : ℂ :=
  -(u : ℂ)^2 * deriv (deriv v) u + (u : ℂ) * deriv v u

noncomputable def cutoffMean (χ : ℝ → ℂ) (A B : ℂ → ℂ) (s : ℂ) (u : ℝ) : ℂ :=
  A s * (χ u * (u : ℂ)^s) + B s * (χ u * (u : ℂ)^(2 - s))

/-- The forcing as a continuous function on the compact annulus. -/
noncomputable def forcing (y : C(X, ℝ)) (hy : ∀ x, 0 < y x)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ) (A B : ℂ → ℂ) (s : ℂ) : C(X, ℂ) :=
  let Y : C(X, ℂ) := ⟨fun x ↦ y x, Complex.continuous_ofReal.comp y.continuous⟩
  let J := meanJet y hy χ hχ A B s
  Y^2 * J 2 - Y * J 1 + (s * (2 - s)) • J 0

def analyticHeightStrip : Prop :=
  ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X],
  ∀ (y : C(X, ℝ)) (hy : ∀ x, 0 < y x) (w : C(X, ℂ)),
    (∀ s x, heightPower y hy s x = (y x : ℂ)^s) ∧
    (∀ s₀ : ℂ, AnalyticAt ℂ (fun s ↦ w * heightPower y hy s) s₀) ∧
    ∀ {A : ℂ → ℂ} {s₀ : ℂ}, MeromorphicAt A s₀ →
      MeromorphicAt (fun s ↦ A s • (w * heightPower y hy s)) s₀

def cutoffJetValues : Prop :=
  ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X],
  ∀ (y : C(X, ℝ)) (hy : ∀ x, 0 < y x) (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ)
    (A B : ℂ → ℂ) (s : ℂ) (x : X),
    let v := cutoffMean χ A B s
    meanJet y hy χ hχ A B s 0 x = v (y x) ∧
    meanJet y hy χ hχ A B s 1 x = deriv v (y x) ∧
    meanJet y hy χ hχ A B s 2 x = deriv (deriv v) (y x) ∧
    forcing y hy χ hχ A B s x = -(heightLaplacian v (y x) - s * (2 - s) * v (y x))

/-- Constant cutoff regions contribute no forcing. -/
def forcingSupport : Prop :=
  ∀ (T : ℝ) (χ : ℝ → ℂ) (A B : ℂ → ℂ),
    0 < T → EqOn χ 0 (Iio T) → EqOn χ 1 (Ioi (2*T)) →
    ∀ (s : ℂ) (u : ℝ), 0 < u → u ∉ Icc T (2*T) →
      heightLaplacian (cutoffMean χ A B s) u = s * (2 - s) * cutoffMean χ A B s u

/-- One common order clears the poles in the sup norm of all three spatial derivatives
and in the annulus L² norm. An arbitrary finite measure includes the hyperbolic volume
restricted to the annulus. -/
def meromorphicForcing : Prop :=
  ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ],
  ∀ (y : C(X, ℝ)) (hy : ∀ x, 0 < y x) (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ)
    (A B : ℂ → ℂ) (s₀ : ℂ), MeromorphicAt A s₀ → MeromorphicAt B s₀ →
    ∃ m : ℕ,
      AnalyticAt ℂ (fun s ↦ (s - s₀)^m • meanJet y hy χ hχ A B s) s₀ ∧
      AnalyticAt ℂ (fun s ↦ (s - s₀)^m •
        ContinuousMap.toLp 2 μ ℂ (forcing y hy χ hχ A B s)) s₀ ∧
      ∃ (p : FormalMultilinearSeries ℂ ℂ (Fin 3 → C(X, ℂ))) (r : ℝ≥0∞),
        HasFPowerSeriesOnBall (fun s ↦ (s - s₀)^m • meanJet y hy χ hχ A B s) p s₀ r ∧
        ∀ ρ : ℝ≥0, (ρ : ℝ≥0∞) < r →
          TendstoUniformlyOn (fun n s ↦ p.partialSum n (s - s₀))
            (fun s ↦ (s - s₀)^m • meanJet y hy χ hχ A B s) atTop (ball s₀ ρ)

end Strip
end OrdinaryV89.ApHilbertSpec
