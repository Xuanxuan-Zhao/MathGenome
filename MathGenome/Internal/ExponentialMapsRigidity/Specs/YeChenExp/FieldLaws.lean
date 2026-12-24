import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Area
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field

open Set Function Filter MeasureTheory

namespace Specs.YeChenExp.FieldLaws

open Base (planeArea)
open Specs.YeChenExp.Field (pullback InvariantCoefficient InvariantLineFieldOn)

/-- Changing the coefficient almost everywhere on the target open set changes
its pullback only almost everywhere on the source open set. -/
def pullback_congr_ae_type : Prop :=
  ∀ (U V : Set ℂ) (f μ ν : ℂ → ℂ),
    D12Complex.HolomorphicOn U f →
    (∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, f y ≠ f x) →
    NullMeasurableSet V planeArea → MapsTo f U V →
    μ =ᵐ[planeArea.restrict V] ν →
    pullback f μ =ᵐ[planeArea.restrict U] pullback f ν

def aemeasurable_pullback_type : Prop :=
  ∀ (U V : Set ℂ) (f μ : ℂ → ℂ),
    D12Complex.HolomorphicOn U f →
    (∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, f y ≠ f x) →
    NullMeasurableSet V planeArea → MapsTo f U V →
    AEMeasurable μ (planeArea.restrict V) →
    AEMeasurable (pullback f μ) (planeArea.restrict U)

/-- With total division the chain rule for pullbacks also holds at critical points. -/
def pullback_comp_type : Prop :=
  ∀ (U V : Set ℂ) (f g μ : ℂ → ℂ),
    D12Complex.HolomorphicOn U f → D12Complex.HolomorphicOn V g → MapsTo f U V →
    EqOn (pullback (g ∘ f) μ) (pullback f (pullback g μ)) U

def pullback_inverse_type : Prop :=
  ∀ (U V : Set ℂ) (f g μ ν : ℂ → ℂ), D12Complex.BiholomorphicPair U V f g →
    EqOn (pullback f (pullback g μ)) μ U ∧ EqOn (pullback g (pullback f ν)) ν V

/-- Invariance transports in either direction under a conformal chart. -/
def pullback_conjugacy_type : Prop :=
  ∀ (U V : Set ℂ) (h k f g μ : ℂ → ℂ),
    D12Complex.BiholomorphicPair U V h k →
    D12Complex.HolomorphicOn U f → MapsTo f U U →
    D12Complex.HolomorphicOn V g → MapsTo g V V →
    EqOn (h ∘ f) (g ∘ h) U →
    (pullback g μ =ᵐ[planeArea.restrict V] μ ↔
     pullback f (pullback h μ) =ᵐ[planeArea.restrict U] pullback h μ)

def pullback_iterate_type : Prop :=
  ∀ (U : Set ℂ) (f μ : ℂ → ℂ), D12Complex.HolomorphicOn U f → MapsTo f U U →
    ∀ n : ℕ, EqOn (pullback (f^[n]) μ) ((pullback f)^[n] μ) U

def invariant_pullback_iterate_type : Prop :=
  ∀ (U : Set ℂ) (f μ : ℂ → ℂ), D12Complex.HolomorphicOn U f →
    (∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, f y ≠ f x) → MapsTo f U U →
    pullback f μ =ᵐ[planeArea.restrict U] μ →
    ∀ n : ℕ, pullback (f^[n]) μ =ᵐ[planeArea.restrict U] μ

def norm_pullback_type : Prop :=
  ∀ (f μ : ℂ → ℂ) (z : ℂ), deriv f z ≠ 0 → ‖pullback f μ z‖ = ‖μ (f z)‖

def norm_pullback_ae_type : Prop :=
  ∀ (U : Set ℂ) (f μ : ℂ → ℂ), D12Complex.HolomorphicOn U f →
    (∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, f y ≠ f x) →
    ∀ᵐ z ∂(planeArea.restrict U), ‖pullback f μ z‖ = ‖μ (f z)‖

def invariant_support_type : Prop :=
  ∀ (U : Set ℂ) (f μ : ℂ → ℂ), D12Complex.HolomorphicOn U f →
    (∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, f y ≠ f x) →
    pullback f μ =ᵐ[planeArea.restrict U] μ →
    ∀ᵐ z ∂(planeArea.restrict U), f z ∈ support μ ↔ z ∈ support μ

/-- Total division gives the prescribed extension by zero. The implication uses
no size bound on the input coefficient, so in particular applies to bounded
Beltrami coefficients. -/
def normalize_invariant_type : Prop :=
  ∀ (S : Set ℂ) (f μ : ℂ → ℂ), D12Complex.HolomorphicOn univ f →
    (∀ x : ℂ, ∃ y : ℂ, f y ≠ f x) →
    AEMeasurable μ planeArea → ¬ μ =ᵐ[planeArea] 0 →
    (∀ᵐ z ∂planeArea, z ∈ support μ → z ∈ S) → InvariantCoefficient f μ →
    InvariantLineFieldOn f S (fun z => μ z / (‖μ z‖ : ℂ))

/-- The saturation contains precisely the points whose forward orbit meets a
forward orbit of a point of the exceptional set. -/
def grand_orbit_null_type : Prop :=
  ∀ (f : ℂ → ℂ) (N : Set ℂ), D12Complex.ConformalOn univ f → planeArea N = 0 →
    let B := {z | ∃ m n : ℕ, z ∈ (f^[m]) ⁻¹' ((f^[n]) '' N)}
    N ⊆ B ∧ planeArea B = 0 ∧ f ⁻¹' B = B

def invariant_off_null_type : Prop :=
  ∀ (f μ : ℂ → ℂ) (N : Set ℂ), D12Complex.ConformalOn univ f →
    InvariantCoefficient f μ → planeArea N = 0 →
    ∃ B : Set ℂ, N ⊆ B ∧ planeArea B = 0 ∧ f ⁻¹' B = B ∧
      EqOn (pullback f μ) μ Bᶜ ∧ MapsTo f (support μ \ B) (support μ \ B) ∧
      f ⁻¹' (support μ \ B) = support μ \ B

end Specs.YeChenExp.FieldLaws
