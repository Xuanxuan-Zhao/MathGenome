import MathGenome.Internal.MultivariableAnalysis.D04.C03.HigherInterfaces

open scoped ContDiff
open Specs.D04.C03.HigherInterfaces.Model

namespace Specs.FourVolumeAnalysis.AN02

def finiteRegularityType := ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F], ℕ → Set E → (E → F) → Prop

def finiteRegularityValue : finiteRegularityType :=
  fun {_ _} _ _ _ _ k U f =>
      (∀ j : ℕ, j ≤ k → ContinuousOn (higherDifferential j f) U) ∧
      (∀ j : ℕ, j < k → DifferentiableOn ℝ (higherDifferential j f) U)

def differential_norm_eq_sup : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (T : Differential E F j),
    ‖T‖ = sSup {r : ℝ | ∃ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) ∧ ‖T v‖ = r}

def higher_zero : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) (v : Fin 0 → E),
    higherDifferential 0 f x v = f x

def higher_succ : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) (f : E → F) (x : E) (v : Fin (j+1) → E),
    higherDifferential (j+1) f x v =
      fderiv ℝ (higherDifferential j f) x (v 0) (Fin.tail v)

def diagonal_bound : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : ℕ} (T : Differential E F j) (h : E),
    ‖differentialDiagonal T h‖ ≤ ‖T‖ * ‖h‖ ^ j

def taylor_expansion : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (f : E → F) (x h : E),
    taylorPolynomial k f x h =
      ∑ j ∈ Finset.range (k+1), (j.factorial : ℝ)⁻¹ • higherDifferential j f x (fun _ => h)

def pointwise_zero : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E) (f : E → F) (x : E),
    TimesDifferentiableAt 0 U f x ↔ IsOpen U ∧ x ∈ U

def pointwise_succ : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (U : Set E) (f : E → F) (x : E),
    TimesDifferentiableAt (k+1) U f x ↔
      ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
        (∀ y ∈ V, TimesDifferentiableAt k U f y) ∧ DifferentiableAt ℝ (higherDifferential k f) x

def finite_regularity : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (U : Set E) (f : E → F) (_hU : IsOpen U),
    ContDiffOn ℝ k f U ↔ finiteRegularityValue k U f

def finite_iff_crOn : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (U : Set E) (f : E → F) (_hU : IsOpen U),
    ContDiffOn ℝ k f U ↔ D04.CrOn k U f

def smooth_iff_all : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E) (f : E → F) (_hU : IsOpen U),
    ContDiffOn ℝ ∞ f U ↔ ∀ k : ℕ, D04.CrOn k U f

def finite_pointwise : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (U : Set E) (f : E → F) (_hU : IsOpen U),
    ContDiffOn ℝ k f U → ∀ x ∈ U, TimesDifferentiableAt k U f x

def pointwise_without_continuous_derivative : Prop :=
  ∃ f : ℝ → ℝ, TimesDifferentiableAt 1 Set.univ f 0 ∧
      ¬ ContinuousAt (higherDifferential 1 f) 0

end Specs.FourVolumeAnalysis.AN02
