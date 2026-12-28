import Mathlib.Analysis.Calculus.MeanValue

open Filter Topology

namespace Specs.FourVolumeAnalysis.AN02

def segment_linear_error_le : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    {x y : E} (_hU : IsOpen U) (_hseg : segment ℝ x y ⊆ U)
    (_hf : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    (A : E →L[ℝ] F) {M : ℝ} (_hM : 0 ≤ M)
    (_hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z - A‖ ≤ M),
    ‖f y - f x - A (y - x)‖ ≤ M * ‖y - x‖

def segment_norm_sub_le : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    {x y : E} (_hU : IsOpen U) (_hseg : segment ℝ x y ⊆ U)
    (_hf : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    {M : ℝ} (_hM : 0 ≤ M) (_hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z‖ ≤ M),
    ‖f y - f x‖ ≤ M * ‖y - x‖

def lipschitzOnWith_of_fderiv_bound : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    (_hU : IsOpen U) (_hc : Convex ℝ U) (_hf : ∀ z ∈ U, DifferentiableAt ℝ f z)
    {M : ℝ} (hM : 0 ≤ M) (_hb : ∀ z ∈ U, ‖fderiv ℝ f z‖ ≤ M),
    LipschitzOnWith ⟨M, hM⟩ f U

def exists_ball_linear_error_le : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    {a : E} (_hU : IsOpen U) (_ha : a ∈ U) (_hf : ∀ᶠ z in 𝓝 a, DifferentiableAt ℝ f z)
    (_hc : ContinuousAt (fderiv ℝ f) a) {ε : ℝ} (_he : 0 < ε),
    ∃ r : ℝ, 0 < r ∧ Metric.ball a r ⊆ U ∧
      ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r,
        ‖f y - f x - fderiv ℝ f a (y - x)‖ ≤ ε * ‖y - x‖

end Specs.FourVolumeAnalysis.AN02
