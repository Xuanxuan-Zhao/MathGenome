import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Manifolds

noncomputable section
namespace IndexGeometry.GEO12.Support

abbrev manifold := Manifold
abbrev bundle := @SmoothBundle
abbrev closed := Closed
abbrev smooth := Smooth
abbrev immersion := Immersion
abbrev embedding := Embedding
abbrev pairing := @_root_.IndexGeometry.GEO12.pairing
abbrev density := PositiveDensity
abbrev orientation := Orientation
abbrev metric := RiemannianMetric
abbrev tangent := Tangent
abbrev cotangent := Cotangent
abbrev «section» := @SmoothBundle.Section
abbrev connection := @SmoothBundle.Connection
abbrev fiberMetric := @SmoothBundle.Metric
abbrev pullback := @SmoothBundle.pullback
abbrev tensor := @SmoothBundle.TensorSectionOn
abbrev exterior := @SmoothBundle.ExteriorSectionOn

theorem convention : Specs.IndexGeometry.GEO12.convention := by
  intro H _ _
  refine ⟨fun x y a => inner_smul_right y x a, fun x y => (inner_conj_symm y x).symm,
    fun x => inner_self_eq_norm_sq_to_K x, fun T x => inner_re_symm (𝕜 := ℂ) x (T x), ?_⟩
  intro S x
  rw [Submodule.mem_orthogonal]
  exact forall_congr' fun _ => forall_congr' fun _ => inner_eq_zero_symm

theorem adjoint : Specs.IndexGeometry.GEO12.adjoint := by
  intro H G _ _ _ _ _ _ A x y
  exact (ContinuousLinearMap.adjoint_inner_left A x y).symm

end IndexGeometry.GEO12.Support
