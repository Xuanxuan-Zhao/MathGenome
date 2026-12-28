import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.NormalizedBall

noncomputable section
namespace FourVolumeAnalysis.AN02

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

abbrev dA (A : X ≃L[ℝ] Y) := normalizedDist A
abbrev pairwiseBound (A : X ≃L[ℝ] Y) := NormalizedOn A

theorem normalizedDist_metric (A : X ≃L[ℝ] Y) :
    ∃ m : MetricSpace Y,
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Y) ∧
      m.dist = normalizedDist A := by
  refine ⟨Topology.IsEmbedding.comapMetricSpace A.symm A.symm.toHomeomorph.isEmbedding, rfl, ?_⟩
  funext y w
  change dist (A.symm y) (A.symm w) = ‖A.symm (y - w)‖
  rw [dist_eq_norm, map_sub]

variable {A : X ≃L[ℝ] Y} {F : X → Y} {S : Set X} {q : ℝ}

theorem NormalizedOn.bounds (h : NormalizedOn A F S q) (x : X) (hx : x ∈ S)
    (z : X) (hz : z ∈ S) :
    (1 - q) * ‖x - z‖ ≤ normalizedDist A (F x) (F z) ∧
    normalizedDist A (F x) (F z) ≤ (1 + q) * ‖x - z‖ := by
  have he := h.2.2 x hx z hz
  rw [sub_mul, add_mul, one_mul]
  constructor
  · rw [sub_le_comm]
    rw [norm_sub_rev] at he
    exact (norm_sub_norm_le _ _).trans he
  · exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans he)

theorem NormalizedOn.injOn (h : NormalizedOn A F S q) : Set.InjOn F S := by
  intro x hx z hz heq
  have hl := (h.bounds x hx z hz).1
  rw [heq, normalizedDist, sub_self, map_zero, norm_zero] at hl
  by_contra hne
  exact (mul_pos (sub_pos.mpr h.2.1) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).not_ge hl

theorem NormalizedOn.exists_inverse (h : NormalizedOn A F S q) :
    ∃ G : Y → X, Set.MapsTo G (F '' S) S ∧ Set.InvOn G F S (F '' S) ∧
      ∀ y ∈ F '' S, ∀ w ∈ F '' S,
        ‖G y - G w‖ ≤ (1 - q)⁻¹ * normalizedDist A y w := by
  have left := h.injOn.leftInvOn_invFunOn
  refine ⟨Function.invFunOn F S, fun _ hy => Function.invFunOn_mem hy,
    ⟨left, fun _ hy => Function.invFunOn_eq hy⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
  rw [left hx, left hz]
  exact (le_inv_mul_iff₀ (sub_pos.mpr h.2.1)).mpr (h.bounds x hx z hz).1

end FourVolumeAnalysis.AN02
