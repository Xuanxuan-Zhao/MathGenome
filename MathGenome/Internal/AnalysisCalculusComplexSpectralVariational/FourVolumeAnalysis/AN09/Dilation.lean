import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Dilation

namespace FourVolumeAnalysis.AN09

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Compression of every forward power of an isometry. -/
def IsometricPowerDilation (T : H →L[ℂ] H) (j : H →ₗᵢ[ℂ] K) (V : K →ₗᵢ[ℂ] K) : Prop :=
  IsometricPowerDilationValue T j V

/-- The forward orbit of the embedded space generates the dilation space. -/
def MinimalIsometricPowerDilation (T : H →L[ℂ] H) (j : H →ₗᵢ[ℂ] K) (V : K →ₗᵢ[ℂ] K) : Prop :=
  MinimalIsometricPowerDilationValue T j V

/-- Compression of every forward power of a unitary. -/
def UnitaryPowerDilation (T : H →L[ℂ] H) (j : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K) : Prop :=
  UnitaryPowerDilationValue T j U

/-- The bilateral orbit of the embedded space generates the dilation space. -/
def MinimalUnitaryPowerDilation (T : H →L[ℂ] H) (j : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K) : Prop :=
  MinimalUnitaryPowerDilationValue T j U

local instance embeddingRangeComplete (j : H →ₗᵢ[ℂ] K) : CompleteSpace j.range := by
  exact j.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe

/-- The compressed vector, embedded back into K, is the orthogonal projection. -/
theorem projection_eq_embedding_adjoint (j : H →ₗᵢ[ℂ] K) (y : K) :
    j.range.starProjection y = j (j.toContinuousLinearMap.adjoint y) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨_, rfl⟩
  · rintro _ ⟨h, rfl⟩
    change inner ℂ (y - j (j.toContinuousLinearMap.adjoint y)) (j h) = 0
    rw [inner_sub_left, j.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
    exact sub_self _

end FourVolumeAnalysis.AN09
