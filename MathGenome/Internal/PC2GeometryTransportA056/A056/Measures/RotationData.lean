import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RotationData

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace A056
variable {n m : ℕ}

namespace RotationData
abbrev Orthogonal (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  A056.Orthogonal H
abbrev orthogonalHaar (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] := A056.orthogonalHaar H
abbrev O := A056.O
abbrev UnitSphere (d : ℕ) : Type := ↥(A056.UnitSphere d)
abbrev rotateSphere (x : UnitSphere n) := A056.rotateSphere x
abbrev rotatePlane (V : G n m) := A056.rotatePlane V
abbrev extendRotation (W : Submodule ℝ (E n)) := A056.extendRotation W
abbrev sphereLaw (x : UnitSphere n) := A056.sphereLaw x
abbrev planeLaw (V : G n m) := A056.planeLaw V
abbrev stabilizerLaw (W : Submodule ℝ (E n)) := A056.stabilizerLaw W
end RotationData

instance orthogonalHaar_probability (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] : IsProbabilityMeasure (orthogonalHaar H) where
  measure_univ := Measure.haarMeasure_self (K₀ := (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ :
    TopologicalSpace.PositiveCompacts (Orthogonal H)))

theorem continuous_orthogonal_operator (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    Continuous (fun g : Orthogonal H => (g : H →L[ℝ] H)) :=
  continuous_subtype_val.comp (toUnitary_embedding H).continuous

theorem continuous_rotateSphere (x : UnitSphere n) : Continuous (rotateSphere x) :=
  ((continuous_orthogonal_operator (E n)).clm_apply (continuous_const (y := x.val))).subtype_mk _

theorem continuous_rotatePlane (V : G n m) : Continuous (rotatePlane V) := by
  apply continuous_induced_rng.mpr
  have he : (Subtype.val ∘ rotatePlane V) =
      fun g : O n => (g : E n →L[ℝ] E n).comp
        ((planeSubspace V).starProjection.comp (g.symm : E n →L[ℝ] E n)) := by
    funext g
    apply ContinuousLinearMap.ext
    intro x
    exact Submodule.starProjection_map_apply g (planeSubspace V) x
  rw [he]
  have hc := continuous_orthogonal_operator (E n)
  exact hc.clm_comp (continuous_const.clm_comp (hc.comp continuous_inv))

theorem continuous_extendRotation (W : Submodule ℝ (E n)) :
    Continuous (extendRotation W) := by
  apply (toUnitary_embedding (E n)).isInducing.continuous_iff.mpr
  apply continuous_induced_rng.mpr
  have he : (Subtype.val ∘ toUnitary (E n) ∘ extendRotation W) =
      fun k : Orthogonal ↥Wᗮ => W.starProjection +
        Wᗮ.subtypeL.comp ((k : ↥Wᗮ →L[ℝ] ↥Wᗮ).comp Wᗮ.orthogonalProjectionOnto) := by
    funext k
    apply ContinuousLinearMap.ext
    intro x
    change W.orthogonalDecomposition.symm ((LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.refl ℝ W) k) (W.orthogonalDecomposition x)) = _
    rw [W.orthogonalDecomposition_apply]
    rfl
  rw [he]
  exact continuous_const.add ((continuous_const (y := Wᗮ.subtypeL)).clm_comp
    ((continuous_orthogonal_operator ↥Wᗮ).clm_comp continuous_const))

instance sphereLaw_probability (x : UnitSphere n) : IsProbabilityMeasure (sphereLaw x) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_rotateSphere x).measurable.aemeasurable).mpr inferInstance

instance planeLaw_probability (V : G n m) : IsProbabilityMeasure (planeLaw V) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_rotatePlane V).measurable.aemeasurable).mpr inferInstance

instance stabilizerLaw_probability (W : Submodule ℝ (E n)) :
    IsProbabilityMeasure (stabilizerLaw W) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_extendRotation W).measurable.aemeasurable).mpr inferInstance

end A056
