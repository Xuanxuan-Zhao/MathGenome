import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMotions
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RotationData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneData

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace A056.Geometry
variable {n k : ℕ}

namespace GMotions
abbrev SO := Geometry.SO
abbrev rotationHaar := Geometry.rotationHaar
abbrev σ := Geometry.σ
abbrev σ₀ (d : ℕ) [NeZero d] := Geometry.σ₀ d
abbrev ν (V : G n k) := Geometry.ν V
abbrev affinePlane (V : G n k) := Geometry.affinePlane V
abbrev translationVolume (V : G n k) := Geometry.translationVolume V
abbrev affineIntegral (V : G n k) := Geometry.affineIntegral V
end GMotions

instance rotationHaar_probability (d : ℕ) : IsProbabilityMeasure (rotationHaar d) where
  measure_univ := Measure.haarMeasure_self (K₀ := (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ :
    TopologicalSpace.PositiveCompacts (SO d)))

instance σ₀_probability (d : ℕ) [NeZero d] : IsProbabilityMeasure (σ₀ d) := by
  unfold σ₀
  infer_instance

instance ν_probability (V : G n k) : IsProbabilityMeasure (ν V) :=
  planeLaw_probability V

private theorem orbit_invariant {X : Type} [MeasurableSpace X] (f : O n → X)
    (hf : Measurable f) (T : X → X) (hT : Measurable T) (g : O n)
    (he : ∀ h, T (f h) = f (g * h)) :
    ((orthogonalHaar (E n)).map f).map T = (orthogonalHaar (E n)).map f := by
  have : (orthogonalHaar (E n)).IsMulLeftInvariant := by
    unfold orthogonalHaar
    infer_instance
  rw [Measure.map_map hT hf, show T ∘ f = f ∘ (fun h => g * h) from funext he,
    ← Measure.map_map hf (measurable_const_mul g), map_mul_left_eq_self]

theorem σ₀_invariant [NeZero n] (g : O n) :
    (σ₀ n).map (fun x => rotateSphere x g) = σ₀ n := by
  unfold σ₀ sphereLaw
  apply orbit_invariant _ (continuous_rotateSphere _).measurable _ _ g
  · intro h
    rfl
  · exact (g.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable

private theorem rotatePlane_apply (V : G n k) (g : O n) (x : E n) :
    (rotatePlane V g).val x = g (V.val (g.symm x)) := by
  calc
    _ = g ((planeSubspace V).starProjection (g.symm x)) :=
      Submodule.starProjection_map_apply g (planeSubspace V) x
    _ = _ := by rw [← plane_projection]

theorem ν_invariant (V : G n k) (g : O n) :
    (ν V).map (fun W => rotatePlane W g) = ν V := by
  unfold ν planeLaw
  refine orbit_invariant _ (continuous_rotatePlane V).measurable _ ?_ g ?_
  · apply Continuous.measurable
    apply continuous_induced_rng.mpr
    have he : (fun W : G n k => (rotatePlane W g).val) =
        fun W => (g : E n →L[ℝ] E n).comp (W.val.comp (g.symm : E n →L[ℝ] E n)) := by
      funext W
      exact ContinuousLinearMap.ext (rotatePlane_apply W g)
    change Continuous (fun W : G n k => (rotatePlane W g).val)
    rw [he]
    exact continuous_const.clm_comp (continuous_subtype_val.clm_comp continuous_const)
  · intro h
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    rw [rotatePlane_apply, rotatePlane_apply, rotatePlane_apply]
    rfl

end A056.Geometry
