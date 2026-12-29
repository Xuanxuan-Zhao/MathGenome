import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_CONSTANCY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.StationaryPlane
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RadialHomogeneity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiableVarifoldTangent
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiablePush

open MeasureTheory Set
namespace A056.Varifold

theorem constancy_plane : ConstancySpec.plane := by
  intro N m V a P _ hs hp
  exact stationaryPlane V a P (.inl rfl) hs hp

variable {N m : ℕ} (V : Varifold (univ : Set (E N)) m) (a : E N)

private lemma dilation_jacobian (t : ℝ) (ht : 0 < t) (x : E N) (S : G N m) :
    planeJacobian (fderiv ℝ (dilation a t ht).val.1 x) S = t ^ m := by
  have hd : fderiv ℝ (dilation a t ht).val.1 x =
      t • ContinuousLinearMap.id ℝ (E N) :=
    ((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).const_smul t).const_add a).fderiv
  rw [hd]
  simpa only [fderiv_eta, inv_inv] using planeJacobian_eta S a x t⁻¹ (inv_pos.mpr ht)

private lemma dilation_weight (t : ℝ) (ht : 0 < t)
    (W : Varifold (univ : Set (E N)) m) (hw : W.val = V.push (dilation a t ht)) :
    W.ambientWeight = ENNReal.ofReal t ^ m •
      V.ambientWeight.map (fun x => a + t • (x - a)) := by
  have hb := (GrassmannPush.bundle_continuous (m := m) (dilation a t ht)).1.measurable
  have hc : Continuous (fun x : E N => a + t • (x - a)) := by fun_prop
  have hj : (fun z : GrassmannBundle (univ : Set (E N)) m =>
      ENNReal.ofReal (planeJacobian (fderiv ℝ (dilation a t ht).val.1 z.1) z.2)) =
      fun _ => ENNReal.ofReal t ^ m := by
    funext z
    rw [dilation_jacobian, ENNReal.ofReal_pow ht.le]
  unfold ambientWeight weight
  rw [hw, push, hj, withDensity_const,
    Measure.map_map measurable_subtype_coe measurable_fst,
    Measure.map_map (measurable_subtype_coe.comp measurable_fst) hb,
    Measure.map_smul _ ((measurable_subtype_coe.comp measurable_fst).comp hb).aemeasurable,
    Measure.map_map measurable_subtype_coe measurable_fst,
    Measure.map_map hc.measurable (measurable_subtype_coe.comp measurable_fst)]
  rfl

theorem constancy_radial : ConstancySpec.radial := by
  intro N m V a hm hs hc
  have hom := radial_weight V a hm hs hc
  refine ⟨hom, ?_⟩
  intro hr t ht
  obtain ⟨M, θ, T, h⟩ := hr
  obtain ⟨W, hw, rep, _⟩ := RectifiablePush.push hm h (dilation a t ht)
  have he : W.ambientWeight = V.ambientWeight := by
    rw [dilation_weight V a t ht W hw]
    let f := fun x : E N => a + t • (x - a)
    have hf : Measurable f := by unfold f; fun_prop
    have surj : Function.Surjective f := fun y =>
      ⟨a + t⁻¹ • (y - a), by simp [f, smul_inv_smul₀ ht.ne']⟩
    ext A hA
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hf hA]
    have e := hom (f ⁻¹' A) (hf hA) t ht
    rw [image_preimage_eq A surj] at e
    exact e.symm
  have eq : W = V := VarifoldTheory.eq_of_weight ⟨_, _, _, rep⟩ ⟨_, _, _, h⟩
    ((MeasurableEmbedding.subtype_coe MeasurableSet.univ).map_injective he)
  exact hw.symm.trans (congrArg Subtype.val eq)

end A056.Varifold
