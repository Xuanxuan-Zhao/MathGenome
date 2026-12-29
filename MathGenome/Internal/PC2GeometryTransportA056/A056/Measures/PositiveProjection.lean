import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PositiveProjection
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SurfaceArea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PolarRotation
import Batteries.Tactic.OpenPrivate

open MeasureTheory Function Set Filter
open scoped ENNReal NNReal
namespace A056
namespace PositiveProjection
variable {m n : ℕ}

lemma injective_projection (V : G n m) (B : E m →L[ℝ] E n) (hb : Injective B) :
    ∀ᵐ Q ∂planeLaw V, Injective (Q.val.comp B) := by
  have dim : Module.finrank ℝ B.range = m :=
    (LinearMap.finrank_range_of_inj (f := B.toLinearMap) hb).trans
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m))
  obtain ⟨P,hP⟩ := plane_exists B.range dim
  filter_upwards [PolarRotation.projection_rank P V] with Q hq
  rw [hP] at hq
  have hi := ((Q.val.toLinearMap.comp B.range.subtype).normDet_ne_zero_tfae.out 3 5).mp
    (hq.trans dim.symm)
  intro x y h
  exact hb (congrArg Subtype.val
    (@hi ⟨B x, x, rfl⟩ ⟨B y, y, rfl⟩ h))

lemma chart_fubini (V : G n m) {A : Set (E m)} (ha : MeasurableSet A)
    {p : E m → E n} (hd : ∀ a ∈ A, Injective (fderiv ℝ p a)) :
    ∀ᵐ Q ∂planeLaw V, ∀ᵐ a ∂volume.restrict A, Injective (Q.val.comp (fderiv ℝ p a)) := by
  have hc : Continuous (fun z : G n m × (E m →L[ℝ] E n) => z.1.val.comp z.2) :=
    (continuous_subtype_val.comp continuous_fst).clm_comp continuous_snd
  have hm : Measurable (fun z : E m × G n m => z.2.val.comp (fderiv ℝ p z.1)) :=
    hc.measurable.comp (measurable_snd.prodMk ((measurable_fderiv ℝ p).comp measurable_fst))
  apply (Measure.ae_ae_comm (p := fun a (Q : G n m) => Injective (Q.val.comp (fderiv ℝ p a)))
    (ContinuousLinearMap.isOpen_injective.measurableSet.preimage hm)).mp
  filter_upwards [ae_restrict_mem ha] with a ha'
  exact injective_projection V _ (hd a ha')

open private A056.Area.jac_meas from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA

lemma image_pos (hm : 1 ≤ m) (hn : m ≤ n) {A : Set (E m)} (ha : MeasurableSet A)
    (hv : volume A ≠ 0) {f : E m → E n} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hd : ∀ᵐ a ∂volume.restrict A, DifferentiableAt ℝ f a ∧ Injective (fderiv ℝ f a)) :
    0 < H m (f '' A) := by
  have hl : LocallyLipschitzOn univ f :=
    fun _ _ => ⟨L,univ,self_mem_nhdsWithin,hf.lipschitzOnWith⟩
  obtain ⟨hw,he⟩ := SurfaceArea.restricted hm hn isOpen_univ hl ha (subset_univ A)
    (w := fun _ => 1) aemeasurable_const
  apply pos_iff_ne_zero.mpr
  intro hz
  have hy : ∀ᵐ y ∂H m, y ∉ f '' A := by simpa only [ae_iff, not_not, setOf_mem_eq] using hz
  have hzero : weightedMultiplicity A f (fun _ => 1) =ᵐ[H m] 0 := by
    filter_upwards [hy] with y h
    have hem : fiber A f y = ∅ := eq_empty_of_forall_notMem fun x hx => h ⟨x,hx.1,hx.2⟩
    rw [Area.weighted_tsum, hem]
    simp
  rw [(lintegral_eq_zero_iff' hw).mpr hzero] at he
  simp only [one_mul] at he
  have hj : AEMeasurable (columnJacobianAtENNReal f) (volume.restrict A) :=
    ((A056.Area.jac_meas isOpen_univ hl).mono_set (subset_univ A)).ennreal_ofReal
  have : NeBot (ae (volume.restrict A)) := ⟨mt ae_restrict_eq_bot.mp hv⟩
  obtain ⟨a,⟨d,i⟩,h⟩ := (hd.and ((lintegral_eq_zero_iff' hj).mp he)).exists
  change columnJacobianAtENNReal f a = 0 at h
  rw [columnJacobianAtENNReal,columnJacobianAt,ite_eq_left d,GramVolumes.column_eq] at h
  have hi := ((fderiv ℝ f a).toLinearMap.normDet_ne_zero_tfae.out 1 5).mpr i
  exact (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (LinearMap.normDet_nonneg _) hi.symm)).ne' h

end PositiveProjection

/-- On a positive chart, almost every projection preserves full rank almost
everywhere in parameter space. The area formula then excludes a null image. -/
theorem positiveProjection : PositiveProjectionSpec.positiveProjection := by
  intro m n hm hn S hs hr hpos V
  obtain ⟨s, hp, _, he⟩ := SurfaceArea.atlas hm hn.le hs hr
  have hex : ∃ i, H m (s i) ≠ 0 := by
    by_contra! h
    exact hpos.ne' ((measure_congr he).symm.trans (measure_iUnion_null h))
  obtain ⟨i,hi⟩ := hex
  obtain ⟨hsub,_,A,p,L,_,ha,hl,e,hd,_⟩ := hp i
  rw [e] at hi hsub
  have hv : volume A ≠ 0 := by
    intro hz
    have hz' : H m A = 0 := by rw [H_eq_euclideanVolume]; exact hz
    have h := H_image_le_lipschitz (A := A) hl.lipschitzOnWith (Nat.cast_nonneg m)
    rw [hz',mul_zero] at h
    exact hi (le_zero_iff.mp h)
  filter_upwards [PositiveProjection.chart_fubini V (p := p) ha (fun a h => (hd a h).2)]
    with Q hQ
  apply lt_of_lt_of_le _ (measure_mono (image_mono (f := Q.val) hsub))
  rw [image_image]
  apply PositiveProjection.image_pos hm hn.le ha hv (Q.val.lipschitzWith.comp hl)
  filter_upwards [ae_restrict_mem ha,hQ] with a h i'
  have d := Q.val.hasFDerivAt.comp a (hd a h).1.hasFDerivAt
  exact ⟨d.differentiableAt, by rw [d.fderiv]; exact i'⟩

end A056
