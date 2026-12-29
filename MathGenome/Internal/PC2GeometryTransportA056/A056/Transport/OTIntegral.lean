import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntegral

open MeasureTheory
noncomputable section
namespace A056.OT

abbrev admissible {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : X → EReal) : Prop :=
  Admissible μ h

abbrev extendedIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : X → EReal) : EReal :=
  A056.OT.integral μ h

theorem narrow : Spec.narrow := by
  unfold Spec.narrow
  intros
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto

theorem productBorel : Spec.productBorel := by
  unfold Spec.productBorel
  intros
  infer_instance

theorem representative : Spec.representative := by
  unfold Spec.representative
  intro X Y _ _ _ _ μ f hf
  exact ⟨hf.mk f, hf.measurable_mk, hf.ae_eq_mk⟩

theorem completedSet : Spec.completedSet := by
  unfold Spec.completedSet
  intros
  exact Iff.rfl

private theorem parts (a : EReal) :
    (a.toENNReal : EReal) - ((-a).toENNReal : EReal) = a := by
  rcases le_total 0 a with h | h
  · have hn : -a ≤ 0 := by simpa using (EReal.neg_le_neg_iff.mpr h)
    rw [EReal.coe_toENNReal h, EReal.toENNReal_of_nonpos hn, EReal.coe_ennreal_zero, sub_zero]
  · rw [EReal.toENNReal_of_nonpos h, EReal.coe_ennreal_zero,
      EReal.coe_toENNReal (EReal.neg_nonneg.mpr h), zero_sub, neg_neg]

theorem zeroDimension : Spec.zeroDimension := by
  have hv := volume_euclideanSpace_eq_dirac (Fin 0)
  refine ⟨hv, ?_, fun _ _ => Subsingleton.elim _ _, fun _ => Matrix.det_isEmpty⟩
  intro h
  rw [hv, A056.OT.integral, lintegral_dirac, lintegral_dirac]
  exact parts _

end A056.OT
