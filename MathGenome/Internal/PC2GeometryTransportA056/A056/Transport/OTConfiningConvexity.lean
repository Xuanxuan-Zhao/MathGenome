import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTConfiningConvexity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGibbsEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPotentialChord
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_D02_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C05_05

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace A056.OT

variable {d : ℕ} {K : ℝ} {V : E d → ℝ}

private theorem integratedChord (hK : 0 < K) (hV : Continuous V)
    (hc : ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2))
    (μ ν : Pp (E d) 2 (by norm_num))
    (π : ProbabilityMeasure (E d × E d)) (ho : IsPowerOptimal μ ν π)
    (hμ : Integrable V μ.law.toMeasure) (hν : Integrable V ν.law.toMeasure)
    (t : unitInterval) :
    potentialIntegral V (interpolationLaw π t) ≤
      ((1 - (t : ℝ) : ℝ) : EReal) * potentialIntegral V μ.law +
      ((t : ℝ) : EReal) * potentialIntegral V ν.law -
      ((K / 2 * (t : ℝ) * (1 - (t : ℝ)) * Wp μ ν ^ 2 : ℝ) : EReal) := by
  have proj (f : E d × E d → E d) (hf : Measurable f)
      (ξ : ProbabilityMeasure (E d)) (he : π.map f = ξ)
      (hi : Integrable V ξ.toMeasure) :
      Integrable (fun z => V (f z)) π.toMeasure ∧
      (∫ z, V (f z) ∂π.toMeasure) = ∫ x, V x ∂ξ.toMeasure := by
    subst ξ
    rw [ProbabilityMeasure.toMeasure_map] at hi ⊢
    exact ⟨(integrable_map_measure hi.aestronglyMeasurable hf.aemeasurable).mp hi,
      (MeasureTheory.integral_map hf.aemeasurable hi.aestronglyMeasurable).symm⟩
  obtain ⟨hx, ex⟩ := proj Prod.fst measurable_fst _ ho.1.1 hμ
  obtain ⟨hy, ey⟩ := proj Prod.snd measurable_snd _ ho.1.2 hν
  have hd := couplingMoment (by norm_num : (1 : ℝ) ≤ 2) μ.2 ν.2 ho.1
  have ed := wp_rpow μ ν
  rw [← ho.2, planCost_power (μ := μ) (ν := ν) ho.1, EReal.coe_eq_coe_iff] at ed
  simp only [Real.rpow_two, dist_eq_norm] at ed hd
  let a := K / 2 * (t : ℝ) * (1 - (t : ℝ))
  have h₁ := hx.const_mul (1 - (t : ℝ))
  have h₂ := hy.const_mul (t : ℝ)
  have h₃ := hd.const_mul a
  have hu := (h₁.add h₂).sub h₃
  have hf := continuous_interpolatePoint (d := d) t
  obtain ⟨C, hC⟩ := quadraticLowerBound hK hV hc
  have hl (x : E d) : -C ≤ V x := by
    linarith [hC x, show 0 ≤ K / 4 * ‖x‖ ^ 2 by positivity]
  have hc' (z : E d × E d) := potentialChord V K hc z.1 z.2 t t.property
  have hi : Integrable (V ∘ interpolatePoint t) π.toMeasure :=
    integrable_of_le_of_le (hV.comp hf).aestronglyMeasurable
      (Eventually.of_forall fun z => hl (interpolatePoint t z))
      (Eventually.of_forall hc') (integrable_const (-C)) hu
  have hi' : Integrable V (interpolationLaw π t).toMeasure := by
    rw [interpolationLaw, ProbabilityMeasure.toMeasure_map]
    exact (integrable_map_measure hV.aestronglyMeasurable hf.measurable.aemeasurable).mpr hi
  have b := MeasureTheory.integral_mono hi hu hc'
  rw [MeasureTheory.integral_sub' (h₁.add h₂) h₃, MeasureTheory.integral_add' h₁ h₂,
    integral_const_mul, integral_const_mul, integral_const_mul, ex, ey, ← ed] at b
  unfold potentialIntegral
  rw [integral_real hi', integral_real hμ, integral_real hν, interpolationLaw,
    ProbabilityMeasure.toMeasure_map, MeasureTheory.integral_map hf.measurable.aemeasurable
      hV.aestronglyMeasurable, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact b

private theorem combineChord {x y u v e w : EReal} (t c l : ℝ)
    (hx : ⊥ < x ∧ x < ⊤) (hy : ⊥ < y ∧ y < ⊤)
    (hu : ⊥ < u ∧ u < ⊤) (hv : ⊥ < v ∧ v < ⊤)
    (he : e ≤ ((1 - t : ℝ) : EReal) * x + (t : EReal) * y)
    (hw : w ≤ ((1 - t : ℝ) : EReal) * u + (t : EReal) * v - (c : EReal)) :
    e + w + (l : EReal) ≤ ((1 - t : ℝ) : EReal) * (x + u + (l : EReal)) +
      (t : EReal) * (y + v + (l : EReal)) - (c : EReal) := by
  refine (add_le_add (add_le_add he hw) (le_refl (l : EReal))).trans_eq ?_
  rw [← EReal.coe_toReal hx.2.ne hx.1.ne', ← EReal.coe_toReal hy.2.ne hy.1.ne',
      ← EReal.coe_toReal hu.2.ne hu.1.ne', ← EReal.coe_toReal hv.2.ne hv.1.ne']
  simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
  ring

theorem confiningConvexity : Spec.confiningConvexity := by
  intro d hd K hK V hV hc h₀ hfin μ ν γ hμ hν hg
  have m := gibbsEntropy_finite hd hK hV hc h₀ hfin μ.law μ.2 hμ
  have n := gibbsEntropy_finite hd hK hV hc h₀ hfin ν.law ν.2 hν
  have ent := entropyDisplacement hd μ ν γ m.1.2.ne n.1.2.ne hg
  obtain ⟨π, ho, hπ⟩ := displacementOfGeodesic (by norm_num) μ ν γ hg
  refine ⟨hg, by rw [hg.1], by rw [hg.2.1], ?_⟩
  intro t ht ht'
  have he := ent.2.2.2 t ht ht'
  simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero] at he
  have hw := integratedChord hK hV hc μ ν π ho m.2.2 n.2.2 t
  rw [← hπ t] at hw
  dsimp only
  rw [gibbsEntropy hd hK hV hc h₀ hfin (γ t).law (γ t).2,
      gibbsEntropy hd hK hV hc h₀ hfin μ.law μ.2,
      gibbsEntropy hd hK hV hc h₀ hfin ν.law ν.2]
  exact combineChord t _ _ m.1 n.1 m.2.1 n.2.1 he hw

end A056.OT
