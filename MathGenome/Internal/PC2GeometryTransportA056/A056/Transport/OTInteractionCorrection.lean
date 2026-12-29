import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInteractionCorrection
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPotentialChord
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTInterpolation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPowerOptimum
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Abel

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace A056.OT
variable {d : ℕ}

abbrev Energy.interaction := @A056.OT.interaction d
abbrev Energy.barycenter := @A056.OT.barycenter d

private theorem independentVariance {α : Type} [MeasurableSpace α]
    {m : Measure α} [IsProbabilityMeasure m] {f : α → E d} (h : MemLp f 2 m) :
    (∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂m.prod m) =
      2 * ((∫ x, ‖f x‖ ^ 2 ∂m) - ‖∫ x, f x ∂m‖ ^ 2) := by
  have hi := h.integrable (by norm_num)
  have hc : Integrable (fun z : α × α => ⟪f z.1, f z.2⟫) (m.prod m) :=
    (hi.norm.mul_prod hi.norm).mono'
      (hi.1.comp_fst.inner hi.1.comp_snd) (Filter.Eventually.of_forall fun _ =>
        norm_inner_le_norm _ _)
  have cross : (∫ z, ⟪f z.1, f z.2⟫ ∂m.prod m) = ‖∫ x, f x ∂m‖ ^ 2 := by
    rw [integral_prod _ hc]
    simp only [integral_inner hi]
    simp_rw [real_inner_comm (∫ x, f x ∂m)]
    rw [integral_inner hi, real_inner_self_eq_norm_sq]
  have ha := h.norm.integrable_sq.comp_fst m
  have hb := h.norm.integrable_sq.comp_snd m
  simp_rw [norm_sub_sq_real (f _) (f _)]
  rw [MeasureTheory.integral_add (ha.sub' (hc.const_mul 2)) hb,
    MeasureTheory.integral_sub ha (hc.const_mul 2), integral_const_mul, cross,
    integral_fun_fst (fun x => ‖f x‖ ^ 2), integral_fun_snd (fun x => ‖f x‖ ^ 2)]
  simp
  ring

private theorem liftMoment {α : Type} [MeasurableSpace α]
    (μ : Pp (E d) 2 (by norm_num)) (π : ProbabilityMeasure α)
    {f : α → E d} (hf : Measurable f) (he : π.map f = μ.law) :
    MemLp f 2 (π : Measure α) ∧ (∫ x, f x ∂(π : Measure α)) = barycenter μ.law := by
  have h : MemLp (fun x => x) 2 (μ.law : Measure (E d)) := by
    apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).2
    simpa using (euclideanMomentIff (p := 2) (by norm_num) μ.law).mp μ.2
  unfold barycenter
  rw [← he, ProbabilityMeasure.toMeasure_map] at h ⊢
  exact ⟨h.comp_of_map hf.aemeasurable,
    (MeasureTheory.integral_map hf.aemeasurable measurable_id.aestronglyMeasurable).symm⟩

theorem displacementVariance : Spec.displacementVariance := by
  intro d μ ν π h
  obtain ⟨hx, ex⟩ := liftMoment μ π measurable_fst h.1.1
  obtain ⟨hy, ey⟩ := liftMoment ν π measurable_snd h.1.2
  have he := (planCost_power (μ := μ) (ν := ν) h.1).symm.trans
    (h.2.trans (wp_rpow μ ν).symm)
  have hs := EReal.coe_injective he
  simp only [Real.rpow_two, dist_eq_norm] at hs
  have hd : MemLp (fun z : E d × E d => z.2 - z.1) 2 (π : Measure _) := hy.sub hx
  rw [independentVariance hd, MeasureTheory.integral_sub (hy.integrable (by norm_num))
    (hx.integrable (by norm_num)), ex, ey]
  simp_rw [norm_sub_rev (Prod.snd _) (Prod.fst _)]
  rw [hs]

private theorem interaction_map {α : Type} [MeasurableSpace α]
    (π : ProbabilityMeasure α) {W : E d → ℝ} (hw : Continuous W)
    {f : α → E d} (hf : Measurable f) :
    interaction W (π.map f) =
      (1 / 2 : ℝ) * ∫ z, W (f z.1 - f z.2) ∂(π : Measure α).prod (π : Measure α) := by
  unfold interaction
  have hW : Continuous (fun z : E d × E d => W (z.1 - z.2)) := by fun_prop
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_prod_map _ _ hf hf,
    MeasureTheory.integral_map (hf.prodMap hf).aemeasurable
      hW.aestronglyMeasurable]
  rfl

private theorem interaction_integrable {α : Type} [MeasurableSpace α]
    {m : Measure α} [IsProbabilityMeasure m] {W : E d → ℝ} (hw : Continuous W)
    {C : ℝ} (hg : ∀ x, |W x| ≤ C * (1 + ‖x‖ ^ 2))
    {f : α → E d} (hf : MemLp f 2 m) :
    Integrable (fun z => W (f z.1 - f z.2)) (m.prod m) := by
  have h : MemLp (fun z => f z.1 - f z.2) 2 (m.prod m) :=
    (hf.comp_fst m).sub (hf.comp_snd m)
  refine Integrable.mono' (((integrable_const (1 : ℝ)).add h.norm.integrable_sq).const_mul C)
    (hw.comp_aestronglyMeasurable h.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hg _

private theorem integrateCorrection {α : Type} [MeasurableSpace α] {m : Measure α}
    {A B D Z : α → ℝ} (a b c : ℝ) (ha : Integrable A m) (hb : Integrable B m)
    (hd : Integrable D m) (hz : Integrable Z m)
    (h : ∀ x, Z x ≤ a * A x + b * B x - c * D x) :
    (∫ x, Z x ∂m) ≤ a * (∫ x, A x ∂m) + b * (∫ x, B x ∂m) - c * (∫ x, D x ∂m) := by
  have hab : Integrable (fun x => a * A x + b * B x) m := (ha.const_mul a).add (hb.const_mul b)
  refine (MeasureTheory.integral_mono hz (hab.sub' (hd.const_mul c)) h).trans_eq ?_
  rw [MeasureTheory.integral_sub hab (hd.const_mul c),
    MeasureTheory.integral_add (ha.const_mul a) (hb.const_mul b)]
  simp only [integral_const_mul]

theorem interactionCorrection : Spec.interactionCorrection := by
  intro d W L hw _heven hg hc μ ν π h t
  obtain ⟨C, hg⟩ := hg
  have hx := (liftMoment μ π measurable_fst h.1.1).1
  have hy := (liftMoment ν π measurable_snd h.1.2).1
  let m := (π : Measure (E d × E d))
  have ht : MemLp (interpolatePoint (t : ℝ)) 2 m :=
    (hx.const_smul (1 - (t : ℝ))).add (hy.const_smul (t : ℝ))
  have hd : MemLp (fun z : E d × E d => z.2 - z.1) 2 m := hy.sub hx
  have hv : MemLp (fun z => (z.1.2 - z.1.1) - (z.2.2 - z.2.1)) 2 (m.prod m) :=
    (hd.comp_fst m).sub (hd.comp_snd m)
  have hi := integrateCorrection (1 - (t : ℝ)) (t : ℝ) (L / 2 * (t : ℝ) * (1 - (t : ℝ)))
    (interaction_integrable hw hg hx) (interaction_integrable hw hg hy)
    hv.norm.integrable_sq (interaction_integrable hw hg ht) (by
      rintro ⟨⟨x,y⟩,⟨u,v⟩⟩
      dsimp only [interpolatePoint]
      have hp := potentialChord W L hc (x - u) (y - v) t t.property
      rw [smul_sub, smul_sub, show (1 - (t : ℝ)) • x - (1 - (t : ℝ)) • u +
        ((t : ℝ) • y - (t : ℝ) • v) =
        (1 - (t : ℝ)) • x + (t : ℝ) • y - ((1 - (t : ℝ)) • u + (t : ℝ) • v) by abel,
        norm_sub_rev (x - u), show y - v - (x - u) = y - x - (v - u) by abel] at hp
      exact hp)
  rw [displacementVariance μ ν π h] at hi
  have hm : Measurable (interpolatePoint (d := d) (t : ℝ)) := by
    unfold interpolatePoint
    fun_prop
  unfold interpolationLaw
  rw [interaction_map π hw hm, ← h.1.1, ← h.1.2, interaction_map π hw measurable_fst,
    interaction_map π hw measurable_snd, h.1.1, h.1.2]
  refine (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  ring

end A056.OT
