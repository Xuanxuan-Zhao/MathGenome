import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D02_08
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_D02_07
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGibbsEntropy

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
namespace A056.OT

private lemma pairingBound {d : ℕ} {α : Type*} [MeasurableSpace α] {m : Measure α}
    {a b : α → E d} (ha : MemLp a 2 m) (hb : MemLp b 2 m)
    (hi : Integrable (fun z => ⟪a z, b z⟫) m) :
    -(∫ z, ⟪a z, b z⟫ ∂m) ≤
      Real.sqrt (∫ z, ‖a z‖ ^ 2 ∂m) * Real.sqrt (∫ z, ‖b z‖ ^ 2 ∂m) := by
  rw [← integral_neg]
  refine (integral_mono hi.neg (ha.norm.integrable_mul hb.norm) ?_).trans ?_
  · intro z
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  · have h := integral_mul_norm_le_Lp_mul_Lq (f := a) (g := b) (μ := m)
      Real.HolderConjugate.two_two (by norm_num; exact ha) (by norm_num; exact hb)
    simpa only [Pi.mul_apply, Real.rpow_two, Real.sqrt_eq_rpow] using h

private lemma quadraticBound (D I K : ℝ) (hi : 0 ≤ I) (hk : 0 < K) :
    D * Real.sqrt I - K / 2 * D ^ 2 ≤ 1 / (2 * K) * I := by
  rw [div_mul_eq_mul_div 1, one_mul, le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (K * D - Real.sqrt I), Real.sq_sqrt hi]

private lemma scoreMemLp {d : ℕ} {m : Measure (E d)} [IsProbabilityMeasure m]
    {h V : E d → ℝ} {C : ℝ} (hh : ContDiff ℝ 1 h) (hv : ContDiff ℝ 1 V)
    (hg : ∀ x, ‖gradient h x‖ ≤ C * (1 + ‖x‖))
    (hx : Integrable (fun x => ‖x‖ ^ 2) m) (hp : MemLp (gradient V) 2 m) :
    MemLp (gradient (h + V)) 2 m := by
  have hc : Continuous (gradient h) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp (hh.continuous_fderiv one_ne_zero)
  have x2 : MemLp (fun x => ‖x‖) 2 m :=
    (memLp_two_iff_integrable_sq continuous_id.norm.aestronglyMeasurable).mpr hx
  have hl : MemLp (gradient h) 2 m :=
    (((memLp_const (1 : ℝ)).add x2).const_mul C).mono'
      hc.aestronglyMeasurable (Eventually.of_forall hg)
  have eq : gradient (h + V) = gradient h + gradient V := by
    funext x
    simp only [gradient, fderiv_add (hh.differentiable one_ne_zero x)
      (hv.differentiable one_ne_zero x), map_add, Pi.add_apply]
  rw [eq]
  exact hl.add hp

private lemma energyReal {d : ℕ} {V : E d → ℝ} {μ : ProbabilityMeasure (E d)}
    (he : ⊥ < entropy μ ∧ entropy μ < ⊤)
    (hp : ⊥ < potentialIntegral V μ ∧ potentialIntegral V μ < ⊤) :
    ∃ r : ℝ, freeEnergy V μ = ↑r := by
  refine ⟨(entropy μ).toReal + (potentialIntegral V μ).toReal, ?_⟩
  rw [EReal.coe_add, EReal.coe_toReal he.2.ne he.1.ne', EReal.coe_toReal hp.2.ne hp.1.ne']
  rfl

theorem smoothHWI : Spec.smoothHWI := by
  intro d hd K hk V hv hc
  obtain ⟨h₀,hf,hm,_⟩ := (confinement hd hk hv.continuous hc).2
  refine ⟨h₀,hf,hm,?_⟩
  intro γ μ ρ hr C hg hrel hp
  let M := (μ.law : Measure (E d))
  let a := gradient ((Real.log ∘ ρ) + V)
  have ha : MemLp a 2 M := scoreMemLp
    (hr.2.1.log (fun x => (hr.1 x).ne')) hv hg (SmoothSupport.square μ) hp
  have hs := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have heq : relativeFisher V μ.law ρ hv hr = ENNReal.ofReal (∫ x, ‖a x‖ ^ 2 ∂M) :=
    (ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall fun x => sq_nonneg _)).symm
  have hi : relativeFisher V μ.law ρ hv hr < ∞ := by rw [heq]; exact ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  intro I D
  have hI : I = ∫ x, ‖a x‖ ^ 2 ∂M := by
    unfold I relativeFisherReal
    rw [heq, ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)]
  refine ⟨?_, quadraticBound D I K ENNReal.toReal_nonneg hk⟩
  obtain ⟨em,pm,im⟩ := gibbsEntropy_finite hd hk hv.continuous hc h₀ hf μ.law μ.2 hrel
  obtain ⟨eg,pg,ig⟩ := gibbsEntropy_self hd hk hv.continuous hc h₀ hf
  obtain ⟨π,ho⟩ := exists_powerOptimal μ γ
  obtain ⟨hint,hl⟩ := (entropySubgradient hd μ γ ρ C π em.2.ne eg.2.ne hr.2.2.symm
    hr.1 hr.2.1 hg ho).2 V K hv hc im ig hp
  let J := (π : Measure (E d × E d))
  let b := fun z : E d × E d => z.2 - z.1
  have hb : MemLp b 2 J := by
    apply (memLp_two_iff_integrable_sq_norm
      (continuous_snd.sub continuous_fst).aestronglyMeasurable).mpr
    simpa only [Real.rpow_two, Pi.sub_apply, norm_sub_rev] using
      euclideanCouplingMoment (p := 2) (by norm_num) μ.2 γ.2 ho.1
  have cost : (∫ z, ‖b z‖ ^ 2 ∂J) = D ^ 2 := by
    have e := (wp_rpow μ γ).trans (ho.2.symm.trans (planCost_power (μ := μ) (ν := γ) ho.1))
    simpa only [b, Real.rpow_two, dist_eq_norm, norm_sub_rev] using (EReal.coe_injective e).symm
  have map : J.map Prod.fst = M := by
    unfold M
    rw [← ho.1.1, ProbabilityMeasure.toMeasure_map]
  have hap : MemLp (a ∘ Prod.fst) 2 J :=
    (show MemLp a 2 (J.map Prod.fst) by rw [map]; exact ha).comp_of_map measurable_fst.aemeasurable
  have first : (∫ z, ‖(a ∘ Prod.fst) z‖ ^ 2 ∂J) = I := by
    rw [hI, ← map]
    exact (MeasureTheory.integral_map measurable_fst.aemeasurable
      (show AEStronglyMeasurable (fun x => ‖a x‖ ^ 2) (J.map Prod.fst) by
        rw [map]; exact hs.aestronglyMeasurable)).symm
  have bound := pairingBound hap hb hint
  rw [first, cost, Real.sqrt_sq (wp_nonneg μ γ), mul_comm] at bound
  obtain ⟨r,hrm⟩ := energyReal em pm
  obtain ⟨s,hsg⟩ := energyReal eg pg
  change freeEnergy V γ.law = ↑s at hsg
  have hμ : relativeEntropy μ.law γ.law =
      freeEnergy V μ.law + ↑(Real.log (gibbsMass V).toReal) :=
    gibbsEntropy hd hk hv.continuous hc h₀ hf μ.law μ.2
  have hγ : relativeEntropy γ.law γ.law =
      freeEnergy V γ.law + ↑(Real.log (gibbsMass V).toReal) :=
    gibbsEntropy hd hk hv.continuous hc h₀ hf γ.law γ.2
  rw [relativeEntropy_self, hsg, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hγ
  rw [hμ, hrm, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [hsg, hrm, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hl
  change (∫ z, ⟪(a ∘ Prod.fst) z, b z⟫ ∂J) + K / 2 * D ^ 2 ≤ s - r at hl
  linarith only [hγ, hl, bound]

end A056.OT
