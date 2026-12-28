import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PowerFlux
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Sobolev
import MathGenome.Internal.VariationalMethods.VariationalNotes.Flux.PowerWeakEquation
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
open MeasureTheory TopologicalSpace Set Filter VariationalNotes.Sobolev VariationalNotes.Flux
open VariationalNotes.Flux.WeakDivergenceSpec VariationalNotes.Flux.PowerWeakEquation
open scoped Topology ENNReal
namespace FourVolumeAnalysis.AN17.PowerFlux
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} (Ω : Opens (Domain d)) (p : Exponent) (hp : 1 < p.real)

include hp in
lemma continuous_B : Continuous (B (d := d) p.real) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt, show B p.real (0 : Domain d) = 0 by simp [B_eq_smul],
      tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_B p.real hp]
    have h := (continuous_norm (E := Domain d)).continuousAt (x := 0) |>.rpow_const
      (p := p.real - 1) (Or.inr (sub_nonneg.mpr hp.le))
    simpa [ContinuousAt, Real.zero_rpow (sub_pos.mpr hp).ne'] using h
  · rw [show B (d := d) p.real = fun x => ‖x‖ ^ (p.real - 2) • x from funext (B_eq_smul _)]
    exact (continuousAt_id.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hz))).smul
      continuousAt_id

lemma grad_le (u : X Ω p) : ‖gradientMap Ω p u‖ ≤ ‖u‖ := by
  rw [← DirichletDuality.gradientMap_eq, scalar_gradient_norm]
  change _ ≤ ‖u.val‖
  rw [Sobolev.norm_eq, one_div]
  exact le_trans (Real.rpow_rpow_inv (norm_nonneg _) p.pos.ne').symm.le
    (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left (by positivity))
      (inv_nonneg.mpr p.pos.le))

def fieldLp (u : X Ω p) : Flux Ω p hp :=
  (memLp_B (domainMeasure Ω) p hp (Lp.memLp (gradientMap Ω p u))).toLp _

def operator (u : X Ω p) : X Ω p →L[ℝ] ℝ :=
  fluxAdjoint Ω p hp (fieldLp Ω p hp u)

lemma formula (u h : X Ω p) :
    let g := fun x => inner ℝ (B p.real (gradientMap Ω p u x)) (gradientMap Ω p h x)
    Integrable g (domainMeasure Ω) ∧ operator Ω p hp u h = ∫ x, g x ∂domainMeasure Ω := by
  obtain ⟨hi, he⟩ := WeakDivergence.adjoint_formula Ω p hp (fieldLp Ω p hp u) h
  have ha : (fun x => inner ℝ (fieldLp Ω p hp u x) (gradientMap Ω p h x)) =ᵐ[domainMeasure Ω]
      fun x => inner ℝ (B p.real (gradientMap Ω p u x)) (gradientMap Ω p h x) := by
    filter_upwards [(memLp_B (domainMeasure Ω) p hp (Lp.memLp (gradientMap Ω p u))).coeFn_toLp]
      with x hx using congrArg (fun y => inner ℝ y (gradientMap Ω p h x)) hx
  exact ⟨hi.congr ha, he.trans (integral_congr_ae ha)⟩

lemma norm_field (u : X Ω p) : ‖fieldLp Ω p hp u‖ = ‖gradientMap Ω p u‖ ^ (p.real - 1) := by
  let f := gradientMap Ω p u
  have hpos := sub_pos.mpr hp
  have hq : (conjugate p hp).ennreal * ENNReal.ofReal (p.real - 1) = p.ennreal := by
    rw [Exponent.ennreal, ← ENNReal.ofReal_mul (conjugate p hp).pos.le]
    unfold conjugate
    dsimp
    rw [div_mul_cancel₀ _ hpos.ne']
    rfl
  have he := eLpNorm_norm_rpow (μ := domainMeasure Ω) (p := (conjugate p hp).ennreal)
    f (Lp.aestronglyMeasurable f) hpos
  rw [hq] at he
  rw [Lp.norm_def, Lp.norm_def, ENNReal.toReal_rpow]
  apply congrArg ENNReal.toReal
  refine Eq.trans ?_ he
  apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    (((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const _).aestronglyMeasurable)
  filter_upwards [(memLp_B (domainMeasure Ω) p hp (Lp.memLp f)).coeFn_toLp] with x hx
  change ‖fieldLp Ω p hp u x‖ = ‖‖f x‖ ^ (p.real - 1)‖
  rw [show fieldLp Ω p hp u x = B p.real (f x) from hx, norm_B _ hp,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma pairing_le (u h : X Ω p) :
    |operator Ω p hp u h| ≤ ‖gradientMap Ω p u‖ ^ (p.real - 1) * ‖gradientMap Ω p h‖ := by
  rw [← Real.norm_eq_abs, ← norm_field Ω p hp]
  let T := innerSL ℝ (E := Domain d)
  have hi := L1.norm_integral_le (T.holder 1 (fieldLp Ω p hp u) (gradientMap Ω p h))
  rw [L1.integral_eq' ℝ] at hi
  refine hi.trans ?_
  refine (T.norm_holder_apply_apply_le _ _).trans ?_
  gcongr
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_innerSL_le ℝ)

lemma energy_int (u : X Ω p) : Integrable
    (fun x => PowerEnergySpecs.energy p.real (gradientMap Ω p u x)) (domainMeasure Ω) :=
  PowerEnergy.integrable_energy Ω p _

include hp in
lemma convex_energy : ConvexOn ℝ univ (functional Ω p) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  have hu := (energy_int Ω p u).const_mul a
  have hv := (energy_int Ω p v).const_mul b
  unfold functional
  rw [smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hu hv]
  apply integral_mono_ae (energy_int Ω p _) (hu.add hv)
  rw [map_add, map_smul, map_smul]
  filter_upwards [Lp.coeFn_add (a • gradientMap Ω p u) (b • gradientMap Ω p v),
    Lp.coeFn_smul a (gradientMap Ω p u), Lp.coeFn_smul b (gradientMap Ω p v)] with x hx hu' hv'
  simp only [Pi.add_apply, Pi.smul_apply] at *
  rw [hx, hu', hv']
  exact (PowerEnergy.strictConvex_power d p.real hp).convexOn.2
    (mem_univ _) (mem_univ _) ha hb hab

def line (u w : X Ω p) (t : ℝ) (x : Domain d) :=
  gradientMap Ω p u x + t • gradientMap Ω p w x

lemma line_ae (u w : X Ω p) (t : ℝ) :
    ⇑(gradientMap Ω p (u + t • w)) =ᵐ[domainMeasure Ω] line Ω p u w t := by
  rw [map_add, map_smul]
  filter_upwards [Lp.coeFn_add (gradientMap Ω p u) (t • gradientMap Ω p w),
    Lp.coeFn_smul t (gradientMap Ω p w)] with x hx hw
  simp only [line, hx, Pi.add_apply, hw, Pi.smul_apply]

def test (u w z : X Ω p) (t : ℝ) (x : Domain d) :=
  inner ℝ (B p.real (line Ω p u w t x)) (gradientMap Ω p z x)

lemma test_formula (u w z : X Ω p) (t : ℝ) :
    Integrable (test Ω p u w z t) (domainMeasure Ω) ∧
    operator Ω p hp (u + t • w) z = ∫ x, test Ω p u w z t x ∂domainMeasure Ω := by
  obtain ⟨hi, he⟩ := formula Ω p hp (u + t • w) z
  have ha : (fun x => inner ℝ (B p.real (gradientMap Ω p (u + t • w) x))
      (gradientMap Ω p z x)) =ᵐ[domainMeasure Ω] test Ω p u w z t := by
    filter_upwards [line_ae Ω p u w t] with x hx
    rw [hx]
    rfl
  exact ⟨hi.congr ha, he.trans (integral_congr_ae ha)⟩

include hp in
lemma domination (u w z : X Ω p) (R : ℝ) :
    ∃ b : Domain d → ℝ, Integrable b (domainMeasure Ω) ∧
      ∀ t : ℝ, ‖t‖ ≤ R → ∀ x, ‖test Ω p u w z t x‖ ≤ b x := by
  let M := fun x => ‖gradientMap Ω p u x‖ + R * ‖gradientMap Ω p w x‖
  have hm : MemLp M p.ennreal (domainMeasure Ω) :=
    (Lp.memLp (gradientMap Ω p u)).norm.add ((Lp.memLp (gradientMap Ω p w)).norm.const_mul R)
  have hpow := hm.norm_rpow_div (ENNReal.ofReal (p.real - 1))
  have he : p.ennreal / ENNReal.ofReal (p.real - 1) = (conjugate p hp).ennreal :=
    (ENNReal.ofReal_div_of_pos (sub_pos.mpr hp)).symm
  rw [he, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.le)] at hpow
  refine ⟨_, hpow.integrable_mul (Lp.memLp (gradientMap Ω p z)).norm, ?_⟩
  intro t ht x
  apply (norm_inner_le_norm _ _).trans
  rw [norm_B _ hp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.rpow_le_rpow (norm_nonneg _) _ (sub_nonneg.mpr hp.le)
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))
    (le_abs_self (M x))

lemma hemi (u w z : X Ω p) : Continuous fun t : ℝ => operator Ω p hp (u + t • w) z := by
  simp_rw [fun t => (test_formula Ω p hp u w z t).2]
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨b, hi, hb⟩ := domination Ω p hp u w z (‖t‖ + 1)
  apply continuousAt_of_dominated (F := test Ω p u w z) _ _ hi
  · apply Eventually.of_forall
    intro x
    exact ((continuous_B p hp).continuousAt.comp
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const))).inner
        continuousAt_const
  · exact Eventually.of_forall fun s => (test_formula Ω p hp u w z s).1.aestronglyMeasurable
  · filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds
      (show ‖t‖ < ‖t‖ + 1 by linarith))] with s hs
    exact Eventually.of_forall (hb s (le_of_lt hs))

lemma derivative (u h : X Ω p) :
    HasDerivAt (fun t : ℝ => functional Ω p (u + t • h)) (operator Ω p hp u h) 0 := by
  let F := fun (t : ℝ) (x : Domain d) => PowerEnergySpecs.energy p.real (line Ω p u h t x)
  have hF (t : ℝ) : Integrable (F t) (domainMeasure Ω) ∧
      functional Ω p (u + t • h) = ∫ x, F t x ∂domainMeasure Ω := by
    have ha : (fun x => PowerEnergySpecs.energy p.real (gradientMap Ω p (u + t • h) x))
        =ᵐ[domainMeasure Ω] F t := by
      filter_upwards [line_ae Ω p u h t] with x hx using congrArg (PowerEnergySpecs.energy _) hx
    exact ⟨(energy_int Ω p _).congr ha, integral_congr_ae ha⟩
  have ht := (test_formula Ω p hp u h h 0).2
  rw [zero_smul, add_zero] at ht
  simp_rw [fun t => (hF t).2, ht]
  obtain ⟨b, hi, hb⟩ := domination Ω p hp u h h 1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := test Ω p u h h) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall fun t => (hF t).1.aestronglyMeasurable) (hF 0).1
    (test_formula Ω p hp u h h 0).1.aestronglyMeasurable ?_ hi ?_).2
  · refine Eventually.of_forall fun x t ht' => hb t ?_ x
    simpa [Metric.mem_ball] using (Metric.mem_ball.mp ht').le
  · refine Eventually.of_forall fun x t _ => ?_
    have hl : HasDerivAt (fun s => line Ω p u h s x) (gradientMap Ω p h x) t := by
      simpa only [one_smul, line, id_eq] using
        (((hasDerivAt_id t).smul_const (gradientMap Ω p h x)).const_add (gradientMap Ω p u x))
    exact (hasFDerivAt_energy p.real hp _).comp_hasDerivAt t hl

lemma op_le (u : X Ω p) : ‖operator Ω p hp u‖ ≤ ‖gradientMap Ω p u‖ ^ (p.real - 1) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  rw [Real.norm_eq_abs]
  exact (pairing_le Ω p hp u h).trans
    (mul_le_mul_of_nonneg_left (grad_le Ω p h) (by positivity))

theorem power_flux : Spec.Statement := by
  intro d Ω p hp
  refine ⟨continuous_B p hp, energy_int Ω p, convex_energy Ω p hp,
    operator Ω p hp, formula Ω p hp, pairing_le Ω p hp, op_le Ω p hp, ?_,
    hemi Ω p hp, derivative Ω p hp⟩
  intro s hs
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hs
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨C ^ (p.real - 1), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (op_le Ω p hp u).trans (Real.rpow_le_rpow (norm_nonneg _)
    ((grad_le Ω p u).trans (hC u hu)) (sub_nonneg.mpr hp.le))

end FourVolumeAnalysis.AN17.PowerFlux
