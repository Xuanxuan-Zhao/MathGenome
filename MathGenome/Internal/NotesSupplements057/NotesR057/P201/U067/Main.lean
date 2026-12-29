import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U067.Main
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C04_06

/-! R057-P2-01-067. Complex heat kernel recovery. -/
open MeasureTheory Filter P201 P201.Heat
open scoped Topology

namespace NotesR057.P201.U067

theorem flowZero : Spec.flowZero := by
  intro n g
  exact ite_eq_left rfl

theorem globalRecovery : Spec.globalRecovery :=
  fun n hn => FourVolumes.EQ01.C04_06.recovery n hn ℂ

theorem localRecovery : Spec.localRecovery := by
  intro n hn g hg hb
  obtain ⟨M, hM⟩ := hb
  have hi : ∀ t > 0, ∀ x, Integrable
      (fun y => gaussianKernel n t (x - y) • g y) (spatialMeasure n) :=
    fun t ht x => ((gaussianIntegrable n hn t ht).comp_sub_left x).smul_bdd M
      hg.aestronglyMeasurable (.of_forall hM)
  have proj (L : ℂ →L[ℝ] ℝ) (t : ℝ) (ht : 0 < t) (x : Space n) :
      L (heatConvolution t g x) = heatConvolution t (fun y => L (g y)) x := by
    change L (∫ y, gaussianKernel n t (x-y) • g y ∂spatialMeasure n) = _
    rw [← L.integral_comp_comm (hi t ht x)]
    simp only [map_smul]
    rfl
  refine ⟨fun t ht x => ⟨hi t ht x, proj Complex.reCLM t ht x,
    proj Complex.imCLM t ht x⟩, ?_⟩
  intro K hK
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  have estimate (L : ℂ →L[ℝ] ℝ) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ K, |L (g x - heatConvolution t g x)| < ε / 2 := by
    have h := (boundedContinuousRecovery n hn (fun y => L (g y))
      (L.continuous.comp hg) ⟨‖L‖ * M, fun y =>
        (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _))⟩).2 K hK
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (half_pos hε),
      self_mem_nhdsWithin] with t htime (ht : 0 < t)
    intro x hx
    rw [map_sub, proj L t ht x]
    simpa only [Real.dist_eq] using htime x hx
  filter_upwards [estimate Complex.reCLM, estimate Complex.imCLM] with t hr hi'
  intro x hx
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    ((add_lt_add (hr x hx) (hi' x hx)).trans_eq (add_halves ε))

/-- R057-P2-01-067. On any line through the origin, a phase change of π
can take place over an arbitrarily short interval. -/
theorem quadraticPhase : Spec.quadraticPhase := by
  intro n hn g
  have hc : Continuous g := by unfold g; fun_prop
  have hu : ∀ x, ‖g x‖ = 1 := fun _ => Complex.norm_exp_ofReal_mul_I _
  refine ⟨hc, hu, ?_, (localRecovery n hn g hc ⟨1, fun x => (hu x).le⟩).2⟩
  intro h
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp h 1 one_pos
  let e : Space n := PiLp.single 2 (⟨0, hn⟩ : Fin n) 1
  have he : ‖e‖ = 1 := by unfold e; rw [PiLp.norm_single, norm_one]
  let d := δ / 2
  have hd : 0 < d := half_pos hδ
  let a := (Real.pi - d ^ 2) / (2 * d)
  have hsq : ‖(a + d) • e‖ ^ 2 = ‖a • e‖ ^ 2 + Real.pi := by
    rw [norm_smul, norm_smul, he, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    have ha : a * (2 * d) = Real.pi - d ^ 2 := div_mul_cancel₀ _ (by positivity)
    linarith
  have hneg : g ((a + d) • e) = -g (a • e) := by
    unfold g
    rw [hsq, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      mul_neg_one]
  have near : dist ((a + d) • e) (a • e) < δ := by
    rw [dist_eq_norm, ← sub_smul, add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_eq_abs, abs_of_pos hd]
    exact half_lt_self hδ
  have bad := hclose near
  rw [hneg, dist_eq_norm, neg_sub_left, norm_neg, ← two_mul, norm_mul, hu,
    mul_one, Complex.norm_ofNat] at bad
  norm_num at bad

end NotesR057.P201.U067
