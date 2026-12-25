import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ArcExtension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PuiseuxLift
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch21.AlgebraicGrowth
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section

namespace JointGeometry

open Set Filter Topology Polynomial D12Complex
open D12Complex.Ch20.PunctureCompletion D12Complex.Ch20.PuncturedDiskLoops
open ComplexBranches

/-- Interpret the parameter coefficients as ordinary univariate polynomials. -/
private def polynomialCoefficients {K : Type} [CommRing K] (i : ℝ →+* K)
    (P : Equation) : Polynomial (Polynomial K) :=
  P.map (MvPolynomial.eval₂Hom (Polynomial.C.comp i) (fun _ => Polynomial.X))

private theorem polynomialCoefficients_specialize {K : Type} [CommRing K]
    (i : ℝ →+* K) (P : Equation) (z : K) :
    (polynomialCoefficients i P).map (Polynomial.evalRingHom z) = specialize i z P := by
  rw [polynomialCoefficients, Polynomial.map_map, specialize]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro j
    simp

private theorem ofReal_tendsto_punctured :
    Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [Complex.ofReal_zero] at h
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
    simpa using (ne_of_gt hs)

private theorem real_power_lt {s R : ℝ} {m : ℕ} (hm : 0 < m) (hs : s ∈ Ioo 0 R) :
    s ^ m < R ^ m :=
  pow_lt_pow_left₀ hs.2 hs.1.le hm.ne'

private theorem real_branch_limit {f : ℝ → ℝ} {ε R : ℝ} {m : ℕ} {W : ℂ → ℂ}
    (hε : 0 < ε) (hf : ContinuousOn f (Ico 0 ε)) (hm : 0 < m) (hR : 0 < R)
    (hRε : R ^ m ≤ ε)
    (hW : ∀ s ∈ Ioo (0 : ℝ) R, W (s : ℂ) = (f (s ^ m) : ℂ)) :
    Tendsto (fun s : ℝ => W (s : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (f 0 : ℂ)) := by
  have hpow : Tendsto (fun s : ℝ => s ^ m) (𝓝[>] (0 : ℝ)) (𝓝[Ico 0 ε] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : ContinuousAt (fun s : ℝ => s ^ m) 0 := by fun_prop
      simpa [zero_pow hm.ne'] using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hR] with s hs
      exact ⟨pow_nonneg hs.1.le _, (real_power_lt hm hs).trans_le hRε⟩
  have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((hf 0 ⟨le_rfl, hε⟩).tendsto.comp hpow)
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsGT hR] with s hs
  exact (hW s hs).symm

private theorem analytic_specialize_eval {P : Equation} {m : ℕ} {g : ℝ → ℝ} {x : ℝ}
    (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun s => (specialize (RingHom.id ℝ) (s ^ m) P).eval (g s)) x := by
  simp only [← polynomialCoefficients_specialize, Polynomial.eval_map]
  induction polynomialCoefficients (RingHom.id ℝ) P using Polynomial.induction_on with
  | C p =>
    simp only [Polynomial.eval₂_C]
    exact (((AnalyticOnNhd.eval_polynomial p) _ (mem_univ _)).comp (analyticAt_id.pow m))
  | add p q hp hq =>
    convert hp.add hq using 1
    ext s
    simp only [Polynomial.eval₂_add, Pi.add_apply]
  | monomial n a h =>
    convert h.mul hg using 1
    ext s
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Pi.mul_apply, pow_succ, mul_assoc]

theorem arcExtension : Specs.arcExtension := by
  intro ε f P hε hf hP heq
  obtain ⟨ρ, Q, hρ, hρε, hd, hQ, a, S, m, hm, _, Φ, W, _, hW, hΦ, hreal⟩ :=
    puiseuxLift ε f P hε hf hP heq
  let R := rootRadius ρ m
  have hR : 0 < R := rootRadius_pos hρ m
  have hRm : R ^ m = ρ := rootRadius_pow hρ hm
  have hholo : HolomorphicOn (puncturedDisk 0 R) W := by
    simpa only [puncturedDisk, sub_zero] using hW
  let Qc := polynomialCoefficients Complex.ofRealHom Q
  have hQc : Qc ≠ 0 := by
    let t : Disk ρ := ⟨((ρ / 2 : ℝ) : ℂ), by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      constructor <;> linarith⟩
    intro hz
    have he := (hQ t).1
    rw [← polynomialCoefficients_specialize] at he
    change (Qc.map (evalRingHom (t : ℂ))).natDegree = Q.natDegree at he
    rw [hz, Polynomial.map_zero, Polynomial.natDegree_zero] at he
    omega
  have hfiber : ∀ s ∈ puncturedDisk 0 R,
      (D12Complex.AlgebraicCovering.fiber Qc (0 + s ^ m)).eval (W s) = 0 := by
    intro s hs
    let t : Disk R := ⟨s, by simpa only [puncturedDisk, Set.mem_ofPred_eq, sub_zero] using hs⟩
    have hr := (Φ t).val.property
    change (specialize Complex.ofRealHom (projection (Φ t).val : ℂ) Q).eval
      (Φ t).val.val.2 = 0 at hr
    rw [(hΦ t).1, (hΦ t).2] at hr
    change (Qc.map (Polynomial.evalRingHom (0 + s ^ m))).eval (W s) = 0
    rw [zero_add, polynomialCoefficients_specialize]
    exact hr
  -- The algebraic growth estimate gives a removable singularity or a pole.
  obtain ⟨_, _, _, _, hsing, _⟩ :=
    D12Complex.AlgebraicGrowth.finite_parameter Qc hQc 0 m hm R hR W hholo hfiber
  have hrem : RemovableSingularityAt W 0 := by
    rcases hsing with hrem | ⟨j, _, hpole⟩
    · exact hrem
    · have htop := ((SingularityGrowth.pole_iff W 0 ⟨R, hR, hholo⟩).mpr ⟨j, hpole⟩).comp
        ofReal_tendsto_punctured
      have hlim := real_branch_limit hε hf hm hR (hRm.trans_le hρε.le) hreal
      exact (not_tendsto_atTop_of_tendsto_nhds hlim.norm htop).elim
  obtain ⟨_, r, hr, G, hG, hWG⟩ := hrem
  let δ := min R r
  have hδ : 0 < δ := lt_min hR hr
  have hδR : δ ≤ R := min_le_left _ _
  have hδr : δ ≤ r := min_le_right _ _
  have hδε : δ ^ m ≤ ε := by
    rw [← hRm] at hρε
    exact (pow_le_pow_left₀ hδ.le hδR _).trans hρε.le
  have hGA : AnalyticOnNhd ℂ G (Metric.ball 0 r) :=
    ((D12Complex.holomorphicOn_iff_differentiableOn _ _).mp hG).2.analyticOnNhd
      Metric.isOpen_ball
  have hAG : AnalyticOnNhd ℝ (fun s : ℝ => G (s : ℂ)) (Ioo (-δ) δ) := by
    intro s hs
    have hmem : (s : ℂ) ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_lt.mpr hs).trans_le hδr
    exact ((hGA _ hmem).restrictScalars (𝕜 := ℝ)).comp
      (Complex.ofRealCLM.analyticAt s)
  have hpos : ∀ s ∈ Ioo (0 : ℝ) δ, G (s : ℂ) = (f (s ^ m) : ℂ) := by
    intro s hs
    have hmem : (s : ℂ) ∈ puncturedDisk 0 r := by
      simpa [puncturedDisk, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
        using And.intro (ne_of_gt hs.1) (hs.2.trans_le hδr)
    exact (hWG _ hmem).symm.trans (hreal s ⟨hs.1, hs.2.trans_le hδR⟩)
  -- The real part gives a real-analytic continuation of the positive branch.
  let g (s : ℝ) := (G (s : ℂ)).re
  have hg : AnalyticOnNhd ℝ g (Ioo (-δ) δ) :=
    fun s hs => (Complex.reCLM.analyticAt _).comp (hAG s hs)
  have hposg : ∀ s ∈ Ioo (0 : ℝ) δ, g s = f (s ^ m) := by
    intro s hs
    simpa [g] using congrArg Complex.re (hpos s hs)
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hcenter : G 0 = (f 0 : ℂ) := by
    have hGL := real_branch_limit hε hf hm hδ hδε hpos
    have hG0 := (hAG 0 h0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Complex.ofReal_zero] using tendsto_nhds_unique hG0 hGL
  refine ⟨m, δ, g, hm, hδ, hδε, hg, ?_, hposg, ?_⟩
  · simp [g, hcenter]
  · let E (s : ℝ) := (specialize (RingHom.id ℝ) (s ^ m) P).eval (g s)
    have hE : AnalyticOnNhd ℝ E (Ioo (-δ) δ) :=
      fun s hs => analytic_specialize_eval (hg s hs)
    have hfreq : ∃ᶠ s in 𝓝[≠] (0 : ℝ), E s = 0 := by
      apply (Eventually.frequently ?_).filter_mono (nhdsGT_le_nhdsNE 0)
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
      exact show E s = 0 by
        dsimp [E]
        rw [hposg s hs]
        exact heq (s ^ m) ⟨pow_pos hs.1 _, (real_power_lt hm hs).trans_le hδε⟩
    exact hE.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_const (v := 0))
      (convex_Ioo _ _).isPreconnected h0 hfreq

end JointGeometry
