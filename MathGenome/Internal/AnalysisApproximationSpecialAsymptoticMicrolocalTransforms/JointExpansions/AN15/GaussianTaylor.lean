import Mathlib.Analysis.InnerProductSpace.Calculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GaussianTaylor
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory Real Laplacian InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace JointExpansions.AN15
noncomputable section
variable {d : ℕ} {b : Space d → ℂ} {L : ℝ}
private abbrev e (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ
private def D (v : Space d) (b : Space d → ℂ) (x : Space d) := fderiv ℝ b x v
private lemma fd (h : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (fderiv ℝ b) :=
  h.fderiv_right (by simp)
private lemma sd (h : ContDiff ℝ ∞ b) (v : Space d) : ContDiff ℝ ∞ (D v b) :=
  (fd h).clm_apply contDiff_const
private lemma cd (h : HasCompactSupport b) (v : Space d) : HasCompactSupport (D v b) :=
  (h.fderiv ℝ).comp_left (g := fun A : Space d →L[ℝ] ℂ => A v) rfl
private lemma lap (h : ContDiff ℝ ∞ b) :
    Δ b = fun x => ∑ i, D (e d i) (D (e d i) b) x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis b (e d)]
  funext x
  apply Finset.sum_congr rfl
  intro i _
  unfold D
  rw [iteratedFDeriv_two_apply, (((fd h).differentiable (by simp) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (e d i) x)).fderiv]
  simp
private lemma sl (h : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (Δ b) := by
  rw [lap h]
  exact ContDiff.sum fun i _ => sd (sd h _) _
private lemma cl (h : HasCompactSupport b) : HasCompactSupport (Δ b) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis b (e d)]
  exact (h.iteratedFDeriv (𝕜 := ℝ) 2).comp_left
    (g := fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Space d) ℂ => ∑ i, A ![e d i, e d i]) (by simp)
private lemma bd (h : ContDiff ℝ ∞ b) (k : ℕ) (x : Space d) (i : Fin d) :
    ‖iteratedFDeriv ℝ k (D (e d i) b) x‖ ≤ ‖iteratedFDeriv ℝ (k+1) b x‖ := by
  unfold D
  simpa only [ (e d).norm_eq_one, one_mul, norm_iteratedFDeriv_fderiv] using
    norm_iteratedFDeriv_clm_apply_const (c := e d i) ((fd h).contDiffAt (x := x))
      (show (k : ℕ∞ω) ≤ ∞ by simp)
private lemma bl (h : ContDiff ℝ ∞ b) (k : ℕ) (x : Space d) :
    ‖iteratedFDeriv ℝ k (Δ b) x‖ ≤ d * ‖iteratedFDeriv ℝ (k+2) b x‖ := by
  rw [lap h, iteratedFDeriv_sum (f := fun i => D (e d i) (D (e d i) b))
    (fun i _ => (sd (sd h _) _).of_le (by simp)), Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (bd (sd h (e d i)) k x i).trans (bd h (k+1) x i)

private def w (L : ℝ) (x : Space d) := Real.exp (-(L/2) * ‖x‖^2)
private def mass (d : ℕ) (L : ℝ) := (2 * π / L) ^ ((d : ℝ) / 2)
private def avg (L : ℝ) (b : Space d → ℂ) (t : ℝ) := ∫ x, w L x • b (t • x)
private lemma wp (L : ℝ) (x : Space d) : 0 < w L x := exp_pos _
private lemma wc (L : ℝ) : Continuous (w (d := d) L) := by unfold w; fun_prop
private lemma wm (hL : 0 < L) : (∫ x : Space d, w L x) = mass d L := by
  unfold w mass
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hL)]
  simp [Space, show π / (L/2) = 2*π/L by ring]
private lemma wi (hL : 0 < L) : Integrable (w (d := d) L) := by
  by_contra hn
  have hh := integral_undef hn
  rw [wm hL] at hh
  exact (show 0 < mass d L by unfold mass; positivity).ne' hh
private lemma wi1 (hL : 0 < L) : Integrable (fun x : Space d => w L x * ‖x‖) := by
  refine ((wi (d := d) (half_pos hL)).mul_const (1 + 4/L)).mono'
    (((wc L).mul continuous_norm).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (wp _ _).le (norm_nonneg _))]
  have h : w (L/2) x = w L x * Real.exp (L/4 * ‖x‖^2) := by
    unfold w
    rw [← exp_add]
    congr 1
    ring
  rw [h, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (wp _ _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity))
  field_simp
  nlinarith [mul_nonneg hL.le (sq_nonneg (‖x‖-1)), sq_nonneg (L * ‖x‖)]
private lemma ai (hL : 0 < L) (h : ContDiff ℝ ∞ b) (c : HasCompactSupport b) (t : ℝ) :
    Integrable (fun x => w L x • b (t • x)) := by
  obtain ⟨M,hM⟩ := c.exists_bound_of_continuous h.continuous
  refine ((wi (d := d) hL).mul_const M).mono' (Continuous.aestronglyMeasurable ?_)
    (Filter.Eventually.of_forall fun x => ?_)
  · have := h.continuous; have := wc (d := d) L; fun_prop
  rw [norm_smul, Real.norm_of_nonneg (wp _ _).le]
  exact mul_le_mul_of_nonneg_left (hM _) (wp _ _).le
private lemma wd (L : ℝ) (x v : Space d) :
    fderiv ℝ (w L) x v = -L * (w L x * ⟪v,x⟫) := by
  unfold w
  erw [(((hasFDerivAt_id x).norm_sq.const_mul (-(L/2))).exp).fderiv]
  simp [real_inner_comm x v]
  ring

private lemma dirInt (hL : 0 < L) (h : ContDiff ℝ ∞ b) (c : HasCompactSupport b)
    (t : ℝ) (v : Space d) :
    Integrable (fun x => (w L x * ⟪v,x⟫) • b (t • x)) := by
  obtain ⟨M,hM⟩ := c.exists_bound_of_continuous h.continuous
  refine ((wi1 (d := d) hL).mul_const (‖v‖ * M)).mono' (Continuous.aestronglyMeasurable ?_)
    (Filter.Eventually.of_forall fun x => ?_)
  · have := h.continuous
    have := wc (d := d) L
    fun_prop
  rw [norm_smul, norm_mul, Real.norm_of_nonneg (wp _ _).le]
  calc
    _ ≤ w L x * (‖v‖ * ‖x‖) * M := by
      gcongr
      · exact mul_nonneg (wp _ _).le (by positivity)
      · exact (wp _ _).le
      · exact norm_inner_le_norm _ _
      · exact hM _
    _ = _ := by ring

private lemma stein (hL : 0 < L) (h : ContDiff ℝ ∞ b) (c : HasCompactSupport b)
    (t : ℝ) (v : Space d) :
    (∫ x, (w L x * ⟪v,x⟫) • b (t • x)) = (t/L) • avg L (D v b) t := by
  let g := fun x : Space d => b (t • x)
  have dg (x : Space d) := ((h.differentiable (by simp)) (t • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul t)
  have eq (x : Space d) : fderiv ℝ g x v = t • D v b (t • x) := by
    erw [(dg x).fderiv]
    simp [D]
  have eq1 (x : Space d) : fderiv ℝ (w L) x v • g x =
      -L • ((w L x * ⟪v,x⟫) • b (t • x)) := by rw [wd, mul_smul]
  have eq2 (x : Space d) : w L x • fderiv ℝ g x v = t • (w L x • D v b (t • x)) := by
    rw [eq, smul_comm]
  have H := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := w L) (g := g) (v := v)
    (by simp_rw [eq1]; exact (dirInt hL h c t v).smul (-L))
    (by simp_rw [eq2]; exact (ai hL (sd h v) (cd c v) t).smul t)
    (ai hL h c t)
    (fun x _ => (((hasFDerivAt_id x).norm_sq.const_mul (-(L/2))).exp).differentiableAt)
    (fun x _ => (dg x).differentiableAt)
  simp_rw [eq1, eq2, integral_smul, neg_smul, neg_neg] at H
  unfold avg
  rw [div_eq_inv_mul, mul_smul, H, inv_smul_smul₀ hL.ne']

private lemma avgDeriv (hL : 0 < L) (h : ContDiff ℝ ∞ b) (c : HasCompactSupport b)
    (t : ℝ) : HasDerivAt (avg L b) ((t/L) • avg L (Δ b) t) t := by
  obtain ⟨M,hM⟩ := (c.fderiv ℝ).exists_bound_of_continuous (fd h).continuous
  let F := fun s : ℝ => fun x : Space d => w L x • fderiv ℝ b (s • x) x
  have H : HasDerivAt (avg L b) (∫ x, F t x) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x => w L x • b (s • x)) (F' := F) (s := Set.univ)
      (Filter.univ_mem) (Filter.Eventually.of_forall fun s => (ai hL h c s).1)
      (ai hL h c t) (Continuous.aestronglyMeasurable ?_)
      (Filter.Eventually.of_forall fun x s _ => ?_) ((wi1 hL).mul_const M)
      (Filter.Eventually.of_forall fun x s _ => ?_)).2
    · unfold F
      have := (fd h).continuous
      have := wc (d := d) L
      fun_prop
    · unfold F
      rw [norm_smul, Real.norm_of_nonneg (wp _ _).le, mul_assoc, mul_comm ‖x‖]
      exact mul_le_mul_of_nonneg_left (((fderiv ℝ b _).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))) (wp _ _).le
    · have hx := (hasDerivAt_id' s).smul_const x
      simp only [one_smul] at hx
      exact (((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hx)).const_smul (w L x)
  have fe (x : Space d) : F t x = ∑ i, (w L x * ⟪e d i,x⟫) • D (e d i) b (t • x) := by
    unfold F D
    have aux (A : Space d →L[ℝ] ℂ) : A x = ∑ i, ⟪e d i,x⟫ • A (e d i) := by
      simpa only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply] using
        (congrArg A ((e d).sum_repr x)).symm
    rw [aux (fderiv ℝ b (t • x)), Finset.smul_sum]
    simp only [mul_smul]
  convert H using 1
  simp_rw [fe]
  rw [integral_finsetSum _ fun i _ => dirInt hL (sd h _) (cd c _) t _]
  simp_rw [stein hL (sd h _) (cd c _)]
  rw [lap h]
  unfold avg
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum _ fun i _ => ai hL (sd (sd h _) _) (cd (cd c _) _) t, Finset.smul_sum]

private def term (L : ℝ) (b : Space d → ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (2*j) * (Laplacian.laplacian^[j] b) 0 /
    (2 ^ j * (j.factorial : ℂ) * (L : ℂ) ^ j)
private def poly (L : ℝ) (b : Space d → ℂ) (N : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range N, term L b j t
private lemma td (hL : 0 < L) (b : Space d → ℂ) (j : ℕ) (t : ℝ) :
    HasDerivAt (term L b (j+1)) ((t/L) • term L (Δ b) j t) t := by
  unfold term
  convert (((hasDerivAt_id' t).ofReal_comp.pow (2*(j+1))).mul_const
    ((Laplacian.laplacian^[j+1] b) 0)).div_const
    (2 ^ (j+1) * ((j+1).factorial : ℂ) * (L : ℂ) ^ (j+1)) using 1
  rw [Function.iterate_succ_apply, Nat.factorial_succ, Complex.real_smul,
    show 2*(j+1)-1 = 2*j+1 by omega]
  push_cast
  have hl : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [pow_succ, pow_succ, pow_succ]
  field_simp

private lemma pd (hL : 0 < L) (b : Space d → ℂ) (N : ℕ) (t : ℝ) :
    HasDerivAt (poly L b (N+1)) ((t/L) • poly L (Δ b) N t) t := by
  have H := (HasDerivAt.fun_sum (u := Finset.range N) fun j _ => td hL b j t).add_const (b 0)
  unfold poly
  simp_rw [Finset.sum_range_succ', Finset.smul_sum]
  simpa only [show term L b 0 = fun _ => b 0 by ext; simp [term]] using H
private def err (L : ℝ) (b : Space d → ℂ) (N : ℕ) (t : ℝ) :=
  avg L b t - mass d L • poly L b N t
private lemma ed (hL : 0 < L) (h : ContDiff ℝ ∞ b) (c : HasCompactSupport b)
    (N : ℕ) (t : ℝ) : HasDerivAt (err L b (N+1)) ((t/L) • err L (Δ b) N t) t := by
  unfold err
  rw [smul_sub, smul_comm (t/L) (mass d L)]
  exact (avgDeriv hL h c t).sub ((pd hL b N t).const_smul (mass d L))
private lemma ez (hL : 0 < L) (b : Space d → ℂ) (N : ℕ) :
    err L b (N+1) 0 = 0 := by
  have hz (j : ℕ) : term L b (j+1) 0 = 0 := by simp [term]
  simp only [zero_smul, Finset.sum_const_zero, zero_add, sub_self, err, avg, poly, Finset.sum_range_succ', hz, integral_smul_const, wm hL,
    show term L b 0 0 = b 0 by simp [term]]

private lemma mp (d : ℕ) (hL : 0 < L) : 0 < mass d L := by unfold mass; positivity

private lemma bound (hL : 0 < L) (N : ℕ) (h : ContDiff ℝ ∞ b) (c : HasCompactSupport b)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ x, ‖iteratedFDeriv ℝ (2*N) b x‖ ≤ M)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖err L b N t‖ ≤ mass d L * ((d : ℝ)^N * M / L^N) := by
  induction N generalizing b M t with
  | zero =>
    simp only [Nat.mul_zero, norm_iteratedFDeriv_zero] at hb
    simp only [err, poly, Finset.range_zero, Finset.sum_empty, smul_zero, sub_zero,
      pow_zero, one_mul, div_one, avg]
    rw [← wm hL, ← integral_mul_const]
    apply norm_integral_le_of_norm_le ((wi hL).mul_const M)
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_smul, Real.norm_of_nonneg (wp _ _).le]
    exact mul_le_mul_of_nonneg_left (hb _) (wp _ _).le
  | succ n ih =>
    have hb' (x : Space d) : ‖iteratedFDeriv ℝ (2*n) (Δ b) x‖ ≤ (d : ℝ)*M := by
      refine (bl h _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simpa only [Nat.mul_succ] using hb x
    let C := mass d L * ((d : ℝ)^(n+1) * M / L^(n+1))
    have hc : 0 ≤ C := by unfold C; have := mp d hL; positivity
    have H (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) t) :
        ‖(s/L) • err L (Δ b) n s‖ ≤ C := by
      have hs1 : s ≤ 1 := hs.2.le.trans ht.2
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 hL.le)]
      calc
        _ ≤ (1/L) * (mass d L * ((d : ℝ)^n * (d*M) / L^n)) :=
          mul_le_mul (div_le_div_of_nonneg_right hs1 hL.le)
            (ih (sl h) (cl c) (by positivity) hb' s ⟨hs.1, hs1⟩) (norm_nonneg _) (by positivity)
        _ = C := by unfold C; rw [pow_succ, pow_succ]; ring
    have HH := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s _ => (ed hL h c n s).hasDerivWithinAt) H t (Set.right_mem_Icc.mpr ht.1)
    rw [ez hL, sub_zero, sub_zero] at HH
    exact HH.trans (mul_le_of_le_one_right hc ht.2)

private lemma estimate (N : ℕ) (h : ContDiff ℝ ∞ b) (c : HasCompactSupport b)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ x, ‖iteratedFDeriv ℝ (2*N) b x‖ ≤ M) :
    gaussianEstimate N ((d : ℝ)^N * M) b := by
  intro L hL
  refine ⟨(mass d L)⁻¹ • err L b N 1, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mp d hL).le),
      inv_mul_le_iff₀ (mp d hL)]
    exact bound hL N h c hm hb 1 ⟨zero_le_one, le_rfl⟩
  · have H : avg L b 1 = mass d L • (poly L b N 1 + (mass d L)⁻¹ • err L b N 1) := by
      rw [smul_add, smul_inv_smul₀ (mp d hL).ne', err, add_sub_cancel]
    simpa only [avg, one_smul, poly, term, Complex.ofReal_one, one_pow, one_mul, mass, w] using H

/-- Gaussian Laplace expansion, with a uniform remainder for bounded families. -/
theorem gaussianTaylor : GaussianTaylorSpec := by
  intro d N _
  constructor
  · intro b h c
    obtain ⟨M,hM⟩ := (c.iteratedFDeriv (𝕜 := ℝ) (2*N)).exists_bound_of_continuous
      (h.continuous_iteratedFDeriv (by exact_mod_cast (show ((2*N : ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)))
    exact ⟨_, estimate N h c ((norm_nonneg _).trans (hM 0)) hM⟩
  · intro M hm
    exact ⟨(d : ℝ)^N * M, fun b h c hb => estimate N h c hm (hb _ le_rfl)⟩

end
end JointExpansions.AN15
