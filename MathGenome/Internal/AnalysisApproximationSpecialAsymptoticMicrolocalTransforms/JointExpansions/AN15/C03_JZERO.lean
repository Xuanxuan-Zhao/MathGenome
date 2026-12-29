import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_JZERO
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_STATIONARY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BesselSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open scoped Real ContDiff ComplexConjugate
open Filter Complex MeasureTheory Set
namespace JointExpansions.AN15
open Stationary
namespace JZero
abbrev V := Space 1
def e : V ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
def L : V →L[ℝ] ℝ := e.toContinuousLinearEquiv.toContinuousLinearMap
def phase (x : V) := Real.cos (L x)
def s (x : ℝ) := Real.smoothTransition ((x - π/4) / (π/2))
/-- On [-π,0] the weights at x and x+π sum to one. The support stays inside (-π,π). -/
def w (x : ℝ) : ℂ := ↑(s (x + π) - s x)
def amp (x : V) := w (L x)

lemma s0 {x : ℝ} (h : x ≤ π/4) : s x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
lemma s1 {x : ℝ} (h : 3*π/4 ≤ x) : s x = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0 < π/2)).2 (by linarith))
lemma w0 : w 0 = 1 := by
  rw [w, s1 (by linarith [Real.pi_pos]), s0 (by linarith [Real.pi_pos])]
  simp
lemma ws : ContDiff ℝ ∞ w := by
  have hs : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact ofRealCLM.contDiff.comp ((hs.comp (contDiff_id.add contDiff_const)).sub hs)
lemma supp {x : ℝ} (h : w x ≠ 0) : x ∈ Icc (-(3*π/4)) (3*π/4) := by
  constructor
  · by_contra! hx
    exact h (by rw [w, s0 (by linarith), s0 (by linarith [Real.pi_pos])]; simp)
  · by_contra! hx
    exact h (by rw [w, s1 (by linarith [Real.pi_pos]), s1 hx.le]; simp)

lemma df (x : V) : fderiv ℝ phase x = -Real.sin (L x) • L :=
  (L.hasFDerivAt.cos).fderiv
lemma hh (u v : V) : hess phase 0 u v = -(L u * L v) := by
  unfold hess
  erw [show fderiv ℝ phase = _ from funext df,
    (L.hasFDerivAt.sin.neg.smul_const L (x := (0 : V))).fderiv]
  simp
lemma reg : RegularCenter phase := by
  refine ⟨by simp [df], fun u v => by rw [hh, hh, mul_comm],
    (ContinuousLinearEquiv.neg ℝ).trans
      (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv, ?_⟩
  ext u v
  change inner ℝ (-u) v = _
  rw [hh, inner_neg_left, ← e.inner_map_map]
  simp [L, mul_comm]

lemma sub : tsupport amp ⊆ L ⁻¹' Icc (-(3*π/4)) (3*π/4) :=
  closure_minimal (fun _ h => supp h) (isClosed_Icc.preimage L.continuous)

lemma crit : critical phase amp = {0} := by
  ext x
  constructor
  · rintro ⟨hx,hd⟩
    obtain ⟨ha,hb⟩ := sub hx
    rw [df] at hd
    have hz := DFunLike.congr_fun hd (e.symm 1)
    simp [L] at hz
    apply e.injective
    rw [map_zero]
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos] : -π < L x)
      (by linarith [Real.pi_pos])).mp hz
  · rintro (rfl : x = 0)
    exact ⟨subset_closure (show amp 0 ≠ 0 by simp [amp,w0]), by simp [df]⟩

lemma adm : Admissible phase amp := by
  refine ⟨ws.comp L.contDiff, ?_, fun x _ => Eventually.of_forall
    (fun z => L.contDiff.cos.contDiffAt), ?_⟩
  · exact (isCompact_Icc.image e.symm.continuous).of_isClosed_subset
      (isClosed_tsupport _) (fun x h => ⟨e x, sub h, e.symm_apply_apply x⟩)
  · rw [crit]
    rintro x (rfl : x = 0)
    simpa using reg

lemma mat : HessMatrix phase 0 = -1 := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [hess_inner, map_neg]
  simp [hh, ← e.inner_map_map, L, mul_comm]

lemma sig : hessianSignature (HessMatrix phase 0) = -1 := by
  rw [mat]
  have he : (-1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ => -1) := by
    ext i j
    fin_cases i; fin_cases j; simp
  unfold hessianSignature
  rw [he, Matrix.charpoly_diagonal, Fin.prod_univ_one, Polynomial.roots_X_sub_C]
  change (Multiset.countP (fun t : ℝ => 0 < t) ((-1) ::ₘ 0) : ℤ) -
    (Multiset.countP (fun t : ℝ => t < 0) ((-1) ::ₘ 0) : ℤ) = -1
  simp only [Multiset.countP_cons, Multiset.countP_zero]
  norm_num

def f (t x : ℝ) := exp (I * t * Real.cos x)
def g (t x : ℝ) := f t x * w x
lemma fc (t : ℝ) : Continuous (f t) := by unfold f; fun_prop
lemma gc (t : ℝ) : Continuous (g t) := (fc t).mul ws.continuous

lemma osc_eq (t : ℝ) : osc phase amp t = ∫ x in -π..π, g t x := by
  change (∫ x : V, g t (e x)) = _
  rw [e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hw : w x = 0 := by
    by_contra h
    obtain ⟨a,b⟩ := supp h
    exact hx ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simp [g,hw]

lemma paired (u : ℝ → ℂ) (hu : Continuous u) :
    (∫ x in -π..π, u x) = ∫ x in -π..0, u x + u (x+π) := by
  have hc : Continuous (fun x => u (x+π)) := hu.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_add (hu.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right, neg_add_cancel, zero_add,
    intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable _ _)
      (hu.intervalIntegrable _ _)]

/-- Translation by π conjugates the wave, so the second patch needs no new estimate. -/
lemma split (t : ℝ) : besselJ 0 t =
    (2 * (π : ℂ))⁻¹ * (osc phase amp t + conj (osc phase amp t)) := by
  rw [besselJ_cosine, osc_eq]
  congr 1
  have h : Continuous (fun x => g t x + g t (x+π)) :=
    (gc t).add ((gc t).comp (continuous_id.add continuous_const))
  change (∫ x in -π..π, f t x) = _
  have hc : Continuous (fun x => conj (g t x + g t (x+π))) := h.star
  rw [paired _ (fc t), paired _ (gc t), ← intervalIntegral.intervalIntegral_conj,
    ← intervalIntegral.integral_add (h.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by linarith [Real.pi_pos] : -π ≤ 0)] at hx
  have hf : f t (x+π) = conj (f t x) := by
    simp [f, Real.cos_add_pi, ← exp_conj, -ofReal_cos]
  dsimp only [g]
  rw [hf, w, w, s0 (show x ≤ π/4 by linarith [hx.2,Real.pi_pos]),
    s1 (show 3*π/4 ≤ x+π+π by linarith [hx.1,Real.pi_pos])]
  simp
  <;> ring

def lead (t : ℝ) : ℂ := ↑(Real.sqrt (2*π/t)) * exp (↑(t-π/4) * I)

lemma estimate : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    ‖osc phase amp t - lead t‖ ≤ C * t ^ ((-3 : ℝ)/2) := by
  obtain ⟨⟨S,p,he,_⟩,h⟩ := stationary phase amp adm
  have hs : S = {0} := Finset.coe_injective (by rw [he,crit]; simp)
  subst S
  obtain ⟨C,_,ha,hb⟩ := h _ p he 1 le_rfl
  refine ⟨C, fun t ht => ?_⟩
  specialize hb t ht
  let z : ↥({0} : Finset V) := ⟨0,by simp⟩
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_attach _ _) (by
    intro b _ hn
    exact (hn (Subtype.ext (Finset.mem_singleton.mp b.property))).elim)] at hb
  have hz := ha z
  change (p 0 _).pull amp 0 = amp 0 at hz
  simp only [mainTerm, z, Finset.sum_range_one, quadraticOpIterate,
    Function.iterate_zero_apply, hz, sig] at hb
  have hp : phase 0 = 1 := by simp [phase]
  have hw : amp 0 = 1 := by simp [amp,w0]
  rw [mat, hp, hw] at hb
  norm_num [Matrix.det_fin_one, ← Real.sqrt_eq_rpow] at hb
  unfold lead
  push_cast
  convert hb using 1 <;> ring_nf

lemma leading (t : ℝ) : (2 * (π : ℂ))⁻¹ * (lead t + conj (lead t)) =
    ↑(Real.sqrt (2/(π*t)) * Real.cos (t-π/4)) := by
  have hs : Real.sqrt (2*π/t) = π * Real.sqrt (2/(π*t)) := by
    rw [show 2*π/t = π^2 * (2/(π*t)) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [lead, hs, map_mul, ← exp_conj]
  simp only [ofReal_mul, conj_ofReal, map_mul, conj_I, ofReal_cos, Complex.cos]
  field_simp

end JZero
open JZero
theorem jzero : Specs.jzero := by
  refine ⟨besselJ_cosine, fun w => ?_, ?_⟩
  · simpa [besselTerm, sq] using (besselJ_uniform 0 ‖w‖).hasSum
      (show w ∈ {z : ℂ | ‖z‖ ≤ ‖w‖} from (le_refl ‖w‖))
  obtain ⟨C,hC⟩ := estimate
  refine Asymptotics.IsBigO.of_bound (‖(2 * (π : ℂ))⁻¹‖ * (C+C)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [JZero.split, ← leading, ← mul_sub, add_sub_add_comm, ← map_sub, norm_mul,
    mul_assoc, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), add_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_add_le _ _).trans (add_le_add (hC t ht) (by simpa only [Complex.norm_conj] using hC t ht))

end JointExpansions.AN15
