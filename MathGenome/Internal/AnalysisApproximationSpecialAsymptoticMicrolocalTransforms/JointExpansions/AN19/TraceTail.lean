import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TraceTail
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PoissonScale
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TorusEmbedding
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open MeasureTheory Complex Set
open scoped ContDiff Topology
namespace JointExpansions.AN19.TraceTail
open Specs.AN06.Fourier.PoissonSummation (latticePoint)
open Spectral Spectral.TorusEmbedding
open SchwartzMap.PoissonSummation.Standard
variable {n : ℕ}
set_option maxHeartbeats 800000

lemma finite_ball (R : ℝ) : {j : Fin n → ℤ | ‖latticePoint j‖ ≤ R}.Finite :=
  (finite_norm_le_lattice (d := n) R).preimage equivIntVec.injective.injOn

private lemma square (L h : ℝ) (k : Fin n → ℤ) :
    ‖(2 * Real.pi * h / L) • latticePoint k‖^2 = h^2 * squareFreq L k := by
  rw [EuclideanSpace.norm_sq_eq, squareFreq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, latticePoint, Periodic.freq, div_eq_mul_inv]
  ring

theorem identity : Expected.identity := by
  intro n hn a ha hc L v t h hL hh P
  obtain ⟨b,hb,_,_,he⟩ := embedding hn L h hL hh (fun _ => v) continuous_const
    (by intro x k; rfl)
  refine ⟨⟨b,hb,he v (fun _ => rfl)⟩, ?_, ?_⟩
  · obtain ⟨R,hR⟩ := hc.isCompact.exists_bound_of_continuousOn
      (f := fun x => x) continuousOn_id
    let δ := 2 * Real.pi * h / L
    have hd : 0 < δ := by unfold δ; positivity
    refine (finite_ball (n := n) (R / δ)).subset fun k hk => ?_
    have hm : δ • latticePoint k ∈ tsupport a := subset_tsupport a <| fun e => by
      apply hk
      change a (δ • latticePoint k) * _ = 0
      rw [e,zero_mul]
    have hx := hR _ hm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, mul_comm] at hx
    exact (le_div_iff₀ hd).mpr hx
  let δ := 2 * Real.pi * h / L
  have hd : 0 < δ := by unfold δ; positivity
  let g := fun x : E n => a x * exp (-I * ↑(t * (v + ‖x‖^2) / h))
  have gs : ContDiff ℝ ∞ g := by
    apply ha.mul
    apply ContDiff.cexp
    apply contDiff_const.mul
    exact ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_const.add
      (contDiff_id.norm_sq ℝ))).div_const _)
  let f := (show HasCompactSupport g from hc.mul_right).toSchwartzMap gs
  have spatial (k : Fin n → ℤ) : f (δ • latticePoint k) = mode a L v t h k := by
    change g _ = _
    simp only [g, δ, square, mode]
  have freq (j : Fin n → ℤ) :
      fourier f ((2 * Real.pi / δ) • latticePoint j) = term a L v t h j := by
    have e : 2 * Real.pi / δ = L / h := by
      unfold δ
      field_simp
    rw [e]
    unfold fourier term euclideanVolume
    apply integral_congr_ae
    filter_upwards with x
    change exp _ * g x = _
    unfold g dot
    rw [real_inner_smul_right, mul_left_comm, ← exp_add, mul_comm (a x)]
    congr 2
    push_cast
    ring
  obtain ⟨_,hs,heq⟩ := PoissonScale.poisson_scale hn f δ hd
  have sc : (δ ^ n)⁻¹ = scale n L h := by rw [← inv_pow]; simp [δ,scale]
  simp_rw [freq] at hs heq
  simp_rw [spatial,sc] at heq
  exact ⟨hs,heq⟩

private abbrev Param (n : ℕ) := ℝ × E n

private def slope (L : ℝ) (p : Param n) (x : E n) :=
  L + 2 * p.1 * inner ℝ x p.2

private def recip (L y : ℝ) := y / (y^2 + expNegInvGlue (L/2 - y))

private lemma smoothRecip {L : ℝ} (hL : 0 < L) : ContDiff ℝ ∞ (recip L) := by
  apply contDiff_id.div ((contDiff_id.pow 2).add
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)))
  intro y
  change y^2 + expNegInvGlue (L/2-y) ≠ 0
  by_cases hy : y = 0
  · subst y
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (expNegInvGlue.pos_of_pos (by linarith))).ne'
  exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (expNegInvGlue.nonneg _)).ne'

private def coeff (L : ℝ) (p : Param n) (x : E n) : ℂ := recip L (slope L p x)

private lemma smoothCoeff {L : ℝ} (hL : 0 < L) :
    ContDiff ℝ ∞ (Function.uncurry (coeff (n := n) L)) := by
  apply ofRealCLM.contDiff.comp (f := fun z : Param n × E n => recip L (slope L z.1 z.2))
  apply (smoothRecip hL).comp (f := fun z : Param n × E n => slope L z.1 z.2)
  unfold slope
  exact contDiff_const.add ((contDiff_const.mul (contDiff_fst.comp contDiff_fst)).mul
    (contDiff_snd.inner ℝ (contDiff_snd.comp contDiff_fst)))

private lemma ibp {e b a : E n → ℂ} (u : E n) (q : ℂ)
    (he : ContDiff ℝ ∞ e) (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (hd : ∀ x, e x * a x = q * (fderiv ℝ e x u * b x)) :
    (∫ x, e x * a x) = -q * ∫ x, e x * fderiv ℝ b x u := by
  have ce := (he.fderiv_right (m := ∞) (by simp)).continuous.clm_apply
    (continuous_const (y := u))
  have cb := (hb.fderiv_right (m := ∞) (by simp)).continuous.clm_apply
    (continuous_const (y := u))
  have cc : HasCompactSupport (fun x => fderiv ℝ b x u) := by
    apply (hc.fderiv ℝ).isCompact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro x hx h
    exact hx (by simp [h])
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := e) (g := b) (v := u)
    ((ce.mul hb.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((he.continuous.mul cb).integrable_of_hasCompactSupport cc.mul_left)
    ((he.continuous.mul hb.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => he.differentiable (by simp) x) (fun x _ => hb.differentiable (by simp) x)
  simp_rw [hd]
  rw [integral_const_mul,H]
  ring

private lemma uniform {L : ℝ} (hL : 0 < L) {S : Set (E n)} (hS : IsCompact S)
    (K : ℕ) (a : Param n → E n → ℂ) (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (hs : ∀ p, tsupport (a p) ⊆ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Param n, ‖p‖ ≤ 1 →
      ∀ (e : E n → ℂ) (q : ℂ), ContDiff ℝ ∞ e → (∀ x, ‖e x‖ = 1) →
      (∀ x ∈ S, q * fderiv ℝ e x p.2 * coeff L p x = e x) →
      ‖∫ x, e x * a p x‖ ≤ C * ‖q‖^K := by
  induction K generalizing a with
  | zero =>
    obtain ⟨B,hB⟩ := ((isCompact_closedBall (0 : Param n) 1).prod hS).exists_bound_of_continuousOn
      ha.continuous.continuousOn
    refine ⟨|B * volume.real S| + 1, by positivity, fun p hp e q _ he _ => ?_⟩
    rw [pow_zero,mul_one, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
      (fun x hx => mul_eq_zero_of_right _ (show a p x = 0 from
        by_contra fun h => hx (hs p (subset_tsupport _ h))))]
    apply le_trans _ ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    apply norm_setIntegral_le_of_norm_le_const hS.measure_lt_top
    intro x hx
    rw [norm_mul, he, one_mul]
    exact hB (p,x) ⟨by simpa using hp,hx⟩
  | succ K ih =>
    let b := fun p : Param n => coeff L p * a p
    let c := fun (p : Param n) (x : E n) => fderiv ℝ (b p) x p.2
    have hb : ContDiff ℝ ∞ (Function.uncurry b) := (smoothCoeff hL).mul ha
    have sb (p) : tsupport (b p) ⊆ S := tsupport_mul_subset_right.trans (hs p)
    have hc : ContDiff ℝ ∞ (Function.uncurry c) := by
      have hd : ContDiff ℝ ∞ (fun z : Param n × E n => fderiv ℝ (b z.1) z.2) := by
        apply ContDiff.fderiv (f := fun z : Param n × E n => b z.1) (g := Prod.snd)
          (m := ∞) _ contDiff_snd (by simp)
        exact hb.comp (f := fun z : (Param n × E n) × E n => (z.1.1,z.2)) (by fun_prop)
      exact hd.clm_apply (contDiff_snd.comp contDiff_fst)
    have sc (p) : tsupport (c p) ⊆ S := by
      apply Subset.trans _ ((tsupport_fderiv_subset ℝ).trans (sb p))
      apply closure_mono
      intro x hx h
      exact hx (by simp [c,h])
    obtain ⟨C,hC,H⟩ := ih c hc sc
    refine ⟨C,hC,fun p hp e q he hn hd => ?_⟩
    have bp : ContDiff ℝ ∞ (b p) :=
      hb.comp (f := fun x => (p,x)) (contDiff_const.prodMk contDiff_id)
    have D (x) : e x * a p x = q * (fderiv ℝ e x p.2 * b p x) := by
      simp only [b, Pi.mul_apply, ← mul_assoc]
      by_cases hx : x ∈ S
      · rw [hd x hx]
      have hz : a p x = 0 := by_contra fun h => hx (hs p (subset_tsupport _ h))
      rw [hz,mul_zero,mul_zero]
    rw [ibp p.2 q he bp (hS.of_isClosed_subset (isClosed_tsupport _) (sb p)) D,
      norm_mul,norm_neg,pow_succ]
    exact (mul_le_mul_of_nonneg_left (H p hp e q he hn hd) (norm_nonneg q)).trans_eq (by ring)

private def osc (L v t h : ℝ) (y x : E n) :=
  exp (-I * ↑((t * ‖x‖^2 + L * inner ℝ y x + t*v) * h⁻¹))

private lemma osc_smooth (L v t h : ℝ) (y : E n) : ContDiff ℝ ∞ (osc L v t h y) := by
  apply ContDiff.cexp
  apply contDiff_const.mul
  exact ofRealCLM.contDiff.comp ((((contDiff_const.mul (contDiff_id.norm_sq ℝ)).add
    (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))).add contDiff_const).mul contDiff_const)

private lemma osc_deriv (L v t h : ℝ) (y x u : E n) :
    fderiv ℝ (osc L v t h y) x u =
    osc L v t h y x * (-I * ↑((t * (2 * inner ℝ x u) + L * inner ℝ y u) * h⁻¹)) := by
  have H := (((((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_mul t).add
    (((innerSL ℝ y).hasFDerivAt (x := x)).const_mul L)).add_const (t*v)).mul_const h⁻¹)
  have D := ((ofRealCLM.hasFDerivAt.comp x H).const_mul (-I)).cexp
  rw [show fderiv ℝ (osc L v t h y) x = _ from D.fderiv]
  simp [osc, smul_eq_mul, mul_comm]
  ring

private lemma cancel {L v t h r : ℝ} (hL : 0 < L) (hh : 0 < h) (hr : 0 < r)
    (u x : E n) (hu : ‖u‖ = 1) (hd : L/2 ≤ slope L (t/r,u) x) :
    (I * ↑(h/r)) * fderiv ℝ (osc L v t h (r • u)) x u * coeff L (t/r,u) x =
      osc L v t h (r • u) x := by
  have d : 0 < slope L (t/r,u) x := by linarith
  have eq : t * (2 * inner ℝ x u) + L * inner ℝ (r • u) u = r * slope L (t/r,u) x := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
    simp only [slope]
    field_simp
    ring
  rw [osc_deriv,eq,coeff,recip,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hd), add_zero]
  push_cast
  have dn : (slope L (t/r,u) x : ℂ) ≠ 0 := ofReal_ne_zero.mpr d.ne'
  have hn : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have rn : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  field_simp
  ring_nf
  simp [I_sq]

private lemma distant {a : E n → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {L : ℝ} (hL : 0 < L) (v : ℝ) {T : Set ℝ} (hT : IsCompact T) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ T, ∀ h : ℝ, 0 < h →
      ∀ j : Fin n → ℤ, R < ‖latticePoint j‖ →
        ‖term a L v t h j‖ ≤ C * (h / ‖latticePoint j‖) ^ K := by
  obtain ⟨B,hB⟩ := hc.isCompact.exists_bound_of_continuousOn (f := fun x => x) continuousOn_id
  obtain ⟨M,hM⟩ := hT.exists_bound_of_continuousOn (f := fun t => t) continuousOn_id
  refine ⟨max 1 (max M (4 * |M| * |B| / L)),le_max_left _ _,fun K => ?_⟩
  obtain ⟨C,hC,H⟩ := uniform hL hc.isCompact K (fun _ => a)
    (ha.comp contDiff_snd) (fun _ => Subset.rfl)
  refine ⟨C,hC,fun t ht h hh j hj => ?_⟩
  let r := ‖latticePoint j‖
  let u := r⁻¹ • latticePoint j
  obtain ⟨hr1,hj⟩ := max_lt_iff.mp hj
  obtain ⟨hm,hb⟩ := max_lt_iff.mp hj
  have hr : 0 < r := zero_lt_one.trans hr1
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hy : r • u = latticePoint j := smul_inv_smul₀ hr.ne' _
  have ht' : |t| ≤ M := by simpa using hM t ht
  have hp : ‖((t/r,u) : Param n)‖ ≤ 1 := by
    simp only [Prod.norm_def,hu,max_le_iff,Real.norm_eq_abs,abs_div,abs_of_pos hr]
    exact ⟨div_le_one_of_le₀ (ht'.trans hm.le) hr.le,le_rfl⟩
  let e := osc L v t h (r • u)
  have hn (x) : ‖e x‖ = 1 := by
    unfold e osc
    rw [norm_exp, neg_mul, neg_re, I_mul_re, ofReal_im, neg_zero, neg_zero, Real.exp_zero]
  have hd (x) (hx : x ∈ tsupport a) : L/2 ≤ slope L (t/r,u) x := by
    have hx' : |inner ℝ x u| ≤ |B| := (abs_real_inner_le_norm x u).trans (by
      rw [hu,mul_one]; exact (hB x hx).trans (le_abs_self _))
    have hi := mul_le_mul (ht'.trans (le_abs_self M)) hx' (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul] at hi
    have lo := (abs_le.mp hi).1
    have hi' : 4 * |M| * |B| < r * L := (div_lt_iff₀ hL).mp hb
    simp only [slope]
    field_simp
    linarith
  have A := H (t/r,u) hp e (I * ↑(h/r)) (osc_smooth _ _ _ _ _) hn
    (fun x hx => cancel hL hh hr u x hu (hd x hx))
  rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hh hr)] at A
  have eq : term a L v t h j = ∫ x, e x * a x := by
    unfold term e osc dot
    simp_rw [hy,div_eq_mul_inv,real_inner_comm (latticePoint j)]
  rw [eq]
  exact A

theorem tail : Expected.tail := by
  intro n _ a ha hc L v hL T hT _
  obtain ⟨R,hR,H⟩ := distant ha hc hL v hT
  refine ⟨R,zero_lt_one.trans_le hR,finite_ball R,?_,?_⟩
  · intro K
    obtain ⟨C,hC,hb⟩ := H K
    refine ⟨C * 2^K, by positivity, fun t ht h hh j hj => ?_⟩
    have hr := hR.trans hj.le
    have hr' := zero_lt_one.trans_le hr
    apply (hb t ht h hh j hj).trans
    rw [mul_assoc, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply pow_le_pow_left₀ (by positivity)
    field_simp
    linarith
  intro N
  let d := Module.finrank ℤ (SchwartzMap.standardLattice n)
  let K := n + N + (d + 1)
  obtain ⟨C,hC,hb⟩ := H K
  let J := {j : Fin n → ℤ // R < ‖latticePoint j‖}
  let w := fun j : J => ‖latticePoint j.val‖⁻¹ ^ K
  have hw : Summable w := by
    have hs := ZLattice.summable_norm_pow_inv (SchwartzMap.standardLattice n) K
      (show d < K by unfold K; omega)
    exact (hs.comp_injective equivIntVec.injective).subtype (fun j => R < ‖latticePoint j‖)
  let D := (L / (2 * Real.pi))^n * C * (∑' j, w j)
  refine ⟨|D| + 1,by positivity,fun t ht h hh h1 => ?_⟩
  let f := fun j : J => ‖term a L v t h j.val‖
  have le (j : J) : f j ≤ C * h^(n+N) * w j := by
    apply (hb t ht h hh j.val j.property).trans
    rw [div_eq_mul_inv, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hh.le h1 (show n + N ≤ K by unfold K; omega)) hC.le) (by positivity)
  have hs := hw.mul_left (C * h^(n+N))
  have hf : Summable f := hs.of_nonneg_of_le (fun _ => norm_nonneg _) le
  apply (mul_le_mul_of_nonneg_left (hf.tsum_le_tsum le hs)
    (show 0 ≤ scale n L h by unfold scale; positivity)).trans
  rw [tsum_mul_left]
  have eq : scale n L h * (C * h^(n+N) * ∑' j, w j) = D * h^N := by
    unfold scale D
    rw [pow_add, ← div_div, div_pow]
    field_simp
  rw [eq]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (le_add_of_nonneg_right zero_le_one)) (by positivity)

end JointExpansions.AN19.TraceTail
