import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PhaseMass
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SemiPairing
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
namespace JointExpansions.AN19.PhaseMass
variable {d : ℕ}
open Complex
-- Rescale by ρ so p = (1/ρ, ξ/ρ) ranges in a compact set and k = h/ρ.
private abbrev Param (d : ℕ) := ℝ × E d
private def G (φ : E d → ℝ) (p : Param d) (x : E d) :=
  p.1 • gradient φ x - p.2
private def osc (φ : E d → ℝ) (p : Param d) (k : ℝ) (x : E d) :=
  exp (I / k * ((p.1 * φ x - inner ℝ p.2 x : ℝ) : ℂ))

private lemma gradSmooth {φ : E d → ℝ} {x : E d} (hx : ContDiffAt ℝ ∞ φ x) :
    ContDiffAt ℝ ∞ (gradient φ) x :=
  (InnerProductSpace.toDual ℝ (E d)).symm.contDiff.contDiffAt.comp x
    (hx.fderiv_right (by simp))

private lemma oscDeriv {φ : E d → ℝ} {x : E d} (hx : ContDiffAt ℝ ∞ φ x)
    (p : Param d) (k : ℝ) (v : E d) :
    DifferentiableAt ℝ (osc φ p k) x ∧
    fderiv ℝ (osc φ p k) x v =
      osc φ p k x * (I / k * (inner ℝ (G φ p x) v : ℂ)) := by
  have H := ((hx.differentiableAt (by simp)).hasFDerivAt.const_mul p.1).sub
    (innerSL ℝ p.2).hasFDerivAt
  have D := ((ofRealCLM.hasFDerivAt.comp x H).const_mul (I / k)).cexp
  refine ⟨D.differentiableAt, ?_⟩
  rw [show fderiv ℝ (osc φ p k) x = _ from D.fderiv]
  simp [G, osc, real_inner_smul_left, inner_sub_left, inner_gradient_left]

private lemma supportedCont {b g : E d → ℂ} {S : Set (E d)}
    (hb : Continuous b) (hz : ∀ x ∉ S, b x = 0) (hs : IsClosed S)
    (hg : ∀ x ∈ S, ContinuousAt g x) : Continuous (fun x => b x * g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ S
  · exact hb.continuousAt.mul (hg x hx)
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hs.isOpen_compl.mem_nhds hx] with y hy
    simp [hz y hy]

private lemma intProd {b g : E d → ℂ} {S : Set (E d)}
    (hb : Continuous b) (ht : tsupport b ⊆ S) (hs : IsCompact S)
    (hg : ∀ x ∈ S, ContinuousAt g x) : Integrable (fun x => b x * g x) := by
  have hc : HasCompactSupport b := HasCompactSupport.of_support_subset_isCompact hs
    (subset_tsupport b |>.trans ht)
  exact (supportedCont hb (fun x hx => image_eq_zero_of_notMem_tsupport
    (fun h => hx (ht h))) hs.isClosed hg).integrable_of_hasCompactSupport
      (hc.mul_right (f' := g))

private abbrev Family (d : ℕ) := Param d × E d → ℂ
private def coeff (φ : E d → ℝ) (b : Family d) (v : E d) (z : Param d × E d) :=
  b z * ((inner ℝ v (G φ z.1 z.2) / ‖G φ z.1 z.2‖ ^ 2 : ℝ) : ℂ)
private def dx (b : Family d) (v : E d) (z : Param d × E d) :=
  fderiv ℝ b z (0,v)
-- Smoothness is joint in p and x at good parameters. Vanishing outside S
-- holds for every parameter, so differentiation there needs no phase regularity.
private def nice (S : Set (E d)) (K : Set (Param d)) (b : Family d) : Prop :=
  (∀ p ∈ K, ∀ x, ContDiffAt ℝ ∞ b (p,x)) ∧ ∀ p x, x ∉ S → b (p,x) = 0

variable {φ : E d → ℝ} {S : Set (E d)} {K : Set (Param d)} {b : Family d}
private lemma nice.coeff' (hb : nice S K b) (hs : IsClosed S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ φ x)
    (hn : ∀ p ∈ K, ∀ x ∈ S, G φ p x ≠ 0) (v : E d) :
    nice S K (coeff φ b v) := by
  refine ⟨?_, fun p x hx => by simp [coeff, hb.2 p x hx]⟩
  intro p hp x
  by_cases hx : x ∈ S
  · have A : ContDiffAt ℝ ∞ (@Prod.fst (Param d) (E d)) (p,x) := contDiffAt_fst
    have B := (gradSmooth (hf x hx)).comp (p,x) (f := Prod.snd) contDiffAt_snd
    have H := (A.fst.smul B).sub A.snd
    have D := ((contDiffAt_const (c := v)).inner ℝ H).div (H.norm_sq ℝ)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn p hp x hx)))
    exact (hb.1 p hp x).mul (ofRealCLM.contDiff.contDiffAt.comp (p,x) D)
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt (x := (p,x)) (hs.isOpen_compl.mem_nhds hx)]
      with z hz
    simp [coeff, hb.2 z.1 z.2 hz]

private lemma nice.dx' (hb : nice S K b) (hs : IsClosed S) (v : E d) :
    nice S K (dx b v) := by
  refine ⟨fun p hp x => ((hb.1 p hp x).fderiv_right (by simp)).clm_apply contDiffAt_const, ?_⟩
  intro p x hx
  have he : b =ᶠ[𝓝 (p,x)] fun _ => 0 := by
    filter_upwards [continuous_snd.continuousAt (x := (p,x)) (hs.isOpen_compl.mem_nhds hx)]
      with z hz using hb.2 z.1 z.2 hz
  simp [dx, he.fderiv_eq]

private lemma slice (hb : nice S K b) (hs : IsClosed S) {p : Param d} (hp : p ∈ K) :
    ContDiff ℝ ∞ (fun x => b (p,x)) ∧ tsupport (fun x => b (p,x)) ⊆ S := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x =>
    (hb.1 p hp x).comp x (contDiffAt_const.prodMk contDiffAt_id), closure_minimal ?_ hs⟩
  exact fun x hx => by_contra fun h => hx (hb.2 p x h)

private lemma ibp (hb : nice S K b) (hs : IsCompact S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ φ x)
    {p : Param d} (hp : p ∈ K) (k : ℝ) (v : E d) :
    Integrable (fun x => dx b v (p,x) * osc φ p k x) ∧
    Integrable (fun x => b (p,x) * fderiv ℝ (osc φ p k) x v) ∧
    (∫ x, b (p,x) * fderiv ℝ (osc φ p k) x v) =
      -(∫ x, dx b v (p,x) * osc φ p k x) := by
  obtain ⟨hc,ht⟩ := slice hb hs.isClosed hp
  have ho := fun x hx => (oscDeriv (hf x hx) p k v).1
  have D : (fun x => dx b v (p,x)) = fun x => fderiv ℝ (fun y => b (p,y)) x v := by
    funext x
    have A := ((hb.1 p hp x).differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_const (𝕜 := ℝ) p x).prodMk (hasFDerivAt_id _))
    change _ = fderiv ℝ (b ∘ fun y => (p,y)) x v
    rw [A.fderiv]
    simp [dx]
  have hd := slice (hb.dx' hs.isClosed v) hs.isClosed hp
  have h1 := intProd hd.1.continuous hd.2 hs (fun x hx => (ho x hx).continuousAt)
  have h2 : Integrable (fun x => b (p,x) * fderiv ℝ (osc φ p k) x v) := by
    have hc' : ∀ x ∈ S, ContinuousAt (fun y => osc φ p k y *
        (I / k * (inner ℝ (G φ p y) v : ℂ))) x := by
      intro x hx
      have H : ContinuousAt (G φ p) x :=
        ((gradSmooth (hf x hx)).continuousAt.const_smul p.1).sub continuousAt_const
      exact (ho x hx).continuousAt.mul (continuousAt_const.mul
        ((H.inner continuousAt_const).ofReal))
    refine (intProd hc.continuous ht hs hc').congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S
    · simp [(oscDeriv (hf x hx) p k v).2]
    · simp [hb.2 p x hx]
  refine ⟨h1,h2,?_⟩
  simp only [show ∀ x, dx b v (p,x) = _ from congrFun D] at h1 ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2
    (intProd hc.continuous ht hs (fun x hx => (ho x hx).continuousAt))
    (fun x _ => hc.differentiable (by simp) x) (fun x hx => ho x (ht hx))

-- Transfer one derivative in each basis direction and sum the resulting integrals.
private lemma step (hb : nice S K b) (hs : IsCompact S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ φ x)
    (hn : ∀ p ∈ K, ∀ x ∈ S, G φ p x ≠ 0) :
    ∃ b' : Family d, nice S K b' ∧ ∀ p ∈ K, ∀ k : ℝ, 0 < k →
      (∫ x, b (p,x) * osc φ p k x) =
        k * I * (∫ x, b' (p,x) * osc φ p k x) := by
  let e := stdOrthonormalBasis ℝ (E d)
  let w := fun j => coeff φ b (e j)
  have hw := fun j => hb.coeff' hs.isClosed hf hn (e j)
  have hd := fun j => (hw j).dx' hs.isClosed (e j)
  refine ⟨fun z => ∑ j, dx (w j) (e j) z,
    ⟨fun p hp x => ContDiffAt.sum fun j _ => (hd j).1 p hp x,
     fun p x hx => Finset.sum_eq_zero fun j _ => (hd j).2 p x hx⟩, ?_⟩
  intro p hp k hk
  have H := fun j => ibp (hw j) hs hf hp k (e j)
  have eq : (fun x => b (p,x) * osc φ p k x) = fun x =>
      -(k * I) * ∑ j, w j (p,x) * fderiv ℝ (osc φ p k) x (e j) := by
    funext x
    by_cases hx : x ∈ S
    · have hne : (‖G φ p x‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn p hp x hx))
      have hke := ofReal_ne_zero.mpr hk.ne'
      have aux : (∑ j, w j (p,x) * fderiv ℝ (osc φ p k) x (e j)) =
          b (p,x) * osc φ p k x * (I / k) / (‖G φ p x‖ : ℂ)^2 *
          ((∑ j, inner ℝ (G φ p x) (e j) * inner ℝ (e j) (G φ p x) : ℝ) : ℂ) := by
        rw [ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(oscDeriv (hf x hx) p k (e j)).2]
        simp only [w, coeff, ofReal_div, ofReal_pow, ofReal_mul]
        ring
      rw [aux, e.sum_inner_mul_inner, real_inner_self_eq_norm_sq, ofReal_pow]
      field_simp
      ring_nf
      simp
    · simp [w, coeff, hb.2 p x hx]
  rw [eq, integral_const_mul, integral_finsetSum _ (fun j _ => (H j).2.1)]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => (H j).1)]
  simp_rw [fun j => (H j).2.2, Finset.sum_neg_distrib, neg_mul_neg]

private lemma uniformBound (hs : IsCompact S) (hK : IsCompact K)
    (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ φ x)
    (hn : ∀ p ∈ K, ∀ x ∈ S, G φ p x ≠ 0) (N : ℕ) (hb : nice S K b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ k : ℝ, 0 < k →
      ‖∫ x, b (p,x) * osc φ p k x‖ ≤ C * k ^ N := by
  induction N generalizing b with
  | zero =>
    obtain ⟨C,hC⟩ := (hK.prod hs).exists_bound_of_continuousOn
      (f := b) (fun z hz => (hb.1 z.1 hz.1 z.2).continuousAt.continuousWithinAt)
    refine ⟨|C| * volume.real S, by positivity, fun p hp k hk => ?_⟩
    rw [pow_zero, mul_one, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := S) (fun x hx => by simp [hb.2 p x hx])]
    apply norm_setIntegral_le_of_norm_le_const (hs.measure_lt_top)
    intro x hx
    rw [norm_mul, show ‖osc φ p k x‖ = 1 by simp [osc, norm_exp, div_re], mul_one]
    exact (hC (p,x) ⟨hp,hx⟩).trans (le_abs_self _)
  | succ N ih =>
    obtain ⟨b',hb',he⟩ := step hb hs hf hn
    obtain ⟨C,hC,H⟩ := ih hb'
    refine ⟨C,hC,fun p hp k hk => ?_⟩
    rw [he p hp k hk, norm_mul, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_eq_abs, abs_of_pos hk, pow_succ, ← mul_assoc, mul_comm k]
    exact mul_le_mul_of_nonneg_right (H p hp k hk) hk.le

private lemma rhoBounds (ξ : E d) : 1 ≤ rho ξ ∧ ‖ξ‖ ≤ rho ξ := by
  unfold rho
  constructor <;> apply (Real.le_sqrt (by positivity) (by positivity)).mpr <;> nlinarith [norm_nonneg ξ, sq_nonneg ‖ξ‖]

private lemma pointwise {a : E d → ℂ} (ha : ContDiff ℝ ∞ a) (hs : HasCompactSupport a)
    (hf : ∀ x ∈ tsupport a, ContDiffAt ℝ ∞ φ x)
    (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : SemiParam, ∀ ξ : E d, separated a φ c ξ →
      ‖semiFourier h (wave a φ h) ξ‖ ≤ C * h.val ^ ((N : ℝ) - d / 2) / rho ξ ^ N := by
  let K : Set (Param d) := Metric.closedBall 0 1 ∩
    ⋂ x ∈ tsupport a, {p | c ≤ ‖G φ p x‖}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    exact isClosed_biInter fun x _ => isClosed_le continuous_const
      (((continuous_fst.smul continuous_const).sub continuous_snd).norm)
  have hn : ∀ p ∈ K, ∀ x ∈ tsupport a, G φ p x ≠ 0 := by
    intro p hp x hx
    exact norm_pos_iff.mp (hc.trans_le (Set.mem_iInter₂.mp hp.2 x hx))
  have hb : nice (tsupport a) K (fun z => a z.2) :=
    ⟨fun p _ x => (ha.comp contDiff_snd).contDiffAt,
      fun _ _ hx => image_eq_zero_of_notMem_tsupport hx⟩
  obtain ⟨C,hC,H⟩ := uniformBound hs hK hf hn N hb
  refine ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2) * C, by positivity, ?_⟩
  intro h ξ hξ
  have hh := h.property.1
  have hr := lt_of_lt_of_le zero_lt_one (rhoBounds ξ).1
  let p : Param d := ((rho ξ)⁻¹, (rho ξ)⁻¹ • ξ)
  have hp : p ∈ K := by
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      simp only [p, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), norm_smul]
      exact max_le (inv_le_one_of_one_le₀ (rhoBounds ξ).1)
        ((inv_mul_le_iff₀ hr).mpr (by simpa using (rhoBounds ξ).2))
    · apply Set.mem_iInter₂.mpr
      intro x hx
      change c ≤ ‖(rho ξ)⁻¹ • gradient φ x - (rho ξ)⁻¹ • ξ‖
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
        le_inv_mul_iff₀ hr, mul_comm]
      exact hξ x hx
  have he : fourier (wave a φ h) (h.val⁻¹ • ξ) =
      ∫ x, a x * osc φ p (h.val / rho ξ) x := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [wave, osc, p, dot, real_inner_smul_right, real_inner_smul_left,
      real_inner_comm ξ x, ofReal_div, ofReal_mul, ofReal_sub, ofReal_inv]
    rw [mul_left_comm, ← exp_add]
    congr 2
    have := ofReal_ne_zero.mpr hr.ne'
    have := ofReal_ne_zero.mpr hh.ne'
    field_simp
    ring
  unfold semiFourier
  rw [he, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left (H p hp _ (div_pos hh hr)) (by positivity)).trans
  rw [Real.mul_rpow (by positivity) hh.le, Real.rpow_sub hh, Real.rpow_natCast,
    neg_div, Real.rpow_neg hh.le, div_pow]
  exact le_of_eq (by ring)

variable {a : E d → ℂ}

private lemma total (ha : ContDiff ℝ ∞ a) (hs : HasCompactSupport a)
    (hf : ∀ x ∈ tsupport a, ContDiffAt ℝ ∞ φ x) (h : SemiParam) :
    AEStronglyMeasurable (semiFourier h (wave a φ h)) volume ∧
    eLpNorm (semiFourier h (wave a φ h)) 2 volume = eLpNorm a 2 volume := by
  have hw : Continuous (wave a φ h) := by
    apply supportedCont ha.continuous (fun x hx => image_eq_zero_of_notMem_tsupport hx)
      (isClosed_tsupport a)
    intro x hx
    exact (continuousAt_const.mul (((hf x hx).continuousAt.div_const h.val).ofReal)).cexp
  have hc : HasCompactSupport (wave a φ h) := hs.mul_right
    (f' := fun x => exp (I * (φ x / h.val : ℝ)))
  have hm : MemLp (wave a φ h) 2 volume := hw.memLp_of_hasCompactSupport hc
  obtain ⟨U,hU⟩ := SemiPairing.unitary d h
  have he := (hU _ hm (hw.integrable_of_hasCompactSupport hc)).1
  refine ⟨(Lp.aestronglyMeasurable _).congr he, ?_⟩
  rw [← eLpNorm_congr_ae he, ← Lp.enorm_def, U.enorm_map, Lp.enorm_toLp]
  apply eLpNorm_congr_norm_ae hw.aestronglyMeasurable ha.continuous.aestronglyMeasurable
  filter_upwards with x
  simp [wave, norm_exp]

private lemma tail (ha : ContDiff ℝ ∞ a) (hs : HasCompactSupport a)
    (hf : ∀ x ∈ tsupport a, ContDiffAt ℝ ∞ φ x)
    (ψ : E d → ℂ) (hm : Measurable ψ) (hb : ∃ B : ℝ, ∀ ξ, ‖ψ ξ‖ ≤ B)
    (hsep : ∃ c : ℝ, 0 < c ∧ ∀ ξ, ψ ξ ≠ 0 → separated a φ c ξ) (L : ℕ) :
    ∃ C : ℝ, ∀ h : SemiParam,
      eLpNorm (fun ξ => ψ ξ * semiFourier h (wave a φ h) ξ) 2 volume ≤
        ENNReal.ofReal (C * h.val ^ L) := by
  obtain ⟨B,hB⟩ := hb
  have hB0 := (norm_nonneg _).trans (hB 0)
  obtain ⟨c,hc,hsep⟩ := hsep
  let N := L + d + 1
  obtain ⟨C,hC,H⟩ := pointwise ha hs hf c hc N
  let g := fun ξ : E d => (rho ξ ^ N)⁻¹
  have hg : MemLp g 2 volume := by
    have hgc : Continuous g := by
      apply Continuous.inv₀
      · unfold rho
        fun_prop
      · exact fun ξ => pow_ne_zero N (lt_of_lt_of_le zero_lt_one (rhoBounds ξ).1).ne'
    apply (memLp_two_iff_integrable_sq_norm hgc.aestronglyMeasurable).mpr
    have hi : (Module.finrank ℝ (E d) : ℝ) < 2 * (N : ℝ) := by
      simp [E,N]
      <;> linarith
    refine (integrable_rpow_neg_one_add_norm_sq hi).congr (Eventually.of_forall fun ξ => ?_)
    have hr := lt_of_lt_of_le zero_lt_one (rhoBounds ξ).1
    dsimp only
    rw [show -(2 * (N : ℝ)) / 2 = -(N : ℝ) by ring, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    simp only [g, Real.norm_eq_abs, sq_abs, inv_pow]
    rw [← pow_mul, mul_comm N, pow_mul, rho, Real.sq_sqrt (by positivity)]
  refine ⟨B * C * (eLpNorm g 2 volume).toReal, fun h => ?_⟩
  have hh := h.property.1
  have bound : ∀ᵐ ξ ∂volume, ‖ψ ξ * semiFourier h (wave a φ h) ξ‖ ≤
      B * C * h.val ^ L * ‖g ξ‖ := by
    filter_upwards with ξ
    have hr := lt_of_lt_of_le zero_lt_one (rhoBounds ξ).1
    by_cases hz : ψ ξ = 0
    · rw [hz,zero_mul,norm_zero]
      positivity
    rw [norm_mul]
    have hp : h.val ^ ((N : ℝ) - d / 2) ≤ h.val ^ L := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_ge hh h.property.2
      simp [N]
      <;> linarith
    apply (mul_le_mul (hB ξ) (H h ξ (hsep ξ hz)) (norm_nonneg _) hB0).trans
    rw [show ‖g ξ‖ = (rho ξ ^ N)⁻¹ by simp [g, abs_of_pos hr]]
    calc
      _ ≤ B * (C * h.val ^ L / rho ξ ^ N) := by gcongr
      _ = _ := by ring
  apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hm.aestronglyMeasurable.mul (total ha hs hf h).1) bound 2).trans
  rw [show B * C * (eLpNorm g 2 volume).toReal * h.val ^ L =
    B * C * h.val ^ L * (eLpNorm g 2 volume).toReal by ring,
    ENNReal.ofReal_mul (show 0 ≤ B * C * h.val ^ L by positivity), ENNReal.ofReal_toReal hg.ne]

private lemma away (hs : HasCompactSupport a)
    (hf : ∀ x ∈ tsupport a, ContDiffAt ℝ ∞ φ x)
    (ψ : E d → ℂ) (he : ∀ x ∈ tsupport a, ∀ᶠ ξ in 𝓝 (gradient φ x), ψ ξ = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ, 1 - ψ ξ ≠ 0 → separated a φ c ξ := by
  have hi : IsCompact (gradient φ '' tsupport a) :=
    hs.isCompact.image_of_continuousOn fun x hx =>
      (gradSmooth (hf x hx)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hi.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨r,hr,hsub⟩ := hi.exists_thickening_subset_open
    (isOpen_interior (s := {ξ | ψ ξ = 1})) (by
      rintro _ ⟨x,hx,rfl⟩
      exact mem_interior_iff_mem_nhds.mpr (he x hx))
  refine ⟨r / (r + 1 + |M|), by positivity, ?_⟩
  intro ξ hξ x hx
  have hd : r ≤ ‖gradient φ x - ξ‖ := by
    by_contra! h
    have h' : ξ ∈ {z | ψ z = 1} := interior_subset (hsub (Metric.mem_thickening_iff.mpr
      ⟨_,⟨x,hx,rfl⟩, by rw [dist_comm, dist_eq_norm]; exact h⟩))
    exact hξ (by rw [h', sub_self])
  have hm : ‖gradient φ x‖ ≤ |M| := (hM _ ⟨x,hx,rfl⟩).trans (le_abs_self M)
  have hu : rho ξ ≤ 1 + ‖ξ‖ := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith [norm_nonneg ξ]
  have ht := norm_sub_norm_le ξ (gradient φ x)
  rw [norm_sub_rev] at ht
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left
    (show rho ξ ≤ 1 + |M| + ‖gradient φ x - ξ‖ by linarith) hr.le,
    mul_le_mul_of_nonneg_right hd (abs_nonneg M)]

theorem localization : Expected.localization := by
  intro d a φ ha hs hf
  refine ⟨pointwise ha hs hf, tail ha hs hf, ?_⟩
  intro hn ψ hm hb he
  obtain ⟨B,hB⟩ := hb
  have hb' : ∃ D : ℝ, ∀ ξ, ‖1 - ψ ξ‖ ≤ D := by
    refine ⟨1+B, fun ξ => (norm_sub_le _ _).trans ?_⟩
    simpa using hB ξ
  obtain ⟨C,hC⟩ := tail ha hs hf (fun ξ => 1 - ψ ξ) (measurable_const.sub hm)
    hb' (away hs hf ψ he) 1
  have ham : MemLp a 2 volume := ha.continuous.memLp_of_hasCompactSupport hs
  have hne : eLpNorm a 2 volume ≠ 0 := by
    intro H
    exact hn (Measure.eq_of_ae_eq ((eLpNorm_eq_zero_iff (by norm_num)).mp H)
      ha.continuous continuous_zero)
  let m := (eLpNorm a 2 volume).toReal / 3
  have hm0 : 0 < m := div_pos (ENNReal.toReal_pos hne ham.ne) (by norm_num)
  refine ⟨m, m / (|C| + 1), hm0, by positivity, ?_⟩
  intro h hh
  have hsmall : C * h.val ^ 1 ≤ m := by
    rw [pow_one, mul_comm]
    exact (mul_le_mul_of_nonneg_left (show C ≤ |C| + 1 by linarith [le_abs_self C])
      h.property.1.le).trans ((lt_div_iff₀ (by positivity)).mp hh).le
  let F := semiFourier h (wave a φ h)
  let u := fun ξ => ψ ξ * F ξ
  let v := fun ξ => (1 - ψ ξ) * F ξ
  have huv : u + v = F := by
    ext ξ : 1
    simp only [u,v,Pi.add_apply]
    ring
  have hv : eLpNorm v 2 volume ≤ ENNReal.ofReal m :=
    (hC h).trans (ENNReal.ofReal_le_ofReal hsmall)
  by_contra! hlt
  have hu : eLpNorm u 2 volume ≤ ENNReal.ofReal m := hlt.le
  have bad : eLpNorm a 2 volume ≤ ENNReal.ofReal m + ENNReal.ofReal m := by
    rw [← (total ha hs hf h).2]
    change eLpNorm F 2 volume ≤ _
    rw [← huv]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hu hv)
  rw [← ENNReal.ofReal_add hm0.le hm0.le] at bad
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top bad
  rw [ENNReal.toReal_ofReal (by positivity)] at H
  unfold m at *
  linarith
end JointExpansions.AN19.PhaseMass
