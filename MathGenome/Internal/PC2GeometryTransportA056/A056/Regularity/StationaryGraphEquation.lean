import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.StationaryGraphEquation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskHilbert
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace A056.StationaryGraph
variable {m : ℕ}

def scale (p : E m) := Real.sqrt (1 + ‖p‖ ^ 2)

lemma scale_sq (p : E m) : scale p ^ 2 = 1 + ‖p‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma scale_one (p : E m) : 1 ≤ scale p := by
  unfold scale
  exact Real.one_le_sqrt.mpr (by simp)

lemma scale_pos (p : E m) : 0 < scale p := lt_of_lt_of_le zero_lt_one (scale_one p)

lemma flux_derivative (p : E m) :
    DifferentiableAt ℝ flux p ∧ ∀ v : E m, fderiv ℝ flux p v =
      (scale p)⁻¹ • v + (-(⟪p,v⟫_ℝ / scale p ^ 3)) • p := by
  have hp := scale_pos p
  have hs := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_add (1 : ℝ)).sqrt
    (by dsimp; positivity)
  have hf := ((hasDerivAt_inv hp.ne').comp_hasFDerivAt p hs).smul (hasFDerivAt_id (𝕜 := ℝ) p)
  refine ⟨hf.differentiableAt, fun v => ?_⟩
  have he : fderiv ℝ flux p = _ := hf.fderiv
  rw [he]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, id_eq,
    innerSL_apply_apply, two_smul, smul_eq_mul]
  unfold scale at *
  congr 2
  field_simp
  ring

theorem ellipticity : ellipticitySpec := by
  intro m p
  obtain ⟨hd,h⟩ := flux_derivative p
  have hp := scale_pos p
  have he := scale_sq p
  refine ⟨hd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h, real_inner_self_eq_norm_sq, ← add_smul]
    change _ = (scale p ^ 3)⁻¹ • p
    congr 1
    field_simp
    linarith
  · intro v hv
    rw [h, hv, zero_div, neg_zero, zero_smul, add_zero]
    rfl
  · intro hz
    subst p
    ext1 v
    rw [h]
    simp [scale]
  · intro v w
    rw [h, h, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm v p]
    ring
  · intro L hL v
    rw [h, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hL' : scale p ≤ Real.sqrt (1 + L ^ 2) :=
      Real.sqrt_le_sqrt (by gcongr)
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right
        (inv_anti₀ (pow_pos hp 3) (pow_le_pow_left₀ hp.le hL' 3)) (sq_nonneg ‖v‖)) ?_
      have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p v) 2
      rw [sq_abs, mul_pow] at hi
      field_simp
      nlinarith [congrArg (fun t : ℝ => t * ‖v‖ ^ 2) he]
    · have hi : (scale p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (scale_one p)
      have hn : 0 ≤ ⟪p,v⟫_ℝ ^ 2 / scale p ^ 3 := by positivity
      simp only [div_eq_mul_inv] at hn ⊢
      linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg ‖v‖)]

open scoped ContDiff

lemma flux_smooth : ContDiff ℝ ∞ (flux (m := m)) := by
  have hs : ContDiff ℝ ∞ (scale (m := m)) :=
    (contDiff_const.add (contDiff_id.norm_sq (𝕜 := ℝ))).sqrt (fun x => by dsimp; positivity)
  exact (hs.inv (fun x => (scale_pos x).ne')).smul contDiff_id

def along (p q : E m) (t : ℝ) := p + t • (q - p)

def avg (p q : E m) : E m →L[ℝ] E m :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ flux (along p q t)

lemma along_cont (p q : E m) :
    Continuous (fun t => fderiv ℝ flux (along p q t)) :=
  (flux_smooth.continuous_fderiv (by simp)).comp
    (show Continuous (along p q) by unfold along; fun_prop)

lemma avg_apply (p q v : E m) :
    avg p q v = ∫ t in (0 : ℝ)..1, fderiv ℝ flux (along p q t) v :=
  ContinuousLinearMap.intervalIntegral_apply ((along_cont p q).intervalIntegrable ..) v

lemma avg_secant (p q : E m) : avg p q (q - p) = flux q - flux p := by
  rw [avg_apply]
  have hd (t : ℝ) : HasDerivAt (fun t => flux (along p q t))
      (fderiv ℝ flux (along p q t) (q - p)) t := by
    have hl : HasDerivAt (along p q) (q - p) t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (q - p)).const_add p
    exact (flux_derivative _).1.hasFDerivAt.comp_hasDerivAt t hl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (((along_cont p q).clm_apply continuous_const).intervalIntegrable ..)]
  simp [along]

lemma avg_inner (p q v w : E m) :
    ⟪w,avg p q v⟫_ℝ = ∫ t in (0 : ℝ)..1, ⟪w,fderiv ℝ flux (along p q t) v⟫_ℝ := by
  rw [avg_apply]
  exact ((innerSL ℝ w).intervalIntegral_comp_comm
    (((along_cont p q).clm_apply (continuous_const (y := v))).intervalIntegrable ..)).symm

lemma avg_lower (p q v : E m) {L : ℝ} (hp : ‖p‖ ≤ L) (hq : ‖q‖ ≤ L) :
    (Real.sqrt (1 + L ^ 2) ^ 3)⁻¹ * ‖v‖ ^ 2 ≤ ⟪v,avg p q v⟫_ℝ := by
  rw [avg_inner]
  have hc := continuous_const (y := v) |>.inner (𝕜 := ℝ)
    ((along_cont p q).clm_apply (continuous_const (y := v)))
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖along p q t‖ ≤ L := by
    have he : along p q t = (1-t) • p + t • q := by
      unfold along
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    nlinarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left hq ht.1]
  have hi := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (intervalIntegrable_const (c := (Real.sqrt (1 + L ^ 2) ^ 3)⁻¹ * ‖v‖ ^ 2))
    (hc.intervalIntegrable 0 1) (fun t ht => by
      rw [real_inner_comm]
      exact ((ellipticity (along p q t)).2.2.2.2.2 L (h t ht) v).1)
  simpa using hi

lemma avg_continuous : Continuous (fun x : E m × E m => avg x.1 x.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x : E m × E m) t => fderiv ℝ flux (along x.1 x.2 t))
  apply (flux_smooth.continuous_fderiv (by simp)).comp
    (f := fun x : (E m × E m) × ℝ => along x.1.1 x.1.2 x.2)
  unfold along
  fun_prop

lemma avg_diag (p : E m) : avg p p = fderiv ℝ flux p := by
  simp [avg, along]

open Filter Topology

lemma grad_cont {u : E m → ℝ} {x : E m} (hu : ContDiffAt ℝ 1 u x) :
    ContinuousAt (grad u) x := by
  apply (PiLp.continuous_toLp 2 _).continuousAt.comp
    (f := fun y => fun i => Disk.partialD u i y)
  exact continuousAt_pi.mpr fun i =>
    (hu.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

lemma avg_uniform {u : E m → ℝ} {K : Set (E m)} (hK : IsCompact K)
    (hu : ∀ x ∈ K, ContDiffAt ℝ 1 u x) (e : E m) :
    TendstoUniformlyOn (fun h : ℝ => fun x => avg (grad u x) (grad u (x + h • e)))
      (matrixField u) (𝓝 0) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  have hc := grad_cont (hu x hx)
  have ht : ContinuousAt (fun z : ℝ × E m => grad u (z.2 + z.1 • e)) (0,x) :=
    (show ContinuousAt (grad u) (x + (0:ℝ) • e) by simpa using hc).comp
      (g := grad u) (f := fun z : ℝ × E m => z.2 + z.1 • e) (by fun_prop)
  have ha := avg_continuous.continuousAt.comp ((hc.comp continuousAt_snd).prodMk_nhds ht)
  have hb := (flux_smooth.continuous_fderiv (by simp)).continuousAt.comp
    (hc.comp (continuousAt_snd (p := ((0:ℝ),x))))
  exact (hb.dist ha).eventually (gt_mem_nhds (by simp [Function.comp_def, avg_diag, hε]))

def quotient (u : E m → ℝ) (e : E m) (h : ℝ) (x : E m) :=
  h⁻¹ * (u (x + h • e) - u x)

lemma quotient_uniform {u : E m → ℝ} {K : Set (E m)} (hK : IsCompact K)
    (hu : ∀ x ∈ K, ContDiffAt ℝ 1 u x) (e : E m) (he : ‖e‖ = 1) :
    TendstoUniformlyOn (quotient u e) (fun x => fderiv ℝ u x e) (𝓝[≠] 0) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have H : ∀ᶠ h : ℝ in 𝓝 0, ∀ y ∈ K, h ≠ 0 →
      dist (fderiv ℝ u y e) (quotient u e h y) < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hc := hu x hx
    have ht : Tendsto (fun z : ℝ × E m => (z.2 + z.1 • e, z.2)) (𝓝 (0,x)) (𝓝 (x,x)) := by
      simpa [ContinuousAt] using
        (show ContinuousAt (fun z : ℝ × E m => (z.2 + z.1 • e, z.2)) (0,x) by fun_prop)
    have hd := (hc.hasStrictFDerivAt one_ne_zero).isLittleO.def (half_pos hε)
    have hc' : ContinuousAt (fun z : ℝ × E m => fderiv ℝ u z.2 e) (0,x) :=
      ((hc.continuousAt_fderiv one_ne_zero).comp continuousAt_snd).clm_apply continuousAt_const
    filter_upwards [ht.eventually hd, hc'.eventually (Metric.ball_mem_nhds _ (half_pos hε))]
      with z hz hz' hn
    refine (dist_triangle_right _ _ (fderiv ℝ u x e)).trans_lt ?_
    rw [← add_halves ε]
    refine add_lt_add_of_lt_of_le hz' ?_
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, he, mul_one] at hz
    rw [Real.dist_eq, quotient, ← mul_div_cancel_left₀ (fderiv ℝ u x e) hn]
    rw [← div_eq_inv_mul, ← sub_div, abs_div, div_le_iff₀ (abs_pos.mpr hn)]
    exact hz
  filter_upwards [H.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh hn
  exact fun y hy => hh y hy hn

lemma grad_shift {u : E m → ℝ} {x a : E m} (hu : DifferentiableAt ℝ u (x + a)) :
    grad (fun y => u (y + a)) x = grad u (x + a) := by
  have he := hu.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const a)
  have hf : fderiv ℝ (fun y => u (y + a)) x = _ := he.fderiv
  simp [grad, Disk.partialD, hf]

lemma grad_quotient {u : E m → ℝ} {x e : E m} {h : ℝ}
    (hx : DifferentiableAt ℝ u x) (hy : DifferentiableAt ℝ u (x + h • e)) :
    grad (quotient u e h) x = h⁻¹ • (grad u (x + h • e) - grad u x) := by
  have he := hy.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (h • e))
  have hf : fderiv ℝ (quotient u e h) x = _ :=
    ((he.sub hx.hasFDerivAt).const_smul h⁻¹).fderiv
  ext i
  simp [grad, Disk.partialD, hf]

lemma avg_quotient {u : E m → ℝ} {x e : E m} {h : ℝ}
    (hx : DifferentiableAt ℝ u x) (hy : DifferentiableAt ℝ u (x + h • e)) :
    avg (grad u x) (grad u (x + h • e)) (grad (quotient u e h) x) =
      h⁻¹ • (flux (grad u (x + h • e)) - flux (grad u x)) := by
  rw [grad_quotient hx hy, map_smul, avg_secant]

lemma grad_off {φ : E m → ℝ} {x : E m} (hx : x ∉ tsupport φ) : grad φ x = 0 := by
  ext i
  simp [grad, Disk.partialD, fderiv_of_notMem_tsupport ℝ hx]

lemma test_restrict (F : E m → E m) {φ : E m → ℝ} {S : Set (E m)}
    (hs : tsupport φ ⊆ S) :
    (∫ x in S, ⟪F x, grad φ x⟫_ℝ) = ∫ x, ⟪F x, grad φ x⟫_ℝ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [grad_off (mt (@hs x) hx), inner_zero_right]

lemma shifted_equation {D : Disk m} {u : E m → ℝ} (hw : WeakEquation D u)
    {φ : E m → ℝ} (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (a : E m) (ha : ∀ x ∈ tsupport φ, x + a ∈ D.domain) :
    (∫ x in tsupport φ, ⟪flux (grad u (x+a)), grad φ x⟫_ℝ) = 0 := by
  let ψ := fun y => φ (y + -a)
  have hs : tsupport ψ ⊆ D.domain := by
    have ht : tsupport ψ ⊆ (fun y => y + -a) ⁻¹' tsupport φ :=
      closure_minimal (fun y hy => subset_closure (show y + -a ∈ Function.support φ from hy))
        ((isClosed_tsupport φ).preimage (by fun_prop))
    intro y hy
    simpa using ha _ (ht hy : y + -a ∈ tsupport φ)
  have hψ := hw ψ (hc.comp (contDiff_id.add contDiff_const))
    (hk.comp_homeomorph (Homeomorph.addRight (-a))) hs
  unfold Disk.measure euclideanVolume at hψ
  rw [test_restrict (fun x => flux (grad u x)) hs,
      ← integral_add_right_eq_self (μ := volume) (fun x => ⟪flux (grad u x), grad ψ x⟫_ℝ) a] at hψ
  have hgrad (x : E m) : grad ψ (x+a) = grad φ x := by
    unfold ψ
    rw [grad_shift (hc.differentiable one_ne_zero _), add_neg_cancel_right]
  simp_rw [hgrad] at hψ
  rw [test_restrict (fun x => flux (grad u (x+a))) (Set.Subset.rfl)]
  exact hψ

lemma quotient_equation {D : Disk m} {u : E m → ℝ} (hu : ContDiffOn ℝ 1 u D.domain)
    (hw : WeakEquation D u) {φ : E m → ℝ} (hc : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ D.domain)
    (e : E m) (h : ℝ) (ha : ∀ x ∈ tsupport φ, x + h • e ∈ D.domain)
    {S : Set (E m)} (hS : tsupport φ ⊆ S) :
    (∫ x in S, ⟪avg (grad u x) (grad u (x + h • e)) (grad (quotient u e h) x),
      grad φ x⟫_ℝ) = 0 := by
  have hd (x) (hx : x ∈ D.domain) := hu.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hi (a : E m) (hA : ∀ x ∈ tsupport φ, x + a ∈ D.domain) :
      IntegrableOn (fun x => ⟪flux (grad u (x+a)), grad φ x⟫_ℝ) (tsupport φ) volume := by
    apply ContinuousOn.integrableOn_compact hk
    intro x hx
    have hg : ContinuousAt (fun y => grad u (y+a)) x :=
      (grad_cont (hd _ (hA x hx))).comp (f := fun y => y+a) (by fun_prop)
    exact ((flux_smooth.continuous.continuousAt.comp hg).inner
      (grad_cont (hc.contDiffAt (x := x)))).continuousWithinAt
  have hz : ∀ x ∈ tsupport φ, x + 0 ∈ D.domain := by simpa using (show ∀ x ∈ tsupport φ, x ∈ D.domain from fun _ hx => hs hx)
  have hi0 := hi 0 hz
  have hw0 := shifted_equation hw hc hk 0 hz
  simp only [add_zero] at hi0 hw0
  let F := fun x => avg (grad u x) (grad u (x + h • e)) (grad (quotient u e h) x)
  rw [test_restrict F hS, ← test_restrict F (Set.Subset.rfl (s := tsupport φ))]
  calc
    _ = ∫ x in tsupport φ, h⁻¹ * (⟪flux (grad u (x+h • e)), grad φ x⟫_ℝ -
        ⟪flux (grad u x), grad φ x⟫_ℝ) := by
      apply setIntegral_congr_fun (isClosed_tsupport φ).measurableSet
      intro x hx
      dsimp only [F]
      rw [avg_quotient ((hd _ (hs hx)).differentiableAt one_ne_zero)
        ((hd _ (ha x hx)).differentiableAt one_ne_zero), real_inner_smul_left, inner_sub_left]
    _ = 0 := by
      rw [integral_const_mul, integral_sub (hi _ ha) hi0, shifted_equation hw hc hk _ ha, hw0]
      simp

lemma avg_upper (p q v : E m) : ⟪v,avg p q v⟫_ℝ ≤ ‖v‖ ^ 2 := by
  rw [avg_inner]
  have hc := continuous_const (y := v) |>.inner (𝕜 := ℝ)
    ((along_cont p q).clm_apply (continuous_const (y := v)))
  have hi := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hc.intervalIntegrable 0 1) (intervalIntegrable_const (c := ‖v‖ ^ 2))
    (fun t _ => by
      rw [real_inner_comm]
      exact ((ellipticity (along p q t)).2.2.2.2.2 _ le_rfl v).2)
  simpa using hi

lemma avg_symm (p q v w : E m) : ⟪v,avg p q w⟫_ℝ = ⟪w,avg p q v⟫_ℝ := by
  rw [avg_inner, avg_inner]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← (ellipticity (along p q t)).2.2.2.2.1 v w, real_inner_comm]

lemma avg_cutoff_bound (p q v w : E m) (z : ℝ) {L : ℝ} (hp : ‖p‖ ≤ L) (hq : ‖q‖ ≤ L) :
    (Real.sqrt (1 + L ^ 2) ^ 3)⁻¹ / 2 * (z ^ 2 * ‖v‖ ^ 2) ≤
      ⟪avg p q v, z ^ 2 • v + (2*z) • w⟫_ℝ + 2 * ‖w‖ ^ 2 := by
  have ha := avg_lower p q (z • v + (2:ℝ) • w) hp hq
  have hn : 0 ≤ ⟪z • v + (2:ℝ) • w, avg p q (z • v + (2:ℝ) • w)⟫_ℝ :=
    le_trans (by positivity) ha
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, avg_symm p q v w] at hn
  rw [real_inner_comm, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith only [hn, mul_le_mul_of_nonneg_left (avg_lower p q v hp hq) (sq_nonneg z),
    avg_upper p q w]

lemma cutoff_grad {z v : E m → ℝ} {x : E m}
    (hz : DifferentiableAt ℝ z x) (hv : DifferentiableAt ℝ v x) :
    grad (fun y => z y ^ 2 * v y) x =
      z x ^ 2 • grad v x + (2*z x) • (v x • grad z x) := by
  have hf : fderiv ℝ (fun y => z y ^ 2 * v y) x = _ :=
    ((hz.hasFDerivAt.pow 2).mul hv.hasFDerivAt).fderiv
  ext i
  simp [grad, Disk.partialD, hf, two_smul]
  ring

lemma cutoff_energy {D : Disk m} {u : E m → ℝ} (hu : ContDiffOn ℝ 1 u D.domain)
    (hw : WeakEquation D u) {z : E m → ℝ} (hc : ContDiff ℝ 1 z)
    (hk : HasCompactSupport z) (hs : tsupport z ⊆ D.domain)
    (e : E m) (h : ℝ) (ha : ∀ x ∈ tsupport z, x + h • e ∈ D.domain)
    {L : ℝ} (hp : ∀ x ∈ tsupport z, ‖grad u x‖ ≤ L)
    (hq : ∀ x ∈ tsupport z, ‖grad u (x+h • e)‖ ≤ L) :
    (Real.sqrt (1 + L ^ 2) ^ 3)⁻¹ / 2 *
      (∫ x in tsupport z, z x ^ 2 * ‖grad (quotient u e h) x‖ ^ 2) ≤
      2 * ∫ x in tsupport z, ‖quotient u e h x • grad z x‖ ^ 2 := by
  let v := quotient u e h
  let φ := fun y => z y ^ 2 * v y
  let A := fun x => avg (grad u x) (grad u (x + h • e))
  let c := (Real.sqrt (1 + L ^ 2) ^ 3)⁻¹ / 2
  have hd (x) (hx : x ∈ D.domain) := hu.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hv (x) (hx : x ∈ tsupport z) : ContDiffAt ℝ 1 v x := by
    have ht : ContDiffAt ℝ 1 (fun y => u (y + h • e)) x :=
      (hd _ (ha x hx)).comp x (contDiffAt_id.add contDiffAt_const)
    exact contDiffAt_const.mul (ht.sub (hd _ (hs hx)))
  have hsub : tsupport φ ⊆ tsupport z := by
    apply closure_minimal _ (isClosed_tsupport z)
    intro x hx
    apply subset_closure
    exact show z x ≠ 0 from fun he => hx (by simp [φ, he])
  have hφ : ContDiff ℝ 1 φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport z
    · exact (hc.contDiffAt.pow 2).mul (hv x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@hsub x) hx))
  have hzero : (∫ x in tsupport z, ⟪A x (grad v x), grad φ x⟫_ℝ) = 0 :=
    quotient_equation hu hw hφ (hk.of_isClosed_subset (isClosed_tsupport φ) hsub)
      (hsub.trans hs) e h (fun x hx => ha x (hsub hx)) hsub
  have hg : ContinuousOn (grad v) (tsupport z) :=
    fun x hx => (grad_cont (hv x hx)).continuousWithinAt
  have hz : Continuous (grad z) := continuous_iff_continuousAt.mpr fun _ => grad_cont hc.contDiffAt
  have hA : ContinuousOn A (tsupport z) := by
    intro x hx
    have hq' : ContinuousAt (fun y => grad u (y+h • e)) x :=
      (grad_cont (hd _ (ha x hx))).comp (f := fun y => y+h • e) (by fun_prop)
    exact (avg_continuous.continuousAt.comp
      ((grad_cont (hd _ (hs hx))).prodMk_nhds hq')).continuousWithinAt
  have h1 : IntegrableOn (fun x => z x ^ 2 * ‖grad v x‖ ^ 2) (tsupport z) volume :=
    ContinuousOn.integrableOn_compact hk ((hc.continuous.continuousOn.pow 2).mul (hg.norm.pow 2))
  have h2 : IntegrableOn (fun x => ⟪A x (grad v x), grad φ x⟫_ℝ) (tsupport z) volume :=
    ContinuousOn.integrableOn_compact hk ((hA.clm_apply hg).inner
      (fun _ _ => (grad_cont hφ.contDiffAt).continuousWithinAt))
  have h3 : IntegrableOn (fun x => ‖v x • grad z x‖ ^ 2) (tsupport z) volume := by
    have hv' : ContinuousOn v (tsupport z) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
    exact ContinuousOn.integrableOn_compact hk ((hv'.smul hz.continuousOn).norm.pow 2)
  have hi := integral_mono_ae (h1.const_mul c) (h2.add (h3.const_mul 2)) (by
    filter_upwards [ae_restrict_mem (isClosed_tsupport z).measurableSet] with x hx
    simp only [Pi.add_apply]
    unfold φ
    rw [cutoff_grad (hc.differentiable one_ne_zero x) ((hv x hx).differentiableAt one_ne_zero)]
    exact avg_cutoff_bound _ _ _ _ _ (hp x hx) (hq x hx))
  simp only [Pi.add_apply] at hi
  rw [integral_add h2 (h3.const_mul 2), hzero, zero_add, integral_const_mul, integral_const_mul] at hi
  exact hi

lemma disk_ibp {B : Disk m} {v : E m → ℝ} (hv : ∀ x ∈ B.domain, ContDiffAt ℝ 1 v x)
    {φ : E m → ℝ} (hφ : B.IsTest φ) (i : Fin m) :
    (∫ x, v x * Disk.partialD φ i x ∂B.measure) =
      -∫ x, Disk.partialD v i x * φ x ∂B.measure := by
  let e : E m := EuclideanSpace.single i 1
  have hs := hφ.2.2
  have hk : IsCompact (tsupport φ) := hφ.2.1
  have ht : ContinuousOn v (tsupport φ) :=
    fun x hx => (hv x (hs hx)).continuousAt.continuousWithinAt
  have hd : ContinuousOn (Disk.partialD v i) (tsupport φ) := fun x hx =>
    (((hv x (hs hx)).continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y := e))).continuousWithinAt
  have hg : Continuous (Disk.partialD φ i) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have iz (x) (hx : x ∉ tsupport φ) : Disk.partialD φ i x = 0 := by
    simp [Disk.partialD, fderiv_of_notMem_tsupport ℝ hx]
  have ip (x) (hx : x ∉ tsupport φ) : φ x = 0 := by
    by_contra hn
    exact hx (subset_tsupport φ hn)
  unfold Disk.measure euclideanVolume
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [iz x (mt (@hs x) hx), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [ip x (mt (@hs x) hx), mul_zero])]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e)
  · apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
    · exact ContinuousOn.integrableOn_compact hk (hd.mul hφ.1.continuous.continuousOn)
    · intro x hx
      by_contra hn
      exact hx (by simp [ip x hn])
  · apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
    · exact ContinuousOn.integrableOn_compact hk (ht.mul hg.continuousOn)
    · intro x hx
      by_contra hn
      exact hx (by simp [fderiv_of_notMem_tsupport ℝ hn])
  · apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
    · exact ContinuousOn.integrableOn_compact hk (ht.mul hφ.1.continuous.continuousOn)
    · intro x hx
      by_contra hn
      exact hx (by simp [ip x hn])
  · exact fun x hx => (hv x (hs hx)).differentiableAt one_ne_zero
  · exact fun x _ => hφ.1.differentiable (by simp) x

def scalarRow (p : E m) : Disk.Jacobian m 1 :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun _ => p i))

lemma disk_memLp {F : Type} [NormedAddCommGroup F] {B : Disk m} {v : E m → F}
    (hv : ContinuousOn v (closure B.domain)) : MemLp v 2 B.measure := by
  have hk : IsCompact (closure B.domain) :=
    (isCompact_closedBall B.center B.radius).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hv
  have hm : MeasurableSet B.domain := Metric.isOpen_ball.measurableSet
  have : IsFiniteMeasure ((euclideanVolume m).restrict B.domain) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono subset_closure).trans_lt hk.measure_lt_top))
  apply MemLp.of_bound ((hv.mono subset_closure).aestronglyMeasurable hm) C
  filter_upwards [ae_restrict_mem hm] with x hx
  exact hC x (subset_closure hx)

lemma scalar_pair {B : Disk m} {v : E m → ℝ}
    (hv : ∀ x ∈ closure B.domain, ContDiffAt ℝ 1 v x) :
    ∃ w : B.Pair 1, w ∈ B.W12 1 ∧
      w.fst =ᵐ[B.measure] (fun x => WithLp.toLp 2 (fun _ => v x)) ∧
      w.snd =ᵐ[B.measure] (fun x => scalarRow (grad v x)) := by
  let f := fun x => (WithLp.toLp 2 (fun _ => v x) : E 1)
  let g := fun x => scalarRow (grad v x)
  have hf : MemLp f 2 B.measure := by
    apply disk_memLp
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn
      (continuousOn_pi.mpr (fun _ x hx => (hv x hx).continuousAt.continuousWithinAt))
  have hg : MemLp g 2 B.measure := by
    apply disk_memLp
    have hr : Continuous (scalarRow (m := m)) := by unfold scalarRow; fun_prop
    exact hr.comp_continuousOn (fun x hx => (grad_cont (hv x hx)).continuousWithinAt)
  refine ⟨WithLp.toLp 2 (hf.toLp f, hg.toLp g), ?_, hf.coeFn_toLp, hg.coeFn_toLp⟩
  intro i j φ hφ
  refine Eq.trans ?_ ((disk_ibp (B := B) (fun x hx => hv x (subset_closure hx)) hφ i).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    exact congrArg (fun y : E 1 => y j * Disk.partialD φ i x) hx
  · congr 1
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    exact congrArg (fun y : Disk.Jacobian m 1 => y i j * φ x) hx.symm

lemma quotient_pair {D B : Disk m} {u : E m → ℝ} (hu : ContDiffOn ℝ 1 u D.domain)
    (hw : WeakEquation D u) (hB : closure B.domain ⊆ D.domain)
    (e : E m) (h : ℝ) (ha : ∀ x ∈ closure B.domain, x + h • e ∈ D.domain) :
    ∃ w : B.Pair 1,
      w.fst =ᵐ[B.measure] (fun x => WithLp.toLp 2 (fun _ => quotient u e h x)) ∧
      w.snd =ᵐ[B.measure] (fun x => scalarRow (grad (quotient u e h) x)) ∧
      B.SolvesDiv (fun x => avg (grad u x) (grad u (x+h • e))) 0 w := by
  have hd (x) (hx : x ∈ D.domain) := hu.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hv (x) (hx : x ∈ closure B.domain) : ContDiffAt ℝ 1 (quotient u e h) x := by
    have ht : ContDiffAt ℝ 1 (fun y => u (y + h • e)) x :=
      (hd _ (ha x hx)).comp x (contDiffAt_id.add contDiffAt_const)
    exact contDiffAt_const.mul (ht.sub (hd _ (hB hx)))
  obtain ⟨w,hW,hf,hg⟩ := scalar_pair (B := B) hv
  refine ⟨w,hf,hg,hW,?_⟩
  intro φ hφ
  have hs := hφ.2.2.trans subset_closure
  have he := quotient_equation hu hw (hφ.1.of_le (by simp)) hφ.2.1 (hs.trans hB)
    e h (fun x hx => ha x (hs hx)) hφ.2.2
  simp only [Pi.zero_apply, inner_zero_left, integral_zero]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  rw [hx]
  rfl
lemma disk_finite (B : Disk m) : IsFiniteMeasure B.measure := by
  have hk : IsCompact (closure B.domain) :=
    (isCompact_closedBall B.center B.radius).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  unfold Disk.measure
  exact isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono subset_closure).trans_lt hk.measure_lt_top))

lemma strong_of_uniform {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Disk m} {w : ℕ → Lp F 2 B.measure} {v : Lp F 2 B.measure}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ᵐ x ∂B.measure, ‖w n x - v x‖ ≤ δ) :
    Tendsto w atTop (𝓝 v) := by
  have := disk_finite B
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun d : ℝ => B.measure.real Set.univ * d ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hh : ContinuousAt (fun d : ℝ => B.measure.real Set.univ * d ^ 2) 0 := by fun_prop
    simpa using (hh.continuousWithinAt (s := Set.Ioi 0)).tendsto
  obtain ⟨δ,hδ,hlt⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds (pow_pos hε 2)))).exists
  filter_upwards [h δ hδ] with n hn
  let y := w n - v
  have hi : ‖y‖ ^ 2 ≤ B.measure.real Set.univ * δ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have he := integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) y y)
      (integrable_const (μ := B.measure) (δ ^ 2)) (by
        filter_upwards [hn, Lp.coeFn_sub (w n) v] with x hx he
        rw [real_inner_self_eq_norm_sq, show y x = w n x - v x from he]
        exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
    simpa [integral_const, smul_eq_mul] using he
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hi.trans_lt hlt)

lemma weak_pairing {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w z : ℕ → H} {v y : H} {R : ℝ} (hb : ∀ n, ‖w n‖ ≤ R)
    (hw : ∀ f : H →L[ℝ] ℝ, Tendsto (fun n => f (w n)) atTop (𝓝 (f v)))
    (hz : Tendsto z atTop (𝓝 y)) (he : ∀ n, ⟪z n,w n⟫_ℝ = 0) : ⟪y,v⟫_ℝ = 0 := by
  have ht : Tendsto (fun n => ‖z n - y‖ * R) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hz).mul_const R
  have hh : Tendsto (fun n => ⟪y,w n⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => norm_nonneg _) (fun n => ?_)
    have h := (norm_inner_le_norm (𝕜 := ℝ) (z n - y) (w n)).trans
      (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))
    simpa [inner_sub_left, he] using h
  exact tendsto_nhds_unique (hw (innerSL ℝ y)) hh

lemma row_inner (p : E m) (J : Disk.Jacobian m 1) :
    ⟪scalarRow p,J⟫_ℝ = ⟪p,WithLp.toLp 2 (fun i => J i 0)⟫_ℝ := by
  simp [PiLp.inner_apply, scalarRow]

lemma row_norm (p : E m) : ‖scalarRow p‖ = ‖p‖ := by
  have hh := row_inner p (scalarRow p)
  change ⟪scalarRow p,scalarRow p⟫_ℝ = ⟪p,p⟫_ℝ at hh
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg p, norm_nonneg (scalarRow p)]

lemma weak_equation_limit {B : Disk m} {w : ℕ → B.Pair 1} {v : B.Pair 1}
    {A : ℕ → E m → E m →L[ℝ] E m} {M : E m → E m →L[ℝ] E m}
    (hA : ∀ n, ContinuousOn (A n) (closure B.domain))
    (hM : ContinuousOn M (closure B.domain))
    (hs : ∀ n x a b, ⟪A n x a,b⟫_ℝ = ⟪a,A n x b⟫_ℝ)
    (ht : ∀ x a b, ⟪M x a,b⟫_ℝ = ⟪a,M x b⟫_ℝ)
    (hc : TendstoUniformlyOn A M atTop (closure B.domain))
    {R : ℝ} (hb : ∀ n, ‖w n‖ ≤ R)
    (hw : ∀ n, B.SolvesDiv (A n) 0 (w n))
    (hv : v ∈ B.W12 1)
    (hg : ∀ f : Lp (Disk.Jacobian m 1) 2 B.measure →L[ℝ] ℝ,
      Tendsto (fun n => f (w n).snd) atTop (𝓝 (f v.snd))) :
    B.SolvesDiv M 0 v := by
  refine ⟨hv,?_⟩
  intro φ hφ
  have hφ' : Continuous (grad φ) := continuous_iff_continuousAt.mpr fun x =>
    grad_cont (hφ.1.contDiffAt.of_le (by simp))
  let T := fun (N : E m → E m →L[ℝ] E m) x => scalarRow (N x (grad φ x))
  have hT (N) (hN : ContinuousOn N (closure B.domain)) :
      MemLp (T N) 2 B.measure := by
    have hr : Continuous (scalarRow (m := m)) := by unfold scalarRow; fun_prop
    exact disk_memLp (hr.comp_continuousOn (hN.clm_apply hφ'.continuousOn))
  have he (N : E m → E m →L[ℝ] E m) (hN : ContinuousOn N (closure B.domain))
      (h : ∀ x a b, ⟪N x a,b⟫_ℝ = ⟪a,N x b⟫_ℝ) (u : B.Pair 1) :
      ⟪(hT N hN).toLp (T N), u.snd⟫_ℝ =
        ∫ x, ⟪N x (WithLp.toLp 2 (fun i => u.snd x i 0)), grad φ x⟫_ℝ ∂B.measure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hT N hN).coeFn_toLp] with x hx
    rw [hx]
    unfold T
    rw [row_inner, real_inner_comm, ← h]
  let z := fun n => (hT _ (hA n)).toLp (T (A n))
  let y := (hT _ hM).toLp (T M)
  have hz : Tendsto z atTop (𝓝 y) := by
    apply strong_of_uniform
    intro δ hδ
    have hk : IsCompact (closure B.domain) :=
      (isCompact_closedBall B.center B.radius).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hφ'.continuousOn
    have hp : 0 < |C| + 1 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc _ (div_pos hδ hp)] with n hn
    filter_upwards [(hT _ (hA n)).coeFn_toLp, (hT _ hM).coeFn_toLp,
      ae_restrict_mem (μ := euclideanVolume m) (show MeasurableSet B.domain from
        Metric.isOpen_ball.measurableSet)] with x hx hy hxB
    have hx' := subset_closure hxB
    change ‖(hT _ (hA n)).toLp _ x - (hT _ hM).toLp _ x‖ ≤ δ
    rw [hx,hy]
    have heq : T (A n) x - T M x = scalarRow ((A n x - M x) (grad φ x)) := by
      ext i j
      rfl
    rw [heq, row_norm]
    have hi := hn x hx'
    rw [dist_comm, dist_eq_norm, lt_div_iff₀ hp] at hi
    exact ((A n x - M x).le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((hC x hx').trans (by linarith [le_abs_self C] : C ≤ |C| + 1)) (norm_nonneg _)).trans hi.le)
  have hh (n) : ⟪z n,(w n).snd⟫_ℝ = 0 := by
    unfold z
    rw [he _ (hA n) (hs n)]
    simpa [grad] using (hw n).2 φ hφ
  have hlim := weak_pairing (w := fun n => (w n).snd) (R := R)
    (fun n => (WithLp.norm_snd_le _ _).trans (hb n)) hg hz hh
  unfold y at hlim
  rw [he _ hM ht] at hlim
  simpa [grad] using hlim

lemma disk_compact (B : Disk m) : IsCompact (closure B.domain) :=
  (isCompact_closedBall B.center B.radius).of_isClosed_subset isClosed_closure
    Metric.closure_ball_subset_closedBall

lemma cutoff_exists {K U : Set (E m)} (hk : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ z : E m → ℝ, ContDiff ℝ 1 z ∧ HasCompactSupport z ∧ tsupport z ⊆ U ∧
      K ⊆ tsupport z ∧ ∀ x ∈ K, z x = 1 := by
  obtain ⟨V,hV,hKV,hVU,hc⟩ := exists_open_between_and_isCompact_closure hk ho hs
  obtain ⟨z,hz,_,he,hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1) hV hk.isClosed hKV
  have h : tsupport z = closure V := congrArg closure he
  exact ⟨z,hz,by unfold HasCompactSupport; rw [h]; exact hc, h.symm ▸ hVU,h.symm ▸ hKV.trans subset_closure,
    fun x hx => (hone x).mp hx⟩

lemma scalar_norm (a : ℝ) : ‖(WithLp.toLp 2 (fun _ => a) : E 1)‖ = ‖a‖ := by
  have h := PiLp.norm_sq_eq_of_L2 _ (WithLp.toLp 2 (fun _ => a) : E 1)
  simp only [Fin.sum_univ_one] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma pair_energy {B : Disk m} {w : B.Pair 1} {v : E m → ℝ}
    (hf : w.fst =ᵐ[B.measure] (fun x => WithLp.toLp 2 (fun _ => v x)))
    (hg : w.snd =ᵐ[B.measure] (fun x => scalarRow (grad v x))) :
    ‖w‖ ^ 2 = (∫ x in B.domain, ‖v x‖ ^ 2) + ∫ x in B.domain, ‖grad v x‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, ← real_inner_self_eq_norm_sq w.fst,
    ← real_inner_self_eq_norm_sq w.snd, L2.inner_def, L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx, real_inner_self_eq_norm_sq, scalar_norm]
  · apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx, real_inner_self_eq_norm_sq, row_norm]

lemma quotient_bounded {D B : Disk m} {u : E m → ℝ} (hu : ContDiffOn ℝ 1 u D.domain)
    (hw : WeakEquation D u) (hB : closure B.domain ⊆ D.domain)
    (e : E m) (he : ‖e‖ = 1) :
    ∃ R : ℝ, ∀ᶠ h : ℝ in 𝓝[≠] 0,
      (∀ x ∈ closure B.domain, x + h • e ∈ D.domain) ∧
      (∫ x in B.domain, ‖quotient u e h x‖ ^ 2) +
      (∫ x in B.domain, ‖grad (quotient u e h) x‖ ^ 2) ≤ R := by
  have ho : IsOpen D.domain := Metric.isOpen_ball
  obtain ⟨z,hc,hk,hs,hsub,hz⟩ := cutoff_exists (disk_compact B) ho hB
  have hd (x) (hx : x ∈ D.domain) := hu.contDiffAt (ho.mem_nhds hx)
  have hK : IsCompact (tsupport z) := hk
  have hg : ContinuousOn (grad u) D.domain :=
    fun x hx => (grad_cont (hd x hx)).continuousWithinAt
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn (hg.mono hs)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := fun x => fderiv ℝ u x e)
    (fun x hx => (((hd x (hs hx)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt)
  have ha : ∀ᶠ h : ℝ in 𝓝 0, ∀ x ∈ tsupport z,
      x + h • e ∈ D.domain ∧ ‖grad u (x + h • e)‖ ≤ L + 1 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have ht : Tendsto (fun t : ℝ × E m => t.2 + t.1 • e) (𝓝 (0,x)) (𝓝 x) := by
      simpa [ContinuousAt] using
        (show ContinuousAt (fun t : ℝ × E m => t.2 + t.1 • e) (0,x) by fun_prop)
    exact ht.eventually ((ho.eventually_mem (hs hx)).and
      (((grad_cont (hd _ (hs hx))).norm.eventually
        (gt_mem_nhds (show ‖grad u x‖ < L + 1 by linarith [hL x hx]))).mono
          (fun _ h => le_of_lt h)))
  let c := (Real.sqrt (1 + (L+1) ^ 2) ^ 3)⁻¹ / 2
  have cp : 0 < c := by unfold c; positivity
  let C := |M| + 1
  refine ⟨(∫ _ in B.domain, C ^ 2) +
    (2 * ∫ x in tsupport z, C ^ 2 * ‖grad z x‖ ^ 2) / c, ?_⟩
  have hq := quotient_uniform hK (fun x hx => hd x (hs hx)) e he
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds,
    Metric.tendstoUniformlyOn_iff.mp hq 1 zero_lt_one] with h hh hq'
  refine ⟨fun x hx => (hh x (hsub hx)).1, ?_⟩
  let v := quotient u e h
  have hv (x) (hx : x ∈ tsupport z) : ContDiffAt ℝ 1 v x := by
    have ht : ContDiffAt ℝ 1 (fun y => u (y + h • e)) x :=
      (hd _ (hh x hx).1).comp x (contDiffAt_id.add contDiffAt_const)
    exact contDiffAt_const.mul (ht.sub (hd _ (hs hx)))
  have hv' : ContinuousOn v (tsupport z) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hgv : ContinuousOn (grad v) (tsupport z) :=
    fun x hx => (grad_cont (hv x hx)).continuousWithinAt
  have hgz : Continuous (grad z) := continuous_iff_continuousAt.mpr fun _ => grad_cont hc.contDiffAt
  have hvC (x) (hx : x ∈ tsupport z) : ‖v x‖ ^ 2 ≤ C ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h := dist_triangle (0:ℝ) (fderiv ℝ u x e) (v x)
    rw [dist_zero_left, dist_zero_left] at h
    unfold C
    exact h.trans (add_le_add ((hM x hx).trans (le_abs_self _)) (hq' x hx).le)
  have hB' : B.domain ⊆ tsupport z := subset_closure.trans hsub
  apply add_le_add
  · have : IsFiniteMeasure (volume.restrict B.domain) := disk_finite B
    exact setIntegral_mono_on ((ContinuousOn.integrableOn_compact hK
      (hv'.norm.pow 2)).mono_set hB') (integrable_const _) Metric.isOpen_ball.measurableSet
      (fun x hx => hvC x (hB' hx))
  · apply (le_div_iff₀' cp).mpr
    have hi := cutoff_energy hu hw hc hk hs e h (fun x hx => (hh x hx).1)
      (fun x hx => (hL x hx).trans (by linarith : L ≤ L + 1)) (fun x hx => (hh x hx).2)
    have hi' : IntegrableOn (fun x => z x ^ 2 * ‖grad v x‖ ^ 2) (tsupport z) volume :=
      ContinuousOn.integrableOn_compact hK ((hc.continuous.continuousOn.pow 2).mul (hgv.norm.pow 2))
    refine le_trans (mul_le_mul_of_nonneg_left ?_ cp.le) (hi.trans ?_)
    · refine le_trans (le_of_eq ?_) (setIntegral_mono_set hi'
        (Eventually.of_forall (fun x => by dsimp; positivity)) (Eventually.of_forall hB'))
      apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      intro x hx
      simp [hz x (subset_closure hx)]
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply setIntegral_mono_on
        (ContinuousOn.integrableOn_compact hK ((hv'.smul hgz.continuousOn).norm.pow 2))
        (ContinuousOn.integrableOn_compact hK
          (continuousOn_const.mul (hgz.continuousOn.norm.pow 2))) hK.measurableSet
      intro x hx
      dsimp
      rw [norm_smul,mul_pow]
      exact mul_le_mul_of_nonneg_right (hvC x hx) (sq_nonneg _)

lemma value_limit {B : Disk m} {w : ℕ → B.Pair 1} {v : B.Pair 1}
    {q : ℕ → E m → ℝ} {f : E m → ℝ}
    (hf : ContinuousOn f (closure B.domain))
    (hw : ∀ n, (w n).fst =ᵐ[B.measure] (fun x => WithLp.toLp 2 (fun _ => q n x)))
    (hq : TendstoUniformlyOn q f atTop (closure B.domain))
    (ht : ∀ g : Lp (E 1) 2 B.measure →L[ℝ] ℝ,
      Tendsto (fun n => g (w n).fst) atTop (𝓝 (g v.fst))) :
    (fun x => v.fst x 0) =ᵐ[B.measure] f := by
  let F := fun x => (WithLp.toLp 2 (fun _ => f x) : E 1)
  have hm : MemLp F 2 B.measure := by
    apply disk_memLp
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr (fun _ => hf))
  let y := hm.toLp F
  have hs : Tendsto (fun n => (w n).fst) atTop (𝓝 y) := by
    apply strong_of_uniform
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hq δ hδ] with n hn
    filter_upwards [hw n, hm.coeFn_toLp,
      ae_restrict_mem (μ := euclideanVolume m) (show MeasurableSet B.domain from
        Metric.isOpen_ball.measurableSet)] with x hx hy hxB
    change ‖(w n).fst x - hm.toLp F x‖ ≤ δ
    rw [hx,hy]
    have hi := hn x (subset_closure hxB)
    rw [dist_comm, dist_eq_norm] at hi
    exact (scalar_norm (q n x - f x)).le.trans hi.le
  have he : v.fst = y := by
    let g := innerSL ℝ (v.fst - y)
    have h := tendsto_nhds_unique (ht g) (g.continuous.continuousAt.tendsto.comp hs)
    have hz : ⟪v.fst - y,v.fst - y⟫_ℝ = 0 := by rw [inner_sub_right]; exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  rw [he]
  filter_upwards [hm.coeFn_toLp] with x hx
  exact congrArg (fun a : E 1 => a 0) hx

theorem linearization : linearizationSpec := by
  intro m D u hu hw i B hB
  let e : E m := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨R,hR⟩ := quotient_bounded hu hw hB e he
  obtain ⟨s,hs⟩ := exists_seq_tendsto (𝓝[≠] (0:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually hR)
  let t := fun n : ℕ => s (n+N)
  have ht : Tendsto t atTop (𝓝[≠] 0) := hs.comp (tendsto_add_atTop_nat N)
  have ha (n : ℕ) := (hN (n+N) (Nat.le_add_left N n)).1
  choose w hf hg hd using fun n => quotient_pair hu hw hB e (t n) (ha n)
  have hb (n : ℕ) : ‖w n‖ ≤ Real.sqrt R := by
    apply Real.le_sqrt_of_sq_le
    rw [pair_energy (hf n) (hg n)]
    exact (hN (n+N) (Nat.le_add_left N n)).2
  obtain ⟨v,σ,hv,_,hσ,hf',hg',_⟩ := Disk.compactness B (B.W12 1) (.inl rfl) w
    (Real.sqrt R) (fun n => (hd n).1) hb
  have hc (x) (hx : x ∈ D.domain) := hu.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hc' := fun x hx => hc x (hB hx)
  have hts := ht.comp hσ.tendsto_atTop
  refine ⟨v,?_,?_⟩
  · exact value_limit (w := fun n => w (σ n)) (q := fun n => quotient u e (t (σ n)))
      (f := fun x => fderiv ℝ u x e)
      (fun x hx => (((hc' x hx).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt) (fun n => hf (σ n))
      ((quotient_uniform (disk_compact B) hc' e he).seq_tendstoUniformlyOn _ hts) hf'
  · let A := fun n x => avg (grad u x) (grad u (x + t (σ n) • e))
    apply weak_equation_limit (w := fun n => w (σ n)) (A := A) (R := Real.sqrt R)
      _ _ _ _ _ (fun n => hb (σ n)) (fun n => hd (σ n)) hv hg'
    · intro n x hx
      have hq : ContinuousAt (fun y => grad u (y+t (σ n) • e)) x :=
        (grad_cont (hc _ (ha (σ n) x hx))).comp
          (f := fun y => y+t (σ n) • e) (by fun_prop)
      exact (avg_continuous.continuousAt.comp
        ((grad_cont (hc' x hx)).prodMk_nhds hq)).continuousWithinAt
    · exact fun x hx => ((flux_smooth.continuous_fderiv (by simp)).continuousAt.comp
        (grad_cont (hc' x hx))).continuousWithinAt
    · intro n x a b
      rw [real_inner_comm]
      exact avg_symm _ _ b a
    · exact fun x => (ellipticity (grad u x)).2.2.2.2.1
    · exact (avg_uniform (disk_compact B) hc' e).seq_tendstoUniformlyOn _
        (hts.mono_right nhdsWithin_le_nhds)
open Topology Filter

section Graph
variable {b n : E (m+1)} {ι : E m →ₗᵢ[ℝ] E (m+1)} {u : E m → ℝ}

lemma grad_eval (f : E m → ℝ) (x v : E m) : fderiv ℝ f x v = ⟪grad f x,v⟫_ℝ := by
  nth_rw 1 [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v]
  simp [map_sum, PiLp.inner_apply, grad, Disk.partialD]

def base (b : E (m+1)) (ι : E m →ₗᵢ[ℝ] E (m+1)) (y : E (m+1)) :=
  ContinuousLinearMap.adjoint ι.toContinuousLinearMap (y-b)

lemma base_graph (ho : ∀ v, ⟪ι v,n⟫_ℝ = 0) (x : E m) :
    base b ι (parametrization b ι n u x) = x := by
  apply ext_inner_right ℝ
  intro v
  rw [base, ContinuousLinearMap.adjoint_inner_left]
  simp [parametrization, add_assoc, inner_add_left, real_inner_smul_left,
    (real_inner_comm (ι v) n).trans (ho v), ι.inner_map_map]

lemma graph_deriv {x : E m} (hu : DifferentiableAt ℝ u x) (v : E m) :
    fderiv ℝ (parametrization b ι n u) x v = ι v + ⟪grad u x,v⟫_ℝ • n := by
  have hd := (ι.toContinuousLinearMap.hasFDerivAt (x := x)).const_add b
  have he : fderiv ℝ (parametrization b ι n u) x = _ :=
    (hd.add (hu.hasFDerivAt.smul_const n)).fderiv
  rw [he]
  simp [grad_eval u x v]

lemma graph_inner (hn : ‖n‖ = 1) (ho : ∀ v, ⟪ι v,n⟫_ℝ = 0)
    {x : E m} (hu : DifferentiableAt ℝ u x) (v w : E m) :
    let L := fderiv ℝ (parametrization b ι n u) x
    ⟪L v,L w⟫_ℝ = ⟪v,w⟫_ℝ + ⟪grad u x,v⟫_ℝ * ⟪grad u x,w⟫_ℝ := by
  dsimp only
  rw [graph_deriv hu, graph_deriv hu]
  simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    (real_inner_comm (ι w) n).trans (ho w), ho, ι.inner_map_map, hn, mul_comm]

lemma graph_jacobian (hn : ‖n‖ = 1) (ho : ∀ v, ⟪ι v,n⟫_ℝ = 0)
    {x : E m} (hu : DifferentiableAt ℝ u x) :
    columnJacobian (fderiv ℝ (parametrization b ι n u) x) = scale (grad u x) := by
  let L := (fderiv ℝ (parametrization b ι n u) x).toLinearMap
  let p := grad u x
  let B := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have he : LinearMap.toMatrix B B ((LinearMap.adjoint L).comp L) =
      1 + Matrix.replicateCol Unit p.ofLp * Matrix.replicateRow Unit p.ofLp := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      LinearMap.comp_apply, OrthonormalBasis.repr_apply_apply, LinearMap.adjoint_inner_right]
    change ⟪fderiv ℝ (parametrization b ι n u) x (B i),
      fderiv ℝ (parametrization b ι n u) x (B j)⟫_ℝ = _
    rw [graph_inner hn ho hu]
    simp [B, Matrix.mul_apply, Matrix.one_apply,
      EuclideanSpace.inner_single_right, PiLp.single_apply, p, eq_comm]
  unfold columnJacobian scale
  rw [← LinearMap.det_toMatrix B, he, Matrix.det_one_add_replicateCol_mul_replicateRow]
  rw [← real_inner_self_eq_norm_sq]
  rw [PiLp.inner_apply]
  simp [dotProduct, p, sq]

lemma projected_vertical (hn : ‖n‖ = 1) (ho : ∀ v, ⟪ι v,n⟫_ℝ = 0)
    {x : E m} (hu : DifferentiableAt ℝ u x) (S : G (m+1) m)
    (hS : planeSubspace S = (fderiv ℝ (parametrization b ι n u) x).range) :
    S.val n = fderiv ℝ (parametrization b ι n u) x
      ((scale (grad u x) ^ 2)⁻¹ • grad u x) := by
  let L := fderiv ℝ (parametrization b ι n u) x
  let p := grad u x
  let v := (scale p ^ 2)⁻¹ • p
  have hP : S.val = (planeSubspace S).starProjection :=
    (isStarProjection_iff_eq_starProjection_range.mp S.property.1).choose_spec
  have hs : S.val n ∈ planeSubspace S := ⟨n,rfl⟩
  obtain ⟨y,hy⟩ := (show S.val n - L v ∈ L.range by
    rw [← show planeSubspace S = L.range from hS]
    exact (planeSubspace S).sub_mem hs (hS.symm ▸ (show L v ∈ L.range from ⟨v,rfl⟩)))
  change L y = S.val n - L v at hy
  change S.val n = L v
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [← hy]
  have h1 : ⟪n - S.val n,L y⟫_ℝ = 0 := by
    rw [hP]
    apply Submodule.starProjection_inner_eq_zero
    rw [hS]
    exact ⟨y,rfl⟩
  rw [inner_sub_left] at h1
  conv_lhs => lhs; rw [hy]
  rw [inner_sub_left, ← sub_eq_zero.mp h1]
  unfold L
  rw [graph_inner hn ho hu, graph_deriv hu]
  simp only [inner_add_right, (real_inner_comm (ι y) n).trans (ho y), real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn, v, real_inner_smul_left, p]
  rw [scale_sq]
  field_simp
  ring

lemma graph_contDiff {D : Disk m} (hu : ContDiffOn ℝ 1 u D.domain) :
    ContDiffOn ℝ 1 (parametrization b ι n u) D.domain :=
  (contDiffOn_const.add ι.toContinuousLinearMap.contDiff.contDiffOn).add
    (hu.smul contDiffOn_const)

lemma vertical_div {D : Disk m} (hu : ContDiffOn ℝ 1 u D.domain)
    (hn : ‖n‖ = 1) (ho : ∀ v, ⟪ι v,n⟫_ℝ = 0)
    {φ : E m → ℝ} {ψ : E (m+1) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (he : Set.EqOn (ψ ∘ parametrization b ι n u) φ D.domain)
    (x : E m) (hx : x ∈ D.domain) (S : G (m+1) m)
    (hS : planeSubspace S = (fderiv ℝ (parametrization b ι n u) x).range) :
    tangentialDiv S (fun y => ψ y • n) (parametrization b ι n u x) =
      ⟪flux (grad u x),grad φ x⟫_ℝ / scale (grad u x) := by
  let g := parametrization b ι n u
  have hx' : D.domain ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
  have hg : DifferentiableAt ℝ g x :=
    ((graph_contDiff hu).contDiffAt hx').differentiableAt one_ne_zero
  have hp := (hψ.differentiable one_ne_zero (g x)).hasFDerivAt
  have hφ := (hp.comp x hg.hasFDerivAt).congr_of_eventuallyEq
    (show φ =ᶠ[𝓝 x] ψ ∘ g from Filter.eventuallyEq_of_mem hx' he.symm)
  have hX : fderiv ℝ (fun y => ψ y • n) (g x) = _ := (hp.smul_const n).fderiv
  change LinearMap.trace ℝ _ (S.val.comp (fderiv ℝ (fun y => ψ y • n) (g x))).toLinearMap = _
  rw [hX]
  have hmul : (S.val.comp ((fderiv ℝ ψ (g x)).smulRight n)).toLinearMap =
      (fderiv ℝ ψ (g x)).toLinearMap.smulRight (S.val n) := by
    ext1 y
    simp
  rw [hmul, LinearMap.trace_smulRight, projected_vertical hn ho
    ((hu.contDiffAt hx').differentiableAt one_ne_zero) S hS]
  change ((fderiv ℝ ψ (g x)).comp (fderiv ℝ g x)) _ = _
  rw [← hφ.fderiv, grad_eval, real_inner_smul_right, real_inner_comm (grad u x) (grad φ x)]
  change _ = ⟪(scale (grad u x))⁻¹ • grad u x,grad φ x⟫_ℝ / _
  rw [real_inner_smul_left]
  ring

lemma stationary_integral {U M : Set (E (m+1))} {V : Varifold U m}
    {T : E (m+1) → G (m+1) m} (hr : V.Represents M (fun _ => 1) T)
    (hv : V.Stationary) (X : VariationTest U) :
    (∫ y in M, tangentialDiv (T y) X.val y ∂H m) = 0 := by
  have hh := hv X
  have hm := hr.1.2.2.2.2.1
  have he : surfaceWeight m M (fun _ : U => 1) = surfaceMeasure U m M := by
    unfold surfaceWeight
    simp only [ENNReal.ofReal_one]
    exact withDensity_one
  let tr : (E (m+1) →L[ℝ] E (m+1)) →ₗ[ℝ] ℝ :=
    { toFun := fun A => LinearMap.trace ℝ _ A.toLinearMap
      map_add' := fun A B => by change LinearMap.trace ℝ _ (A.toLinearMap + B.toLinearMap) = _
                                rw [map_add]
      map_smul' := fun c A => by change LinearMap.trace ℝ _ (c • A.toLinearMap) = _
                                 rw [map_smul]; rfl }
  have hc : Continuous (fun z : GrassmannBundle U m =>
      tangentialDiv z.2 X.val z.1.val) := by
    apply tr.continuous_of_finiteDimensional.comp
      (f := fun z : GrassmannBundle U m => z.2.val.comp (fderiv ℝ X.val z.1.val))
    exact (continuous_subtype_val.comp continuous_snd).clm_comp
      ((X.property.1.continuous_fderiv one_ne_zero).comp
        (continuous_subtype_val.comp continuous_fst))
  rw [Varifold.firstVariation, hr.2, tangentGraphMeasure, he,
    integral_map (show AEMeasurable (fun x : U => (x,T x.val)) (surfaceMeasure U m M) from aemeasurable_id.prodMk hm) hc.aestronglyMeasurable] at hh
  unfold surfaceMeasure at hh
  rw [integral_subtype_comap V.property.1.measurableSet
      (fun y => tangentialDiv (T y) X.val y),
    Measure.restrict_restrict V.property.1.measurableSet,
    Set.inter_eq_self_of_subset_right hr.1.1] at hh
  exact hh

lemma vertical_test {D : Disk m} (hu : ContDiffOn ℝ 1 u D.domain)
    (ho : ∀ v, ⟪ι v,n⟫_ℝ = 0) {U : Set (E (m+1))} (hU : IsOpen U)
    (hs : parametrization b ι n u '' D.domain ⊆ U)
    {φ : E m → ℝ} (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (hd : tsupport φ ⊆ D.domain) :
    ∃ ψ : E (m+1) → ℝ, ContDiff ℝ 1 ψ ∧
      Set.EqOn (ψ ∘ parametrization b ι n u) φ D.domain ∧
      HasCompactSupport (fun y => ψ y • n) ∧ tsupport (fun y => ψ y • n) ⊆ U := by
  let g := parametrization b ι n u
  have hK : IsCompact (g '' tsupport φ) :=
    IsCompact.image_of_continuousOn hk ((graph_contDiff hu).continuousOn.mono hd)
  obtain ⟨z,hz,hzk,hzu,_,hone⟩ := cutoff_exists hK hU ((Set.image_mono hd).trans hs)
  let ψ := fun y => z y * φ (base b ι y)
  have ht : tsupport (fun y => ψ y • n) ⊆ tsupport z := by
    apply closure_minimal _ (isClosed_tsupport z)
    intro y hy
    apply subset_closure
    exact show z y ≠ 0 from fun he => hy (by simp [ψ,he])
  refine ⟨ψ,hz.mul (hc.comp ?_),?_,hzk.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans hzu⟩
  · unfold base
    fun_prop
  · intro x _
    simp only [Function.comp_apply,ψ,base_graph ho]
    by_cases hx : x ∈ tsupport φ
    · rw [hone _ (Set.mem_image_of_mem g hx), one_mul]
    · rw [show φ x = 0 from by_contra fun h => hx (subset_tsupport φ h), mul_zero]

open scoped ENNReal
lemma graph_multiplicity {D : Disk m} {g : E m → E (m+1)} (hi : Function.Injective g)
    {f : E m → ℝ} {F : E (m+1) → ℝ} (he : ∀ x ∈ D.domain, f x = F (g x)) :
    signedMultiplicity D.domain g f = (g '' D.domain).indicator F := by
  classical
  funext y
  have h (a : ℝ → ℝ≥0∞) :
      weightedMultiplicity D.domain g (fun x => a (f x)) y =
      (g '' D.domain).indicator (fun z => a (F z)) y := by
    unfold weightedMultiplicity
    rw [← ENNReal.tsum_eq_iSup_sum]
    by_cases hy : y ∈ g '' D.domain
    · rw [Set.indicator_of_mem hy]
      obtain ⟨x,hx,rfl⟩ := hy
      let z : fiber D.domain g (g x) := ⟨x,hx,rfl⟩
      rw [tsum_eq_single z]
      · exact congrArg a (he x hx)
      · intro w hw
        exact (hw (Subtype.ext (hi w.property.2))).elim
    · rw [Set.indicator_of_notMem hy]
      have : IsEmpty (fiber D.domain g y) := ⟨fun w => hy ⟨w.val,w.property⟩⟩
      simp
  unfold signedMultiplicity
  rw [h (fun t => ENNReal.ofReal |t|), h (fun t => ENNReal.ofReal t),
    h (fun t => ENNReal.ofReal (-t))]
  by_cases hy : y ∈ g '' D.domain
  · simp only [Set.indicator_of_mem hy, ENNReal.ofReal_lt_top, ite_true]
    rcases le_total 0 (F y) with hp|hp
    · rw [ENNReal.toReal_ofReal hp, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hp)]; simp
    · rw [ENNReal.toReal_ofReal (neg_nonneg.mpr hp), ENNReal.ofReal_eq_zero.mpr hp]; simp
  · simp [hy]

theorem vertical : verticalSpec := by
  intro m D u hu hstat φ hc hk hd
  obtain ⟨b,ι,n,hn,ho,U,V,T,hr,hS,hv⟩ := hstat
  let g := parametrization b ι n u
  obtain ⟨ψ,hψ,he,hk',hs⟩ := vertical_test hu ho V.property.1 hr.1.1 hc hk hd
  let X : VariationTest U := ⟨fun y => ψ y • n,hψ.smul contDiff_const,hk',hs⟩
  let F := fun y => tangentialDiv (T y) X.val y
  let integrand := fun x => ⟪flux (grad u x),grad φ x⟫_ℝ
  let f := fun x => integrand x / scale (grad u x)
  have hf (x) (hx : x ∈ D.domain) : f x = F (g x) :=
    (vertical_div hu hn ho hψ he x hx _ (hS x hx)).symm
  have hi : Function.Injective g := Function.LeftInverse.injective
    (show Function.LeftInverse (base b ι) g from fun x => base_graph ho x)
  have hg : ContDiffOn ℝ 1 g D.domain := graph_contDiff hu
  have hD : IsOpen D.domain := Metric.isOpen_ball
  have hj (x) (hx : x ∈ D.domain) : columnJacobianAt g x = scale (grad u x) := by
    have hx' := hD.mem_nhds hx
    rw [columnJacobianAt, if_pos ((hg.contDiffAt hx').differentiableAt one_ne_zero)]
    exact graph_jacobian hn ho ((hu.contDiffAt hx').differentiableAt one_ne_zero)
  have hgr : ContinuousOn (grad u) D.domain := fun x hx =>
    (grad_cont (hu.contDiffAt (hD.mem_nhds hx))).continuousWithinAt
  have hgp : Continuous (grad φ) := continuous_iff_continuousAt.mpr fun _ => grad_cont hc.contDiffAt
  have hcI : ContinuousOn integrand D.domain :=
    (flux_smooth.continuous.comp_continuousOn hgr).inner hgp.continuousOn
  have hsc : Continuous (scale (m := m)) := by unfold scale; fun_prop
  have hcf : ContinuousOn f D.domain :=
    hcI.div (hsc.comp_continuousOn hgr) (fun x _ => (scale_pos _).ne')
  have hInt : Integrable (fun x => |integrand x|) volume := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
    · exact ContinuousOn.integrableOn_compact hk (hcI.abs.mono hd)
    · intro x hx
      by_contra h
      exact hx (by simp [integrand,grad_off h])
  have hi' : Integrable (fun x => |f x| * columnJacobianAt g x) ((euclideanVolume m).restrict D.domain) := by
    apply hInt.integrableOn.congr
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    dsimp only [f]
    rw [hj _ hx,abs_div,abs_of_pos (scale_pos _), div_mul_cancel₀ _ (scale_pos _).ne']
  have ha := (A056.Area.signed D.dim_pos (Nat.le_succ m) hD
    (hg.locallyLipschitzOn (convex_ball _ _)) (hcf.aemeasurable hD.measurableSet) hi').2.2
  rw [graph_multiplicity hi hf, integral_indicator₀ hr.1.2.1, stationary_integral hr hv X] at ha
  refine Eq.trans ?_ ha
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
  dsimp only [f]
  rw [hj _ hx, div_mul_cancel₀ _ (scale_pos _).ne']
end Graph
end A056.StationaryGraph
