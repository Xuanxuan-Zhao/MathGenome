import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.HessianCongruence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open scoped ContDiff
open Metric Filter Topology
noncomputable section
namespace JointExpansions.AN15
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem analyticSquareRoot (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ R : Op E → Op E, AnalyticAt ℝ R 1 ∧ R 1 = 1 ∧
      (∀ᶠ A in 𝓝 (1 : Op E), R A * R A = A) := by
  let := FiniteDimensional.complete ℝ E
  let F : Op E → Op E := fun A => A.comp A
  let D := (LinearEquiv.smulOfNeZero ℝ (Op E) 2 two_ne_zero).toContinuousLinearEquiv
  have hf : ContDiffAt ℝ ω F 1 := contDiffAt_id.clm_comp contDiffAt_id
  have hd : HasFDerivAt F D.toContinuousLinearMap 1 := by
    have h := hasFDerivAt_id (𝕜 := ℝ) (1 : Op E)
    convert h.clm_comp h using 1
    · rfl
    ext A x
    change ((2 : ℝ) • A) x = A x + A x
    rw [two_smul]
    rfl
  have h0 : (ω : ℕ∞ω) ≠ 0 := by simp
  have e : F 1 = 1 := by ext; rfl
  refine ⟨hf.localInverse hd h0, ?_, ?_, ?_⟩
  · simpa only [e] using (hf.to_localInverse hd h0).analyticAt
  · simpa only [e] using hf.localInverse_apply_image hd h0
  · have h := (hf.hasStrictFDerivAt' hd h0).eventually_right_inverse
    rw [e] at h
    exact h

private theorem realNorm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) : ‖(2 : ℝ) • x‖ = ‖(2 : ℝ)‖ * ‖x‖ := norm_smul _ _

omit [FiniteDimensional ℝ E] in
theorem squareRootCongruence (H S : Form E) (B : Op E)
    (hs : ∀ x y, H x y = H y x) (ht : ∀ x y, S x y = S y x)
    (hb : ‖B - 1‖ < 1) (he : ∀ x y, H (B (B x)) y = S x y) :
    ∀ x y, H (B x) (B y) = S x y := by
  let D := H.comp B - (H.comp B).flip
  let L := D.comp (B - 1)
  have eq : (2 : ℝ) • D = L.flip - L := by
    ext x y
    simp only [D, L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      sub_apply, one_apply_eq_self, map_sub,
      smul_apply, smul_eq_mul, he]
    rw [ht y x, hs (B y) (B x)]
    ring
  have hd : D = 0 := by
    by_contra hn
    have h := norm_sub_le L.flip L
    rw [← eq, realNorm D, ContinuousLinearMap.opNorm_flip] at h
    norm_num at h
    have hl : ‖L‖ < ‖D‖ := (D.opNorm_comp_le (B - 1)).trans_lt
      (mul_lt_of_lt_one_right (norm_pos_iff (a := D) |>.mpr hn) hb)
    linarith
  intro x y
  have hh := DFunLike.congr_fun (DFunLike.congr_fun hd (B x)) y
  change H (B (B x)) y - H (B y) (B x) = 0 at hh
  rw [he, hs (B y)] at hh
  exact (sub_eq_zero.mp hh).symm

open Set MeasureTheory

variable {f : E → ℝ} {z : E}
private theorem integralEval {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : ℝ → X →L[ℝ] Y)
    (hg : ContinuousOn g (uIcc 0 1)) (x : X) :
    (∫ t in (0 : ℝ)..1, g t) x = ∫ t in (0 : ℝ)..1, g t x :=
  ContinuousLinearMap.intervalIntegral_apply hg.intervalIntegrable x


omit [FiniteDimensional ℝ E] in
theorem averaged_apply (hf : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (t • z))
    (u v : E) :
    averaged f z u v = 2 * ∫ t in (0 : ℝ)..1, (1-t) * hess f (t • z) u v := by
  have hc : ContinuousOn (fun t : ℝ => (1-t) • hess f (t • z)) (uIcc 0 1) := by
    refine (continuousOn_const.sub continuousOn_id).smul ?_
    intro t ht
    have h : ContDiffAt ℝ ∞ (hess f) (t • z) :=
      ((hf t ht).fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
    exact (h.continuousAt.comp (f := fun s : ℝ => s • z) (continuousAt_id.smul continuousAt_const)).continuousWithinAt
  unfold averaged
  simp only [smul_apply, smul_eq_mul]
  rw [integralEval _ hc u, integralEval _ (hc.clm_apply continuousOn_const) v]
  simp only [smul_apply, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
theorem averaged_symm (hf : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (t • z))
    (u v : E) : averaged f z u v = averaged f z v u := by
  rw [averaged_apply hf, averaged_apply hf]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  exact congrArg ((1-t) * ·) ((hf t ht).isSymmSndFDerivAt (by simp) u v)

omit [FiniteDimensional ℝ E] in
theorem centeredTaylor (hf : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (t • z))
    (h0 : fderiv ℝ f 0 = 0) : f z - f 0 = (1/2 : ℝ) * averaged f z z z := by
  let g := fun t : ℝ => f (t • z) + (1-t) * fderiv ℝ f (t • z) z
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g ((1-t) * hess f (t • z) z z) t := by
    intro t ht
    have hl : HasDerivAt (fun s : ℝ => s • z) z t := by
      simpa using (hasDerivAt_id' t).smul_const z
    have h := ((hf t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl
    have h' := (((hf t ht).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hl
    convert h.add (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul
      (h'.clm_apply (hasDerivAt_const t z))) using 1
    · rfl
    simp [hess]
  have hc : ContinuousOn (fun t : ℝ => (1-t) * hess f (t • z) z z) (uIcc 0 1) := by
    refine (continuousOn_const.sub continuousOn_id).mul
      ((ContinuousOn.clm_apply ?_ continuousOn_const).clm_apply continuousOn_const)
    intro t ht
    have h : ContDiffAt ℝ ∞ (hess f) (t • z) :=
      ((hf t ht).fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
    exact (h.continuousAt.comp (f := fun s : ℝ => s • z) (continuousAt_id.smul continuousAt_const)).continuousWithinAt
  rw [averaged_apply hf, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [g, h0]

theorem averaged_zero (f : E → ℝ) : averaged f 0 = hess f 0 := by
  let := FiniteDimensional.complete ℝ E
  have h : (∫ t in (0 : ℝ)..1, 1-t) = 1/2 := by
    rw [intervalIntegral.integral_sub (g := fun t => t) intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _)]
    norm_num [integral_id]
  have aux {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (x : X) :
      (2 : ℝ) • (∫ t in (0 : ℝ)..1, (1-t) • x) = x := by
    rw [intervalIntegral.integral_smul_const, h, smul_smul]
    norm_num
  simp only [averaged, smul_zero]
  exact aux _

omit [FiniteDimensional ℝ E] in
theorem normalized_center (hf : RegularCenter f) :
    (hess f 0).inverse.comp (hess f 0) = 1 := by
  obtain ⟨e, he⟩ := hf.2.2
  rw [← he, ContinuousLinearMap.inverse_equiv]
  ext
  simp

theorem represents_near_identity {R : Op E → Op E} (ha : AnalyticAt ℝ R 1) (h1 : R 1 = 1)
    (hr : ∀ᶠ A in 𝓝 (1 : Op E), R A * R A = A) :
    ∀ᶠ A in 𝓝 (1 : Op E), ContDiffAt ℝ ∞ R A ∧
      ∀ (f : E → ℝ) (z : E), RegularCenter f →
      (∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (t • z)) →
      (hess f 0).inverse.comp (averaged f z) = A → Represents R f z := by
  let := FiniteDimensional.complete ℝ E
  have hb : ∀ᶠ A in 𝓝 (1 : Op E), ‖R A - 1‖ < 1 :=
    (ha.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simp [h1]))
  filter_upwards [ha.eventually_analyticAt, hr, hb] with A han he hB
  refine ⟨han.contDiffAt, ?_⟩
  intro f z hc hf hn
  refine ⟨centeredTaylor hf hc.1, ?_⟩
  unfold factor
  rw [hn]
  apply squareRootCongruence _ _ _ hc.2.1 (averaged_symm hf) hB
  intro x y
  change hess f 0 ((R A * R A) x) y = _
  rw [he, ← hn]
  obtain ⟨e, ee⟩ := hc.2.2
  rw [← ee, ContinuousLinearMap.inverse_equiv]
  simp

section Integration
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set E}
def segmentD (F : E → ℝ → Y) (x : E) (t : ℝ) := fderiv ℝ (fun y => F y t) x

omit [FiniteDimensional ℝ E] in
theorem segmentD_smooth {F : E → ℝ → Y}
    (hf : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry F) (x,t)) :
    ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry (segmentD F)) (x,t) := by
  intro x hx t ht
  refine ContDiffAt.fderiv (f := fun p : E × ℝ => fun y => F y p.2)
    (g := Prod.fst) (n := ∞) ?_ contDiffAt_fst (by simp)
  exact (hf x hx t ht).comp _ (g := Function.uncurry F)
    (f := fun w : (E × ℝ) × E => (w.2,w.1.2)) (by fun_prop)

omit [FiniteDimensional ℝ E] in
theorem segment_cont {F : E → ℝ → Y}
    (hf : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry F) (x,t))
    {x : E} (hx : x ∈ U) : ContinuousOn (F x) (Icc (0 : ℝ) 1) := by
  intro t ht
  exact ((hf x hx t ht).continuousAt.comp (f := fun s => (x,s))
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem segment_hasDeriv {F : E → ℝ → Y} (hu : IsOpen U)
    (hf : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry F) (x,t))
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, F y t)
      (∫ t in (0 : ℝ)..1, segmentD F x t) x := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds hx)
  have hd := segmentD_smooth hf
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (f := Function.uncurry (segmentD F)) (fun p hp =>
      (hd _ (hs hp.1) _ hp.2).continuousAt.continuousWithinAt)
  have sub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F := F) (F' := segmentD F)
    (bound := fun _ => C) (closedBall_mem_nhds x hr) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hu.mem_nhds hx] with y hy
    exact ((segment_cont hf hy).mono sub).aestronglyMeasurable measurableSet_uIoc
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact segment_cont hf hx
  · exact ((segment_cont hd hx).mono sub).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact fun y hy => hC (y,t) ⟨hy,sub ht⟩
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    intro y hy
    have hh : ContDiffAt ℝ ∞ (fun w => F w t) y :=
      (hf y (hs hy) t (sub ht)).comp y (f := fun w => (w,t)) (by fun_prop)
    exact (hh.differentiableAt (by simp)).hasFDerivAt

theorem segment_smooth {F : E → ℝ → Y} (hu : IsOpen U)
    (hf : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry F) (x,t)) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in (0 : ℝ)..1, F y t) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing Y with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (segment_hasDeriv hu hf hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hu]
    refine ⟨fun x hx => (segment_hasDeriv hu hf hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (ih (segmentD_smooth hf)).congr fun x hx => (segment_hasDeriv hu hf hx).fderiv
theorem weighted_smooth {F : E → ℝ → Y} (hu : IsOpen U)
    (hf : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry F) (x,t)) :
    ContDiffOn ℝ ∞ (fun y => (2 : ℝ) • ∫ t in (0 : ℝ)..1, (1-t) • F y t) U := by
  refine (contDiffOn_const (c := (2 : ℝ))).smul (segment_smooth
    (F := fun z t => (1-t) • F z t) hu ?_)
  intro z hz t ht
  exact ((contDiffAt_const (c := (1 : ℝ))).sub contDiffAt_snd).smul (hf z hz t ht)
end Integration

omit [FiniteDimensional ℝ E] in
theorem segment_ball {a t : ℝ} (hz : z ∈ ball (0 : E) a) (ht : t ∈ Icc (0 : ℝ) 1) :
    t • z ∈ ball (0 : E) a := by
  simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at *
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) ht.2) hz

theorem averaged_smooth {a : ℝ} (hf : ContDiffOn ℝ ∞ f (ball 0 a)) :
    ContDiffOn ℝ ∞ (averaged f) (ball 0 a) := by
  refine weighted_smooth (F := fun z t => hess f (t • z)) isOpen_ball ?_
  intro z hz t ht
  have hh : ContDiffAt ℝ ∞ (hess f) (t • z) :=
    ((hf.contDiffAt (isOpen_ball.mem_nhds (segment_ball hz ht))).fderiv_right
      (m := ∞) (by simp)).fderiv_right (by simp)
  exact (hh.comp _ (f := fun p : E × ℝ => p.2 • p.1) (by fun_prop))

theorem localCongruence {R : Op E → Op E} (ha : AnalyticAt ℝ R 1) (h1 : R 1 = 1)
    (hr : ∀ᶠ A in 𝓝 (1 : Op E), R A * R A = A)
    (hf : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ f x) (hc : RegularCenter f) :
    ∃ r > 0, WorksOn R f r := by
  obtain ⟨a,ha',hs⟩ := Metric.eventually_nhds_iff.mp hf
  have h : ContDiffOn ℝ ∞ f (ball 0 a) :=
    fun _ hx => (hs hx).contDiffWithinAt
  let A := fun z => (hess f 0).inverse.comp (averaged f z)
  have hA : ContDiffOn ℝ ∞ A (ball 0 a) :=
    contDiffOn_const.clm_comp (averaged_smooth h)
  have ht : Tendsto A (𝓝 0) (𝓝 1) := by
    have hh := (hA.contDiffAt (ball_mem_nhds _ ha')).continuousAt.tendsto
    simpa only [A, averaged_zero, normalized_center hc] using hh
  obtain ⟨r,hpos,hr'⟩ := Metric.eventually_nhds_iff.mp
    ((ht.eventually (represents_near_identity ha h1 hr)).and (ball_mem_nhds _ ha'))
  refine ⟨r,hpos,averaged_zero f,by rw [factor, averaged_zero, normalized_center hc, h1],?_,?_⟩
  · intro z hz
    obtain ⟨⟨hd,_⟩, hz'⟩ := hr' hz
    exact (hd.comp z (hA.contDiffAt (isOpen_ball.mem_nhds hz'))).contDiffWithinAt
  · intro z hz
    obtain ⟨⟨_,hd⟩, hz'⟩ := hr' hz
    apply hd f z hc _ rfl
    intro t ht'
    rw [uIcc_of_le zero_le_one] at ht'
    exact hs (segment_ball hz' ht')

section Parameters
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] in
theorem partial_smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : P → E → Y} {x : P × E} (hg : ContDiffAt ℝ ∞ (Function.uncurry g) x) :
    ContDiffAt ℝ ∞ (fun w : P × E => fderiv ℝ (g w.1) w.2) x := by
  refine ContDiffAt.fderiv (f := fun w : P × E => g w.1)
    (g := Prod.snd) (n := ∞) ?_ contDiffAt_snd (by simp)
  exact hg.comp (x,x.2) (g := Function.uncurry g) (f := fun w : (P × E) × E => (w.1.1,w.2)) (by fun_prop)

theorem joint_average {g : P → E → ℝ} {V : Set P} {a : ℝ} (hv : IsOpen V)
    (hg : ∀ x ∈ V ×ˢ ball (0 : E) a, ContDiffAt ℝ ∞ (Function.uncurry g) x) :
    ContDiffOn ℝ ∞ (fun x : P × E => averaged (g x.1) x.2) (V ×ˢ ball (0 : E) a) := by
  refine weighted_smooth (E := P × E) (Y := Form E) (U := V ×ˢ ball (0 : E) a) (F := fun x t => hess (g x.1) (t • x.2)) (hv.prod isOpen_ball) ?_
  intro x hx t ht
  have hh := partial_smooth (g := fun q => fderiv ℝ (g q))
    (partial_smooth (hg (x.1,t • x.2) ⟨hx.1,segment_ball hx.2 ht⟩))
  exact hh.comp (x,t) (f := fun w : (P × E) × ℝ => (w.1.1,w.2 • w.1.2)) (by fun_prop)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] [NormedSpace ℝ E] [NormedSpace ℝ P] in
private theorem rectangle {p : P} {Q : P × E → Prop} (h : ∀ᶠ x in 𝓝 (p, (0 : E)), Q x) :
    ∃ V ∈ 𝓝 p, IsOpen V ∧ ∃ r > 0, ∀ x ∈ V ×ˢ ball (0 : E) r, Q x := by
  obtain ⟨u,hu,v,hv,hs⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨V,hV,ho,hp⟩ := _root_.mem_nhds_iff.mp hu
  obtain ⟨r,hr,hs'⟩ := Metric.mem_nhds_iff.mp hv
  exact ⟨V,ho.mem_nhds hp,ho,r,hr,fun _ hx => hs ⟨hV hx.1,hs' hx.2⟩⟩

theorem paramCongruence {R : Op E → Op E} (ha : AnalyticAt ℝ R 1) (h1 : R 1 = 1)
    (hr : ∀ᶠ A in 𝓝 (1 : Op E), R A * R A = A)
    {p : P} {g : P → E → ℝ}
    (hg : ∀ᶠ x in 𝓝 (p, (0 : E)), ContDiffAt ℝ ∞ (Function.uncurry g) x)
    (hcrit : ∀ᶠ q in 𝓝 p, fderiv ℝ (g q) 0 = 0) (hc : RegularCenter (g p)) :
    ∃ U ∈ 𝓝 p, ∃ r > 0, (∀ q ∈ U, WorksOn R (g q) r) ∧
      ContDiffOn ℝ ∞ (fun x : P × E => factor R (g x.1) x.2) (U ×ˢ ball 0 r) := by
  let := FiniteDimensional.complete ℝ E
  obtain ⟨V,hv,ho,a,ha',hs⟩ := rectangle hg
  have hav := joint_average ho hs
  let H := fun q => hess (g q) 0
  have hH : ∀ q ∈ V, ContDiffAt ℝ ∞ H q := by
    intro q hq
    have hh := hav.contDiffAt ((ho.prod isOpen_ball).mem_nhds
      (show (q,(0 : E)) ∈ V ×ˢ ball 0 a from ⟨hq,mem_ball_self ha'⟩))
    have h := hh.comp q (f := fun w => (w,(0 : E))) (by fun_prop)
    simpa only [Function.comp_def, averaged_zero, H] using h
  have hi : (H p).IsInvertible := hc.2.2
  have he := (hH p (mem_of_mem_nhds hv)).continuousAt.eventually hi.eventually_nhds
  let A := fun x : P × E => (H x.1).inverse.comp (averaged (g x.1) x.2)
  have hx : ∀ᶠ x in 𝓝 (p, (0 : E)), ContDiffAt ℝ ∞ A x ∧ RegularCenter (g x.1) ∧
      ContDiffAt ℝ ∞ (g x.1) x.2 := by
    filter_upwards [prod_mem_nhds hv (ball_mem_nhds (0 : E) ha'),
      continuousAt_fst.eventually (he.and hcrit)] with x hm hx
    have hh := hav.contDiffAt ((ho.prod isOpen_ball).mem_nhds hm)
    have hl : ContDiffAt ℝ ∞ (g x.1) x.2 :=
      (hs x hm).comp x.2 (f := fun z => (x.1,z)) (by fun_prop)
    have hl0 : ContDiffAt ℝ ∞ (g x.1) 0 :=
      (hs (x.1,0) ⟨hm.1,mem_ball_self ha'⟩).comp (0 : E) (f := fun z => (x.1,z)) (by fun_prop)
    refine ⟨?_,⟨hx.2,hl0.isSymmSndFDerivAt (by simp),hx.1⟩,hl⟩
    exact (hx.1.contDiffAt_map_inverse.comp x
      ((hH x.1 hm.1).comp x contDiffAt_fst)).clm_comp hh
  have ht : Tendsto A (𝓝 (p,0)) (𝓝 1) := by
    have h := hx.self_of_nhds.1.continuousAt.tendsto
    simpa only [A,H,averaged_zero,normalized_center hc] using h
  obtain ⟨U,hu,huo,r,hpos,hh⟩ := rectangle
    (hx.and (ht.eventually (represents_near_identity ha h1 hr)))
  have hb : ∀ x ∈ U ×ˢ ball (0 : E) r, ContDiffAt ℝ ∞
      (fun y : P × E => factor R (g y.1) y.2) x :=
    fun x h => (hh x h).2.1.comp x (hh x h).1.1
  refine ⟨U,hu,r,hpos,?_,fun x h => (hb x h).contDiffWithinAt⟩
  intro q hq
  have hq' := (hh (q,0) ⟨hq,mem_ball_self hpos⟩).1.2.1
  refine ⟨averaged_zero _,by rw [factor, averaged_zero, normalized_center hq', h1],?_,?_⟩
  · intro z hz
    exact ((hb (q,z) ⟨hq,hz⟩).comp z (f := fun w => (q,w)) (by fun_prop)).contDiffWithinAt
  · intro z hz
    apply (hh (q,z) ⟨hq,hz⟩).2.2 _ _ hq' _ rfl
    intro t ht'
    rw [uIcc_of_le zero_le_one] at ht'
    exact (hh (q,t • z) ⟨hq,segment_ball hz ht'⟩).1.2.2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ P] in
theorem translated_smooth {p : P} {c : P → E} {φ : P × E → ℝ}
    (hc : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ c q)
    (hf : ∀ᶠ x in 𝓝 (p,c p), ContDiffAt ℝ ∞ φ x) :
    ∀ᶠ x in 𝓝 (p,(0 : E)), ContDiffAt ℝ ∞
      (Function.uncurry (fun q z => φ (q,c q + z))) x := by
  let T := fun x : P × E => (x.1,c x.1 + x.2)
  have h : ∀ᶠ x in 𝓝 (p,(0 : E)), ContDiffAt ℝ ∞ T x := by
    filter_upwards [continuousAt_fst.eventually hc] with x hx
    exact contDiffAt_fst.prodMk ((hx.comp x contDiffAt_fst).add contDiffAt_snd)
  have ht : Tendsto T (𝓝 (p,0)) (𝓝 (p,c p)) := by
    simpa only [T,add_zero] using h.self_of_nhds.continuousAt.tendsto
  filter_upwards [h, ht.eventually hf] with x hx hy
  exact hy.comp x hx
end Parameters

section Bounds
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem radialBound {a C : ℝ} {g : E → Y} (hg : ∀ x ∈ ball (0 : E) a, ContDiffAt ℝ ∞ g x)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw' : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ 1)
    (n : ℕ) (hb : ∀ x ∈ ball (0 : E) a, ‖iteratedFDeriv ℝ n g x‖ ≤ C)
    (hz : z ∈ ball (0 : E) a) :
    ‖iteratedFDeriv ℝ n (fun x => ∫ t in (0 : ℝ)..1, w t • g (t • x)) z‖ ≤ C := by
  induction n generalizing Y w with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    suffices h : ∀ t ∈ uIoc (0 : ℝ) 1, ‖w t • g (t • z)‖ ≤ C by
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const h
    rw [uIoc_of_le zero_le_one]
    intro t ht
    have ht' := Ioc_subset_Icc_self ht
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw' t ht')).trans
      (by simpa only [norm_iteratedFDeriv_zero] using hb _ (segment_ball hz ht'))
  | succ n ih =>
    let F := fun x : E => fun t : ℝ => w t • g (t • x)
    have hf : ∀ x ∈ ball (0 : E) a, ∀ t ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ ∞ (Function.uncurry F) (x,t) := by
      intro x hx t ht
      exact (hw.contDiffAt.comp (x,t) contDiffAt_snd).smul
        ((hg _ (segment_ball hx ht)).comp (x,t) (f := fun p : E × ℝ => p.2 • p.1) (by fun_prop))
    have eq : fderiv ℝ (fun x => ∫ t in (0 : ℝ)..1, F x t) =ᶠ[𝓝 z]
        (fun x => ∫ t in (0 : ℝ)..1, (w t * t) • fderiv ℝ g (t • x)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with x hx
      rw [(segment_hasDeriv isOpen_ball hf hx).fderiv]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro t ht
      have hl := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul t
      have hd := ((hg _ (segment_ball hx ht)).differentiableAt (by simp)).hasFDerivAt
      have h := (hd.comp x (f := fun y => t • y) hl).const_smul (w t)
      exact h.fderiv.trans (by ext; simp [smul_smul])
    rw [← norm_iteratedFDeriv_fderiv, (eq.iteratedFDeriv ℝ n).eq_of_nhds]
    apply ih (g := fderiv ℝ g) (w := fun t => w t * t)
    · exact fun x hx => (hg x hx).fderiv_right (by simp)
    · exact hw.mul contDiff_id
    · intro t ht
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw' t ht)).trans (by simpa [abs_of_nonneg ht.1] using ht.2)
    · intro x hx
      rw [norm_iteratedFDeriv_fderiv]
      exact hb x hx

theorem weightedBound {a C : ℝ} {g : E → Y} (hg : ∀ x ∈ ball (0 : E) a, ContDiffAt ℝ ∞ g x)
    (n : ℕ) (hb : ∀ x ∈ ball (0 : E) a, ‖iteratedFDeriv ℝ n g x‖ ≤ C)
    (hz : z ∈ ball (0 : E) a) :
    ‖iteratedFDeriv ℝ n (fun x => (2 : ℝ) • ∫ t in (0 : ℝ)..1, (1-t) • g (t • x)) z‖ ≤ 2*C := by
  let J := fun x : E => ∫ t in (0 : ℝ)..1, (1-t) • g (t • x)
  have hj : ContDiffOn ℝ ∞ J (ball 0 a) := by
    refine segment_smooth (F := fun x t => (1-t) • g (t • x)) isOpen_ball ?_
    intro x hx t ht
    exact ((contDiffAt_const (c := (1 : ℝ))).sub contDiffAt_snd).smul
      ((hg _ (segment_ball hx ht)).comp (x,t) (f := fun p : E × ℝ => p.2 • p.1) (by fun_prop))
  change ‖iteratedFDeriv ℝ n ((2 : ℝ) • J) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply
    ((hj.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp)), norm_smul]
  norm_num
  have h := radialBound hg (w := fun t => 1-t) (by fun_prop) (by
    intro t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact sub_le_self _ ht.1) n hb hz
  exact h

def normalized (f : E → ℝ) (z : E) := (hess f 0).inverse.comp (averaged f z)

omit [FiniteDimensional ℝ E] in
theorem leftBound {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : E → X →L[ℝ] Y} {T : Y →L[ℝ] Z}
    {D C : ℝ} (hd : ‖T‖ ≤ D) (hg : ContDiffAt ℝ ∞ g z)
    {n : ℕ} (hw : ‖iteratedFDeriv ℝ n g z‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun x => T.comp (g x)) z‖ ≤ D*C := by
  let L := ContinuousLinearMap.compL ℝ X Y Z T
  have hl : ‖L‖ ≤ D :=
    ContinuousLinearMap.opNorm_le_bound L ((norm_nonneg _).trans hd) fun A =>
      (T.opNorm_comp_le A).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg A))
  exact (L.norm_iteratedFDeriv_comp_left hg (n := n) (by simp)).trans
    (mul_le_mul hl hw (norm_nonneg _) ((norm_nonneg _).trans hd))

theorem normalizedBound {a C D : ℝ} (hf : ContDiffOn ℝ ∞ f (ball 0 a))
    (hd : ‖(hess f 0).inverse‖ ≤ D) (n : ℕ)
    (hb : ∀ x ∈ ball (0 : E) a, ‖iteratedFDeriv ℝ (n+1+1) f x‖ ≤ C)
    (hz : z ∈ ball (0 : E) a) :
    ‖iteratedFDeriv ℝ n (normalized f) z‖ ≤ D * (2*C) := by
  have hw : ‖iteratedFDeriv ℝ n (averaged f) z‖ ≤ 2*C := by
    apply weightedBound (g := hess f) _ n _ hz
    · intro x hx
      exact ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right
        (m := ∞) (by simp)).fderiv_right (by simp)
    · intro x hx
      rw [hess,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
      exact hb x hx
  exact leftBound hd ((averaged_smooth hf).contDiffAt (isOpen_ball.mem_nhds hz)) hw

private theorem finiteBound (C : ℕ → ℝ) (n : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ j ≤ n, C j ≤ D := by
  obtain ⟨d,hd⟩ := Finite.bddAbove_range (fun j : Fin (n+1) => C j.val)
  exact ⟨max 1 d,le_max_left _ _,fun j hj =>
    le_trans (hd (show C j ∈ range _ from ⟨⟨j,Nat.lt_succ_of_le hj⟩,rfl⟩)) (le_max_right _ _)⟩

omit [FiniteDimensional ℝ E] in
theorem uniformCompose [FiniteDimensional ℝ Y] {ι : Type} {A : ι → E → Y} {R : Y → Y}
    {b : Y} {r d : ℝ} (hs : ∀ y ∈ closedBall b d, ContDiffAt ℝ ∞ R y)
    (ha : ∀ i, ContDiffOn ℝ ∞ (A i) (ball 0 r))
    (hm : ∀ i, MapsTo (A i) (ball 0 r) (ball b d))
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ i, ∀ z ∈ ball (0 : E) r, ‖iteratedFDeriv ℝ n (A i) z‖ ≤ C)
    (n : ℕ) : ∃ C : ℝ, ∀ i, ∀ z ∈ ball (0 : E) r, ‖iteratedFDeriv ℝ n (R ∘ A i) z‖ ≤ C := by
  let := FiniteDimensional.proper ℝ Y
  have hR : ContDiffOn ℝ ∞ R (ball b d) :=
    fun y hy => (hs y (ball_subset_closedBall hy)).contDiffWithinAt
  have hC : ∀ k : ℕ, ∃ c : ℝ, ∀ y ∈ closedBall b d, ‖iteratedFDeriv ℝ k R y‖ ≤ c :=
    fun k => (isCompact_closedBall b d).exists_bound_of_continuousOn
      (fun y hy => ((hs y hy).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  choose c hc using hC
  choose e he using hb
  obtain ⟨C,_,hC'⟩ := finiteBound c n
  obtain ⟨D,hD,hD'⟩ := finiteBound e n
  refine ⟨n.factorial * C * D^n,fun i z hz => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen n isOpen_ball hz]
  apply norm_iteratedFDerivWithin_comp_le hR (ha i) (by simp) isOpen_ball.uniqueDiffOn
    isOpen_ball.uniqueDiffOn (hm i) hz
  · intro k hk
    rw [iteratedFDerivWithin_of_isOpen k isOpen_ball (hm i hz)]
    exact (hc k _ (ball_subset_closedBall (hm i hz))).trans (hC' k hk)
  · intro k hk hk'
    rw [iteratedFDerivWithin_of_isOpen k isOpen_ball hz]
    exact (he k i z hz).trans ((hD' k hk').trans (le_self_pow₀ hD (by omega)))

omit [FiniteDimensional ℝ E] in
theorem uniformRadius {ι : Type} {A : ι → E → Y} {b : Y} {a d : ℝ} (ha : 0 < a)
    (hd : 0 < d) (h0 : ∀ i, A i 0 = b)
    (hs : ∀ i, ContDiffOn ℝ ∞ (A i) (ball 0 a))
    (hb : ∃ C : ℝ, ∀ i, ∀ z ∈ ball (0 : E) a, ‖iteratedFDeriv ℝ 1 (A i) z‖ ≤ C) :
    ∃ r > 0, r ≤ a ∧ ∀ i, MapsTo (A i) (ball 0 r) (ball b d) := by
  obtain ⟨C,hC⟩ := hb
  have hp : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨min a (d / max 1 C),lt_min ha (div_pos hd hp),min_le_left _ _,?_⟩
  intro i z hz
  have hz' := ball_subset_ball (min_le_left a (d / max 1 C)) hz
  have h := (convex_ball (0 : E) a).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := A i)
    (fun x hx => ((hs i).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
    (C := C) (fun x hx => by simpa only [norm_iteratedFDeriv_one] using hC i x hx)
    (mem_ball_self ha) hz'
  rw [mem_ball, dist_eq_norm, ← h0 i]
  rw [mem_ball,dist_eq_norm] at hz
  exact h.trans_lt ((mul_le_mul_of_nonneg_right (le_max_right 1 C) (norm_nonneg _)).trans_lt
    ((lt_div_iff₀' hp).mp (lt_min_iff.mp hz).2))
end Bounds

theorem hessianCongruence : ExpectedCongruence := by
  intro E _ _ _
  obtain ⟨R,hR,h1,hr⟩ := analyticSquareRoot E
  refine ⟨R,hR,h1,hr,fun _ hf hc => localCongruence hR h1 hr hf hc,?_,?_⟩
  · intro ι f a ha hf hb hi
    obtain ⟨D,hd⟩ := hi
    let A := fun i => normalized (f i)
    have hA : ∀ i, ContDiffOn ℝ ∞ (A i) (ball 0 a) :=
      fun i => contDiffOn_const.clm_comp (averaged_smooth (hf i).1)
    have h0 : ∀ i, A i 0 = 1 := by
      intro i
      change normalized (f i) 0 = 1
      rw [normalized, averaged_zero, normalized_center (hf i).2]
    have hB : ∀ n : ℕ, ∃ C : ℝ, ∀ i, ∀ z ∈ ball (0 : E) a, ‖iteratedFDeriv ℝ n (A i) z‖ ≤ C := by
      intro n
      obtain ⟨C,hC⟩ := hb (n+1+1) (by omega)
      exact ⟨D * (2*C),fun i _ hz => normalizedBound (hf i).1 (hd i) n (hC i) hz⟩
    obtain ⟨d,hd',hs⟩ := nhds_basis_closedBall.mem_iff.mp (represents_near_identity hR h1 hr)
    obtain ⟨r,hpos,hle,hm⟩ := uniformRadius ha hd' h0 hA (hB 1)
    have sub : ball (0 : E) r ⊆ ball 0 a := ball_subset_ball hle
    have hS : ∀ x ∈ closedBall (1 : Op E) d, ContDiffAt ℝ ∞ R x :=
      fun _ hx => (hs hx).1
    refine ⟨r,hpos,hle,?_,uniformCompose hS (fun i => (hA i).mono sub) hm
      (fun n => by
        obtain ⟨C,hC⟩ := hB n
        exact ⟨C,fun i z hz => hC i z (sub hz)⟩)⟩
    intro i
    refine ⟨averaged_zero _,by rw [factor,averaged_zero,normalized_center (hf i).2,h1],?_,?_⟩
    · intro z hz
      exact ((hS _ (ball_subset_closedBall (hm i hz))).comp z
        ((hA i).contDiffAt (isOpen_ball.mem_nhds (sub hz)))).contDiffWithinAt
    · intro z hz
      apply (hs (ball_subset_closedBall (hm i hz))).2 _ _ (hf i).2 _ rfl
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact (hf i).1.contDiffAt (isOpen_ball.mem_nhds (segment_ball (sub hz) ht))
  · intro P _ _ _ p c φ hc hφ hcrit hcenter
    exact paramCongruence hR h1 hr (translated_smooth hc hφ) hcrit hcenter

end JointExpansions.AN15
