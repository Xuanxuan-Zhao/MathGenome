import Mathlib.Tactic.Linarith
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerParameterMorse
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.Ring

open Filter Topology ContDiff MeasureTheory Set
noncomputable section
namespace JointExpansions.AN19.BolkerParameterMorse

open ContinuousLinearMap
set_option maxHeartbeats 800000

section Integral
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set X} {g : X × ℝ → E}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] in
private theorem sliceCont (hg : ∀ x ∈ U, ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ ∞ g (x,t))
    {x : X} (hx : x ∈ U) : ContinuousOn (fun t => g (x,t)) (uIcc (0:ℝ) 1) :=
  fun t ht => ((hg x hx t ht).continuousAt.comp (continuousAt_const.prodMk_nhds
    continuousAt_id)).continuousWithinAt

private def dx (g : X × ℝ → E) (z : X × ℝ) :=
  (fderiv ℝ g z).comp (inl ℝ X ℝ)

private theorem intDiff (hU : IsOpen U)
    (hg : ∀ x ∈ U, ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ ∞ g (x,t))
    {x : X} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, g (y,t)) (∫ t in (0:ℝ)..1, dx g (x,t)) x := by
  have hd : ∀ y ∈ U, ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ ∞ (dx g) (y,t) :=
    fun y hy t ht => ((hg y hy t ht).fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_comp contDiffAt_const
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  let := FiniteDimensional.proper ℝ X
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x r).prod (isCompact_uIcc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    (f := dx g) (fun z hz => (hd _ (hsub hz.1) _ hz.2).continuousAt.continuousWithinAt)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => g (y,t)) (F' := fun y t => dx g (y,t)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds x hr) ?_ (sliceCont hg hx).intervalIntegrable
    ((sliceCont hd hx).mono uIoc_subset_uIcc |>.aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun t ht y hy => hC (y,t) ⟨hy,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const ?_
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact ((sliceCont hg hy).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun t ht y hy => ?_
    exact ((hg y (hsub hy) t (uIoc_subset_uIcc ht)).differentiableAt (by simp)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))

private theorem smoothInt (hU : IsOpen U)
    (hg : ∀ x ∈ U, ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ ∞ g (x,t)) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, g (y,t)) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing g with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (intDiff hU hg hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_fderiv_apply
      (fun x hx => (intDiff hU hg hx).differentiableAt.differentiableWithinAt) (by simp) ?_
    intro v
    have hd : ∀ y ∈ U, ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ ∞ (dx g) (y,t) :=
      fun y hy t ht => ((hg y hy t ht).fderiv_right (by simp : ∞ + 1 ≤ ∞)).clm_comp contDiffAt_const
    refine (ih (g := fun z => dx g z v)
      (fun y hy t ht => (hd y hy t ht).clm_apply contDiffAt_const)).congr ?_
    intro y hy
    rw [fderivWithin_of_isOpen hU hy, (intDiff hU hg hy).fderiv]
    exact ((apply ℝ E v).intervalIntegral_comp_comm (sliceCont hd hy).intervalIntegrable).symm
end Integral

private theorem inverseNear {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {f : X → X} {a : X}
    (hs : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ f x)
    (hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap a)
    (ha : f a = a) :
    ∃ e : OpenPartialHomeomorph X X, (⇑e = f) ∧ a ∈ e.source ∧
      (∀ᶠ y in 𝓝 a, ContDiffAt ℝ ∞ (⇑e.symm) y) ∧
      HasFDerivAt (⇑e.symm) (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap a := by
  let e := hs.self_of_nhds.toOpenPartialHomeomorph f hd (by simp)
  have h : a ∈ e.source := hs.self_of_nhds.mem_toOpenPartialHomeomorph_source hd (by simp)
  have he : e a = a := ha
  have ht := e.map_source h
  rw [he] at ht
  have hi := e.left_inv h
  rw [he] at hi
  refine ⟨e,rfl,h,?_,e.hasFDerivAt_symm (f' := .refl ℝ X) ht (by rw [hi]; exact hd)⟩
  have hc := (hs.self_of_nhds.fderiv_right (by simp : ∞ + 1 ≤ ∞)).continuousAt
  have hu : ∀ᶠ x in 𝓝 a, fderiv ℝ f x ∈ range
      (ContinuousLinearEquiv.toContinuousLinearMap : (X ≃L[ℝ] X) → _) :=
    hc.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds ⟨_,hd.fderiv.symm⟩)
  have hc' : Tendsto e.symm (𝓝 a) (𝓝 a) := by simpa only [hi] using (e.symm.continuousAt ht).tendsto
  filter_upwards [e.open_target.mem_nhds ht, hc'.eventually hs, hc'.eventually hu] with y hy hsy huy
  obtain ⟨L,hL⟩ := huy
  apply e.contDiffAt_symm (f₀' := L) hy _ hsy
  rw [hL]
  exact (hsy.differentiableAt (by simp)).hasFDerivAt

variable {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ W]

private abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] ℝ

private theorem solveQuad {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (C : Y →L[ℝ] Z →L[ℝ] X) (T : X →L[ℝ] Y) (U : X →L[ℝ] Z) (H : X) :
    ∃ A : X → X, A H = 0 ∧ ∀ᶠ K in 𝓝 H, ContDiffAt ℝ ∞ A K ∧
      A K + (2:ℝ)⁻¹ • C (T (A K)) (U (A K)) = (2:ℝ)⁻¹ • (K - H) := by
  let Q := ((C.comp T).flip.comp U).flip
  let g := fun x => x + (2:ℝ)⁻¹ • Q x x
  have hg : ContDiff ℝ ∞ g := contDiff_id.add ((Q.contDiff.clm_apply contDiff_id).const_smul (2:ℝ)⁻¹)
  have hd : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap 0 := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : X)).add
      ((Q.hasFDerivAt.clm_apply (hasFDerivAt_id (0 : X))).const_smul (2:ℝ)⁻¹)
    convert h using 1
    · rfl
    · ext; simp
  have h0 : g 0 = 0 := by simp [g]
  obtain ⟨e,he,hm,hi,_⟩ := inverseNear (Eventually.of_forall fun x => hg.contDiffAt (x := x)) hd h0
  have he0 : e 0 = 0 := by rw [he]; exact h0
  have ht := e.map_source hm
  rw [he0] at ht
  let k := fun K => (2:ℝ)⁻¹ • (K - H)
  have hk : ContDiff ℝ ∞ k := (contDiff_id.sub (contDiff_const (c := H))).const_smul (2:ℝ)⁻¹
  have hk0 : k H = 0 := by simp [k]
  have hc : Tendsto k (𝓝 H) (𝓝 0) := hk0 ▸ hk.continuous.continuousAt (x := H)
  refine ⟨e.symm ∘ k, ?_, ?_⟩
  · rw [Function.comp_apply, hk0, ← he0, e.left_inv hm,he0]
  filter_upwards [hc.eventually hi,hc.eventually (e.open_target.mem_nhds ht)] with K hK htK
  refine ⟨hK.comp K hk.contDiffAt, ?_⟩
  change g (e.symm (k K)) = k K
  rw [← he]; exact e.right_inv htK
/-- Solve the congruence on diagonal evaluations. Writing D for the inverse of H,
    the correction is D A and the quadratic term evaluated at w is A w (D (A w)). -/
private theorem congruenceNear (H : Form W) (hb : Function.Bijective H)
    (hs : ∀ u v, H u v = H v u) :
    ∃ B : Form W → W →L[ℝ] W, B H = 0 ∧
      ∀ᶠ K in 𝓝 H, ContDiffAt ℝ ∞ B K ∧ ∀ w, K w w = H (w + B K w) (w + B K w) := by
  let L := (LinearEquiv.ofBijective H.toLinearMap hb).toContinuousLinearEquiv
  let D := L.symm.toContinuousLinearMap
  let T := (flipₗᵢ ℝ W W ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let U := ContinuousLinearMap.compL ℝ W (W →L[ℝ] ℝ) W D
  let C := ContinuousLinearMap.compL ℝ W W (W →L[ℝ] ℝ)
  obtain ⟨A,h0,hA⟩ := solveQuad (X := Form W) (Y := Form W) (Z := W →L[ℝ] W) C T U H
  refine ⟨U ∘ A, by simp [h0], ?_⟩
  filter_upwards [hA] with K hK
  refine ⟨U.contDiff.contDiffAt.comp K hK.1, fun w => ?_⟩
  let v := D (A K w)
  have eq' := congrArg (fun M : Form W => M w w) hK.2
  change A K w w + (2:ℝ)⁻¹ * A K w v = (2:ℝ)⁻¹ * (K w w - H w w) at eq'
  have hD : H v = A K w := L.apply_symm_apply _
  change K w w = H (w + v) (w + v)
  simp only [map_add, add_apply, hs w v, hD]
  linarith

private def Hess (F : P × W → ℝ) (x : P × W) : Form W :=
  fderiv ℝ (fun w => normalD F (x.1,w)) x.2

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ W] in
private theorem normalSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P × W → E} {x : P × W} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun z : P × W => fderiv ℝ (fun w => f (z.1,w)) z.2) x := by
  apply ContDiffAt.fderiv (f := fun z : P × W => fun w => f (z.1,w))
    (g := Prod.snd) (n := ∞) _ contDiffAt_snd (by simp)
  exact h.comp (x,x.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

private def integrand (F : P × W → ℝ) (z : (P × W) × ℝ) : Form W :=
  (2 * (1 - z.2)) • Hess F (z.1.1, z.2 • z.1.2)

omit [FiniteDimensional ℝ W] in
private theorem radial {f : W → ℝ} {w : W}
    (hf : ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ ∞ f (t • w))
    (h0 : f 0 = 0) (hd : fderiv ℝ f 0 = 0) :
    (∫ t in (0:ℝ)..1, 2 * (1 - t) * fderiv ℝ (fderiv ℝ f) (t • w) w w) = 2 * f w := by
  let v := fun t : ℝ => fderiv ℝ f (t • w) w
  let a := fun t : ℝ => fderiv ℝ (fderiv ℝ f) (t • w) w w
  have hl (t : ℝ) : HasDerivAt (fun r : ℝ => r • w) w t := by
    simpa using (hasDerivAt_id' t).smul_const w
  have h1 : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun r : ℝ => f (r • w)) (v t) t :=
    fun t ht => ((hf t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have h2 : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt v (a t) t := by
    intro t ht
    have h := (hf t ht).fderiv_right (by simp : ∞ + 1 ≤ ∞)
    simpa [Function.comp_def,v,a] using
      (((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)).clm_apply
        (hasDerivAt_const t w))
  have ha : ContinuousOn a (uIcc (0:ℝ) 1) := by
    intro t ht
    have h := ((hf t ht).fderiv_right (by simp : ∞ + 1 ≤ ∞)).fderiv_right (by simp : ∞ + 1 ≤ ∞)
    exact (((h.continuousAt.comp (f := fun r : ℝ => r • w) (hl t).continuousAt).clm_apply continuousAt_const).clm_apply
      continuousAt_const).continuousWithinAt
  have hu : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun r => 2 * (1 - r)) (-2) t := by
    intro t _
    simpa using ((hasDerivAt_id' t).const_sub 1).const_mul 2
  have hv : ContinuousOn v (uIcc (0:ℝ) 1) :=
    fun t ht => (h2 t ht).continuousAt.continuousWithinAt
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu h2
    intervalIntegrable_const ha.intervalIntegrable
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hv.intervalIntegrable] at eq
  simpa [v,a,h0,hd] using eq

private theorem weight : (∫ t in (0:ℝ)..1, 2 * (1 - t)) = 1 := by
  have h (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x => 2*x - x*x) (2 * (1-t)) t := by
    convert ((hasDerivAt_id' t).const_mul 2).sub ((hasDerivAt_id' t).mul (hasDerivAt_id' t)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

private theorem weightedConst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (c : E) :
    (∫ t in (0:ℝ)..1, (2 * (1 - t)) • c) = c := by
  rw [intervalIntegral.integral_smul_const, weight, one_smul]

private theorem smoothScale {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ} {g : X → E} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => f y • g y) x := hf.smul hg

private theorem taylorNear (F : P × W → ℝ) (p : P)
    (hs : ∀ᶠ x in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ F x)
    (hz : ∀ᶠ q in 𝓝 p, F (q,0) = 0 ∧ normalD F (q,0) = 0) :
    ∃ K : P × W → Form W, K (p,0) = normalH F p ∧
      ∀ᶠ x in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ K x ∧ K x x.2 x.2 = 2 * F x := by
  let r := fun z : (P × W) × ℝ => (z.1.1,z.2 • z.1.2)
  have hr : ContDiff ℝ ∞ r := contDiff_fst.fst.prodMk (contDiff_snd.smul contDiff_fst.snd)
  obtain ⟨V,hV,oV,hp⟩ := mem_nhds_iff.mp hs
  obtain ⟨U,J,oU,_,hU,hJ,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (p,(0:W)))) (isCompact_uIcc (a := (0:ℝ)) (b := 1))
    (oV.preimage hr.continuous) (by
      rintro ⟨x,t⟩ ⟨hx,_⟩
      change x = (p,0) at hx
      simpa [r,hx] using hp)
  have hF (x : P × W) (hx : x ∈ U) (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      ContDiffAt ℝ ∞ F (x.1,t • x.2) := hV (hsub (a := (x,t)) ⟨hx,hJ ht⟩)
  have hg : ∀ x ∈ U, ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ ∞ (integrand F) (x,t) := by
    intro x hx t ht
    have hd : ContDiffAt ℝ ∞ (normalD F) (r (x,t)) := normalSmooth (hF x hx t ht)
    have hh : ContDiffAt ℝ ∞ (Hess F) (r (x,t)) := normalSmooth hd
    exact smoothScale (f := fun z : (P × W) × ℝ => 2 * (1 - z.2))
      (by fun_prop) (hh.comp (x,t) hr.contDiffAt)
  let K := fun x => ∫ t in (0:ℝ)..1, integrand F (x,t)
  refine ⟨K, ?_, ?_⟩
  · simp only [K, integrand, smul_zero]
    exact weightedConst (Hess F (p,0))
  filter_upwards [oU.mem_nhds (hU (mem_singleton _)), continuousAt_fst.eventually hz] with x hx hzx
  refine ⟨(smoothInt oU hg).contDiffAt (oU.mem_nhds hx), ?_⟩
  let L := (apply ℝ ℝ x.2).comp (apply ℝ (W →L[ℝ] ℝ) x.2)
  change L (∫ t in (0:ℝ)..1, integrand F (x,t)) = _
  refine (ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) (E := Form W) (F := ℝ) L (μ := volume) (sliceCont hg hx).intervalIntegrable).symm.trans ?_
  exact radial (f := fun w => F (x.1,w)) (w := x.2)
    (fun t ht => (hF x hx t ht).comp (t • x.2) (contDiffAt_const.prodMk contDiffAt_id))
    hzx.1 hzx.2

private def jac (f : P × W → P × W) (x : P × W) :=
  LinearMap.det (fderiv ℝ (fun w => (f (x.1,w)).2) x.2).toLinearMap

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ W] in
private theorem jacNear {f : P × W → P × W} {a : P × W}
    (hs : ContDiffAt ℝ ∞ f a)
    (hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ (P × W)).toContinuousLinearMap a) :
    ∀ᶠ x in 𝓝 a, jac f x ≠ 0 := by
  have hc : ContinuousAt (jac f) a :=
    (continuous_det (𝕜 := ℝ) (E := W)).continuousAt.comp (normalSmooth hs.snd).continuousAt
  apply hc.eventually_ne
  have h : HasFDerivAt (fun w => (f (a.1,w)).2) (ContinuousLinearMap.id ℝ W) a.2 := by
    have ha : HasFDerivAt (fun w : W => (a.1,w)) (inr ℝ P W) a.2 :=
      (hasFDerivAt_const a.1 a.2).prodMk (hasFDerivAt_id a.2)
    exact (HasFDerivAt.comp a.2 (f := fun w : W => (a.1,w)) hd ha).snd
  unfold jac
  rw [h.fderiv]
  change LinearMap.det (LinearMap.id : W →ₗ[ℝ] W) ≠ 0
  simp

private theorem chartNear (p : P) (B : P × W → W →L[ℝ] W)
    (h0 : B (p,0) = 0) (hs : ∀ᶠ x in 𝓝 (p,(0:W)), ContDiffAt ℝ ∞ B x)
    (R : P × W → Prop) (hr : ∀ᶠ x in 𝓝 (p,(0:W)), R x) :
    ∃ e : OpenPartialHomeomorph (P × W) (P × W),
      (p,0) ∈ e.source ∧ (p,0) ∈ e.target ∧ regularChart e ∧ regularChart e.symm ∧
      ∀ x ∈ e.source, R x ∧ (e x).2 = x.2 + B x x.2 := by
  let f := fun x : P × W => (x.1, x.2 + B x x.2)
  have hf : ∀ᶠ x in 𝓝 (p,(0:W)), ContDiffAt ℝ ∞ f x :=
    hs.mono fun x hx => contDiffAt_fst.prodMk (contDiffAt_snd.add (hx.clm_apply contDiffAt_snd))
  have hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ (P × W)).toContinuousLinearMap (p,0) := by
    have h := (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.clm_apply hasFDerivAt_snd
    convert hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add h) using 1
    · ext x <;> simp [h0]
  have he0 (q : P) : f (q,0) = (q,0) := by simp [f]
  obtain ⟨e,he,hm,hi,hdi⟩ := inverseNear hf hd (he0 p)
  let S := {x | R x ∧ ContDiffAt ℝ ∞ f x ∧ jac f x ≠ 0 ∧
    ContDiffAt ℝ ∞ (⇑e.symm) (f x) ∧ jac (⇑e.symm) (f x) ≠ 0 ∧ (x.1,(0:W)) ∈ e.source}
  have hc : Tendsto f (𝓝 (p,0)) (𝓝 (p,0)) := by
    simpa only [he0] using hf.self_of_nhds.continuousAt.tendsto
  have hz : Tendsto (fun x : P × W => (x.1,(0:W))) (𝓝 (p,0)) (𝓝 (p,0)) :=
    continuousAt_fst.prodMk_nhds continuousAt_const
  have hS : (p,(0:W)) ∈ interior S := mem_interior_iff_mem_nhds.mpr
    (hr.and (hf.and ((jacNear hf.self_of_nhds hd).and ((hc.eventually hi).and
      ((hc.eventually (jacNear hi.self_of_nhds hdi)).and (hz.eventually (e.open_source.mem_nhds hm)))))))
  let d := e.restr S
  have dm : (p,(0:W)) ∈ d.source := ⟨hm,hS⟩
  have de : ⇑d = f := he
  have dt := d.map_source dm
  rw [de, he0] at dt
  have good (x) (hx : x ∈ d.source) : x ∈ S := interior_subset hx.2
  have inv (y) (hy : y ∈ d.target) : f (e.symm y) = y := by
    rw [← he]; exact d.right_inv hy
  have gi (y) (hy : y ∈ d.target) :
      ContDiffAt ℝ ∞ (⇑e.symm) y ∧ jac (⇑e.symm) y ≠ 0 ∧ (y.1,(0:W)) ∈ e.source := by
    have h := (good _ (d.map_target hy)).2.2.2
    change ContDiffAt ℝ ∞ (⇑e.symm) (f (e.symm y)) ∧ jac (⇑e.symm) (f (e.symm y)) ≠ 0 ∧
      ((f (e.symm y)).1,(0:W)) ∈ e.source at h
    rwa [inv y hy] at h
  refine ⟨d,dm,dt,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rw [de]; exact fun x hx => (good x hx).2.1.contDiffWithinAt
  · intro x hx
    rw [de]
    exact ⟨rfl, fun h => by rw [show x = (x.1,(0:W)) by rw [← h]]; exact he0 _, (good x hx).2.2.1⟩
  · exact fun y hy => (gi y hy).1.contDiffWithinAt
  · intro y hy
    refine ⟨show (f (e.symm y)).1 = y.1 from congrArg Prod.fst (inv y hy), ?_, (gi y hy).2.1⟩
    intro h
    have h' := e.left_inv (gi y hy).2.2
    rw [he, he0] at h'
    change e.symm y = y
    simpa only [← h, Prod.mk.eta] using h'
  · intro x hx
    rw [de]
    exact ⟨(good x hx).1,rfl⟩

theorem parameterMorse : parameterMorseSpec := by
  intro P W _ _ _ _ _ _ F p hs hz hb
  have h : ContDiffAt ℝ ∞ (fun w : W => F (p,w)) 0 :=
    hs.self_of_nhds.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have sym : ∀ u v, normalH F p u v = normalH F p v u :=
    h.isSymmSndFDerivAt (by simp)
  refine ⟨sym, ?_⟩
  obtain ⟨K,hK0,hK⟩ := taylorNear F p hs hz
  obtain ⟨B,hB0,hB⟩ := congruenceNear (normalH F p) hb sym
  have hc : Tendsto K (𝓝 (p,0)) (𝓝 (normalH F p)) := by
    rw [← hK0]; exact hK.self_of_nhds.1.continuousAt
  have hBK := hc.eventually hB
  obtain ⟨e,hm,ht,he,hi,hq⟩ := chartNear p (B ∘ K) (by simp [hK0,hB0])
    ((hK.and hBK).mono fun x hx => hx.2.1.comp x hx.1.1) _ (hK.and hBK)
  refine ⟨e,hm,ht,he,hi,fun x hx => ?_⟩
  obtain ⟨⟨h1,h2⟩,h3⟩ := hq x hx
  rw [h3, Function.comp_apply, ← h2.2 x.2, h1.2]
  ring

end JointExpansions.AN19.BolkerParameterMorse
