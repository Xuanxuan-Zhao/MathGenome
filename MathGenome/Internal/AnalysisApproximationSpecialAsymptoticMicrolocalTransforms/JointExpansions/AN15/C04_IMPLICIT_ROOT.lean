import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C04_IMPLICIT_ROOT
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

open Asymptotics Filter Topology
noncomputable section
namespace JointExpansions.ImplicitRoot

private lemma vertical (D : (ℝ × ℝ) →L[ℝ] ℝ) (y : ℝ) :
    D (0,y) = D (0,1) * y := by
  rw [show ((0,y) : ℝ × ℝ) = y • ((0,1) : ℝ × ℝ) by ext <;> simp, map_smul,
    smul_eq_mul, mul_comm]

private lemma invert (D : (ℝ × ℝ) →L[ℝ] ℝ) (h : D (0,1) ≠ 0) :
    (D ∘L .inr ℝ ℝ ℝ).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.ofBijective (D ∘L .inr ℝ ℝ ℝ) (LinearMap.ker_eq_bot.mpr ?_)
    (LinearMap.range_eq_top.mpr ?_), rfl⟩
  · intro a b hab
    change D (0,a) = D (0,b) at hab
    rw [vertical, vertical D b] at hab
    exact mul_left_cancel₀ h hab
  · intro b
    refine ⟨b / D (0,1), ?_⟩
    change D (0,b / D (0,1)) = b
    rw [vertical, mul_div_cancel₀ _ h]

private lemma expansion {r : ℝ → ℝ} {N : ℕ} (hr : ContDiffAt ℝ (↑N) r 0) :
    ∃ c : ℕ → ℝ, ∀ n ≤ N, (fun e => r e - approx (r 0) c n e) =o[𝓝 (0 : ℝ)]
      (fun e => e^n) := by
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp (hr.eventually (by simp))
  let s := Metric.ball (0 : ℝ) d
  let c : ℕ → ℝ := fun j => (j.factorial : ℝ)⁻¹ * iteratedDerivWithin j r s 0
  have he (n : ℕ) (e : ℝ) : taylorWithinEval r n s 0 e = approx (r 0) c n e := by
    induction n with
    | zero => simp [approx]
    | succ n ih =>
      rw [taylorWithinEval_succ, ih]
      simp only [approx, Finset.sum_range_succ, c, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, sub_zero, smul_eq_mul]
      ring
  refine ⟨c, fun n hn => ?_⟩
  have hs : ContDiffOn ℝ n r s := fun y hy =>
    ((h hy).of_le (Nat.cast_le.mpr hn)).contDiffWithinAt
  have ht := taylor_isLittleO (convex_ball (0 : ℝ) d) (Metric.mem_ball_self hd) hs
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hd)] at ht
  simp only [← he]
  simpa only [sub_zero] using ht

private lemma residual {G : ℝ × ℝ → ℝ} {x : ℝ} {D : (ℝ × ℝ) →L[ℝ] ℝ}
    (hd : HasStrictFDerivAt G D (0,x)) {r : ℝ → ℝ}
    (hr : Tendsto r (𝓝 0) (𝓝 x)) (hz : ∀ᶠ e in 𝓝 (0 : ℝ), G (e,r e) = 0)
    {p : ℝ → ℝ} (hp : Tendsto p (𝓝 0) (𝓝 x)) :
    (fun e => G (e,p e) - D (0,1) * (p e - r e)) =o[𝓝 (0 : ℝ)] (fun e => p e - r e) := by
  have ht := hd.isLittleO.comp_tendsto
    ((tendsto_id.prodMk_nhds hp).prodMk_nhds (tendsto_id.prodMk_nhds hr))
  apply IsLittleO.of_norm_right
  refine ht.norm_right.congr' ?_ ?_
  · filter_upwards [hz] with e he
    simp [Function.comp, Prod.mk_sub_mk, he]
    rw [vertical]
  · filter_upwards with e
    simp [Function.comp, Prod.norm_def]

private lemma trial {r : ℝ → ℝ} {x : ℝ} {c : ℕ → ℝ} {i : ℕ}
    (ht : (fun e => r e - approx x c (i+1) e) =o[𝓝 (0 : ℝ)] (fun e => e^(i+1)))
    (b : ℝ) :
    (fun e => approx x c i e + b * e^(i+1) - r e - (b - c (i+1)) * e^(i+1))
      =o[𝓝 (0 : ℝ)] (fun e => e^(i+1)) := by
  refine ht.neg_left.congr_left fun e => ?_
  simp only [approx, Finset.sum_range_succ]
  ring

private lemma bound {f g : ℝ → ℝ} {a : ℝ}
    (h : (fun e => f e - a * g e) =o[𝓝 (0 : ℝ)] g) :
    f =O[𝓝 (0 : ℝ)] g := by
  refine (h.isBigO.add ((isBigO_refl g _).const_mul_left a)).congr_left fun e => ?_
  simp

private lemma tends (x : ℝ) (c : ℕ → ℝ) (i : ℕ) :
    Tendsto (approx x c i) (𝓝 0) (𝓝 x) := by
  have h : Continuous (approx x c i) := by unfold approx; fun_prop
  simpa [approx] using h.tendsto 0

theorem simpleRoot : Simple := by
  intro N G x hg h0 A ha
  have pn : (↑(N+1 : ℕ) : WithTop ℕ∞) ≠ 0 := by simp
  have hi := invert (fderiv ℝ G (0,x)) ha
  let r := hg.implicitFunction pn hi
  have hr : r 0 = x := hg.implicitFunction_apply_self pn hi
  have hc : ContDiffAt ℝ (↑(N+1 : ℕ)) r 0 := hg.contDiffAt_implicitFunction pn hi
  have tr : Tendsto r (𝓝 0) (𝓝 x) := hr ▸ hc.continuousAt.tendsto
  have hz : ∀ᶠ e in 𝓝 (0 : ℝ), G (e,r e) = 0 :=
    (hg.eventually_apply_implicitFunction pn hi).mono fun _ h => h.trans h0
  obtain ⟨V,hV,U,hU,hu⟩ := mem_nhds_prod_iff.mp
    (hg.eventually_apply_eq_iff_implicitFunction pn hi)
  obtain ⟨c,ht⟩ := expansion hc
  rw [hr] at ht
  have res := @residual G x _ (hg.hasStrictFDerivAt pn) r tr hz
  refine ⟨r,U,c,hU,hr,?_,?_,?_⟩
  · filter_upwards [tr.eventually (show ∀ᶠ y in 𝓝 x, y ∈ U from hU), hz,
      (show ∀ᶠ e in 𝓝 (0 : ℝ), e ∈ V from hV)] with e he he0 hev
    refine ⟨he,he0,fun y hy hy0 => ?_⟩
    have h : G (e,y) = G (0,x) ↔ r e = y := hu (a := (e,y)) ⟨hev,hy⟩
    exact (h.mp (hy0.trans h0.symm)).symm
  · intro i hi' b
    refine ⟨?_, by simp [ha, sub_eq_zero]⟩
    let p := fun e => approx x c i e + b * e^(i+1)
    have tp : Tendsto p (𝓝 0) (𝓝 x) := by
      have h : Continuous p := by unfold p approx; fun_prop
      simpa [p, approx] using h.tendsto 0
    have h := trial (ht (i+1) (by omega)) b
    have hb : (fun e => p e - r e) =O[𝓝 (0 : ℝ)] (fun e => e^(i+1)) :=
      bound (a := b - c (i+1)) h
    refine (((res tp).trans_isBigO hb).add (h.const_mul_left A)).congr_left fun e => ?_
    dsimp [p,A]
    ring
  · have he : (fun e => approx x c N e - r e) =O[𝓝 (0 : ℝ)] (fun e => e^(N+1)) := by
      have h := trial (ht (N+1) le_rfl) 0
      simp only [zero_mul, add_zero] at h
      exact bound (a := 0 - c (N+1)) h
    have h := res (tends x c N)
    have eqv : (fun e => G (e,approx x c N e)) ~[𝓝 (0 : ℝ)]
        (fun e => A * (approx x c N e - r e)) := IsLittleO.const_mul_right ha h
    have hb := (bound (a := A) (f := fun e => G (e,approx x c N e)) h).trans he
    refine ⟨hb, ?_, ?_⟩
    · refine (eqv.symm.isBigO.const_mul_left (-A⁻¹)).congr_left fun e => ?_
      rw [neg_mul, inv_mul_cancel_left₀ ha, neg_sub]
    · exact he.neg_left.congr_left fun e => neg_sub _ _

theorem multipleRoot : Multiple := by
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  have hf : ¬ (Real.sqrt =O[𝓝[>] (0 : ℝ)] (fun e => e)) := by
    intro h
    obtain ⟨C,hC,hb⟩ := h.exists_pos
    have hl : ∀ᶠ e in 𝓝[>] (0 : ℝ), C * Real.sqrt e < 1 :=
      (tendsto_const_nhds.mul hs).eventually (gt_mem_nhds (by simp))
    obtain ⟨e,he,h1,h2⟩ := ((show ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e from self_mem_nhdsWithin).and (hl.and hb.bound)).exists
    change 0 < e at he
    have hp := Real.sqrt_pos_of_pos he
    simp only [Real.norm_eq_abs, abs_of_pos hp, abs_of_pos he] at h2
    have h3 := mul_lt_mul_of_pos_right h1 hp
    rw [mul_assoc, ← sq, Real.sq_sqrt he.le, one_mul] at h3
    exact (not_lt_of_ge h2) h3
  refine ⟨by norm_num, ?_, hs, by simpa using hs.neg, ?_,hf,fun h => hf ?_⟩
  · simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).sub_const (0 : ℝ)
  · intro e he
    have hp := Real.sqrt_pos_of_pos he
    refine ⟨by linarith, fun x => ?_⟩
    rw [sub_eq_zero, ← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt he.le]
  · simpa using h.neg_left

end JointExpansions.ImplicitRoot
