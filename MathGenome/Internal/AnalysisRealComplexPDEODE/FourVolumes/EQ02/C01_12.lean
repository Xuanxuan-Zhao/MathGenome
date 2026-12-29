import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C01_12
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.JetReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_10
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases

open Set Filter
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.Energy

variable {I : Set ℝ} {y V : ℝ → ℝ}

private theorem constantOn (hi : SolutionInterval I) {f : ℝ → ℝ}
    (hd : ∀ x ∈ I, HasDerivWithinAt f 0 I x) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f s = f t := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hd (by simp) (convex_iff_ordConnected.mpr hi.1) ht hs
  simpa [sub_eq_zero] using h

private theorem dynamics (h : Sol V I y) (t : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt y (derivWithin y I t) I t ∧
    HasDerivWithinAt (derivWithin y I) (-deriv V (y t)) I t := by
  refine ⟨(h.2.2.1 0 (by decide) t ht).hasDerivWithinAt, ?_⟩
  have e : derivWithin (derivWithin y I) I t = -deriv V (y t) := h.2.2.2 t ht
  rw [← e]
  exact (h.2.2.1 1 le_rfl t ht).hasDerivWithinAt

theorem conservation : Conservation := by
  intro V hv I y h s hs t ht
  apply constantOn h.1 (f := fun u => (derivWithin y I u)^2 / 2 + V (y u)) _ hs ht
  intro u hu
  obtain ⟨hy, hd⟩ := dynamics h u hu
  have hc := ((hv.differentiable one_ne_zero (y u)).hasDerivAt).comp_hasDerivWithinAt u hy
  convert ((hd.pow 2).div_const 2).add hc using 1
  <;> first | rfl | (simp; ring)

private theorem boundedGlobal {x : ℝ → Fin 2 → ℝ} {f : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hf : ContinuousOn (Function.uncurry f) univ)
    (h : MaximalClassicalSolution univ f I x)
    (B : ℝ) (bound : ∀ t ∈ I, ‖x t‖ ≤ B) : I = univ := by
  obtain ⟨a,ha,b,hb,hab⟩ := h.1.1.2.exists_lt
  have hu : ¬ BddAbove I := by
    intro hu
    have hs := isLUB_csSup (show I.Nonempty from ⟨a,ha⟩) hu
    have hd := Escape.divergeRight hf h.1 hs (Escape.maximalNoRight h hs)
    obtain ⟨t,ht,hn⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT
      (hab.trans_le (hs.1 hb)))).and (hd.eventually (eventually_gt_atTop B))).exists
    obtain ⟨s,hs',hs''⟩ := hs.exists_between ht.2
    exact hn.not_ge (bound t (h.1.1.1.out ha hs' ⟨ht.1.le,hs''.1.le⟩))
  have hl : ¬ BddBelow I := by
    intro hl
    have hs := isGLB_csInf (show I.Nonempty from ⟨a,ha⟩) hl
    have hd := Escape.divergeLeft hf h.1 hs (Escape.maximalNoLeft h hs)
    obtain ⟨t,ht,hn⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT
      ((hs.1 ha).trans_lt hab))).and (hd.eventually (eventually_gt_atTop B))).exists
    obtain ⟨s,hs',hs''⟩ := hs.exists_between ht.1
    exact hn.not_ge (bound t (h.1.1.1.out hs' hb ⟨hs''.2.le,ht.2.le⟩))
  apply eq_univ_of_forall
  intro t
  obtain ⟨s,hs,st⟩ := not_bddBelow_iff.mp hl t
  obtain ⟨u,hu,tu⟩ := not_bddAbove_iff.mp hu t
  exact h.1.1.1.out hs hu ⟨st.le,tu.le⟩

theorem confinement : Confinement := by
  intro V hv hc I y h
  have hg : ContinuousOn (Function.uncurry (force V)) univ :=
    ((hv.continuous_deriv le_rfl).comp ((continuous_apply 0).comp continuous_snd)).neg.continuousOn
  have hm : MaximalClassicalSolution univ (Jet.field (n := 1) (force V)) I (Jet.jet 1 I y) := by
    refine ⟨Jet.lift hg h.1, ?_⟩
    intro J z hz he
    apply h.2 J (Jet.first z) (Jet.recover hz (y := Jet.first z) (fun _ _ => rfl)).1
    exact ⟨he.1, fun t ht => congrFun (he.2 ht) 0⟩
  obtain ⟨s,hs⟩ := h.1.1.2.nonempty
  let E := (derivWithin y I s)^2 / 2 + V (y s)
  obtain ⟨R,hR⟩ := hc E
  have pos (t) (ht : t ∈ I) : y t ∈ Icc (-R) R := by
    apply abs_le.mp
    by_contra! hx
    have bad := hR _ hx.le
    unfold E at bad
    linarith [conservation V hv I y h.1 s hs t ht, sq_nonneg (derivWithin y I t)]
  obtain ⟨m,_,hmn⟩ := isCompact_Icc.exists_isMinOn ⟨_,pos s hs⟩ hv.continuous.continuousOn
  apply boundedGlobal (Jet.continuous_field hg) hm (max R (Real.sqrt (2*(E-V m))))
  intro t ht
  apply (pi_norm_le_iff_of_nonneg (le_max_of_le_right (Real.sqrt_nonneg _))).mpr
  intro i
  fin_cases i
  · exact le_max_of_le_left (show ‖y t‖ ≤ R from abs_le.mpr (pos t ht))
  · apply le_max_of_le_right
    change |derivWithin y I t| ≤ _
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    unfold E
    linarith [conservation V hv I y h.1 s hs t ht, show V m ≤ V (y t) from hmn (pos t ht)]

private theorem rotation (w : ℝ) (h : Sol (fun x => w^2 * x^2 / 2) univ y)
    (s p : ℝ) : w * y (s+p) = w * y s * Real.cos (w*p) +
      derivWithin y univ s * Real.sin (w*p) := by
  let θ := fun u => w * (s+p-u)
  let f := fun u => w * y u * Real.cos (θ u) + derivWithin y univ u * Real.sin (θ u)
  have hd (u : ℝ) (_ : u ∈ (univ : Set ℝ)) : HasDerivWithinAt f 0 univ u := by
    obtain ⟨hy,hv⟩ := dynamics h u (mem_univ _)
    have dV (x : ℝ) : deriv (fun z : ℝ => w^2 * z^2 / 2) x = w^2*x := by
      refine Eq.trans ((((hasDerivAt_id' x).pow 2).const_mul (w^2)).div_const 2).deriv ?_
      norm_num
      ring
    rw [dV] at hv
    have dθ : HasDerivAt θ (-w) u := by
      simpa [θ] using ((hasDerivAt_id' u).const_sub (s+p)).const_mul w
    convert (((hy.const_mul w).mul dθ.cos.hasDerivWithinAt).add
      (hv.mul dθ.sin.hasDerivWithinAt)) using 1
    ring
  have e := constantOn h.1 hd (mem_univ (s+p)) (mem_univ s)
  simpa [f,θ] using e

theorem oscillation : Oscillation := by
  intro w hw I y h hn
  have hu : I = univ := by
    apply confinement _ (by fun_prop) _ I y h
    intro M
    refine ⟨Real.sqrt (2 * |M| + 1) / w, ?_⟩
    intro x hx
    have hle := (div_le_iff₀ hw).mp hx
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rw [Real.sq_sqrt (by positivity), mul_pow, sq_abs] at hs
    linarith [le_abs_self M]
  subst I
  refine ⟨rfl, ⟨by positivity, ?_⟩, ?_⟩
  · intro t
    apply mul_left_cancel₀ hw.ne'
    simpa [mul_div_cancel₀ _ hw.ne'] using rotation w h.1 t (2 * Real.pi / w)
  · rintro p ⟨hp,per⟩
    obtain ⟨a,_,b,_,hne⟩ := hn
    obtain ⟨s,hs⟩ : ∃ s, y s ≠ 0 := by
      by_contra! e
      exact hne ((e a).trans (e b).symm)
    have e := rotation w h.1 s p
    have d := rotation w h.1 s (-p)
    rw [per s] at e
    rw [per.neg s, mul_neg, Real.cos_neg, Real.sin_neg] at d
    have hc : Real.cos (w*p) = 1 := by
      apply mul_left_cancel₀ (mul_ne_zero hw.ne' hs)
      linarith
    by_contra! lt
    have lt' : w*p < 2 * Real.pi := by
      rw [mul_comm]
      exact (lt_div_iff₀ hw).mp lt
    have pos : 0 < w*p := by positivity
    exact pos.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) lt').mp hc)

private theorem truncatedPower (c t : ℝ) (n : ℕ) :
    HasDerivAt (fun u => max (u-c) 0 ^ (n+2))
      (((n+2 : ℕ) : ℝ) * max (t-c) 0 ^ (n+1)) t := by
  have hd : HasDerivAt (fun u => (u-c)^(n+2))
      (((n+2 : ℕ) : ℝ) * (t-c)^(n+1)) t := by
    convert (((hasDerivAt_id' t).sub_const c).pow (n+2)) using 1
    simp
  rcases lt_trichotomy t c with lt | rfl | gt
  · rw [max_eq_right (sub_nonpos.mpr lt.le), zero_pow (by omega : n+1 ≠ 0), mul_zero]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds lt] with x hx
    simp [max_eq_right (sub_nonpos.mpr (le_of_lt hx))]
  · simp only [sub_self, max_self, zero_pow (by omega : n+1 ≠ 0), mul_zero] at hd ⊢
    have hl : HasDerivWithinAt (fun u => max (u-t) 0 ^ (n+2)) 0 (Iic t) t := by
      apply (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr
      · intro x hx
        simp [max_eq_right (sub_nonpos.mpr (show x ≤ t from hx))]
      · simp
    have hr : HasDerivWithinAt (fun u => max (u-t) 0 ^ (n+2)) 0 (Ici t) t := by
      apply hd.hasDerivWithinAt.congr
      · intro x hx
        rw [max_eq_left (sub_nonneg.mpr (show t ≤ x from hx))]
      · simp
    simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [max_eq_left (sub_nonneg.mpr gt.le)]
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds gt] with x hx
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt hx))]

private theorem solve {v : ℝ → ℝ} (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (-deriv V (y t)) t) : Sol V univ y := by
  have e : Jet.D univ y 1 = v := by
    change derivWithin y univ = v
    rw [derivWithin_univ]
    exact funext fun t => (hy t).deriv
  refine ⟨⟨ordConnected_univ, ⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩⟩, fun _ _ => mem_univ _, ?_, ?_⟩
  · intro k hk
    interval_cases k
    · exact fun t _ => (hy t).differentiableAt.differentiableWithinAt
    · rw [e]
      exact fun t _ => (hv t).differentiableAt.differentiableWithinAt
  · intro t _
    change derivWithin (Jet.D univ y 1) univ t = -deriv V (y t)
    rw [e, derivWithin_univ, (hv t).deriv]

theorem departure : Departure := by
  unfold Departure
  intro V
  have hd (x : ℝ) (hx : 0 ≤ x) : -deriv V x = Real.sqrt x := by
    have he := (((hasDerivAt_abs_rpow x (by norm_num : (1 : ℝ) < 3/2)).const_mul
      (-2 : ℝ)).div_const 3).deriv
    unfold V
    rw [he, abs_of_nonneg hx]
    rcases hx.eq_or_lt with rfl | hp
    · simp
    rw [Real.sqrt_eq_rpow, show (1/2 : ℝ) = (3/2-2)+1 by norm_num,
      Real.rpow_add_one hp.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h : ContDiff ℝ 1 (fun x : ℝ => |x| ^ (3/2 : ℝ)) := by
      simpa using contDiff_norm_rpow (E := ℝ) (p := 3/2) (by norm_num)
    exact (contDiff_const.mul h).div_const _
  · apply solve (v := fun _ => 0) (fun t => hasDerivAt_const t _)
    intro t
    rw [hd 0 le_rfl, Real.sqrt_zero]
    exact hasDerivAt_const t _
  · intro c hc y
    let v := fun t : ℝ => max (t-c) 0 ^ 3 / 36
    have hy (t) : HasDerivAt y (v t) t := by
      unfold y v
      convert (truncatedPower c t 2).div_const 144 using 1
      norm_num
      ring
    refine ⟨solve hy ?_, ?_, ?_, ?_⟩
    · intro t
      unfold y
      rw [hd _ (by positivity), show max (t-c) 0 ^ 4 / 144 =
        (max (t-c) 0 ^ 2 / 12)^2 by ring, Real.sqrt_sq (by positivity)]
      unfold v
      convert (truncatedPower c t 1).div_const 36 using 1
      norm_num
      ring
    · simp [y, max_eq_right (neg_nonpos.mpr hc)]
    · rw [(hy 0).deriv]
      simp [v, max_eq_right (neg_nonpos.mpr hc)]
    · intro t ht
      unfold y
      rw [max_eq_left (sub_nonneg.mpr ht.le)]
      have := sub_pos.mpr ht
      positivity

end FourVolumes.EQ02.Energy
