import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.SmoothData
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C03_05
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C03_06
import Mathlib.Analysis.Normed.Module.HahnBanach
open D13Unified Set Filter Asymptotics
open scoped Topology ContDiff

namespace FourVolumes.EQ02.Perturbation
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {X : ℝ → B} {e : ℝ}

private lemma along {p : ℝ → Prop} (hp : ∀ᶠ z in 𝓝 e, p z) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z ∈ uIcc e (e+h), p z := by
  obtain ⟨δ,hd,H⟩ := Metric.eventually_nhds_iff.mp hp
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ,hd,fun h hh z hz => H ?_⟩
  have := norm_sub_le_of_mem_segment (show z ∈ segment ℝ e (e+h) by
    rwa [segment_eq_uIcc])
  simpa [dist_eq_norm] using this.trans_lt (show ‖e+h-e‖ < δ by
    simpa [dist_eq_norm] using hh)

private lemma bound (n : ℕ) (c : B) (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) X e) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∃ z ∈ uIcc e (e+h),
      ‖X (e+h) - (polynomial X n e h + (h^(n+1) / ((n+1).factorial : ℝ)) • c)‖ ≤
        |h|^(n+1) / ((n+1).factorial : ℝ) * ‖iteratedDeriv (n+1) X z - c‖ := by
  filter_upwards [along (hf.eventually (by simp))] with h hh
  by_cases he : e = e+h
  · have : h = 0 := by linarith
    refine ⟨e,left_mem_uIcc,?_⟩
    simp [this, polynomial, zero_pow_eq, ite_div, ite_smul]
  let a := h^(n+1) / ((n+1).factorial : ℝ)
  obtain ⟨L,hL,hEq⟩ := exists_dual_vector'' ℝ (X (e+h) - (polynomial X n e h + a • c))
  have reg (z) (hz : z ∈ uIcc e (e+h)) :
      ContDiffAt ℝ (↑(n+1 : ℕ)) (L ∘ X) z :=
    L.contDiff.contDiffAt.comp z (hh z hz)
  have comm (j : ℕ) (hj : j ≤ n+1) (z) (hz : z ∈ uIcc e (e+h)) :
      iteratedDeriv j (L ∘ X) z = L (iteratedDeriv j X z) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left (hh z hz)
      (by exact_mod_cast hj)]
    rfl
  obtain ⟨z,hz,H⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n)
    (f := L ∘ X) he (by
      rw [← Nat.cast_succ]
      exact fun y hy => (reg y hy).contDiffWithinAt)
  have hz' : z ∈ uIcc e (e+h) := Ioo_subset_Icc_self hz
  have hp : taylorWithinEval (L ∘ X) n (uIcc e (e+h)) e (e+h) =
      L (polynomial X n e h) := by
    rw [taylor_within_apply, polynomial, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hle := (Finset.mem_range.mp hj).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he)
      ((reg e left_mem_uIcc).of_le (by exact_mod_cast hle)) left_mem_uIcc,
      comm j hle e left_mem_uIcc, map_smul, add_sub_cancel_left, div_eq_mul_inv, mul_comm]
  rw [hp, comm _ le_rfl z hz', Function.comp_apply, add_sub_cancel_left] at H
  refine ⟨z,hz',?_⟩
  have eq : ‖X (e+h) - (polynomial X n e h + a • c)‖ =
      a * L (iteratedDeriv (n+1) X z - c) := by
    change L _ = ‖X (e+h) - (polynomial X n e h + a • c)‖ at hEq
    rw [← hEq, map_sub, map_add, map_smul, map_sub, smul_eq_mul]
    dsimp only [a]
    linear_combination H
  rw [eq]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, show |a| = |h|^(n+1) / ((n+1).factorial : ℝ) by
    simp [a,abs_div,abs_pow]]
  exact mul_le_mul_of_nonneg_left (by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)) (by positivity)

private lemma nearby {n : ℕ} (hf : ContDiffAt ℝ n X e) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z ∈ uIcc e (e+h),
      ‖iteratedDeriv n X z - iteratedDeriv n X e‖ < δ := by
  have hc : ContinuousAt (iteratedDeriv n X) e := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) B).symm.continuous.continuousAt.comp
      (hf.continuousAt_iteratedFDeriv le_rfl)
  apply along
  simpa only [Metric.mem_ball, dist_eq_norm] using
    hc.eventually (Metric.ball_mem_nhds _ hd)

private lemma scale (k : ℕ) (h : ℝ) : |h|^k / (k.factorial : ℝ) ≤ |h|^k :=
  div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)

private lemma sharp {k : ℕ} (hk : 1 ≤ k) (hf : ContDiffAt ℝ k X e) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∃ z ∈ uIcc e (e+h),
      ‖X (e+h) - polynomial X k e h‖ ≤
        |h|^k / (k.factorial : ℝ) * ‖iteratedDeriv k X z - iteratedDeriv k X e‖ := by
  cases k with
  | zero => omega
  | succ n =>
    have hpoly (h : ℝ) : polynomial X (n+1) e h = polynomial X n e h +
        (h^(n+1) / ((n+1).factorial : ℝ)) • iteratedDeriv (n+1) X e := by
      rw [polynomial, Finset.sum_range_succ, polynomial]
    simp_rw [hpoly]
    exact bound n _ hf

private lemma small {k : ℕ} (hk : 1 ≤ k) (hf : ContDiffAt ℝ k X e) :
    (fun h => X (e+h) - polynomial X k e h) =o[𝓝 0] (fun h => |h|^k) := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [sharp hk hf, nearby hf hc] with h H hsmall
  obtain ⟨z,hz,H⟩ := H
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _), mul_comm c]
  exact H.trans (mul_le_mul (scale k h) (hsmall z hz).le (norm_nonneg _) (by positivity))

private lemma extra {k : ℕ} (hf : ContDiffAt ℝ (↑(k+1 : ℕ)) X e) :
    (fun h => X (e+h) - polynomial X k e h) =O[𝓝 0] (fun h => |h|^(k+1)) := by
  refine isBigO_iff.mpr ⟨1 + ‖iteratedDeriv (k+1) X e‖, ?_⟩
  filter_upwards [bound k 0 hf, nearby hf zero_lt_one] with h H hsmall
  obtain ⟨z,hz,H⟩ := H
  simp only [smul_zero, add_zero, sub_zero] at H
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _), mul_comm]
  exact H.trans (mul_le_mul (scale _ _) ((norm_le_norm_sub_add _ _).trans
    (add_le_add_left (hsmall z hz).le _)) (norm_nonneg _) (by positivity))


open D13Unified.Ch06.RegularPerturbation

private lemma partialReg {U : Set (ℝ × ℝ)} (ho : IsOpen U) (n : ℕ)
    {G : ℝ × ℝ → B} (hg : ContDiffOn ℝ n G U) :
    ContinuousOn (fun q : ℝ × ℝ => iteratedDeriv n (fun b => G (q.1,b)) q.2) U := by
  induction n generalizing G with
  | zero => simpa using hg.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ] at hg
    have h' := ih (contDiffOn_scalarPartial ho hg)
    apply h'.congr
    intro q hq
    dsimp only
    rw [iteratedDeriv_succ']
    have he : deriv (fun b => G (q.1,b)) =ᶠ[𝓝 q.2] fun b => scalarPartial G (q.1,b) := by
      have hc : ContinuousAt (fun b : ℝ => (q.1,b)) q.2 := by fun_prop
      filter_upwards [hc.preimage_mem_nhds (ho.mem_nhds hq)] with b hb
      exact (hasDerivAt_scalarPartial (q := (q.1,b))
        ((hg.contDiffAt (ho.mem_nhds hb)).differentiableAt (by simp))).deriv
    exact (he.iteratedDeriv n).eq_of_nhds

private lemma regular {U V : Set ℝ} (ho : IsOpen U) (hv : IsOpen V)
    {L R : ℝ} (hsub : Icc L R ⊆ U) {m : ℕ} {G : ℝ × ℝ → B}
    (hg : ContDiffOn ℝ m G (U ×ˢ V)) :
    Specs.dataRegular V m (fun (t : Icc L R) b => G (t,b)) := by
  have hc : Continuous (fun q : Icc L R × ℝ => (q.1.val,q.2)) := by fun_prop
  have hm : MapsTo (fun q : Icc L R × ℝ => (q.1.val,q.2)) (univ ×ˢ V) (U ×ˢ V) :=
    fun q hq => ⟨hsub q.1.property,hq.2⟩
  refine ⟨hg.continuousOn.comp hc.continuousOn hm, fun t => ?_, fun n hn => ?_⟩
  · push_cast
    exact hg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun b hb => ⟨hsub t.property,hb⟩)
  · have hnm : n ≤ m := by exact_mod_cast hn
    have H := partialReg (ho.prod hv) n (hg.of_le (by exact_mod_cast hnm))
    simp_rw [iteratedFDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin n) B).continuous.comp_continuousOn
      (H.comp hc.continuousOn hm)

theorem window : windowSpec := by
  intro E P _ _ _ _ _ _ F m k hk hkm hf a e l r ha hlr href
  obtain ⟨_,ho,hy,hd,hz⟩ := SmoothData.finiteOrder m (hk.trans hkm) F hf
  obtain ⟨U,W,hu,hw,hI,he,hprod⟩ := generalized_tube_lemma
    (isCompact_Icc (a := l) (b := r)) (isCompact_singleton (x := a e)) ho (by
      rintro ⟨t,p⟩ ⟨ht,hp⟩
      change p = a e at hp
      subst p
      exact href t ht)
  obtain ⟨L,_,_,hL,sl⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hu.mem_nhds (hI (left_mem_Icc.mpr hlr)))
  obtain ⟨_,R,_,hR,sr⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hu.mem_nhds (hI (right_mem_Icc.mpr hlr)))
  obtain ⟨hl,hl'⟩ := Icc_mem_nhds_iff.mp hL
  obtain ⟨hr',hr⟩ := Icc_mem_nhds_iff.mp hR
  have d := (hl.trans_le hlr).trans hr
  have hsub : Icc L R ⊆ U := by
    intro t ht
    rcases le_total t l with h|h
    · exact sl ⟨ht.1,h.trans hl'.le⟩
    rcases le_total t r with h'|h'
    · exact hI ⟨h,h'⟩
    exact sr ⟨hr'.le.trans h',ht.2⟩
  obtain ⟨D,hD,hda⟩ := ha.contDiffOn le_rfl (by simp)
  let V := interior (D ∩ a ⁻¹' W)
  have hv : IsOpen V := isOpen_interior
  have ev : e ∈ V := mem_interior_iff_mem_nhds.mpr
    (inter_mem hD (ha.continuousAt.preimage_mem_nhds (hw.mem_nhds (he rfl))))
  let Q := fun q : ℝ × ℝ => (q.1,a q.2)
  have cq : ContDiffOn ℝ m Q (U ×ˢ V) :=
    contDiffOn_fst.prodMk (hda.comp contDiffOn_snd (fun q hq =>
      (interior_subset (s := D ∩ a ⁻¹' W) hq.2).1))
  have mq : MapsTo Q (U ×ˢ V) (solutionDomain F) :=
    fun q hq => hprod ⟨hq.1,(interior_subset (s := D ∩ a ⁻¹' W) hq.2).2⟩
  obtain ⟨S,hcl,hchar,_,_,lift⟩ := trajectoryLift (A := ℝ) (E := E) d
  obtain ⟨X,hX,cX,_⟩ := lift V hv m _ _
    (regular hu hv hsub (hy.comp cq mq)) (regular hu hv hsub (hz.comp cq mq)) (by
      intro b hb t
      have H := hd _ (mq (x := (t.val,b)) ⟨hsub t.property,hb⟩)
      apply H.differentiableAt.hasDerivAt.hasDerivWithinAt.congr
      · intro x hx
        simp [Function.comp_def, Q, projIcc_of_mem _ hx]
      · simp [Function.comp_def,Q])
  have cm : ContDiffAt ℝ m X e := by simpa using cX.contDiffAt (hv.mem_nhds ev)
  have ck : ContDiffAt ℝ k X e := cm.of_le (by exact_mod_cast hkm)
  refine ⟨L,R,hl,hr,d,S,hcl,hchar,X,cm,?_,sharp hk ck,small hk ck,fun h =>
    extra (cm.of_le (by exact_mod_cast Nat.succ_le_of_lt h))⟩
  filter_upwards [hv.mem_nhds ev] with b hb
  intro t
  exact ⟨mq (x := (t.val,b)) ⟨hsub t.property,hb⟩,hX b hb t⟩

private lemma dragDerivative (g t : ℝ) :
    HasDerivAt (fun e => velocity g e t) (g*t^2/2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Tendsto (fun e : ℝ => |-e*t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := {0}ᶜ) (tendsto_id (α := ℝ) (x := 𝓝 0))).neg.mul_const t).abs
  have hb : Tendsto (fun e : ℝ => |g| * |e| * |t|^3) (𝓝[≠] 0) (𝓝 0) := by
    have H : Tendsto (fun e : ℝ => |g| * |e| * |t|^3) (𝓝 0) (𝓝 (|g| * |(0 : ℝ)| * |t|^3)) :=
      (show Continuous (fun e : ℝ => |g| * |e| * |t|^3) by fun_prop).continuousAt
    exact (by simpa using H.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [self_mem_nhdsWithin, hc.eventually (gt_mem_nhds zero_lt_one)] with e he hs
  change e ≠ 0 at he
  have H := Real.exp_bound (x := -e*t) (le_of_lt hs) (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at H
  simp only [zero_add, velocity, he, if_false, if_true, smul_eq_mul,Real.norm_eq_abs]
  rw [show e⁻¹ * (-g * (1 - Real.exp (-e*t)) / e - -g*t) - g*t^2/2 =
    g * (Real.exp (-e*t) - (1 + -e*t + (-e*t)^2/2)) / e^2 by field_simp; ring,
    abs_div,abs_mul,abs_pow,div_le_iff₀ (by positivity)]
  have H' : |Real.exp (-e*t) - (1 + -e*t + (-e*t)^2/2)| ≤ |-e*t|^3 := by
    refine le_trans ?_ (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) 3)
      (show (4 : ℝ)/(6*3) ≤ 1 by norm_num))
    norm_num
    exact H
  refine (mul_le_mul_of_nonneg_left H' (abs_nonneg g)).trans ?_
  rw [abs_mul,abs_neg]
  exact le_of_eq (by ring)

theorem drag : dragSpec := by
  intro g hg
  have hpos : 0 < g*(1/2 - Real.exp (-1)) := by
    apply mul_pos hg
    rw [Real.exp_neg, ← one_div]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num)
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]))
  have gap (e : ℝ) (he : 0 < e) :
      (-g*(1/e) + e*g*(1/e)^2/2) - velocity g e (1/e) = g*(1/2 - Real.exp (-1))/e := by
    simp only [velocity,he.ne',if_false,show -e*(1/e) = -1 by field_simp]
    field_simp
    ring
  refine ⟨fun e => ⟨by simp [velocity],fun t => ?_⟩,
    fun t => ⟨by simp [velocity],dragDerivative g t⟩,hpos,?_,fun e he => ⟨?_,?_⟩⟩
  · unfold velocity
    by_cases h : e = 0
    · subst e
      simpa using (hasDerivAt_id' t).const_mul (-g)
    simp only [h, if_false]
    convert (((((hasDerivAt_id' t).const_mul (-e)).exp.const_sub 1).const_mul (-g)).div_const e)
      using 1
    field_simp
    ring
  · have H : Tendsto (fun e : ℝ => g*(1/2 - Real.exp (-1)) * e⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop hpos
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    rw [← div_eq_mul_inv]
    exact (gap e he).symm
  · have H : Tendsto (fun t : ℝ => -e*t) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr he)).mpr tendsto_id
    unfold velocity
    simpa [he.ne', Function.comp_def] using
      (((Real.tendsto_exp_atBot.comp H).const_sub 1).const_mul (-g)).div_const e
  · exact gap e he

end FourVolumes.EQ02.Perturbation
