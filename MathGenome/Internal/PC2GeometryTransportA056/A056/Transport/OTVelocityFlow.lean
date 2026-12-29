import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTVelocityFlow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open MeasureTheory Set Filter Function ODE
open scoped NNReal ENNReal Topology Nat

namespace A056.OTVelocityFlow
variable {d : ℕ} {a b s t : ℝ} {v : ℝ → E d → E d} {K : ℝ≥0}

private theorem solve (hc : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hl : ∀ t ∈ Icc a b, LipschitzWith K (v t)) (hs : s ∈ Icc a b) (x : E d) :
    ∃ f : ℝ → E d, f s = x ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt f (v t (f t)) (Icc a b) t := by
  let ext (f : C(Icc a b, E d)) := fun r => f (projIcc a b (hs.1.trans hs.2) r)
  have ce (f : C(Icc a b, E d)) : Continuous (ext f) := f.continuous.comp continuous_projIcc
  have der (f : C(Icc a b, E d)) (r) (hr : r ∈ Icc a b) :=
    hasDerivWithinAt_picard_Icc hs hc (ce f).continuousOn (fun _ _ => mem_univ _) x hr
  let P (f : C(Icc a b, E d)) : C(Icc a b, E d) :=
    ⟨_, continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn (picard v s x (ext f))
      (Icc a b) from fun r hr => (der f r hr).continuousWithinAt)⟩
  have intg (f : C(Icc a b, E d)) (r : Icc a b) :
      IntervalIntegrable (fun z => v z (ext f z)) volume s r :=
    ((ODE.continuousOn_comp hc (ce f).continuousOn (fun _ _ => mem_univ _)).mono
      (uIcc_subset_Icc hs r.2)).intervalIntegrable
  have est (f g : C(Icc a b, E d)) (n : ℕ) (r : Icc a b) :
      dist (P^[n] f r) (P^[n] g r) ≤ (K * |r.val - s|)^n / n ! * dist f g := by
    induction n generalizing r with
    | zero => simpa using ContinuousMap.dist_apply_le_dist (f := f) (g := g) r
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
      change ‖picard v s x (ext (P^[n] f)) r - picard v s x (ext (P^[n] g)) r‖ ≤ _
      rw [picard_apply, picard_apply, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (intg _ r) (intg _ r)]
      calc
        _ ≤ ∫ z in uIoc s r.val, (K : ℝ)^(n+1) * |z-s|^n / n ! * dist f g := by
          rw [intervalIntegral.norm_intervalIntegral_eq]
          apply norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop))
          apply (ae_restrict_mem measurableSet_Ioc).mono
          intro z hz
          have hz' := uIcc_subset_Icc hs r.2 (uIoc_subset_uIcc hz)
          rw [← dist_eq_norm]
          refine ((hl z hz').dist_le_mul _ _).trans ?_
          simp only [ext, projIcc_of_mem _ hz']
          rw [pow_succ', mul_assoc, mul_div_assoc, mul_assoc]
          gcongr
          rw [← mul_pow]
          exact ih ⟨z,hz'⟩
        _ ≤ _ := by
          apply le_of_abs_le
          rw [← intervalIntegral.abs_intervalIntegral_eq, intervalIntegral.integral_mul_const,
            intervalIntegral.integral_div, intervalIntegral.integral_const_mul, abs_mul, abs_div,
            abs_mul, intervalIntegral.abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc, abs_div,
            abs_pow, abs_pow, abs_dist, NNReal.abs_eq, abs_abs, mul_div, div_div, ← abs_mul,
            ← Nat.cast_succ, ← Nat.cast_mul, ← Nat.factorial_succ, Nat.abs_cast, ← mul_pow]
  have hab := hs.1.trans hs.2
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop ((K : ℝ)*(b-a))).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  have pos : 0 ≤ ((K : ℝ)*(b-a))^n / n ! := by have := sub_nonneg.mpr hab; positivity
  have con : ContractingWith ⟨_,pos⟩ (P^[n]) := by
    refine ⟨hn, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    apply (ContinuousMap.dist_le (mul_nonneg pos dist_nonneg)).mpr
    intro r
    refine (est f g n r).trans ?_
    gcongr
    exact abs_sub_le_iff.mpr ⟨by linarith [r.2.2,hs.1], by linarith [r.2.1,hs.2]⟩
  obtain ⟨f,hf⟩ : ∃ f, P f = f := ⟨_,con.isFixedPt_fixedPoint_iterate⟩
  have eq : EqOn (ext f) (picard v s x (ext f)) (Icc a b) := by
    intro r hr
    change f _ = P f ⟨r,hr⟩
    rw [hf,projIcc_of_mem]
  exact ⟨ext f, (eq hs).trans picard_apply₀, fun r hr =>
    (der f r hr).congr eq (eq hr)⟩

private theorem forward {f g : ℝ → E d}
    (hf : ∀ r ∈ Icc a b, HasDerivWithinAt f (g r) (Icc a b) r)
    (hg : ∀ r ∈ Icc a b, ‖g r‖ ≤ K * ‖f r‖)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖f t‖ ≤ ‖f s‖ * Real.exp (K * (b-a)) := by
  have sub := Icc_subset_Icc hs.1 ht.2
  have H := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := g)
    (a := s) (b := t) (K := K) (ε := 0)
    (fun r hr => ((hf r (sub hr)).mono sub).continuousWithinAt)
    (fun r hr => (hf r (sub (Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hr.2) (Icc_subset_Icc (hs.1.trans hr.1) ht.2)))
    le_rfl (fun r hr => by simpa using hg r (sub (Ico_subset_Icc_self hr))) t ⟨hst,le_rfl⟩
  rw [gronwallBound_ε0] at H
  exact H.trans (by gcongr <;> first | exact ht.2 | exact hs.1)

private theorem compare {f g : ℝ → E d}
    (hl : ∀ t ∈ Icc a b, LipschitzWith K (v t))
    (hf : ∀ r ∈ Icc a b, HasDerivWithinAt f (v r (f r)) (Icc a b) r)
    (hg : ∀ r ∈ Icc a b, HasDerivWithinAt g (v r (g r)) (Icc a b) r)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist (f t) (g t) ≤ ‖f s - g s‖ * Real.exp (K * (b-a)) := by
  let F := fun r => f r - g r
  let G := fun r => v r (f r) - v r (g r)
  have h (r) (hr : r ∈ Icc a b) : HasDerivWithinAt F (G r) (Icc a b) r :=
    (hf r hr).sub (hg r hr)
  have j (r) (hr : r ∈ Icc a b) : ‖G r‖ ≤ K * ‖F r‖ := by
    simpa only [dist_eq_norm] using (hl r hr).dist_le_mul (f r) (g r)
  rw [dist_eq_norm]
  rcases le_total s t with hst|hst
  · have H := forward (f := F) (g := G) (K := K) h j hs ht hst
    exact H
  have m : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) :=
    fun _ hr => ⟨le_neg.mp hr.2,neg_le.mp hr.1⟩
  have hn (r) (hr : r ∈ Icc (-b) (-a)) :
      HasDerivWithinAt (F ∘ Neg.neg) (-G (-r)) (Icc (-b) (-a)) r := by
    convert HasFDerivWithinAt.comp_hasDerivWithinAt r (h (-r) (m hr))
      (hasDerivAt_neg r).hasDerivWithinAt m using 1
    simp
  have H := forward (f := F ∘ Neg.neg) (g := fun r => -G (-r)) (K := K) hn (fun r hr => by rw [norm_neg]; exact j _ (m hr))
    (s := -s) (t := -t) ⟨neg_le_neg hs.2,neg_le_neg hs.1⟩
    ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩ (neg_le_neg hst)
  simpa [F,sub_eq_add_neg,add_comm] using H

private theorem dominated {μ : Measure (E d)} {B : E d → ℝ}
    (hB : MemLp B 2 μ) (F : ℝ → E d → E d)
    (hF : ∀ᶠ h in 𝓝[≠] (0 : ℝ), Continuous (F h) ∧ ∀ x, ‖F h x‖ ≤ B x)
    (lim : ∀ x, Tendsto (fun h => F h x) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun h => eLpNorm (F h) 2 μ) (𝓝[≠] 0) (𝓝 0) := by
  have hp : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2 : ℝ≥0∞) ≠ ∞ := by simp
  let q := (2 : ℝ≥0∞).toReal
  have hq : 0 < q := ENNReal.toReal_pos hp ht
  have main : Tendsto (fun h => ∫⁻ x, ‖F h x‖ₑ ^ q ∂μ) (𝓝[≠] 0) (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    apply tendsto_lintegral_filter_of_dominated_convergence (fun x => ‖B x‖ₑ ^ q)
    · filter_upwards [hF] with h hh
      exact (ENNReal.continuous_rpow_const.comp hh.1.enorm).measurable
    · filter_upwards [hF] with h hh
      exact Eventually.of_forall fun x => ENNReal.rpow_le_rpow
        (enorm_le_iff_norm_le.mpr ((hh.2 x).trans (le_abs_self _))) hq.le
    · exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp ht hB).ne
    · apply Eventually.of_forall
      intro x
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hq] using
        (ENNReal.continuous_rpow_const (y := q)).continuousAt.tendsto.comp (lim x).enorm
  have H := (ENNReal.continuous_rpow_const (y := 1/q)).continuousAt.tendsto.comp main
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at H
  apply H.congr'
  filter_upwards [hF] with h hh
  exact (eLpNorm_eq_lintegral_rpow_enorm_toReal hp ht hh.1.aestronglyMeasurable).symm


private theorem limit {S : ℝ → ℝ → E d → E d} {C : ℝ≥0}
    (hc : ContinuousOn (uncurry v) (Icc a b ×ˢ univ))
    (hl : ∀ t ∈ Icc a b, LipschitzWith K (v t))
    (hs : s ∈ Ioo a b) (init : ∀ x, S s s x = x)
    (der : ∀ x r, r ∈ Icc a b →
      HasDerivWithinAt (fun t => S s t x) (v r (S s r x)) (Icc a b) r)
    (lip : ∀ r ∈ Icc a b, LipschitzWith C (S s r))
    (growth : ∀ r ∈ Icc a b, ∀ x, ‖S s r x‖ ≤ C * (1 + ‖x‖))
    (μ : Measure (E d)) [IsProbabilityMeasure μ] (hm : MemLp id 2 μ) :
    Tendsto (fun h : ℝ => eLpNorm
      (fun x => h⁻¹ • (S s (s+h) x - x) - v s x) 2 μ) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ODE.continuousOn_comp hc (continuousOn_const (c := (0 : E d))) (fun _ _ => mem_univ _))
  let B := fun x : E d => (K : ℝ) * (C * (1 + ‖x‖)) + M
  have mb : MemLp B 2 μ :=
    ((((memLp_const (1 : ℝ)).add hm.norm).const_mul (C : ℝ)).const_mul (K : ℝ)).add
      (memLp_const M)
  have speed (r) (hr : r ∈ Icc a b) (x) : ‖v r (S s r x)‖ ≤ B x := by
    have H := (hl r hr).dist_le_mul (S s r x) 0
    rw [dist_zero_right, dist_eq_norm] at H
    exact (norm_le_norm_sub_add _ (v r 0)).trans
      (add_le_add (H.trans (mul_le_mul_of_nonneg_left (growth r hr x) K.coe_nonneg)) (hM r hr))
  have mem := Icc_mem_nhds hs.1 hs.2
  have hs' := Ioo_subset_Icc_self hs
  apply dominated (mb.add mb)
  · have ev : ∀ᶠ h : ℝ in 𝓝[≠] 0, s+h ∈ Icc a b :=
      ((continuous_const.add continuous_id).continuousWithinAt (x := (0 : ℝ))
        (s := {0}ᶜ) (f := fun h => s+h)) (by simpa using mem)
    filter_upwards [ev,self_mem_nhdsWithin] with h hh hn
    refine ⟨(continuous_const (y := h⁻¹) |>.smul ((lip _ hh).continuous.sub continuous_id)).sub
      (hl _ hs').continuous, fun x => ?_⟩
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (der x)
      (fun r hr => speed r hr x) (convex_Icc a b) hs' hh
    rw [init,add_sub_cancel_left] at H
    have J := speed s hs' x
    rw [init] at J
    refine (norm_sub_le _ _).trans (add_le_add ?_ J)
    rw [norm_smul, norm_inv]
    have hh0 : h ≠ 0 := hn
    calc
      _ ≤ ‖h‖⁻¹ * (B x * ‖h‖) := mul_le_mul_of_nonneg_left H (by positivity)
      _ = B x := by field_simp
  · intro x
    have H := hasDerivAt_iff_tendsto_slope_zero.mp ((der x s hs').hasDerivAt mem)
    simp only [init] at H
    simpa using H.sub_const (v s x)


theorem existsFlow : existsFlowSpec := by
  intro d a b v K hc hl
  have sol (s : ℝ) (x : E d) : ∃ f : ℝ → E d, s ∈ Icc a b →
      f s = x ∧ ∀ t ∈ Icc a b, HasDerivWithinAt f (v t (f t)) (Icc a b) t := by
    by_cases hs : s ∈ Icc a b
    · obtain ⟨f,hf⟩ := solve hc hl hs x
      exact ⟨f, fun _ => hf⟩
    exact ⟨fun _ => x, fun h => (hs h).elim⟩
  choose f hf using sol
  let S := fun s t x => f s x t
  have init (s) (hs : s ∈ Icc a b) (x) : S s s x = x := (hf s x hs).1
  have der (s) (hs : s ∈ Icc a b) (x) (t) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun r => S s r x) (v t (S s t x)) (Icc a b) t :=
    (hf s x hs).2 t ht
  let L := Real.exp (K * (b-a))
  have hL : 0 ≤ L := (Real.exp_pos _).le
  have cmp (s) (hs : s ∈ Icc a b) (t) (ht : t ∈ Icc a b)
      (u) (hu : u ∈ Icc a b) (x y : E d) :
      dist (S t u y) (S s u x) ≤ dist y (S s t x) * L := by
    have H := compare (f := f t y) (g := f s x) hl (hf t y ht).2 (hf s x hs).2 ht hu
    rw [(hf t y ht).1, ← dist_eq_norm] at H
    exact H
  have comp (s) (hs : s ∈ Icc a b) (t) (ht : t ∈ Icc a b)
      (u) (hu : u ∈ Icc a b) (x) : S t u (S s t x) = S s u x := by
    have H := cmp s hs t ht u hu x (S s t x)
    simpa using H
  have ref : ContinuousOn (fun r => S a r 0) (Icc a b) :=
    fun r hr => (der a ⟨le_rfl,hr.1.trans hr.2⟩ 0 r hr).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ref
  let C : ℝ≥0 := ⟨L + |M| * L + |M|, by positivity⟩
  have lc : L ≤ (C : ℝ) := by
    change L ≤ L + |M| * L + |M|
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  have lip (s) (hs : s ∈ Icc a b) (t) (ht : t ∈ Icc a b) : LipschitzWith C (S s t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H := cmp s hs s hs t ht y x
    rw [init s hs, mul_comm] at H
    exact H.trans (mul_le_mul_of_nonneg_right lc dist_nonneg)
  have growth (s) (hs : s ∈ Icc a b) (t) (ht : t ∈ Icc a b) (x) :
      ‖S s t x‖ ≤ C * (1 + ‖x‖) := by
    have H := cmp a ⟨le_rfl,hs.1.trans hs.2⟩ s hs t ht 0 x
    rw [dist_eq_norm, dist_eq_norm] at H
    have hm (r) (hr : r ∈ Icc a b) : ‖S a r 0‖ ≤ |M| := (hM r hr).trans (le_abs_self _)
    calc
      _ ≤ ‖S s t x - S a t 0‖ + ‖S a t 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (‖x‖ + |M|) * L + |M| := add_le_add (H.trans (mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add le_rfl (hm s hs))) hL)) (hm t ht)
      _ ≤ L + |M| * L + |M| + C * ‖x‖ := by
        linarith [mul_le_mul_of_nonneg_right lc (norm_nonneg x)]
      _ = _ := by rw [mul_add,mul_one]; rfl
  refine ⟨S,C,init,der,comp,?_,lip,growth,?_⟩
  · intro s hs t ht x
    exact (comp s hs t ht s hs x).trans (init s hs x)
  · intro s hs μ hμ hm
    have h := Ioo_subset_Icc_self hs
    exact limit (S := S) hc hl hs (init s h) (der s h) (lip s h) (growth s h) μ hm

end A056.OTVelocityFlow
