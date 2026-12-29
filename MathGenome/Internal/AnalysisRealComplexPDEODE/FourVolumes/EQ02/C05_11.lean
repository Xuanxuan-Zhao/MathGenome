import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.FixedStep
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C02_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.RelativeTime
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_11
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Set Filter MeasureTheory D13Unified Specs.FourVolumes.EQ02.FixedStep
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
namespace FourVolumes.EQ02.C05_11
theorem linear : Specs.FourVolumes.EQ02.C05_11.linear := FixedStep.stability_iff

section
variable {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
local notation "E" => EuclideanSpace 𝕂 (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) 𝕂
private abbrev coords : E ≃L[ℝ] (Fin n → 𝕂) := PiLp.continuousLinearEquiv 2 ℝ _
local notation "e" => coords (𝕂 := 𝕂) (n := n)
private lemma timeOK : SolutionInterval (Ici (0 : ℝ)) :=
  ⟨ordConnected_Ici, 0, (le_refl (0 : ℝ)), 1, (zero_le_one : (0 : ℝ) ≤ 1), zero_ne_one⟩

private lemma estimate {A : ℝ → M} {C α b s T : ℝ} {x v : ℝ → E}
    {I : Set ℝ} (hI : SolutionInterval I) (sub : I ⊆ Ici 0)
    (hA : ContinuousOn A (Ici 0)) (hC : 0 < C) (hb : 0 ≤ b)
    (bound : ∀ r ≥ 0, ∀ t ≥ r, euclideanOperatorNorm (evolution future A t r) ≤
      C * Real.exp (-α * (t - r)))
    (cx : ContinuousOn x I) (cv : ContinuousOn v I)
    (dx : ∀ t ∈ I, HasDerivWithinAt x (Matrix.toEuclideanLin (A t) (x t) + v t) I t)
    (hs : s ∈ I) (hT : T ∈ I) (hst : s ≤ T)
    (small : ∀ t ∈ Icc s T, ‖v t‖ ≤ b * ‖x t‖) :
    ‖x T‖ ≤ C * Real.exp (-(α-C*b)*(T-s)) * ‖x s‖ := by
  let J : TimeInterval := ⟨I, ⟨s, hs⟩, hI.1⟩
  have seg : Icc s T ⊆ I := hI.1.out hs hT
  let P := fun t r (z : E) => (e).symm (evolution J A t r *ᵥ e z)
  have bp (t r : ℝ) (ht : t ∈ I) (hr : r ∈ I) (hrt : r ≤ t) (z : E) :
      ‖P t r z‖ ≤ C * Real.exp (-α*(t-r)) * ‖z‖ := by
    obtain ⟨⟨hc,hd⟩,_,hi⟩ := (C04_02.transport future A timeOK.2 hA r (sub hr)).2.2.1 (e z)
    have eq := ((C04_02.transport J A hI.2 (hA.mono sub) r hr).2.2.2 t ht).1 _
      ⟨hc.mono sub, fun u hu => (hd u (sub hu)).mono sub⟩
    dsimp only at hi
    rw [hi] at eq
    unfold P
    rw [← eq]
    exact ((Matrix.toEuclideanLin (evolution future A t r)).toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (bound r (sub hr) t hrt) (norm_nonneg z))
  obtain ⟨_,_,_,_,unique,_⟩ := Ch07.VariationConstants.variation_of_constants 𝕂 n J A
    (e ∘ v) s (e (x s)) hs (hA.mono sub) ((e).continuous.comp_continuousOn cv)
  have eq := unique (e ∘ x) ((e).continuous.comp_continuousOn cx) rfl (by
    intro t ht
    have d := (e).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (dx t ht)
    rw [map_add] at d
    exact d)
  let u := fun t => Real.exp (α*(t-s)) * ‖x t‖
  have cu : ContinuousOn u (Icc s T) :=
    (by fun_prop : Continuous (fun t => Real.exp (α*(t-s)))).continuousOn.mul (cx.mono seg).norm
  have step (t : ℝ) (ht : t ∈ Icc s T) :
      u t ≤ C * ‖x s‖ + ∫ r in s..t, C*b*u r := by
    have form : x t = P t s (x s) + ∫ r in s..t, P t r (v r) := by
      have q := congrArg (e).symm (eq (seg ht))
      dsimp only [Function.comp_apply] at q
      rw [ContinuousLinearEquiv.symm_apply_apply, map_add, intervalIntegral.integral_of_le ht.1,
        ← ContinuousLinearEquiv.integral_comp_comm] at q
      rw [intervalIntegral.integral_of_le ht.1]
      exact q
    have bi : ‖∫ r in s..t, P t r (v r)‖ ≤
        ∫ r in s..t, Real.exp (-α*(t-s)) * (C*b*u r) := by
      apply intervalIntegral.norm_integral_le_of_norm_le ht.1
      · apply Eventually.of_forall
        intro r hr
        have hr' : r ∈ Icc s T := ⟨hr.1.le,hr.2.trans ht.2⟩
        refine (bp t r (seg ht) (seg hr') hr.2 _).trans ?_
        refine (mul_le_mul_of_nonneg_left (small r hr') (by positivity :
          0 ≤ C * Real.exp (-α*(t-r)))).trans_eq ?_
        unfold u
        rw [show -α*(t-r) = -α*(t-s)+α*(r-s) by ring, Real.exp_add]
        ring
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le ht.1]
        exact continuousOn_const.mul (continuousOn_const.mul (cu.mono (Icc_subset_Icc_right ht.2)))
    rw [intervalIntegral.integral_const_mul] at bi
    have q := (norm_add_le _ _).trans (add_le_add (bp t s (seg ht) hs ht.1 (x s)) bi)
    rw [← form] at q
    apply (mul_le_mul_of_nonneg_left q (Real.exp_pos (α*(t-s))).le).trans_eq
    rw [neg_mul, Real.exp_neg]
    field_simp
  have q := gronwallAllowanceForward (a := fun _ => C * ‖x s‖) (b := fun _ => C*b)
    cu continuousOn_const (continuousOn_const.integrableOn_Icc)
    (Eventually.of_forall fun _ => mul_nonneg hC.le hb) step T ⟨hst,le_rfl⟩
  have last := q.1.trans (q.2 (fun _ _ _ _ _ => le_rfl))
  rw [intervalIntegral.integral_const, smul_eq_mul] at last
  apply le_of_mul_le_mul_left _ (Real.exp_pos (α*(T-s)))
  refine last.trans_eq ?_
  rw [show -(α-C*b)*(T-s) = -(α*(T-s)) + (T-s)*(C*b) by ring, Real.exp_add, Real.exp_neg]
  field_simp
end

private lemma stay {s t R : ℝ} {w : ℝ → ℝ} (hst : s ≤ t)
    (hc : ContinuousOn w (Icc s t)) (hs : w s < R)
    (h : ∀ a ∈ Icc s t, (∀ r ∈ Icc s a, w r ≤ R) → w a < R) : w t < R := by
  by_contra! bad
  have ex (a) (ha : a ∈ Icc s t) (hw : R ≤ w a) : ∃ u ∈ Icc s a, w u = R :=
    intermediate_value_Icc ha.1 (hc.mono (Icc_subset_Icc_right ha.2)) ⟨hs.le, hw⟩
  have hk : IsCompact {a ∈ Icc s t | w a = R} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hc continuousOn_const)
      (fun _ ha => ha.1)
  obtain ⟨u,hu,he⟩ := ex t ⟨hst, le_rfl⟩ bad
  obtain ⟨a,⟨ha,eq⟩,least⟩ := hk.exists_isLeast ⟨u,hu,he⟩
  apply (h a ha _).ne eq
  intro r hr
  by_contra! big
  obtain ⟨z,hz,ez⟩ := ex r ⟨hr.1,hr.2.trans ha.2⟩ big.le
  have az := least (show z ∈ {a ∈ Icc s t | w a = R} from
    ⟨⟨hz.1,hz.2.trans (hr.2.trans ha.2)⟩,ez⟩)
  exact big.ne ((congrArg w (hr.2.trans az |>.antisymm hz.2)).trans ez).symm

private lemma future_of_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set (ℝ × E)} {f : ℝ → E → E}
    {I : Set ℝ} {x : ℝ → E} {s R : ℝ} (ho : RelativelyOpenDomain (Ici 0) U)
    (hf : ContinuousOn (Function.uncurry f) U) (hm : MaximalClassicalSolution U f I x)
    (hs : s ∈ I) (hs0 : 0 ≤ s)
    (tube : ∀ t ≥ 0, ∀ y, ‖y‖ ≤ R → (t,y) ∈ U)
    (bd : ∀ t ∈ I, s ≤ t → ‖x t‖ ≤ R) : Ici s ⊆ I := by
  intro t ht
  by_contra bad
  have ub : BddAbove I := ⟨t,fun u hu => le_of_not_gt fun h =>
    bad (hm.1.1.1.out hs hu ⟨ht,h.le⟩)⟩
  have lub := isLUB_csSup ⟨s,hs⟩ ub
  have lt : s < sSup I := by
    have mem : I ∈ 𝓝[>] s := nhdsWithin_mono s (Ioi_subset_Ici_self.trans
      (Ici_subset_Ici.mpr hs0)) (RelativeTime.relativelyOpen timeOK ho hf hm s hs)
    obtain ⟨r,hr,hr'⟩ := (eventually_mem_nhdsWithin.and (show ∀ᶠ r in 𝓝[>] s, r ∈ I from mem) :
      ∀ᶠ r in 𝓝[>] s, r ∈ Ioi s ∧ r ∈ I).exists
    exact lt_of_lt_of_le hr (lub.1 hr')
  have esc := RelativeTime.escapeRight timeOK ho hf hm lub
    (by rw [interior_Ici]; exact hs0.trans_lt lt)
    (isCompact_Icc (a := s) (b := sSup I) |>.prod (isCompact_closedBall (0 : E) R))
    (by
      rintro ⟨u,y⟩ ⟨hu,hy⟩
      exact tube u (hs0.trans hu.1) y (by simpa [Metric.mem_closedBall] using hy))
  obtain ⟨r,hr,hout⟩ := ((show ∀ᶠ r in 𝓝[<] (sSup I), r ∈ Ioo s (sSup I) from Ioo_mem_nhdsLT lt).and esc).exists
  obtain ⟨z,hz,hz'⟩ := lub.exists_between hr.2
  have ri := hm.1.1.1.out hs hz ⟨hr.1.le,hz'.1.le⟩
  exact hout ⟨⟨hr.1.le,hr.2.le⟩, by simpa [Metric.mem_closedBall] using bd r ri hr.1.le⟩

theorem perturbation : Specs.FourVolumes.EQ02.C05_11.perturbation := by
  intro K _ n A U g C α b R hA ho hg hC hα hR gap bound small
  let f := fun t x => Matrix.toEuclideanLin (A t) x + g t x
  have hf : ContinuousOn (Function.uncurry f) U := by
    have ca : ContinuousOn (fun p => A p.1) U :=
      hA.comp continuousOn_fst (fun _ hp => (ho.1 hp).1)
    let L := coords (𝕂 := K) (n := n)
    have cm : Continuous (fun p : Matrix (Fin n) (Fin n) K × (Fin n → K) => p.1 *ᵥ p.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    exact (L.symm.continuous.comp_continuousOn (cm.comp_continuousOn
      (ca.prodMk (L.continuous.comp_continuousOn continuousOn_snd)))).add hg
  have half : 0 < R/2 := half_pos hR
  refine ⟨min (R/2) (R/2/C), lt_min half (div_pos half hC), ?_⟩
  intro s hs I x hm si init
  have ini := lt_min_iff.mp init
  have low : C * ‖x s‖ < R/2 := by rw [mul_comm]; exact (lt_div_iff₀ hC).mp ini.2
  have sub : I ⊆ Ici (0 : ℝ) := fun t ht => (ho.1 (hm.1.2.1 t ht)).1
  have cx := hm.1.2.2.1
  have cv : ContinuousOn (fun t => g t (x t)) I :=
    hg.comp (continuousOn_id.prodMk cx) (fun t ht => hm.1.2.1 t ht)
  have est (t) (ht : t ∈ I) (st : s ≤ t) (h : ∀ r ∈ Icc s t, ‖x r‖ ≤ R/2) :
      ‖x t‖ ≤ C * Real.exp (-(α-C*b)*(t-s)) * ‖x s‖ := by
    have sm (r) (hr : r ∈ Icc s t) :=
      (small r (hs.trans hr.1) (x r) ((h r hr).trans_lt (half_lt_self hR))).2
    rcases le_or_gt 0 b with hb|hb
    · exact estimate hm.1.1 sub hA hC hb bound cx cv hm.1.2.2.2.2 si ht st sm
    have z : ‖x t‖ ≤ 0 := le_of_not_gt fun pos =>
      (mul_neg_of_neg_of_pos hb pos).not_ge ((norm_nonneg _).trans (sm t ⟨st,le_rfl⟩))
    exact z.trans (by positivity)
  have stayIn (t) (ht : t ∈ I) (st : s ≤ t) : ‖x t‖ ≤ R/2 := by
    apply le_of_lt
    refine stay st (cx.norm.mono (hm.1.1.1.out si ht)) ini.1 ?_
    intro a ha h
    apply lt_of_le_of_lt (est a (hm.1.1.1.out si ht ha) ha.1 h) _
    have he := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr gap.le))
        (sub_nonneg.mpr ha.1))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC.le he) (norm_nonneg _)) low
  have fut := future_of_bound ho hf hm si hs
    (fun t ht y hy => (small t ht y (hy.trans_lt (half_lt_self hR))).1) stayIn
  exact ⟨fut, fun t ht => est t (fut ht) ht fun r hr => stayIn r (fut hr.1) hr.1⟩

private def H (x : ℝ) := Real.sign x / Real.sqrt (-Real.log |x|)

private lemma oddH (x : ℝ) : H (-x) = -H x := by
  simp [H, Real.sign_neg, neg_div]

private lemma posH {x : ℝ} (hx : 0 < x) (h : x < 1) : 0 < H x := by
  rw [H, Real.sign_of_pos hx, abs_of_pos hx]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg hx h)))

private lemma monoH {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) : H x < H y := by
  rcases hx.eq_or_lt with rfl|hx
  · simpa [H, Real.sign_zero] using posH hxy hy
  have yp := hx.trans hxy
  rw [H,H,Real.sign_of_pos hx, Real.sign_of_pos yp,abs_of_pos hx,abs_of_pos yp]
  have p := neg_pos.mpr (Real.log_neg yp hy)
  exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr p)
    (Real.sqrt_lt_sqrt p.le (neg_lt_neg (Real.log_lt_log hx hxy)))

private lemma ontoH {y : ℝ} (hy : 0 < y) : ∃ x ∈ Ioo (-1 : ℝ) 1, H x = y := by
  let x := Real.exp (-(y^2)⁻¹)
  have xp : 0 < x := Real.exp_pos _
  refine ⟨x, ⟨by linarith, Real.exp_lt_one_iff.mpr (by exact neg_lt_zero.mpr (by positivity))⟩, ?_⟩
  rw [H, Real.sign_of_pos xp, abs_of_pos xp]
  simp [x,Real.sqrt_inv,Real.sqrt_sq hy.le]

private def cubic (y t : ℝ) := y / Real.sqrt (1 + t*y^2)

private lemma flowH (x t : ℝ) (hx : |x| < 1) (ht : 0 ≤ t) :
    H (Real.exp (-t)*x) = cubic (H x) t := by
  by_cases z : x = 0
  · simp [z,H,cubic,Real.sign_zero]
  have ep := Real.exp_pos (-t)
  have sg : Real.sign (Real.exp (-t)*x) = Real.sign x := by
    rcases lt_or_gt_of_ne z with h|h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg ep h)]
    · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos ep h)]
  have sq : (Real.sign x)^2 = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero x z with a|a <;> rw [a] <;> norm_num
  have p := neg_pos.mpr (Real.log_neg (abs_pos.mpr z) hx)
  rw [H,sg,abs_mul,abs_of_pos ep,Real.log_mul ep.ne' (abs_ne_zero.mpr z),Real.log_exp,
    cubic,H,div_pow,sq,Real.sq_sqrt p.le, div_div, ← Real.sqrt_mul p.le]
  congr 2
  rw [mul_add, mul_one, mul_left_comm _ t, one_div, mul_inv_cancel₀ p.ne']
  ring

private lemma cubic_deriv (y t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (cubic y) (-(cubic y t)^3 / 2) t := by
  have p : 0 < 1 + t*y^2 := by positivity
  have q := (((hasDerivAt_id' t).mul_const (y^2)).const_add 1).sqrt p.ne'
  convert (hasDerivAt_const t y).div q (Real.sqrt_pos.mpr p).ne' using 1
  all_goals first | rfl | (unfold cubic; field_simp; ring)

private lemma noRate (r C α : ℝ) (hr : 0 < r) (hc : 0 < C) (ha : 0 < α) :
    ∃ y t : ℝ, |y| < r ∧ 0 ≤ t ∧ C * Real.exp (-α*t) * |y| < |cubic y t| := by
  let t := 2*C/α
  have tp : 0 < t := by unfold t; positivity
  have small : C * Real.exp (-α*t) < 1/2 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<2)]
    have := Real.add_one_le_exp (α*t)
    rw [show α*t = 2*C by unfold t; field_simp] at *
    linarith
  obtain ⟨y,yp,yl⟩ := exists_between (lt_min hr (show 0 < 1 / Real.sqrt t by positivity))
  have ys := (lt_div_iff₀ (Real.sqrt_pos.mpr tp)).mp (lt_min_iff.mp yl).2
  have q : Real.sqrt (1+t*y^2) < 2 := by
    have yy := pow_lt_pow_left₀ ys (by positivity) (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow,Real.sq_sqrt tp.le] at yy
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+t*y^2 by positivity)]
  refine ⟨y,t,by rw [abs_of_pos yp]; exact (lt_min_iff.mp yl).1,tp.le,?_⟩
  rw [abs_of_pos yp, cubic, abs_of_pos (by positivity : 0 < y / Real.sqrt (1+t*y^2))]
  calc
    _ < 1/2*y := mul_lt_mul_of_pos_right small yp
    _ = y/2 := by ring
    _ < _ := div_lt_div_of_pos_left yp (by positivity) q

theorem conjugacy : Specs.FourVolumes.EQ02.C05_11.conjugacy := by
  let h := fun x : Ioo (-1 : ℝ) 1 => H x.val
  have mono : StrictMono h := by
    intro x y lt
    change x.val < y.val at lt
    change H x.val < H y.val
    rcases le_or_gt 0 x.val with hx|hx
    · exact monoH hx lt y.property.2
    rcases le_or_gt y.val 0 with hy|hy
    · have a := monoH (neg_nonneg.mpr hy) (neg_lt_neg lt)
        (show -x.val < 1 by linarith [x.property.1])
      rwa [oddH,oddH,neg_lt_neg_iff] at a
    have a := posH (neg_pos.mpr hx) (show -x.val < 1 by linarith [x.property.1])
    rw [oddH] at a
    exact (neg_pos.mp a).trans (posH hy y.property.2)
  have onto : Function.Surjective h := by
    intro y
    rcases lt_trichotomy y 0 with hy|rfl|hy
    · obtain ⟨x,⟨xl,xu⟩,xe⟩ := ontoH (neg_pos.mpr hy)
      refine ⟨⟨-x,by constructor <;> linarith⟩,?_⟩
      change H (-x) = y
      rw [oddH,xe,neg_neg]
    · exact ⟨⟨0, by norm_num⟩, by simp [h,H, Real.sign_zero]⟩
    · obtain ⟨x,hx,xe⟩ := ontoH hy
      exact ⟨⟨x,hx⟩,xe⟩
  refine ⟨(mono.orderIsoOfSurjective h onto).toHomeomorph, fun _ => rfl,
    show H 0 = 0 by simp [H,Real.sign_zero], ?_, cubic, fun y => by simp [cubic],
    cubic_deriv, ?_, noRate⟩
  · intro x t
    refine ⟨?_, by rw [abs_mul, abs_of_pos (Real.exp_pos _)]⟩
    simpa using (((hasDerivAt_id' t).neg.exp).mul_const x)
  intro x t ht
  have hx := abs_lt.mpr x.property
  have hz : |Real.exp (-t)*x.val| < 1 := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr ht))).trans_lt hx
  exact ⟨⟨_,abs_lt.mp hz⟩,rfl,flowH _ _ hx ht⟩

end FourVolumes.EQ02.C05_11
