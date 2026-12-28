import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.Contours
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
namespace FourVolumeAnalysis.AN09
open Set Filter Complex ExpandedFA.BanachAlgebra.ContourCalculus
open scoped Topology

private def rat (p : ℝ → ℂ) (z : ℂ) := (p 0 - z) / (p 1 - z)

private lemma slit {p : ℝ → ℂ} (hp : ∀ t ∈ Icc (0 : ℝ) 1,
    p t = p 0 + t • (p 1 - p 0)) {z : ℂ} (hz : z ∉ p '' Icc 0 1) :
    rat p z ∈ slitPlane := by
  have hb : p 1 - z ≠ 0 := sub_ne_zero.mpr fun h => hz ⟨1, right_mem_Icc.mpr zero_le_one, h⟩
  rw [mem_slitPlane_iff]
  by_contra! h
  let r := (rat p z).re
  have he : (r : ℂ) * (p 1 - z) = p 0 - z := by
    rw [show (r : ℂ) = rat p z by apply Complex.ext <;> simp [r,h.2], rat, div_mul_cancel₀ _ hb]
  have hr : r ≤ 0 := h.1
  have hn : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show r ≠ 1 by linarith))
  have ht : r / (r - 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg_of_nonpos hr (by linarith), (div_le_iff_of_neg (by linarith : r - 1 < 0)).2 (by linarith)⟩
  apply hz
  refine ⟨_,ht,?_⟩
  rw [hp _ ht, real_smul, ofReal_div, ofReal_sub, ofReal_one]
  field_simp
  linear_combination he

private def turn : ℂ := 2 * Real.pi * I
/- The inverse ratio puts the value on the cut on the exterior side of the edge. -/
private def angleLog (p : ℝ → ℂ) (z : ℂ) := -log (rat p z)

private lemma edgeIntegral {γ : C1Arc} (hp : ∀ t ∈ Icc (0 : ℝ) 1,
    γ.path t = γ.path 0 + t • (γ.path 1 - γ.path 0)) {z : ℂ}
    (hz : z ∉ γ.path '' Icc 0 1) :
    (∫ t in (0 : ℝ)..1, γ.velocity t • (γ.path t - z)⁻¹) = angleLog γ.path z := by
  have ha : γ.path 0 - z ≠ 0 := sub_ne_zero.mpr fun h => hz ⟨0, left_mem_Icc.mpr zero_le_one, h⟩
  have hs := slit hp hz
  let d := (γ.path 1 - γ.path 0) / (γ.path 0 - z)
  have he : (rat γ.path z)⁻¹ = 1 + d := by
    unfold rat d
    rw [inv_div]
    field_simp
    ring
  have hi : (rat γ.path z)⁻¹ ∈ slitPlane := by
    have hn := normSq_pos.mpr (slitPlane_ne_zero hs)
    rw [mem_slitPlane_iff, inv_re, inv_im]
    exact (mem_slitPlane_iff.mp hs).imp (fun h => div_pos h hn) (fun h => div_ne_zero (neg_ne_zero.mpr h) hn.ne')
  rw [angleLog, ← log_inv _ (slitPlane_arg_ne_pi hs), he,
    log_eq_integral (he ▸ hi), ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hv : γ.velocity t = γ.path 1 - γ.path 0 := by
    rw [← C1Arc.line_velocity _ _ ht]
    exact derivWithin_congr hp (hp t ht)
  dsimp only
  rw [hv, hp _ ht, smul_eq_mul, real_smul, real_smul]
  have eq : 1 + (t : ℂ) * d =
      (γ.path 0 + t * (γ.path 1 - γ.path 0) - z) / (γ.path 0 - z) := by
    unfold d
    field_simp
    ring
  rw [eq, inv_div]
  unfold d
  rw [div_mul_div_cancel₀ ha]
  simp [div_eq_mul_inv]

private lemma rat_formula {p : ℝ → ℂ} (hne : p 0 ≠ p 1) {z : ℂ} (hz : p 1 ≠ z) :
    rat p z = 1 + (((z - p 0) / (p 1 - p 0)) - 1)⁻¹ := by
  have hd := sub_ne_zero.mpr hne.symm
  have hb := sub_ne_zero.mpr hz
  rw [show (z - p 0) / (p 1 - p 0) - 1 = -(p 1 - z) / (p 1 - p 0) by field_simp; ring,
    inv_div, div_neg]
  unfold rat
  field_simp
  ring

private lemma cut {p : ℝ → ℂ} (hne : p 0 ≠ p 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : p t = p 0 + t • (p 1 - p 0)) (hz : p 1 ≠ p t) : (rat p (p t)).re < 0 := by
  rw [rat_formula hne hz, show (p t - p 0) / (p 1 - p 0) = (t : ℂ) by
    rw [hp, add_sub_cancel_left, real_smul, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne.symm)]]
  rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv, ← ofReal_add, ofReal_re,
    inv_eq_one_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff_of_neg (sub_neg.mpr ht.2)]
  linarith [ht.1]

/- Across an oriented edge, subtracting one full turn on the left gives a continuous branch. -/
open Classical in
private lemma jump (D : Set ℂ) (p : ℝ → ℂ) (hne : p 0 ≠ p 1) {z : ℂ}
    (hz : p 1 ≠ z) (hc : (rat p z).re < 0)
    (hl : ∀ᶠ w in 𝓝 z, w ∈ D ↔ 0 < ((w - z) / (p 1 - p 0)).im)
    (ht : ((z - p 0) / (p 1 - p 0)).im = 0) :
    ContinuousAt (fun w => angleLog p w - if w ∈ D then turn else 0) z := by
  have hr : ContinuousAt (rat p) z :=
    (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.mpr hz)
  apply (((hr.neg.clog (Or.inl (by rw [Pi.neg_apply, neg_re]; exact neg_pos.mpr hc))).neg).sub
    (continuousAt_const (y := (Real.pi : ℂ) * I))).congr
  filter_upwards [hl, ((continuous_re.continuousAt.comp hr).eventually (gt_mem_nhds hc)),
    (isOpen_ne_fun continuous_const continuous_id).mem_nhds hz] with w hw hneg hw1
  have he : w ∈ D ↔ (rat p w).im < 0 := by
    change p 1 ≠ w at hw1
    rw [hw, rat_formula hne hw1, add_im, one_im, zero_add, inv_im]
    have hn : 0 < normSq ((w - p 0) / (p 1 - p 0) - 1) := by
      rw [normSq_pos, sub_ne_zero, ne_eq, div_eq_iff (sub_ne_zero.mpr hne.symm), one_mul]
      exact fun h => hw1 (sub_left_inj.mp h.symm)
    rw [div_lt_iff₀ hn, zero_mul, neg_neg_iff_pos, sub_im, one_im, sub_zero,
      show w - p 0 = w - z + (z - p 0) by abel, add_div, add_im, ht, add_zero]
  unfold angleLog turn
  split_ifs with h
  · apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg (he.mp h)]; ring
  · have hh := not_lt.mp (mt he.mpr h)
    have ha := arg_neg_eq_arg_sub_pi_iff.mpr (hh.eq_or_lt.elim (fun e => Or.inr ⟨e.symm,hneg⟩) Or.inl)
    apply Complex.ext <;> simp [log_re, log_im, ha]

variable {ι : Type*} [Fintype ι] {D : Set ℂ} {e : ι → C1Arc}
open Classical in
private def liftIndex (D : Set ℂ) (e : ι → C1Arc) (z : ℂ) :=
  (∑ i, angleLog (e i).path z) - if z ∈ D then turn else 0

private def vertices (e : ι → C1Arc) :=
  range (fun i => (e i).path 0) ∪ range (fun i => (e i).path 1)

omit [Fintype ι] in
private lemma away {z : ℂ} (hz : z ∉ vertices e) (i : ι) :
    (e i).path 0 ≠ z ∧ (e i).path 1 ≠ z :=
  ⟨fun h => hz (.inl ⟨i,h⟩), fun h => hz (.inr ⟨i,h⟩)⟩

private lemma lift_cont (h : polygonEdges D e) {z : ℂ} (hz : z ∉ vertices e) :
    ContinuousAt (liftIndex D e) z := by
  classical
  have aux (S : Finset ι) (hs : ∀ i ∈ S, z ∉ (e i).path '' Icc 0 1) :
      ContinuousAt (fun w => ∑ i ∈ S, angleLog (e i).path w) z := by
    apply tendsto_finsetSum
    intro i hi
    have hr : ContinuousAt (rat (e i).path) z :=
      (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr (away hz i).2)
    exact (hr.clog (slit (h.2.2.2.2 i).2.1 (hs i hi))).neg
  by_cases hf : z ∈ frontier D
  · rw [h.2.2.1] at hf
    obtain ⟨i,t,ht,rfl⟩ := mem_iUnion.mp hf
    obtain ⟨hn,hp,hl⟩ := h.2.2.2.2 i
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨ht.1.lt_of_ne fun he => (away hz i).1 (congrArg _ he),
       ht.2.lt_of_ne fun he => (away hz i).2 (congrArg _ he.symm)⟩
    obtain ⟨r,hr,hl⟩ := hl t ht'
    have hj := jump D _ hn (away hz i).2 (cut hn ht' (hp t ht) (away hz i).2)
      (eventually_of_mem (Metric.ball_mem_nhds _ hr) hl)
      (by rw [hp t ht, add_sub_cancel_left, real_smul, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hn.symm), ofReal_im])
    have hc := aux (Finset.univ.erase i) (fun j hj =>
      Set.disjoint_left.mp (h.2.2.2.1 i j (Finset.mem_erase.mp hj).1.symm) ⟨t,ht',rfl⟩)
    apply (hc.add hj).congr
    exact Eventually.of_forall fun w => by
      simp only [Pi.add_apply, liftIndex, ← add_sub_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  · have hc := aux Finset.univ fun i _ hi => hf (h.2.2.1.symm ▸ mem_iUnion.mpr ⟨i,hi⟩)
    rw [h.1.frontier_eq] at hf
    by_cases hd : z ∈ D
    · apply (hc.sub (continuousAt_const (y := turn))).congr
      filter_upwards [h.1.mem_nhds hd] with w hw using by simp [liftIndex,hw]
    · apply hc.congr
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show z ∉ closure D from fun h => hf ⟨h,hd⟩)] with w hw
      simp [liftIndex, show w ∉ D from fun h => hw (subset_closure h)]

private lemma exp_lift (D : Set ℂ) {z : ℂ} (hz : z ∉ vertices e) :
    exp (liftIndex D e z) = (∏ i, ((e i).path 1 - z)) / ∏ i, ((e i).path 0 - z) := by
  classical
  rw [liftIndex, exp_sub, exp_sum, ← Finset.prod_div_distrib]
  have ht : exp (if z ∈ D then turn else 0) = 1 := by
    split <;> [exact exp_two_pi_mul_I; exact exp_zero]
  rw [ht, div_one]
  apply Finset.prod_congr rfl
  intro i _
  rw [angleLog, rat, exp_neg, exp_log (div_ne_zero (sub_ne_zero.mpr (away hz i).1)
    (sub_ne_zero.mpr (away hz i).2)), inv_div]

private lemma lift_unique {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f g : X → ℂ} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (he : ∀ x ∈ s, exp (f x) = exp (g x)) {a b : X} (ha : a ∈ s) (hb : b ∈ s) :
    f b - g b = f a - g a := by
  have hh := isCoveringMap_exp.eqOn_of_comp_eqOn hs (hf.sub hg)
    (continuousOn_const (c := f a - g a)) (by
      intro x hx
      apply Subtype.ext
      change exp (f x - g x) = exp (f a - g a)
      rw [exp_sub, exp_sub, he x hx, he a ha, div_self (exp_ne_zero _), div_self (exp_ne_zero _)])
    ha rfl
  exact hh hb

private lemma turn_ne : turn ≠ 0 := by unfold turn; exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

variable {Γ : Cycle}

private lemma lift_winding (h : polygonBoundary D Γ) {z : ℂ} (hz : z ∉ Γ.trace) :
    (∑ i, angleLog (Γ.arc i).path z) = turn * Γ.winding z := by
  rw [Cycle.winding, ← mul_assoc, show (2 * (Real.pi : ℂ) * I) = turn from rfl,
    mul_inv_cancel₀ turn_ne, one_mul]
  exact Finset.sum_congr rfl fun i _ => (edgeIntegral (h.2.2.2.2 i).2.1
    (fun hi => hz (mem_iUnion.mpr ⟨i,hi⟩))).symm

/- Endpoint matching makes the exponential of the corrected sum one. Uniqueness of lifts on the plane minus the vertices reduces the calculation to a distant point. -/
private lemma lift_zero (h : polygonBoundary D Γ) {z : ℂ} (hz : z ∉ Γ.trace) :
    liftIndex D Γ.arc z = 0 := by
  classical
  have hv : vertices Γ.arc ⊆ Γ.trace := by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact Γ.path_mem_trace i (left_mem_Icc.mpr zero_le_one)
    · exact Γ.path_mem_trace i (right_mem_Icc.mpr zero_le_one)
  have hf : (vertices Γ.arc).Finite := (finite_range _).union (finite_range _)
  have hs := hf.countable.isConnected_compl_of_one_lt_rank (by rw [rank_real_complex]; norm_num)
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp h.2.1.closure
  let a : ℂ := ↑(|r| + 1)
  have ha : r < ‖a‖ := by
    rw [show a = _ from rfl, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self r]
  have hb (w : ℂ) (hw : w ∈ closure D) : ‖w‖ < ‖a‖ := by
    have := Metric.mem_ball.mp (hr hw)
    rw [dist_zero_right] at this
    exact this.trans ha
  have hn : a ∉ closure D := fun he => (hb a he).false
  have ht : Γ.trace ⊆ closure D := by
    rw [show Γ.trace = frontier D from h.2.2.1.symm]
    exact frontier_subset_closure
  have hl := lift_unique hs.isPreconnected
    (show ContinuousOn (liftIndex D Γ.arc) (vertices Γ.arc)ᶜ from
      fun _ hx => (lift_cont h hx).continuousWithinAt)
    (continuousOn_const (c := (0 : ℂ))) (by
      intro w hw
      rw [exp_lift D hw, exp_zero]
      simp_rw [Γ.joins]
      rw [Equiv.prod_comp Γ.next (fun i => (Γ.arc i).path 0 - w)]
      exact div_self (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (away hw i).1))
    (show a ∉ vertices Γ.arc from fun he => hn (ht (hv he)))
    (show z ∉ vertices Γ.arc from fun he => hz (hv he))
  have hne : a ≠ 0 := by
    unfold a
    exact ofReal_ne_zero.mpr (by positivity)
  simp only [sub_zero] at hl
  rw [hl, liftIndex, lift_winding h (fun he => hn (ht he)),
    Γ.winding_eq_zero_of_norm_lt hne (fun w hw => hb w (ht hw)), mul_zero,
    ite_eq_right (show a ∉ D from fun he => hn (subset_closure he)), sub_zero]

theorem polygonBoundaryIndex (h : polygonBoundary D Γ) :
    (∀ z ∈ D, Γ.winding z = 1) ∧ (∀ z ∉ closure D, Γ.winding z = 0) := by
  classical
  have ht : Γ.trace = closure D \ D := h.2.2.1.symm.trans h.1.frontier_eq
  constructor
  · intro z hz
    have hn : z ∉ Γ.trace := by rw [ht]; exact fun he => he.2 hz
    have hl := lift_zero h hn
    rw [liftIndex, lift_winding h hn, ite_eq_left hz, sub_eq_zero] at hl
    exact mul_left_cancel₀ turn_ne (hl.trans (mul_one _).symm)
  · intro z hz
    have hn : z ∉ Γ.trace := by rw [ht]; exact fun he => hz he.1
    have hl := lift_zero h hn
    rw [liftIndex, lift_winding h hn, ite_eq_right (show z ∉ D from fun he => hz (subset_closure he)),
      sub_zero] at hl
    exact (mul_eq_zero.mp hl).resolve_left turn_ne

theorem polygonBoundaryAdmissible {D K U : Set ℂ} {Γ : Cycle} (h : polygonBoundary D Γ)
    (hk : K ⊆ D) (hu : closure D ⊆ U) : Γ.Admissible K U := by
  have ht : Γ.trace = closure D \ D := h.2.2.1.symm.trans h.1.frontier_eq
  obtain ⟨hi,ho⟩ := polygonBoundaryIndex h
  refine ⟨fun z hz => ⟨hu (ht ▸ hz : z ∈ closure D \ D).1,
    fun he => (ht ▸ hz : z ∈ closure D \ D).2 (hk he)⟩, ?_,
    ⟨D,h.1,hk,Set.disjoint_left.mpr fun z hz he => (ht ▸ he : z ∈ closure D \ D).2 hz,hi⟩,
    fun z hz => ho z fun he => hz (hu he)⟩
  intro z hz
  by_cases hd : z ∈ D
  · exact Or.inr (hi z hd)
  · exact Or.inl (ho z fun he => hz (ht.symm ▸ (show z ∈ closure D \ D from ⟨he,hd⟩)))

/- On a small circle about v, each endpoint at v contributes one turn to its logarithm. The corrected sum is single valued, so the incoming and outgoing counts agree. -/
private lemma balanced (h : polygonEdges D e) (v : ℂ) :
    Fintype.card {i // (e i).path 1 = v} = Fintype.card {i // (e i).path 0 = v} := by
  classical
  have hf : (vertices e).Finite := (finite_range _).union (finite_range _)
  have hn : ∀ᶠ w in 𝓝 v, ∀ b ∈ vertices e, b ≠ v → ‖v - w‖ < ‖b - v‖ := by
    rw [eventually_all_finite hf]
    intro b _
    by_cases hb : b = v
    · simp [hb]
    · have hc : ContinuousAt (fun w : ℂ => ‖v - w‖) v := by fun_prop
      exact (hc.eventually (gt_mem_nhds (by simpa using norm_pos_iff.mpr (sub_ne_zero.mpr hb)))).mono
        fun _ he _ => he
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hn
  let u (t : ℝ) : ℂ := ↑(Real.log (r/2)) + t * turn
  let w (t : ℝ) := v - exp (u t)
  have hu : Continuous u := by unfold u; fun_prop
  have hw : Continuous w := continuous_const.sub hu.cexp
  have hd (t : ℝ) : ‖v - w t‖ < r := by
    unfold w u turn
    rw [sub_sub_cancel, norm_exp]
    simp [Real.exp_log (by positivity : 0 < r/2)]
    linarith
  have hs (t : ℝ) (b : ℂ) (hb : b ∈ vertices e) (hne : b ≠ v) :
      1 + (v - w t) / (b - v) ∈ slitPlane := by
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
    apply hball _ b hb hne
    rw [dist_comm, dist_eq_norm]
    exact hd t
  let L (b : ℂ) (t : ℝ) := if b = v then u t else log (b-v) + log (1 + (v-w t)/(b-v))
  have hL (b : ℂ) (hb : b ∈ vertices e) : Continuous (L b) := by
    by_cases he : b = v
    · simpa [L,he] using hu
    · simp only [L,he,ite_false]
      exact continuous_const.add ((continuous_const.add
        ((continuous_const.sub hw).div_const _)).clog (fun t => hs t b hb he))
  have he (b : ℂ) (hb : b ∈ vertices e) (t : ℝ) : exp (L b t) = b - w t := by
    unfold L
    split_ifs with h
    · simp [h,w]
    · rw [exp_add,exp_log (sub_ne_zero.mpr h),exp_log (slitPlane_ne_zero (hs t b hb h))]
      field_simp
      ring
  have hv (t : ℝ) : w t ∉ vertices e := fun hh =>
    exp_ne_zero (L (w t) t) ((he _ hh t).trans (sub_self _))
  let S (a : ℝ) (t : ℝ) := ∑ i, L ((e i).path a) t
  have hc (a : ℝ) (ha : ∀ i, (e i).path a ∈ vertices e) : Continuous (S a) :=
    continuous_finsetSum _ fun i _ => hL _ (ha i)
  have h0 (i : ι) : (e i).path 0 ∈ vertices e := .inl ⟨i,rfl⟩
  have h1 (i : ι) : (e i).path 1 ∈ vertices e := .inr ⟨i,rfl⟩
  have hl : Continuous (fun t => liftIndex D e (w t)) :=
    continuous_iff_continuousAt.mpr fun t => (lift_cont h (hv t)).comp hw.continuousAt
  have heq := lift_unique isPreconnected_univ hl.continuousOn
    ((hc 1 h1).sub (hc 0 h0)).continuousOn (by
      intro t _
      simp only [Pi.sub_apply, exp_lift D (hv t), S,exp_sub,exp_sum,he _ (h0 _),he _ (h1 _)])
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
  have hw' : w 1 = w 0 := by simp [w,u,exp_add,turn,exp_two_pi_mul_I]
  simp only [Pi.sub_apply,hw',sub_right_inj] at heq
  have hdif (a : ℝ) : S a 1 - S a 0 =
      (Fintype.card {i // (e i).path a = v} : ℂ) * turn := by
    unfold S
    rw [← Finset.sum_sub_distrib]
    have hd' (b : ℂ) : L b 1 - L b 0 = if b = v then turn else 0 := by
      unfold L
      split <;> simp [hw',u]
    simp_rw [hd']
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Fintype.card_subtype]
  have hmul := (hdif 1).symm.trans ((show S 1 1 - S 1 0 = S 0 1 - S 0 0 by linear_combination heq).trans (hdif 0))
  exact_mod_cast mul_right_cancel₀ turn_ne hmul

theorem polygonEdgesCycle {α : Type*} [Finite α] {D : Set ℂ} {f : α → C1Arc} (h : polygonEdges D f) :
    ∃ Γ : Cycle, ∃ σ : Fin Γ.count ≃ α, Γ.arc = f ∘ σ := by
  classical
  let := Fintype.ofFinite α
  exact ⟨cycleOfBalancedArcs f (balanced h), (Fintype.equivFin α).symm, rfl⟩

variable {δ : ℝ} {q : ℤ × ℤ} {i : Fin 4} {S : Finset (ℤ × ℤ)}

private def tiles (δ : ℝ) (S : Finset (ℤ × ℤ)) := ⋃ q ∈ S, gridCell δ q

private lemma inTiles (hq : q ∈ S) : gridCell δ q ⊆ tiles δ S :=
  fun _ hz => mem_iUnion₂.mpr ⟨q,hq,hz⟩

private lemma exteriorCell (hd : 0 < δ) (hq : q ∉ S) {z : ℂ} (hz : z ∈ gridCell δ q) :
    z ∉ interior (tiles δ S) := by
  intro he
  rw [← gridCell_closure_interior hd,mem_closure_iff_frequently] at hz
  obtain ⟨w,hw,ht⟩ := (hz.and_eventually (mem_interior_iff_mem_nhds.mp he)).exists
  obtain ⟨r,hr,hwr⟩ := mem_iUnion₂.mp ht
  exact hq (gridCell_interior_unique hd hw hwr ▸ hr)

private lemma insideTiles (hd : 0 < δ) {z : ℂ} (hz : z ∈ tiles δ S)
    (ht : z ∉ (gridBoundaryCycle δ S).trace) : z ∈ interior (tiles δ S) := by
  obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hz
  have hw := gridBoundaryCycle_winding_one_of_mem_cell hd S hq hzq ht
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [Cycle.winding_eventually_eq _ ht] with w he
  by_contra hn
  rw [hw,gridBoundaryCycle_winding, gridTile_winding_sum_zero hd S
    (fun r hr hwr => hn (inTiles hr hwr))] at he
  exact zero_ne_one he

private lemma tiles_frontier (hd : 0 < δ) (S : Finset (ℤ × ℤ)) :
    frontier (interior (tiles δ S)) = (gridBoundaryCycle δ S).trace := by
  have hc : closure (interior (tiles δ S)) ⊆ tiles δ S :=
    closure_minimal interior_subset (S.isCompact_biUnion (fun q _ => gridCell_isCompact δ q)).isClosed
  rw [isOpen_interior.frontier_eq]
  ext z
  constructor
  · exact fun h => by_contra fun ht => h.2 (insideTiles hd (hc h.1) ht)
  · rw [gridBoundaryCycle_trace]
    intro hz
    obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp hz
    refine ⟨closure_mono (interior_mono (inTiles e.val.1.property)) ?_,
      exteriorCell hd (show gridNeighbor e.val.1 e.val.2 ∉ S from e.property)
        (gridSide_mem_neighborClosedCell _ _ _ hd.le ht)⟩
    rw [gridCell_closure_interior hd]
    exact gridSide_mem_closedCell _ _ _ hd.le ht

private def leftSide (γ : C1Arc) (t : ℝ) (z : ℂ) :=
  0 < ((z - γ.path t) / (γ.path 1 - γ.path 0)).im

private lemma side_ne (hd : 0 < δ) (q : ℤ × ℤ) (i : Fin 4) :
    (gridSide δ q i).path 0 ≠ (gridSide δ q i).path 1 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  fin_cases i <;> norm_num [gridSide,gridVertex] at h1 h2 <;> linarith

/- Near an interior point of a side, the open left half lies inside the tile and the closed right half belongs to its neighbor. -/
set_option maxHeartbeats 800000 in
private lemma grid_local (hd : 0 < δ) (q : ℤ × ℤ) (i : Fin 4) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 ((gridSide δ q i).path t),
      (leftSide (gridSide δ q i) t z → z ∈ interior (gridCell δ q)) ∧
      (¬leftSide (gridSide δ q i) t z → z ∈ gridCell δ (gridNeighbor q i)) := by
  let p := (gridSide δ q i).path t
  have hr : ∀ᶠ z in 𝓝 p, z.re ∈ Ioo (p.re - δ*t*(1-t)) (p.re + δ*t*(1-t)) :=
    continuous_re.continuousAt.eventually (Ioo_mem_nhds
      (sub_lt_self _ (mul_pos (mul_pos hd ht.1) (sub_pos.mpr ht.2)))
      (lt_add_of_pos_right _ (mul_pos (mul_pos hd ht.1) (sub_pos.mpr ht.2))))
  have hi : ∀ᶠ z in 𝓝 p, z.im ∈ Ioo (p.im - δ*t*(1-t)) (p.im + δ*t*(1-t)) :=
    continuous_im.continuousAt.eventually (Ioo_mem_nhds
      (sub_lt_self _ (mul_pos (mul_pos hd ht.1) (sub_pos.mpr ht.2)))
      (lt_add_of_pos_right _ (mul_pos (mul_pos hd ht.1) (sub_pos.mpr ht.2))))
  have h1 : δ*t*(1-t) ≤ δ*t := mul_le_of_le_one_right (mul_pos hd ht.1).le (by linarith [ht.1])
  have h2 : δ*t*(1-t) ≤ δ*(1-t) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sub_pos.mpr ht.2).le ht.2.le) hd.le
  have h3 := mul_le_of_le_one_right hd.le ht.2.le
  filter_upwards [hr,hi] with z hz hw
  have ha := mul_pos hd ht.1
  have hb := mul_lt_of_lt_one_right hd ht.2
  unfold p at hz hw
  have hn := normSq_pos.mpr (sub_ne_zero.mpr (side_ne hd q i).symm)
  unfold leftSide
  rw [gridCell_interior, div_im, ← sub_div, lt_div_iff₀ hn, zero_mul]
  fin_cases i <;>
    norm_num [leftSide,gridSide,C1Arc.line,gridVertex,real_smul,gridCell_interior,
      gridCell,gridNeighbor,div_im,mem_reProdIm,mem_Ioo,mem_Icc] at hz hw ⊢
  all_goals
    constructor <;> intro he <;> repeat' constructor
  all_goals first | linarith only [hz,hw,h1,h2,h3,ha,hb] |
    (apply (mul_lt_mul_iff_right₀ hd).mp; linarith only [he]) |
    (apply (mul_le_mul_iff_right₀ hd).mp; linarith only [he])

private lemma incident (hd : 0 < δ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {r : ℤ × ℤ} (hr : (gridSide δ q i).path t ∈ gridCell δ r) :
    r = q ∨ r = gridNeighbor q i := by
  rw [← gridCell_closure_interior hd, mem_closure_iff_frequently] at hr
  obtain ⟨z,hz,h⟩ := (hr.and_eventually (grid_local hd q i ht)).exists
  by_cases hl : leftSide (gridSide δ q i) t z
  · exact Or.inl (gridCell_interior_unique hd hz (interior_subset (h.1 hl)))
  · exact Or.inr (gridCell_interior_unique hd hz (h.2 hl))

private lemma neighbor_inj (q : ℤ × ℤ) : Function.Injective (gridNeighbor q) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [gridNeighbor] at h; all_goals omega)

private abbrev Side (S : Finset (ℤ × ℤ)) :=
  {e : GridSideIndex S // ¬ GridSideInternal S e}

private lemma side_unique (hd : 0 < δ) {a b : Side S} {t s : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (he : (gridSide δ a.val.1 a.val.2).path t = (gridSide δ b.val.1 b.val.2).path s) :
    a = b := by
  have hb : (gridSide δ a.val.1 a.val.2).path t ∈ gridCell δ b.val.1 := by
    rw [he]
    exact gridSide_mem_closedCell _ _ _ hd.le hs
  have hn : (gridSide δ a.val.1 a.val.2).path t ∈ gridCell δ (gridNeighbor b.val.1 b.val.2) := by
    rw [he]
    exact gridSide_mem_neighborClosedCell _ _ _ hd.le hs
  have hq := (incident hd ht hb).resolve_right fun h =>
    a.property (show gridNeighbor a.val.1 a.val.2 ∈ S from h ▸ b.val.1.property)
  have hi := (incident hd ht hn).resolve_left fun h =>
    b.property (show gridNeighbor b.val.1 b.val.2 ∈ S from h.symm ▸ a.val.1.property)
  rw [hq] at hi
  exact Subtype.ext (Prod.ext (Subtype.ext hq.symm) (neighbor_inj _ hi.symm))

private lemma grid_polygon (hd : 0 < δ) (S : Finset (ℤ × ℤ)) :
    polygonBoundary (interior (tiles δ S)) (gridBoundaryCycle δ S) := by
  classical
  have hc : IsCompact (tiles δ S) := S.isCompact_biUnion (fun q _ => gridCell_isCompact δ q)
  refine ⟨isOpen_interior,hc.isBounded.subset interior_subset,tiles_frontier hd S,?_,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ ⟨s,hs,he⟩
    exact hij ((Fintype.equivFin (Side S)).symm.injective
      (side_unique hd ht hs he.symm))
  · intro j
    let a := (Fintype.equivFin (Side S)).symm j
    let q := a.val.1.val
    let i := a.val.2
    refine ⟨side_ne hd q i,?_,?_⟩
    · intro t _
      change (gridSide δ q i).path t = (gridSide δ q i).path 0 +
        t • ((gridSide δ q i).path 1 - (gridSide δ q i).path 0)
      clear_value i
      fin_cases i <;> simp [gridSide,C1Arc.line]
    · intro t ht
      have hl : ∀ᶠ z in 𝓝 ((gridSide δ q i).path t),
          z ∈ interior (tiles δ S) ↔ leftSide (gridSide δ q i) t z := by
        filter_upwards [grid_local hd q i ht] with z hz
        exact ⟨fun he => by_contra fun hn =>
          exteriorCell hd (show gridNeighbor q i ∉ S from a.property) (hz.2 hn) he,
          fun he => interior_mono (inTiles a.val.1.property) (hz.1 he)⟩
      exact Metric.mem_nhds_iff.mp hl

theorem existsPolygonBoundary {K U : Set ℂ} (hk : IsCompact K) (hu : IsOpen U) (hku : K ⊆ U) :
    ∃ (D : Set ℂ) (Γ : Cycle), polygonBoundary D Γ ∧ K ⊆ D ∧ closure D ⊆ U ∧
      Γ.Admissible K U := by
  obtain ⟨δ,hd,hf,_,hc⟩ := compact_grid_cover hk hu hku
  let S := hf.toFinset
  have hs (q) : q ∈ S ↔ q ∈ gridCellsMeeting δ K := hf.mem_toFinset
  have hb (q) (hq : q ∈ S) := hc q ((hs q).mp hq)
  have ht := gridBoundaryCycle_trace_subset hd.le hb (fun q => (hs q).mpr)
  have hi : K ⊆ interior (tiles δ S) := by
    intro z hz
    obtain ⟨q,hq⟩ := gridCell_cover δ hd z
    exact insideTiles hd (inTiles ((hs q).mpr ⟨z,hz,hq⟩) hq) fun he => (ht he).2 hz
  have hcl : closure (interior (tiles δ S)) ⊆ U := by
    have hcomp : IsCompact (tiles δ S) := S.isCompact_biUnion (fun q _ => gridCell_isCompact δ q)
    exact (closure_minimal interior_subset hcomp.isClosed).trans (iUnion₂_subset hb)
  exact ⟨_,_,grid_polygon hd S,hi,hcl,polygonBoundaryAdmissible (grid_polygon hd S) hi hcl⟩

end FourVolumeAnalysis.AN09
