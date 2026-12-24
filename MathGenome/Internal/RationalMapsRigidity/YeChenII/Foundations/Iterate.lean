import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Iterate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Flow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section

open Set Filter Metric D13Unified
open scoped Topology ContDiff NNReal

namespace YeChenII.Iterate

open Specs.YeChenII.Iterate Specs.YeChenII.FlowExist

private lemma c1_of_holomorphic {X : Field}
    (hX : DifferentiableOn ℂ (velocity X) X.domain) : C1 X :=
  (hX.contDiffOn X.isOpen_domain).restrict_scalars ℝ

private lemma compact_trace {X : Field} (hX : C1 X) {s T : ℝ} {K : Set ℂ}
    (hK : TimeFamily X s T K) :
    IsCompact (Trace X s T K) ∧ Trace X s T K ⊆ X.domain := by
  rcases hK with ⟨hcompact, hdomain, _, htime⟩
  have hmaps : MapsTo (fun q : ℝ × ℂ => (s * q.1, q.2)) (Icc 0 T ×ˢ K)
      (Ch06.StateDerivative.flowDomain X) :=
    fun q hq => ⟨hdomain hq.2, htime q.2 hq.2 q.1 hq.1⟩
  have hcont : Continuous (fun q : ℝ × ℂ => (s * q.1, q.2)) :=
    (continuous_const.mul continuous_fst).prodMk continuous_snd
  refine ⟨(isCompact_Icc.prod hcompact).image_of_continuousOn
    ((Ch06.StateDerivative.continuousOn_flow X hX).comp hcont.continuousOn hmaps), ?_⟩
  rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
  exact (FlowExist.maximalTrajectory X hX x (hdomain hx)).1.2.1 _ (htime x hx t ht)

private lemma expansion_rate {U B : Set ℂ} {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ}
    {h : ℕ → ℝ} {V : ℂ → ℂ} (hh : SmallSteps h) (he : ExpansionOn U D F h V)
    (hB : IsCompact B) (hBU : B ⊆ U) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, B ⊆ D n ∧ ∀ z ∈ B, ‖F n z - z - h n • V z‖ ≤ h n * r n := by
  let S (n : ℕ) : Set ℝ :=
    insert 0 ((fun z => ‖F n z - z - h n • V z‖ / h n) '' B)
  let r (n : ℕ) := max 0 (sSup (S n))
  have hupper {η : ℝ} (hη : 0 ≤ η) {n : ℕ} (hn : 0 < h n)
      (hb : ∀ z ∈ B, ‖F n z - z - h n • V z‖ ≤ h n * η) : ∀ a ∈ S n, a ≤ η := by
    intro a ha
    rcases ha with rfl | ⟨z, hz, rfl⟩
    · exact hη
    · exact (div_le_iff₀ hn).2 (by simpa [mul_comm] using hb z hz)
  refine ⟨r, fun _ => le_max_left _ _, Metric.tendsto_nhds.2 ?_, ?_⟩
  · intro δ hδ
    filter_upwards [hh.1, he B hB hBU (δ / 2) (half_pos hδ)] with n hn hb
    have hle : r n ≤ δ / 2 :=
      max_le (half_pos hδ).le (csSup_le ⟨0, by simp [S]⟩ (hupper (half_pos hδ).le hn hb.2))
    have hn0 : 0 ≤ r n := le_max_left _ _
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hn0] using
      hle.trans_lt (half_lt_self hδ)
  · filter_upwards [hh.1, he B hB hBU 1 zero_lt_one] with n hn hb
    refine ⟨hb.1, fun z hz => ?_⟩
    have hle := (le_csSup (show BddAbove (S n) from ⟨1, hupper zero_le_one hn hb.2⟩)
      (show ‖F n z - z - h n • V z‖ / h n ∈ S n from Or.inr ⟨z, hz, rfl⟩)).trans
        (le_max_right 0 _)
    rw [div_le_iff₀ hn, mul_comm] at hle
    exact hle

private lemma signed_velocity_norm {s : ℝ} (hs : s = 1 ∨ s = -1) (v : ℂ) :
    ‖s • v‖ = ‖v‖ := by
  rcases hs with rfl | rfl <;> simp

private lemma curve_estimates {u V : ℝ → ℂ} {T M L : ℝ} {s : ℝ}
    (hs : s = 1 ∨ s = -1)
    (hder : ∀ t ∈ Icc 0 T, HasDerivAt u (s • V t) t)
    (hM : ∀ t ∈ Icc 0 T, ‖V t‖ ≤ M)
    (hL : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, ‖V b - V a‖ ≤ L * ‖u b - u a‖)
    (hL0 : 0 ≤ L) (hM0 : 0 ≤ M) :
    (∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → ‖u b - u a‖ ≤ M * (b - a)) ∧
    (∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b →
      ‖u b - u a - (b - a) • (s • V a)‖ ≤ L * M * (b - a) ^ 2) := by
  have hmove (a) (ha : a ∈ Icc 0 T) (b) (hb : b ∈ Icc 0 T) (hab : a ≤ b) :
      ‖u b - u a‖ ≤ M * (b - a) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
      (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (hder t ht).hasDerivWithinAt)
        (fun t ht => (signed_velocity_norm hs _).le.trans (hM t ht)) ha hb
  refine ⟨hmove, fun a ha b hb hab => ?_⟩
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha.1 hb.2
  have hd (t) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun r => u r - (r - a) • (s • V a))
        (s • V t - s • V a) (Icc a b) t := by
    have hd' : HasDerivAt (fun r : ℝ => (r - a) • (s • V a)) (s • V a) t := by
      simpa only [id, one_smul] using (((hasDerivAt_id t).sub_const a).smul_const (s • V a))
    exact ((hder t (hsub ht)).sub hd').hasDerivWithinAt
  have hbound (t) (ht : t ∈ Icc a b) :
      ‖s • V t - s • V a‖ ≤ L * M * (b - a) := by
    rw [← smul_sub, signed_velocity_norm hs]
    calc
      _ ≤ L * ‖u t - u a‖ := hL a ha t (hsub ht)
      _ ≤ L * (M * (t - a)) := mul_le_mul_of_nonneg_left (hmove a ha t (hsub ht) ht.1) hL0
      _ = L * M * (t - a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) (mul_nonneg hL0 hM0)
  convert (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) using 1
  · simp only [sub_self, zero_smul, sub_zero]
    congr 1
    abel
  · rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
    ring


private lemma discrete_bound {F : ℂ → ℂ} {x : ℂ} {B : Set ℂ} {u : ℝ → ℂ}
    {h T L r : ℝ} (hh : 0 < h) (hL : 0 ≤ L) (hr : 0 ≤ r) (hu0 : u 0 = x)
    (hstep : ∀ j : ℕ, (j + 1 : ℕ) * h ≤ T → (F^[j]) x ∈ B →
      ‖F ((F^[j]) x) - u ((j + 1 : ℕ) * h)‖ ≤
        (1 + L * h) * ‖(F^[j]) x - u (j * h)‖ + h * r) :
    ∀ k : ℕ, k * h ≤ T → (∀ j < k, (F^[j]) x ∈ B) →
      ‖(F^[k]) x - u (k * h)‖ ≤ k * h * r * Real.exp (L * (k * h)) := by
  intro k
  induction k with
  | zero => simp [hu0]
  | succ k ih =>
      intro hk hprefix
      have hclock : (k : ℝ) * h ≤ (k.succ : ℝ) * h := by gcongr; exact_mod_cast Nat.le_succ k
      have ih' := ih (hclock.trans hk) (fun j hj => hprefix j (hj.trans (Nat.lt_succ_self k)))
      have hE := Real.add_one_le_exp (L * h)
      have hE1 : 1 ≤ Real.exp (L * (k.succ * h)) :=
        Real.one_le_exp (by positivity)
      rw [Function.iterate_succ_apply']
      calc
        _ ≤ (1 + L * h) * ‖(F^[k]) x - u (k * h)‖ + h * r :=
          hstep k hk (hprefix k (Nat.lt_succ_self k))
        _ ≤ Real.exp (L * h) * (k * h * r * Real.exp (L * (k * h))) +
                h * r * Real.exp (L * (k.succ * h)) :=
          add_le_add (mul_le_mul (by simpa [add_comm] using hE) ih' (norm_nonneg _)
            (Real.exp_pos _).le) (le_mul_of_one_le_right (mul_nonneg hh.le hr) hE1)
        _ = _ := by
          have hexp : Real.exp (L * h) * Real.exp (L * (k * h)) =
              Real.exp (L * (k.succ * h)) := by rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring
          rw [← hexp, Nat.cast_succ]
          ring

theorem iterationEstimate : IterationEstimate := by
  intro X hX s T K hs hK U hU htraceU hUX D F h hh hF
  have hc1 := c1_of_holomorphic hX
  obtain ⟨htrace, _⟩ := compact_trace hc1 hK
  obtain ⟨ρ, hρ, hρU⟩ := htrace.exists_cthickening_subset_open hU htraceU
  let B := cthickening ρ (Trace X s T K)
  have hB : IsCompact B := htrace.cthickening
  have hBX : B ⊆ X.domain := hρU.trans hUX
  have htraceB : Trace X s T K ⊆ B := self_subset_cthickening _
  obtain ⟨L, hLip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hB
    (fun z hz => by
      obtain ⟨l, N, hN, hLip⟩ := (hc1.contDiffAt (X.isOpen_domain.mem_nhds (hBX hz))).exists_lipschitzOnWith
      exact ⟨l, N, nhdsWithin_le_nhds hN, hLip⟩)
  obtain ⟨M₀, hM₀⟩ := hB.exists_bound_of_continuousOn (hc1.continuousOn.mono hBX)
  let M := max 0 M₀
  have hM : ∀ z ∈ B, ‖velocity X z‖ ≤ M := fun z hz =>
    (hM₀ z hz).trans (le_max_right _ _)
  have hM0 : 0 ≤ M := le_max_left _ _
  have hlip : ∀ y ∈ B, ∀ z ∈ B, ‖velocity X z - velocity X y‖ ≤ (L : ℝ) * ‖z - y‖ :=
    fun y hy z hz => by simpa only [dist_eq_norm] using hLip.dist_le_mul z hz y hy
  obtain ⟨e, he0, he, heF⟩ := expansion_rate hh hF hB hρU
  let r (n : ℕ) := e n + (L : ℝ) * M * max 0 (h n)
  have hr0 : ∀ n, 0 ≤ r n := fun n =>
    add_nonneg (he0 n) (mul_nonneg (mul_nonneg L.coe_nonneg hM0) (le_max_left _ _))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using he.add (tendsto_const_nhds (x := (L : ℝ) * M) |>.mul
      (tendsto_const_nhds (x := (0 : ℝ)).max hh.2))
  have htraj : ∀ x ∈ K, ∀ t ∈ Icc 0 T, flow X (s * t) x ∈ Trace X s T K :=
    fun x hx t ht => ⟨(t,x), ⟨ht,hx⟩, rfl⟩
  have htime : ∀ x ∈ K, let u := fun t => flow X (s * t) x
      (∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → ‖u b - u a‖ ≤ M * (b - a)) ∧
      (∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b →
        ‖u b - u a - (b - a) • (s • velocity X (u a))‖ ≤ (L : ℝ) * M * (b - a)^2) := by
    intro x hx u
    have hder (t) (ht : t ∈ Icc 0 T) : HasDerivAt u (s • velocity X (u t)) t := by
      have hv := (FlowExist.maximalTrajectory X hc1 x (hK.2.1 hx)).1.2.2 _
        (hK.2.2.2 x hx t ht)
      have hslope : HasDerivAt (fun v : ℝ => s * v) s t := by
        simpa only [id, mul_one] using (hasDerivAt_id t).const_mul s
      exact hv.scomp t hslope
    exact curve_estimates hs hder (fun t ht => hM _ (htraceB (htraj x hx t ht)))
      (fun a ha b hb => hlip _ (htraceB (htraj x hx a ha)) _ (htraceB (htraj x hx b hb)))
      L.coe_nonneg hM0
  have hbound : ∀ᶠ n in atTop, B ⊆ D n ∧
      ∀ x ∈ K, ∀ k : ℕ, k * h n ≤ T → (∀ j < k, (F n)^[j] x ∈ B) →
        ‖(F n)^[k] x - flow X (s * (k * h n)) x‖ ≤
          k * h n * r n * Real.exp (L * (k * h n)) := by
    filter_upwards [hh.1, heF] with n hn hFn
    refine ⟨hFn.1, fun x hx => ?_⟩
    let u := fun t => flow X (s * t) x
    have hu0 : u 0 = x := by
      simpa [u] using (FlowExist.maximalTrajectory X hc1 x (hK.2.1 hx)).2.2.1
    apply discrete_bound hn L.coe_nonneg (hr0 n) hu0
    intro j hj hz
    let a : ℝ := j * h n
    let b : ℝ := (j + 1 : ℕ) * h n
    have hab : b = a + h n := by dsimp [a,b]; rw [Nat.cast_add, Nat.cast_one]; ring
    have hba : b - a = h n := by linarith
    have ha : a ∈ Icc 0 T := ⟨by dsimp [a]; positivity, by dsimp [b] at hab; linarith⟩
    have hb : b ∈ Icc 0 T := ⟨by linarith [ha.1], hj⟩
    let z := (F n)^[j] x
    have h1 := hFn.2 z hz
    have h2 := (htime x hx).2 a ha b hb (by linarith)
    change ‖u b - u a - (b - a) • (s • velocity X (u a))‖ ≤ _ at h2
    rw [hba] at h2
    have h3 : ‖h n • (s • velocity X z - s • velocity X (u a))‖ ≤
        h n * ((L : ℝ) * ‖z - u a‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn, ← smul_sub, signed_velocity_norm hs]
      exact mul_le_mul_of_nonneg_left (hlip _ (htraceB (htraj x hx a ha)) _ hz) hn.le
    change ‖F n z - u b‖ ≤ (1 + (L : ℝ) * h n) * ‖z - u a‖ + h n * r n
    have heq : F n z - u b =
        ((F n z - z - h n • (s • velocity X z)) + (z - u a)) +
          (h n • (s • velocity X z - s • velocity X (u a)) -
            (u b - u a - h n • (s • velocity X (u a)))) := by
      rw [smul_sub]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add_left h1 _))
      ((norm_sub_le _ _).trans (add_le_add h3 h2))).trans_eq ?_
    simp only [r, max_eq_right hn.le]
    ring
  refine ⟨B, L, r, hB, ?_, hρU, L.coe_nonneg, hr0, hr, hbound, ?_⟩
  · exact (self_subset_thickening hρ _).trans (thickening_subset_interior_cthickening ρ _)
  intro η hη
  have hsmall : Tendsto (fun n => T * r n * Real.exp ((L : ℝ) * T)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := T)).mul hr |>.mul
      (tendsto_const_nhds (x := Real.exp ((L : ℝ) * T)))
  have hfrac : Tendsto (fun n => M * h n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul hh.2
  filter_upwards [hh.1, hbound, hsmall.eventually (Iio_mem_nhds (lt_min hρ (half_pos hη))),
    hfrac.eventually (Iio_mem_nhds (half_pos hη))] with n hn hbnd hsmalln hfracn x hx t ht
  let k := ⌊t / h n⌋₊
  have hk : (k : ℝ) * h n ≤ t :=
    (le_div_iff₀ hn).1 (Nat.floor_le (div_nonneg ht.1 hn.le))
  have hrem : t - (k : ℝ) * h n < h n := by
    have hf := (div_lt_iff₀ hn).1 (Nat.lt_floor_add_one (t / h n))
    rw [add_mul, one_mul] at hf
    linarith
  have hclock (j : ℕ) (hj : j ≤ k) : (j : ℝ) * h n ≤ t :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hn.le).trans hk
  have hbnd' (j : ℕ) (hj : j ≤ k) (hp : ∀ i < j, (F n)^[i] x ∈ B) :
      ‖(F n)^[j] x - flow X (s * (j * h n)) x‖ < min ρ (η / 2) := by
    refine (hbnd.2 x hx j ((hclock j hj).trans ht.2) hp).trans_lt (lt_of_le_of_lt ?_ hsmalln)
    have hjT := (hclock j hj).trans ht.2
    have hT0 := hK.2.2.1
    exact mul_le_mul (mul_le_mul_of_nonneg_right hjT (hr0 n))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hjT L.coe_nonneg))
      (Real.exp_pos _).le (mul_nonneg hT0 (hr0 n))
  have hstay (j : ℕ) (hj : j ≤ k) : (F n)^[j] x ∈ B := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have he' := hbnd' j hj (fun i hi => ih i hi (hi.le.trans hj))
      have hcenter := htraj x hx (j * h n) ⟨by positivity, (hclock j hj).trans ht.2⟩
      exact (closedBall_subset_cthickening hcenter ρ)
        (mem_closedBall.mpr (by rw [dist_eq_norm]; exact (he'.trans_le (min_le_left _ _)).le))
  refine ⟨fun j hj => hbnd.1 (hstay j hj), ?_⟩
  have hmove := (htime x hx).1 (k * h n) ⟨by positivity, hk.trans ht.2⟩ t ht hk
  have he' := hbnd' k le_rfl (fun i hi => hstay i hi.le)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (flow X (s * (k * h n)) x) _).trans_lt ?_
  have hmove' : ‖flow X (s * (k * h n)) x - flow X (s * t) x‖ < η / 2 := by
    rw [norm_sub_rev]
    exact hmove.trans_lt ((mul_le_mul_of_nonneg_left hrem.le hM0).trans_lt hfracn)
  linarith [he'.trans_le (min_le_right ρ (η / 2))]

theorem positiveTimes : PositiveTimes := by
  intro X hX F h hh _ hF T K hK
  have htrace := (compact_trace (c1_of_holomorphic hX) hK).2
  have he : ExpansionOn X.domain (fun _ => X.domain) F h
      (fun z => (1 : ℝ) • velocity X z) := by simpa using hF
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hu⟩ :=
    iterationEstimate X hX 1 T K (Or.inl rfl) hK X.domain X.isOpen_domain htrace
      Subset.rfl _ F h hh he
  exact hu


private lemma derivative_bound {X : Field} (hX : DifferentiableOn ℂ (velocity X) X.domain)
    {F : ℕ → ℂ → ℂ} {h : ℕ → ℝ} (hh : SmallSteps h)
    (hF : ∀ n, DifferentiableOn ℂ (F n) X.domain)
    (he : ExpansionOn X.domain (fun _ => X.domain) F h (velocity X))
    {B : Set ℂ} (hB : IsCompact B) (hBX : B ⊆ X.domain) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ z ∈ B, ‖deriv (F n) z - 1‖ ≤ M * h n := by
  let P (n : ℕ) (z : ℂ) := (h n)⁻¹ • (F n z - z)
  have hd (n : ℕ) (z : ℂ) (hz : z ∈ X.domain) :
      HasDerivAt (P n) ((h n)⁻¹ • (deriv (F n) z - 1)) z :=
    by
      have hd' : HasDerivAt (fun w => F n w - w) (deriv (F n) z - 1) z :=
        ((hF n z hz).differentiableAt (X.isOpen_domain.mem_nhds hz)).hasDerivAt.sub
          (hasDerivAt_id z)
      exact hd'.const_smul (h n)⁻¹
  have hP : TendstoLocallyUniformlyOn P (velocity X) atTop X.domain := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact X.isOpen_domain).2
    intro C hCX hC
    apply Metric.tendstoUniformlyOn_iff.2
    intro η hη
    filter_upwards [hh.1, he C hC hCX (η / 2) (half_pos hη)] with n hn he' z hz
    rw [dist_eq_norm, norm_sub_rev]
    have hp : P n z - velocity X z = (h n)⁻¹ • (F n z - z - h n • velocity X z) := by
      dsimp only [P]
      rw [smul_sub ((h n)⁻¹) (F n z - z) (h n • velocity X z),
        smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
    rw [hp, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
    refine (mul_le_mul_of_nonneg_left (he'.2 z hz) (inv_nonneg.mpr hn.le)).trans_lt ?_
    simpa only [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul] using half_lt_self hη
  have hPd := hP.deriv (Eventually.of_forall fun n z hz =>
    (hd n z hz).differentiableAt.differentiableWithinAt) X.isOpen_domain
  have hc := (hX.contDiffOn (n := 1) X.isOpen_domain).continuousOn_deriv_of_isOpen
    X.isOpen_domain le_rfl
  obtain ⟨A, hA⟩ := hB.exists_bound_of_continuousOn (hc.mono hBX)
  let M := max 0 A + 1
  have hM : 0 ≤ M := add_nonneg (le_max_left _ _) zero_le_one
  refine ⟨M, hM, ?_⟩
  have hclose := (tendstoLocallyUniformlyOn_iff_forall_isCompact X.isOpen_domain).1 hPd B hBX hB
  filter_upwards [hh.1, Metric.tendstoUniformlyOn_iff.1 hclose 1 zero_lt_one] with n hn hclose' z hz
  have hzclose := hclose' z hz
  simp only [Function.comp_apply, dist_eq_norm, (hd n z (hBX hz)).deriv] at hzclose
  have hnorm : ‖(h n)⁻¹ • (deriv (F n) z - 1)‖ ≤ M := by
    calc
      _ ≤ ‖(h n)⁻¹ • (deriv (F n) z - 1) - deriv (velocity X) z‖ +
          ‖deriv (velocity X) z‖ := by
        simpa only [sub_zero] using
          norm_sub_le_norm_sub_add_norm_sub ((h n)⁻¹ • (deriv (F n) z - 1))
            (deriv (velocity X) z) 0
      _ ≤ 1 + max 0 A := add_le_add
        (by rw [norm_sub_rev]; exact hzclose.le) ((hA z hz).trans (le_max_right _ _))
      _ = M := add_comm _ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), ← div_eq_inv_mul] at hnorm
  exact (div_le_iff₀ hn).1 hnorm

private lemma inverse_on_balls {F : ℂ → ℂ} {W B U : Set ℂ} {ρ d : ℝ}
    (hW : IsOpen W) (hU : IsOpen U) (hBU : B ⊆ U)
    (hρ : 0 < ρ) (hd : d < ρ / 4) (hball : ∀ z ∈ W, closedBall z ρ ⊆ B)
    (hF : DifferentiableOn ℂ F U) (hdisp : ∀ z ∈ B, ‖F z - z‖ ≤ d)
    (hder : ∀ z ∈ B, ‖deriv F z - 1‖ ≤ 1 / 2) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G W ∧
      ∀ z ∈ W, ‖G z - z‖ ≤ d ∧ G z ∈ ball z ρ ∧
        (∀ w ∈ closedBall z ρ, F w = z ↔ w = G z) := by
  let E (z : ℂ) := F z - z
  have hE (z) (hz : z ∈ B) : HasDerivAt E (deriv F z - 1) z :=
    ((hF z (hBU hz)).differentiableAt (hU.mem_nhds (hBU hz))).hasDerivAt.sub (hasDerivAt_id z)
  have hLip (z) (hz : z ∈ W) (u) (hu : u ∈ closedBall z ρ)
      (v) (hv : v ∈ closedBall z ρ) : ‖E v - E u‖ ≤ (1 / 2 : ℝ) * ‖v - u‖ :=
    (convex_closedBall z ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hE w (hball z hz hw)).hasDerivWithinAt)
      (fun w hw => hder w (hball z hz hw)) hu hv
  have hex (z) (hz : z ∈ W) : ∃ y ∈ closedBall z ρ, F y = z := by
    let A (w : ℂ) := z - E w
    have hA : MapsTo A (closedBall z ρ) (closedBall z ρ) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      have heq : A w - z = -E w := by dsimp [A]; abel
      rw [heq, norm_neg]
      exact (hdisp w (hball z hz hw)).trans (by linarith)
    have hAL : LipschitzOnWith (1 / 2 : ℝ≥0) A (closedBall z ρ) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      have heq : A u - A v = E v - E u := by dsimp [A]; abel
      rw [dist_eq_norm, heq, dist_eq_norm, norm_sub_rev u v]
      simpa using hLip z hz u hu v hv
    have hAc : ContractingWith (1 / 2 : ℝ≥0) (hA.restrict A _ _) :=
      ⟨by norm_num, hA.lipschitzOnWith_iff_restrict.1 hAL⟩
    obtain ⟨y, hy, hyfix, _, _⟩ := hAc.exists_fixedPoint' isClosed_closedBall.isComplete
      hA (mem_closedBall_self hρ.le) (edist_ne_top _ _)
    refine ⟨y, hy, ?_⟩
    change z - (F y - y) = y at hyfix
    linear_combination -hyfix
  classical
  let G (z : ℂ) := if hz : z ∈ W then (hex z hz).choose else 0
  have hG (z) (hz : z ∈ W) : G z ∈ closedBall z ρ ∧ F (G z) = z := by
    simpa only [G, dite_eq_left hz] using (hex z hz).choose_spec
  have hclose (z) (hz : z ∈ W) : ‖G z - z‖ ≤ d := by
    calc
      _ = ‖F (G z) - G z‖ := by rw [(hG z hz).2, norm_sub_rev]
      _ ≤ d := hdisp _ (hball z hz (hG z hz).1)
  have hcompare (z) (hz : z ∈ W) (u) (hu : u ∈ closedBall z ρ)
      (v) (hv : v ∈ closedBall z ρ) : ‖v - u‖ ≤ 2 * ‖F v - F u‖ := by
    have heq : v - u = (F v - F u) - (E v - E u) := by dsimp [E]; abel
    have htri := (norm_sub_le (F v - F u) (E v - E u)).trans
      (add_le_add_right (hLip z hz u hu v hv) _)
    rw [← heq] at htri
    linarith
  refine ⟨G, ?_, fun z hz => ⟨hclose z hz, mem_ball.mpr (by
    rw [dist_eq_norm]; exact (hclose z hz).trans_lt (by linarith)), ?_⟩⟩
  · intro z hz
    have hgB := hball z hz (hG z hz).1
    have hcont : ContinuousAt G z := by
      apply Metric.tendsto_nhds.2
      intro η hη
      filter_upwards [hW.mem_nhds hz, ball_mem_nhds z (half_pos hρ),
        ball_mem_nhds z (half_pos hη)] with w hw hwρ hwη
      have hgy : G w ∈ closedBall z ρ := by
        have hne := dist_triangle (G w) w z
        rw [dist_eq_norm (G w) w] at hne
        apply mem_closedBall.2
        have hw' := mem_ball.1 hwρ
        linarith [hclose w hw]
      have hle := hcompare z hz _ (hG z hz).1 _ hgy
      rw [(hG z hz).2, (hG w hw).2, ← dist_eq_norm, ← dist_eq_norm] at hle
      linarith [mem_ball.1 hwη]
    have hnonzero : deriv F (G z) ≠ 0 := by
      intro heq
      have hb := hder _ hgB
      rw [heq] at hb
      norm_num at hb
    have hf := ((hF _ (hBU hgB)).differentiableAt (hU.mem_nhds (hBU hgB))).hasDerivAt
    exact (hf.of_local_left_inverse hcont hnonzero
      ((show ∀ᶠ w in 𝓝 z, w ∈ W from hW.mem_nhds hz).mono
        fun w hw => (hG w hw).2)).differentiableAt.differentiableWithinAt
  · intro w hw
    constructor
    · intro heq
      have hle := hcompare z hz _ (hG z hz).1 _ hw
      rw [heq, (hG z hz).2, sub_self, norm_zero, mul_zero] at hle
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    · rintro rfl
      exact (hG z hz).2


theorem localInverses : LocalInverses := by
  intro X hX F h hh hF he C hC hCX
  obtain ⟨δ, hδ, hδX⟩ := hC.exists_cthickening_subset_open X.isOpen_domain hCX
  let ρ := δ / 2
  let W := thickening ρ C
  let B := cthickening δ C
  have hρ : 0 < ρ := half_pos hδ
  have hW : IsOpen W := isOpen_thickening
  have hWB : W ⊆ B := thickening_subset_cthickening_of_le (by dsimp [ρ]; linarith) _
  have hB : IsCompact B := hC.cthickening
  have hball (z) (hz : z ∈ W) : closedBall z ρ ⊆ B := by
    refine (closedBall_subset_cthickening hz ρ).trans ?_
    simpa only [W, B, show ρ + ρ = δ by dsimp [ρ]; ring] using
      cthickening_thickening_subset hρ.le ρ C
  have hV := hX.continuousOn.mono hδX
  obtain ⟨A₀, hA₀⟩ := hB.exists_bound_of_continuousOn hV
  let A := max 0 A₀ + 1
  have hA : 0 ≤ A := add_nonneg (le_max_left _ _) zero_le_one
  have hdisp : ∀ᶠ n in atTop, ∀ z ∈ B, ‖F n z - z‖ ≤ h n * A := by
    filter_upwards [hh.1, he B hB hδX 1 zero_lt_one] with n hn he' z hz
    have heq : F n z - z = (F n z - z - h n • velocity X z) + h n • velocity X z := by abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn]
    exact (add_le_add (he'.2 z hz)
      (mul_le_mul_of_nonneg_left ((hA₀ z hz).trans (le_max_right _ _)) hn.le)).trans_eq (by
        dsimp [A]
        ring)
  obtain ⟨M, hM, hm⟩ := derivative_bound hX hh hF he hB hδX
  have haSmall : Tendsto (fun n => h n * A) atTop (𝓝 0) := by
    simpa using hh.2.mul (tendsto_const_nhds (x := A))
  have hmSmall : Tendsto (fun n => M * h n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul hh.2
  let Good (n : ℕ) (G : ℂ → ℂ) : Prop :=
    DifferentiableOn ℂ G W ∧
      ∀ z ∈ W, ‖G z - z‖ ≤ h n * A ∧ G z ∈ ball z ρ ∧
        (∀ w ∈ closedBall z ρ, F n w = z ↔ w = G z)
  have hex : ∀ᶠ n in atTop, ∃ G, Good n G := by
    filter_upwards [hdisp, hm, haSmall.eventually (Iio_mem_nhds (by positivity : 0 < ρ / 4)),
      hmSmall.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hdisp' hm' ha' hmSmall'
    exact inverse_on_balls hW X.isOpen_domain hδX hρ ha' hball (hF n) hdisp'
      (fun z hz => (hm' z hz).trans hmSmall'.le)
  classical
  let G (n : ℕ) := if H : ∃ g, Good n g then H.choose else id
  have hg : ∀ᶠ n in atTop, Good n (G n) := by
    filter_upwards [hex] with n hn
    simpa only [G, dite_eq_left hn] using hn.choose_spec
  refine ⟨W, G, ρ, M, hW, self_subset_thickening hρ _, hWB.trans hδX, hρ, hM, ?_, ?_⟩
  · filter_upwards [hg, hm] with n hgn hmn
    exact ⟨hgn.1, fun z hz =>
      ⟨(hball z hz).trans hδX, (hgn.2 z hz).2.1, (hgn.2 z hz).2.2, hmn z (hWB hz)⟩⟩
  · intro K hK hKW η hη
    have hu := hB.uniformContinuousOn_of_continuous hV
    obtain ⟨a, ha, hua⟩ := Metric.uniformContinuousOn_iff.1 hu (η / 2) (half_pos hη)
    filter_upwards [hh.1, hg, he B hB hδX (η / 2) (half_pos hη),
      haSmall.eventually (Iio_mem_nhds ha)] with n hn hgn he' ha'
    refine ⟨hKW, fun z hz => ?_⟩
    have hzW := hKW hz
    obtain ⟨hclose, hgz, hsol⟩ := hgn.2 z hzW
    have hgball := ball_subset_closedBall hgz
    have hgB := hball z hzW hgball
    have hright : F n (G n z) = z := (hsol _ hgball).2 rfl
    have hVclose : ‖velocity X z - velocity X (G n z)‖ < η / 2 := by
      simpa only [dist_eq_norm] using hua z (hWB hzW) (G n z) hgB
        (by rw [dist_eq_norm, norm_sub_rev]; exact hclose.trans_lt ha')
    have heq : G n z - z - h n • (-velocity X z) =
        -(F n (G n z) - G n z - h n • velocity X (G n z)) +
          h n • (velocity X z - velocity X (G n z)) := by
      rw [hright, smul_neg, smul_sub]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hn]
    exact (add_le_add (he'.2 _ hgB)
      (mul_le_mul_of_nonneg_left hVclose.le hn.le)).trans_eq (by ring)

theorem negativeTimes : NegativeTimes := by
  intro X hX F h hh hf he T K hK
  obtain ⟨hc, hs⟩ := compact_trace (c1_of_holomorphic hX) hK
  obtain ⟨W, G, ρ, M, hW, hCW, hWX, _, _, hG, hGe⟩ :=
    localInverses X hX F h hh hf he _ hc hs
  have hexp : ExpansionOn W (fun _ => W) G h
      (fun z => (-1 : ℝ) • velocity X z) := by simpa using hGe
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hu⟩ :=
    iterationEstimate X hX (-1) T K (Or.inr rfl) hK W hW hCW hWX _ G h hh hexp
  refine ⟨W, G, hW, hCW, hWX, ?_, hu⟩
  filter_upwards [hG] with n hgn
  refine ⟨hgn.1, ?_, ?_⟩
  · intro z hz
    obtain ⟨hball, hGball, _, _⟩ := hgn.2 z hz
    exact hball (ball_subset_closedBall hGball)
  · intro z hz
    obtain ⟨_, hGball, hsol, _⟩ := hgn.2 z hz
    exact (hsol _ (ball_subset_closedBall hGball)).2 rfl

end YeChenII.Iterate
