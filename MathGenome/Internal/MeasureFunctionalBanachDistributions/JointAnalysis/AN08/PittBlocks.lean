import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PittBlocks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C04_CANONICAL
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open scoped ENNReal Topology
open Filter ExpandedFA.P1 ExpandedFA.P1.C01SequenceSpaces
open ExpandedFA.P1.C15Canonical.CanonicalSequenceBasesProof
universe u
namespace JointAnalysis.AN08.Pitt

variable {K : Type u} [RCLike K] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private def cut (x : SequenceLp K p) :=
  C15Basis.orderedPartialSum (fun n => lp.single p n (1 : K)) (fun n => x n)

private lemma coord (x : SequenceLp K p) (N i : ℕ) :
    cut x N i = if i < N then x i else 0 :=
  lp_partialSum_apply p x N i

private lemma approx (hp : p ≠ ∞) (x : SequenceLp K p) :
    Tendsto (cut x) atTop (𝓝 x) := lp_expansion p hp x

private lemma weak (hp : p ≠ ∞) (hp1 : 1 < p) (x : ℕ → SequenceLp K p)
    (hx : ∀ n, ‖x n‖ = 1) (hz : ∀ n i, i < n → x n i = 0)
    (f : SequenceLp K p →L[K] K) :
    Tendsto (fun n => f (x n)) atTop (𝓝 0) := by
  let r := (1 - p⁻¹)⁻¹
  have : Fact (1 ≤ r) := ⟨ENNReal.one_le_inv.mpr tsub_le_self⟩
  have hr : r ≠ ∞ := ENNReal.inv_ne_top.mpr
    (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr hp1)).ne'
  have eq : p⁻¹ + r⁻¹ = 1 := by
    unfold r
    rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_lt_one.mpr hp1).le]
  obtain ⟨U, hU, -⟩ := Canonical.duality.2.1 K p r hp1 hp eq
  let a := U.symm f
  have ht := (tendsto_const_nhds (x := a) |>.sub (approx hr a)).norm
  rw [sub_self, norm_zero] at ht
  apply squeeze_zero_norm _ ht
  intro n
  have he : U (a - cut a n) (x n) = f (x n) := by
    have ha : U a = f := U.apply_symm_apply f
    conv_rhs => rw [← ha]
    rw [(hU _ _).2, (hU _ _).2]
    apply tsum_congr
    intro i
    change (a i - cut a n i) * x n i = _
    by_cases h : i < n
    · rw [hz n i h, mul_zero, mul_zero]
    · rw [coord, ite_eq_right h, sub_zero]
  rw [← he]
  simpa only [U.norm_map, hx, mul_one] using (U (a - cut a n)).le_opNorm (x n)

private lemma head (hp : p ≠ ∞) (hp1 : 1 < p) (x : ℕ → SequenceLp K p)
    (hx : ∀ n, ‖x n‖ = 1) (hz : ∀ n i, i < n → x n i = 0)
    (T : SequenceLp K p →L[K] SequenceLp K q) (m : ℕ) :
    Tendsto (fun n => cut (T (x n)) m) atTop (𝓝 0) := by
  have h (i : ℕ) : Tendsto (fun n => T (x n) i) atTop (𝓝 0) :=
    weak hp hp1 x hx hz ((lp.evalCLM K (fun _ : ℕ => K) q i).comp T)
  have hs := tendsto_finsetSum (Finset.range m) fun i _ =>
    (h i).smul (tendsto_const_nhds (x := lp.single (E := fun _ : ℕ => K) q i 1))
  simp only [zero_smul, Finset.sum_const_zero] at hs
  exact hs

private lemma witnesses (hp : p ≠ ∞)
    (T : SequenceLp K p →L[K] SequenceLp K q)
    (P : ℕ → SequenceLp K p →L[K] SequenceLp K p)
    (hP : ∀ n x i, P n x i = if i < n then x i else 0)
    (bad : ¬ Tendsto (fun n => ‖T.comp (ContinuousLinearMap.id K _ - P n)‖) atTop (𝓝 0)) :
    ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, ∃ (x : SequenceLp K p) (b : ℕ),
      ‖x‖ = 1 ∧ a < ‖T x‖ ∧ (∀ i, i < n → x i = 0) ∧ (∀ i, b ≤ i → x i = 0) := by
  rw [Metric.tendsto_atTop] at bad
  push Not at bad
  obtain ⟨e, he, h⟩ := bad
  let a := e / 2
  have ha : 0 < a := half_pos he
  refine ⟨a, ha, fun n => ?_⟩
  obtain ⟨m, hm, H⟩ := h n
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at H
  let S := T.comp (ContinuousLinearMap.id K _ - P m)
  have hs : a < ‖S‖ := (half_lt_self he).trans_le H
  have hex : ∃ z, a * ‖z‖ < ‖S z‖ := by
    by_contra! hn
    exact hs.not_ge (S.opNorm_le_bound ha.le hn)
  obtain ⟨z, hz⟩ := hex
  let v := z - P m z
  change a * ‖z‖ < ‖T v‖ at hz
  have ht := (T.continuous.continuousAt.tendsto.comp (approx hp v)).norm
  obtain ⟨b, hb⟩ := (ht.eventually (lt_mem_nhds hz)).exists
  let w := cut v b
  change a * ‖z‖ < ‖T w‖ at hb
  have hw : ‖w‖ ≤ ‖z‖ := by
    apply lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    intro i
    change ‖cut v b i‖ ≤ _
    rw [coord]
    change ‖if i < b then z i - P m z i else 0‖ ≤ _
    rw [hP]
    split_ifs <;> simp
  have hw' := (mul_le_mul_of_nonneg_left hw ha.le).trans_lt hb
  have hn : w ≠ 0 := by
    intro h0
    simp [h0] at hw'
  let c : K := (↑‖w‖ : K)⁻¹
  refine ⟨c • w, b, norm_smul_inv_norm hn, ?_, ?_, ?_⟩
  · rw [map_smul, norm_smul, show ‖c‖ = ‖w‖⁻¹ by
      simp [c], inv_mul_eq_div]
    exact (lt_div_iff₀ (norm_pos_iff.mpr hn)).mpr hw'
  · intro i hi
    change c • cut v b i = 0
    rw [coord]
    change c • (if i < b then z i - P m z i else 0) = 0
    simp [hP, hi.trans_le hm]
  · intro i hi
    change c • cut v b i = 0
    simp [coord, not_lt.mpr hi]

private lemma step (hp : p ≠ ∞) (hq : q ≠ ∞) (hp1 : 1 < p)
    (T : SequenceLp K p →L[K] SequenceLp K q) (a : ℝ)
    (hw : ∀ n : ℕ, ∃ (x : SequenceLp K p) (b : ℕ),
      ‖x‖ = 1 ∧ a < ‖T x‖ ∧ (∀ i, i < n → x i = 0) ∧ (∀ i, b ≤ i → x i = 0))
    (m : ℕ) (e : ℝ) (he : 0 < e) (hea : e ≤ a / 2) :
    ∃ (M : ℕ) (x : SequenceLp K p) (y : SequenceLp K q), m < M ∧
      (‖x‖ = 1 ∧ (∀ i, i ∉ Set.Ico m M → x i = 0) ∧
        a / 2 ≤ ‖y‖ ∧ ∀ i, y i = if i ∈ Set.Ico m M then T x i else 0) ∧
      ‖T x - y‖ ≤ e := by
  choose x b hx ht hl hu using hw
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop m).and
    ((head hp hp1 x hx hl T m).norm.eventually
      (gt_mem_nhds (show ‖(0 : SequenceLp K q)‖ < e / 2 by
        rw [norm_zero]; exact half_pos he)))).exists
  let v := T (x n)
  obtain ⟨M, ⟨hM, hb⟩, htail⟩ := (((eventually_gt_atTop m).and
    (eventually_ge_atTop (b n))).and
    ((approx hq v).eventually (Metric.ball_mem_nhds v (half_pos he)))).exists
  let y := cut v M - cut v m
  have err : ‖v - y‖ ≤ e := by
    rw [dist_comm, dist_eq_norm] at htail
    change ‖cut v m‖ < e / 2 at hn'
    unfold y
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨M, x n, y, hM, ⟨hx n, ?_, ?_, ?_⟩, err⟩
  · intro i hi
    by_cases hi' : i < m
    · exact hl n i (hi'.trans_le hn)
    exact hu n i (hb.trans (le_of_not_gt fun h => hi ⟨le_of_not_gt hi', h⟩))
  · have hv : a < ‖v‖ := ht n
    linarith [norm_le_norm_sub_add v y]
  · intro i
    change cut v M i - cut v m i = if i ∈ Set.Ico m M then v i else 0
    simp only [coord, Set.mem_Ico]
    split_ifs <;> first | omega | simp

theorem blocks : Spec.blocks.{u} := by
  intro K _ p q _ _ hqp hp T P hP bad
  have hp1 := (Fact.out : 1 ≤ q).trans_lt hqp
  have hq := (hqp.trans_le le_top).ne
  obtain ⟨a, ha, hw⟩ := witnesses hp T P hP bad
  let e := fun j : ℕ => min (a / 2) ((1 / 2 : ℝ) ^ j)
  have he (j) : 0 < e j := lt_min (half_pos ha) (pow_pos (by norm_num) _)
  choose next x y hnext hxy herr using fun j m =>
    step hp hq hp1 T a hw m (e j) (he j) (min_le_left _ _)
  let N : ℕ → ℕ := Nat.rec 0 (fun j m => next j m)
  refine ⟨a / 2, N, fun j => x j (N j), fun j => y j (N j), half_pos ha,
    strictMono_nat_of_lt_succ (fun j => hnext j (N j)), fun j => hxy j (N j), ?_⟩
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => (herr j (N j)).trans (min_le_right _ _)) summable_geometric_two

end JointAnalysis.AN08.Pitt
