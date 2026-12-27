import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.KadecSmall
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C04_DISJOINT
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_PERTURB
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter ExpandedFA.P1 EquivalentBases.Spec
open scoped ENNReal Topology
noncomputable section
namespace JointAnalysis.AN08.Kadec
open private synthesis analysisMap power from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C04_DISJOINT
open private invertCorrection transportProjection from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_PERTURB
open DisjointCopies Bases
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "μ" => (volume.restrict (Set.Icc (0 : ℝ) 1))
local notation "X" => Lp ℝ p μ
local notation "Y" => lp (fun _ : ℕ => ℝ) p

private lemma pn (p : ℝ≥0∞) [Fact (1 ≤ p)] : p ≠ 0 :=
  (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'

set_option maxHeartbeats 800000 in
private lemma transfer (hp : p ≠ ∞) (x y : ℕ → X)
    (hn : ∀ i, ‖x i‖ = 1)
    (hd : ∀ i j, i ≠ j → ∀ᵐ a ∂μ, x i a = 0 ∨ x j a = 0)
    (hs : Summable fun i => ‖y i - x i‖)
    (hb : ∑' i, ‖y i - x i‖ ≤ 1/2) :
    EquivalentFamilies (𝕜 := ℝ)
      (fun i => lp.single (E := fun _ : ℕ => ℝ) p i 1) y ∧
    ∃ P : X →L[ℝ] X, P.comp P = P ∧ P.range = closedSpan y := by
  obtain ⟨A, ha, hj⟩ := analysisMap x hd hn hp
  let c (i : ℕ) := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) p i).comp A
  let D (i : ℕ) := (c i).smulRight (y i - x i)
  have bound (i) : ‖D i‖ ≤ ‖y i - x i‖ := by
    have hc : ‖c i‖ ≤ 1 := by
      apply (c i).opNorm_le_bound zero_le_one
      intro z
      rw [one_mul]
      exact (lp.norm_apply_le_norm (pn p) (A z) i).trans (ha z)
    unfold D
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have hD := Summable.of_nonneg_of_le (fun i => norm_nonneg (D i)) bound hs
  let B := ∑' i, D i
  have hB : ‖B‖ ≤ 1/2 :=
    (norm_tsum_le_tsum_norm hD).trans ((hD.tsum_le_tsum bound hs).trans hb)
  obtain ⟨U, hu, hi⟩ := invertCorrection B hB (by norm_num)
  have hxy (j) : U (x j) = y j := by
    have he : B (x j) = ∑' i, D i (x j) :=
      (ContinuousLinearMap.apply ℝ X (x j)).map_tsum hD.of_norm
    have ec (i) : c i (x j) = if i = j then 1 else 0 := by
      change A (x j) i = _
      rw [hj]
      split
      · subst i; rw [lp.single_apply_self]
      · exact lp.single_apply_ne _ _ _ (by assumption)
    change U.toContinuousLinearMap (x j) = _
    rw [hu, add_apply, ContinuousLinearMap.id_apply, he, tsum_eq_single j]
    · simp [D, ec]
    · intro i hij
      simp [D, ec, hij]
  constructor
  · obtain ⟨T, ht⟩ := synthesis x hd hn hp
    let e (i : ℕ) : Y := lp.single p i 1
    have te (i) : T (e i) = x i := by
      refine (ht _).unique ?_
      convert hasSum_single i (f := fun j => e i j • x j) (fun j h => by
        simp [e, h]) using 1
      simp [e]
    apply (EquivalentBases.equivalentFamilies_iff e y).mpr
    refine ⟨1/2, 2, by norm_num, by norm_num, ?_⟩
    intro a
    let z := T (Finsupp.linearCombination ℝ e a)
    have eq : U z = Finsupp.linearCombination ℝ y a := by
      simp [z, Finsupp.linearCombination_apply, Finsupp.sum, te, hxy]
    rw [← eq, ← T.norm_map (Finsupp.linearCombination ℝ e a)]
    change 1/2 * ‖z‖ ≤ ‖U.toContinuousLinearMap z‖ ∧ ‖U.toContinuousLinearMap z‖ ≤ 2 * ‖z‖
    rw [hu, add_apply, ContinuousLinearMap.id_apply]
    have hz := (B.le_opNorm z).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg z))
    have hsub := norm_sub_le (z + B z) (B z)
    rw [add_sub_cancel_right] at hsub
    constructor <;> linarith [norm_add_le z (B z),
      norm_nonneg z]
  · obtain ⟨_, ht, Q, _, hq, hr⟩ := disjoint ℝ p hp μ x hn hd
    have hu' : ‖U.toContinuousLinearMap - ContinuousLinearMap.id ℝ X‖ ≤ 1/2 := by
      rwa [hu, add_sub_cancel_left]
    obtain ⟨h₁,h₂,_⟩ := transportProjection U hxy hu' hi Q hq (hr.trans ht)
    exact ⟨_, h₁,h₂⟩


private def piece (u : X) {s : Set ℝ} (h : MeasurableSet s) : X :=
  ((Lp.memLp u).indicator h.nullMeasurableSet).toLp (s.indicator u)

omit [Fact (1 ≤ p)] in
private lemma piece_ae (u : X) {s : Set ℝ} (h : MeasurableSet s) :
    ⇑(piece u h) =ᵐ[μ] s.indicator u :=
  ((Lp.memLp u).indicator h.nullMeasurableSet).coeFn_toLp

private lemma smallTail (hp : p ≠ ∞) (u : X)
    (B : ℕ → Set ℝ) (hm : ∀ i, MeasurableSet (B i))
    (ha : ∀ᵐ a ∂μ, ∀ᶠ i in atTop, a ∉ B i)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ‖piece u (hm i)‖ < ε := by
  let F (i : ℕ) (a : ℝ) := ‖piece u (hm i) a‖ ^ p.toReal
  have lim : Tendsto (fun i => ∫ a, F i a ∂μ) atTop (𝓝 0) := by
    have h := (Lp.memLp u).integrable_norm_rpow (pn p) hp
    conv_rhs => rw [← integral_zero ℝ ℝ («μ» := μ)]
    apply tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0 : ℝ)) (fun a => ‖u a‖ ^ p.toReal)
    · exact fun i => ((Lp.memLp (piece u (hm i))).integrable_norm_rpow (pn p) hp).aestronglyMeasurable
    · exact h
    · intro i
      filter_upwards [piece_ae u (hm i)] with a ha'
      unfold F
      rw [ha', Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) (by by_cases hmem : a ∈ B i <;> simp [hmem]) ENNReal.toReal_nonneg
    · filter_upwards [ha, ae_all_iff.mpr (fun i => piece_ae u (hm i))] with a h₁ h₂
      apply tendsto_const_nhds.congr'
      filter_upwards [h₁] with i hi
      simp [F, h₂ i, hi, Real.zero_rpow (ENNReal.toReal_pos (pn p) hp).ne']
  filter_upwards [lim.eventually (gt_mem_nhds (Real.rpow_pos_of_pos he p.toReal))] with i hi
  rw [← Real.rpow_lt_rpow_iff (norm_nonneg _) he.le (ENNReal.toReal_pos (pn p) hp), power hp]
  exact hi

open ExistsSeqTendstoAe

omit [Fact (1 ≤ p)] in
private lemma tails (f : ℕ → X)
    (h : Tendsto (fun i => eLpNorm (f i) 2 μ) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (B : ℕ → Set ℝ), StrictMono σ ∧ Antitone B ∧
      (∀ i, MeasurableSet (B i)) ∧ (∀ᵐ a ∂μ, ∀ᶠ i in atTop, a ∉ B i) ∧
      ∀ i a, a ∉ B i → ‖f (σ i) a‖ ≤ (2⁻¹ : ℝ)^i := by
  have conv : TendstoInMeasure μ (fun i => ⇑(f i)) atTop (0 : ℝ → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (by simpa using h)
  let σ := seqTendstoAeSeq conv
  let S (i : ℕ) := {a | (2⁻¹ : ℝ≥0∞)^i ≤ edist (f (σ i) a) (0 : ℝ)}
  have hs (i) : μ (S i) ≤ (2⁻¹ : ℝ≥0∞)^i :=
    seqTendstoAeSeq_spec conv i (σ i) le_rfl
  have hm (i) : MeasurableSet (S i) :=
    measurableSet_le measurable_const ((Lp.stronglyMeasurable _).measurable.edist measurable_const)
  let B (i : ℕ) := ⋃ j ≥ i, S j
  refine ⟨σ, B, seqTendstoAeSeq_strictMono conv, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Set.iUnion₂_mono' fun k hk => ⟨k, hij.trans hk, Set.Subset.rfl⟩
  · exact fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm j
  · have fin : ∑' i, μ (S i) ≠ ∞ := by
      apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hs)
      simp [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
    filter_upwards [ae_eventually_notMem fin] with a ha
    obtain ⟨N,hN⟩ := eventually_atTop.1 ha
    filter_upwards [eventually_ge_atTop N] with i hi
    simp only [B, Set.mem_iUnion, not_exists]
    exact fun j hj => hN j (hi.trans hj)
  · intro i a ha
    have hh : a ∉ S i := fun ha' => ha (Set.mem_iUnion₂.mpr ⟨i,le_rfl,ha'⟩)
    have ht := lt_of_not_ge (show ¬ (2⁻¹ : ℝ≥0∞)^i ≤ edist (f (σ i) a) (0 : ℝ) from hh)
    rw [edist_dist, dist_zero_right] at ht
    simpa using ENNReal.toReal_mono (by finiteness) ht.le

private lemma annulus (u : X) {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) {ε : ℝ} (he : 0 < ε)
    (ho : ∀ a, a ∉ s → ‖u a‖ ≤ ε) (hi : ‖piece u ht‖ < ε) :
    ‖u - piece u (hs.diff ht)‖ ≤ 2 * ε := by
  let _ : IsProbabilityMeasure μ := ⟨by simp [Real.volume_Icc]⟩
  have hb : ‖u - piece u (hs.diff ht) - piece u ht‖ ≤ ‖Lp.const p μ ε‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (u - piece u (hs.diff ht)) (piece u ht),
      Lp.coeFn_sub u (piece u (hs.diff ht)), piece_ae u (hs.diff ht), piece_ae u ht,
      Lp.coeFn_const p μ ε] with a h₁ h₂ h₃ h₄ h₅
    simp only [h₁, Pi.sub_apply, h₂, h₃, h₄, h₅, Function.const_apply]
    by_cases ha : a ∈ t
    · simp [ha]
    by_cases hb : a ∈ s
    · simp [ha, hb]
    simpa [ha, hb, abs_of_pos he] using ho a hb
  have hc : ‖Lp.const p μ ε‖ ≤ ε := by
    simpa [Measure.real, abs_of_pos he] using Lp.norm_const_le p μ ε
  have hh := norm_sub_le (u - piece u (hs.diff ht) - piece u ht) (-piece u ht)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hh
  linarith

private lemma normalize_est {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖u - v‖ < 1) :
    ‖‖v‖⁻¹ • v‖ = 1 ∧ ‖u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ := by
  have h : 0 < ‖v‖ := by linarith [norm_sub_norm_le u v]
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  have he : ‖v - ‖v‖⁻¹ • v‖ = |‖u‖ - ‖v‖| := by
    calc
      _ = ‖((1 : ℝ) - ‖v‖⁻¹) • v‖ := by rw [sub_smul, one_smul]
      _ = _ := by
        rw [norm_smul, Real.norm_eq_abs, ← abs_of_pos h, ← abs_mul]
        simp [abs_of_pos h, sub_mul, inv_mul_cancel₀ h.ne', hu, abs_sub_comm]
  linarith [norm_sub_le_norm_sub_add_norm_sub u v (‖v‖⁻¹ • v), abs_norm_sub_norm_le u v]

set_option maxHeartbeats 800000 in
theorem small : smallType := by
  intro p _ _ hp m f hn h
  obtain ⟨σ, B, hσ, anti, hm, ha, ho⟩ := tails f h
  let r (i : ℕ) := (2⁻¹ : ℝ)^i
  have pos (i) : 0 < r i := by unfold r; positivity
  have step (i : ℕ) : ∃ j > i, ‖piece (f (σ i)) (hm j)‖ < r i :=
    ((eventually_gt_atTop i).and (smallTail hp (f (σ i)) B hm ha _ (pos i))).exists
  choose nxt hnext hsmall using step
  let k : ℕ → ℕ := Nat.rec 4 (fun _ j => nxt j)
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun i => hnext (k i)
  have lower (i) : i + 4 ≤ k i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
        rw [Nat.succ_add]
        exact Nat.succ_le_of_lt (ih.trans_lt (hk (Nat.lt_succ_self i)))
  have bound (i) : r (k i) ≤ (1/16) * r i := by
    calc
      _ ≤ r (i+4) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (lower i)
      _ = _ := by unfold r; rw [pow_add]; ring
  have ub (i) : r i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let y := f ∘ (σ ∘ k)
  let s (i : ℕ) := B (k i) \ B (k (i+1))
  have ms (i) : MeasurableSet (s i) := (hm _).diff (hm _)
  let v (i) := piece (y i) (ms i)
  have close (i) : ‖y i - v i‖ ≤ 2 * r (k i) :=
    annulus (y i) (hm _) (hm _) (pos _) (ho _) (hsmall (k i))
  let x (i) := ‖v i‖⁻¹ • v i
  have normed (i) : ‖x i‖ = 1 ∧ ‖y i - x i‖ ≤ 2 * ‖y i - v i‖ :=
    normalize_est (y i) (v i) (hn _) (by linarith [close i, bound i, ub i])
  have sep (i j : ℕ) (hij : i < j) : Disjoint (s i) (s j) :=
    Set.disjoint_left.mpr fun _ hi hj => hi.2 (anti (hk.monotone hij) hj.1)
  have van (i) : ∀ᵐ a ∂μ, a ∉ s i → x i a = 0 := by
    have he : ⇑(v i) =ᵐ[μ] (s i).indicator (y i) := piece_ae _ _
    filter_upwards [he, Lp.coeFn_smul ‖v i‖⁻¹ (v i)] with a hv hx hs
    simp [x, hx, hv, hs]
  have hd (i j) (hij : i ≠ j) : ∀ᵐ a ∂μ, x i a = 0 ∨ x j a = 0 := by
    have d := (lt_or_gt_of_ne hij).elim (sep i j) (fun h => (sep j i h).symm)
    filter_upwards [van i, van j] with a hi hj
    by_cases e : a ∈ s i
    · exact Or.inr (hj (Set.disjoint_left.mp d e))
    · exact Or.inl (hi e)
  have err (i) : ‖y i - x i‖ ≤ (1/4) * r i := by
    linarith [(normed i).2, close i, bound i]
  have geom : HasSum (fun i => (1/4) * r i) (1/2) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num)).mul_left (1/4) using 1
    norm_num
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) err geom.summable
  exact ⟨σ ∘ k, hσ.comp hk, transfer hp x y (fun i => (normed i).1) hd hs
    ((hs.tsum_le_tsum err geom.summable).trans_eq geom.tsum_eq)⟩

end JointAnalysis.AN08.Kadec
