import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_DISJOINT
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
universe u v
namespace JointAnalysis.AN08.DisjointCopies
variable {K : Type u} [RCLike K] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma pn (p : ℝ≥0∞) [Fact (1 ≤ p)] : p ≠ 0 :=
  (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'

private lemma power (hp : p ≠ ∞) (x : Lp K p μ) :
    ‖x‖ ^ p.toReal = ∫ a, ‖x a‖ ^ p.toReal ∂μ := by
  rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (pn p) hp
    (Lp.stronglyMeasurable x).aestronglyMeasurable, Real.rpow_inv_rpow (integral_nonneg fun a => by positivity)
      (ENNReal.toReal_pos (pn p) hp).ne']

private lemma sumPower (hp : p ≠ ∞) (g : ℕ → Lp K p μ) (s : Finset ℕ) :
    (∑ i ∈ s, ‖g i‖ ^ p.toReal) = ∫ a, ∑ i ∈ s, ‖g i a‖ ^ p.toReal ∂μ := by
  simp_rw [power hp]
  exact (integral_finsetSum s fun i _ =>
    (Lp.memLp (g i)).integrable_norm_rpow (pn p) hp).symm

private lemma oneTerm (s : Finset ℕ) (b : ℕ → K)
    (h : ∀ i j, i ≠ j → b i = 0 ∨ b j = 0)
    {E : Type*} [AddCommMonoid E] (g : ℕ → E) (hg : ∀ i, b i = 0 → g i = 0)
    {i : ℕ} (hi : i ∈ s) (hb : b i ≠ 0) : ∑ j ∈ s, g j = g i :=
  Finset.sum_eq_single_of_mem i hi fun j _ hj => hg j ((h j i hj).resolve_right hb)

variable (f : ℕ → Lp K p μ)
  (hd : ∀ i j, i ≠ j → ∀ᵐ x ∂μ, f i x = 0 ∨ f j x = 0)
  (hn : ∀ i, ‖f i‖ = 1)

omit [Fact (1 ≤ p)] in
include hd in
private lemma allDisj : ∀ᵐ a ∂μ, ∀ i j, i ≠ j → f i a = 0 ∨ f j a = 0 :=
  ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (hd i j)

include hd hn in
private lemma finiteNorm (hp : p ≠ ∞) (x : lp (fun _ : ℕ => K) p) (s : Finset ℕ) :
    ‖∑ i ∈ s, x i • f i‖ = ‖∑ i ∈ s, lp.single (E := fun _ : ℕ => K) p i (x i)‖ := by
  have h := ENNReal.toReal_pos (pn p) hp
  let g := fun i => x i • f i
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) h.ne').mp
  rw [lp.norm_sum_single h, power hp]
  have eq (i) : ‖x i‖ = ‖g i‖ := by simp [g, norm_smul, hn]
  simp_rw [eq]
  rw [sumPower hp]
  apply integral_congr_ae
  have H : ∀ᵐ a ∂μ, ∀ i, f i a = 0 → g i a = 0 := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [Lp.coeFn_smul (x i) (f i)] with a ha ha'
    simp [g, ha, ha']
  filter_upwards [allDisj f hd, H, Lp.coeFn_finsetSum s g] with a ha hz he
  change ‖(∑ i ∈ s, g i) a‖ ^ p.toReal = _
  rw [he, Finset.sum_apply]
  have hz' (i) (hi : f i a = 0) : ‖g i a‖ ^ p.toReal = 0 := by
    simp [hz i hi, Real.zero_rpow h.ne']
  by_cases e : ∃ i ∈ s, f i a ≠ 0
  · obtain ⟨i, hi, hb⟩ := e
    rw [oneTerm s _ ha _ hz hi hb, oneTerm s _ ha _ hz' hi hb]
  · push Not at e
    rw [Finset.sum_eq_zero (fun i hi => hz i (e i hi)),
      Finset.sum_eq_zero (fun i hi => hz' i (e i hi)), norm_zero, Real.zero_rpow h.ne']

local notation "Seq" => lp (fun _ : ℕ => K) p

include hd hn in
private lemma synthesis (hp : p ≠ ∞) :
    ∃ T : Seq →ₗᵢ[K] Lp K p μ, ∀ x : Seq, HasSum (fun i => x i • f i) (T x) := by
  have hs (x : Seq) : Summable fun i => x i • f i := by
    apply summable_iff_vanishing_norm.mpr
    intro ε hε
    obtain ⟨s, h⟩ := summable_iff_vanishing_norm.mp (lp.hasSum_single hp x).summable ε hε
    exact ⟨s, fun t ht => (finiteNorm f hd hn hp x t).trans_lt (h t ht)⟩
  let L : Seq →ₗ[K] Lp K p μ :=
    { toFun := fun x => ∑' i, x i • f i
      map_add' := by
        intro x y
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hs x).tsum_add (hs y)
      map_smul' := by
        intro c x
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply]
        exact (hs x).tsum_const_smul c }
  have he (x : Seq) : ‖L x‖ = ‖x‖ := by
    apply tendsto_nhds_unique_of_eventuallyEq (hs x).hasSum.norm (lp.hasSum_single hp x).norm
    exact Eventually.of_forall (finiteNorm f hd hn hp x)
  exact ⟨⟨L, he⟩, fun x => (hs x).hasSum⟩

private def cut (u : Lp K p μ) : Lp K p μ →ₗ[K] Lp K p μ :=
  let s := Function.support (fun a => ‖u a‖)
  have hm : MeasurableSet s := measurableSet_support (Lp.stronglyMeasurable u).norm.measurable
  { toFun := fun x => (MemLp.indicator hm.nullMeasurableSet (Lp.memLp x)).toLp (s.indicator x)
    map_add' := by
      intro x y
      apply Lp.ext
      refine (MemLp.coeFn_toLp _).trans ((?_ : _ =ᵐ[μ] _).trans (Lp.coeFn_add _ _).symm)
      filter_upwards [Lp.coeFn_add x y, (MemLp.indicator hm.nullMeasurableSet (Lp.memLp x)).coeFn_toLp,
        (MemLp.indicator hm.nullMeasurableSet (Lp.memLp y)).coeFn_toLp] with a ha hx hy
      by_cases h : a ∈ s <;> simp only [Pi.add_apply, hx, hy, Set.indicator, h, ha, add_zero, ↓reduceIte]
    map_smul' := by
      intro c x
      apply Lp.ext
      refine (MemLp.coeFn_toLp _).trans ((?_ : _ =ᵐ[μ] _).trans (Lp.coeFn_smul _ _).symm)
      filter_upwards [Lp.coeFn_smul c x, (MemLp.indicator hm.nullMeasurableSet (Lp.memLp x)).coeFn_toLp] with a ha hx
      by_cases h : a ∈ s <;> simp only [Pi.smul_apply, hx, RingHom.id_apply] <;> simp [ha, h] }

open scoped Classical
omit [Fact (1 ≤ p)] in
private lemma cut_ae (u x : Lp K p μ) :
    ∀ᵐ a ∂μ, cut u x a = if u a = 0 then 0 else x a := by
  classical
  have hm := measurableSet_support (Lp.stronglyMeasurable u).norm.measurable
  filter_upwards [(MemLp.indicator hm.nullMeasurableSet (Lp.memLp x)).coeFn_toLp] with a ha
  exact ha.trans (by simp [Set.indicator, Function.mem_support])

include hd in
private lemma cutsBound (hp : p ≠ ∞) (x : Lp K p μ) (s : Finset ℕ) :
    ∑ i ∈ s, ‖cut (f i) x‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := by
  rw [sumPower hp, power hp]
  apply integral_mono_ae
  · exact integrable_finsetSum _ fun i _ =>
      (Lp.memLp _).integrable_norm_rpow (pn p) hp
  · exact (Lp.memLp x).integrable_norm_rpow (pn p) hp
  filter_upwards [allDisj f hd, ae_all_iff.mpr (fun i => cut_ae (f i) x)] with a ha he
  have hz (i) (hi : f i a = 0) : ‖cut (f i) x a‖ ^ p.toReal = 0 := by
    simp [he, hi, Real.zero_rpow (ENNReal.toReal_pos (pn p) hp).ne']
  by_cases e : ∃ i ∈ s, f i a ≠ 0
  · obtain ⟨i, hi, hb⟩ := e
    rw [oneTerm s _ ha _ hz hi hb, he, ite_eq_right hb]
  · push Not at e
    rw [Finset.sum_eq_zero (fun i hi => hz i (e i hi))]
    positivity

include hd hn in
private lemma analysisMap (hp : p ≠ ∞) :
    ∃ A : Lp K p μ →L[K] Seq, (∀ x, ‖A x‖ ≤ ‖x‖) ∧
      ∀ j, A (f j) = lp.single p j 1 := by
  choose g hg he using fun i => exists_dual_vector K (f i) (by simp [hn])
  let c (i) := (g i).toLinearMap.comp (cut (f i))
  have bound (x : Lp K p μ) (s : Finset ℕ) :
      ∑ i ∈ s, ‖c i x‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := by
    refine le_trans (Finset.sum_le_sum ?_) (cutsBound f hd hp x s)
    intro i _
    apply Real.rpow_le_rpow (norm_nonneg _) _ ENNReal.toReal_nonneg
    change ‖g i (cut (f i) x)‖ ≤ _
    simpa [hg] using (g i).le_opNorm (cut (f i) x)
  let L : Lp K p μ →ₗ[K] Seq :=
    { toFun := fun x => ⟨fun i => c i x, memℓp_gen' (bound x)⟩
      map_add' := fun x y => lp.ext (funext fun i => map_add (c i) x y)
      map_smul' := fun a x => lp.ext (funext fun i => map_smul (c i) a x) }
  have hL (x) : ‖L x‖ ≤ ‖x‖ :=
    lp.norm_le_of_forall_sum_le (ENNReal.toReal_pos (pn p) hp) (norm_nonneg _) (bound x)
  refine ⟨L.mkContinuous 1 (fun x => by simpa using hL x), hL, ?_⟩
  intro j
  apply lp.ext
  funext i
  change g i (cut (f i) (f j)) = _
  by_cases e : i = j
  · subst i
    have h : cut (f j) (f j) = f j := by
      apply Lp.ext
      filter_upwards [cut_ae (f j) (f j)] with a ha
      rw [ha]
      split <;> simp_all only
    rw [h, he, hn, lp.single_apply_self, RCLike.ofReal_one]
  · have h : cut (f i) (f j) = 0 := by
      apply Lp.ext
      filter_upwards [cut_ae (f i) (f j), hd i j e, Lp.coeFn_zero K p μ] with a ha hb hz
      rw [ha, hz]
      rcases hb with h|h <;> simp [h]
    rw [h, map_zero, lp.single_apply_ne _ _ _ e]

theorem disjoint : Spec.disjoint.{u,v} := by
  intro K _ p _ hp Ω _ μ f hn hd
  obtain ⟨T, ht⟩ := synthesis f hd hn hp
  obtain ⟨A, ha, hj⟩ := analysisMap f hd hn hp
  have left (x) : A (T x) = x := by
    have h := (ht x).map A A.continuous
    simp only [Function.comp_def, map_smul, hj, ← lp.single_smul, smul_eq_mul, mul_one] at h
    exact h.unique (lp.hasSum_single hp x)
  have fixed (j) : T (A (f j)) = f j := by
    rw [hj]
    refine (ht _).unique ?_
    convert hasSum_single j (f := fun i =>
      (lp.single (E := fun _ : ℕ => K) p j 1) i • f i) (fun i hi => by
        rw [lp.single_apply_ne _ _ _ hi, zero_smul]) using 1
    rw [lp.single_apply_self, one_smul]
  let P := T.toContinuousLinearMap.comp A
  refine ⟨T, le_antisymm ?_ ?_, P, le_antisymm ?_ ?_, ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (ht x)
    refine Eventually.of_forall fun s => ?_
    apply Submodule.le_topologicalClosure
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact ⟨_, fixed j⟩
    · exact T.isometry.isClosedEmbedding.isClosed_range
  · apply P.opNorm_le_bound zero_le_one
    intro x
    change ‖T (A x)‖ ≤ _
    rw [T.norm_map, one_mul]
    exact ha x
  · have b := P.le_opNorm (f 0)
    change ‖T (A (f 0))‖ ≤ _ at b
    rwa [fixed, hn, mul_one] at b
  · apply ContinuousLinearMap.ext
    intro x
    change T (A (T (A x))) = T (A x)
    rw [left]
  · rintro _ ⟨x, rfl⟩
    exact ⟨A x, rfl⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨T x, ?_⟩
    change T (A (T x)) = T x
    rw [left]

theorem indicators : Spec.indicators.{u,v} := by
  intro K _ p _ hp Ω _ μ s hs hpos hf hd
  let b := fun i => indicatorConstLp p (hs i) (hf i).ne (1 : K)
  apply disjoint K p hp μ
  · intro i
    have h : 0 < ‖b i‖ := by
      unfold b
      rw [norm_indicatorConstLp (pn p) hp, norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (hpos i).ne' (hf i).ne) _
    change ‖‖b i‖⁻¹ • b i‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  · intro i j hij
    have van (k) : ∀ᵐ a ∂μ, a ∉ s k → (‖b k‖⁻¹ • b k) a = 0 := by
      have he : ∀ᵐ a ∂μ, a ∉ s k → b k a = 0 := indicatorConstLp_coeFn_notMem
      filter_upwards [he, Lp.coeFn_smul ‖b k‖⁻¹ (b k)] with a ha hb h
      rw [hb, Pi.smul_apply, ha h, smul_zero]
    have h : ∀ᵐ a ∂μ, a ∉ s i ∩ s j := ae_iff.mpr (by simpa using hd i j hij)
    filter_upwards [van i, van j, h] with a hi hj ha
    by_cases e : a ∈ s i
    · exact Or.inr (hj fun he => ha ⟨e, he⟩)
    · exact Or.inl (hi e)

theorem interval : Spec.interval.{u} := by
  intro K _ p _ hp
  let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let r (i : ℕ) := (1/2 : ℝ)^i
  let s (i : ℕ) := Set.Ioc (r (i+1)) (r i)
  have pos (i) : 0 < r i := by unfold r; positivity
  have anti : Antitone r := fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hm (i) : MeasurableSet (s i) := measurableSet_Ioc
  have hs (i) : s i ⊆ Set.Icc (0 : ℝ) 1 := fun a ha =>
    ⟨(pos _).le.trans ha.1.le, ha.2.trans ((anti (Nat.zero_le i)).trans (by simp [r]))⟩
  have mass (i) : μ (s i) = ENNReal.ofReal (r i - r (i+1)) := by
    unfold μ
    rw [Measure.restrict_apply (hm i), Set.inter_eq_self_of_subset_left (hs i)]
    exact Real.volume_Ioc
  have hpos (i) : 0 < μ (s i) := by
    rw [mass, ENNReal.ofReal_pos, sub_pos]
    change (1/2 : ℝ)^(i+1) < r i
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pos i) (by norm_num)
  have hf (i) : μ (s i) < ∞ := by rw [mass]; exact ENNReal.ofReal_lt_top
  have sep (i j : ℕ) (h : i < j) : Disjoint (s i) (s j) :=
    Set.disjoint_left.mpr fun _ hi hj => hi.1.not_ge (hj.2.trans (anti h))
  have hd (i j : ℕ) (h : i ≠ j) : μ (s i ∩ s j) = 0 := by
    have d := (lt_or_gt_of_ne h).elim (sep i j) (fun e => (sep j i e).symm)
    rw [Set.disjoint_iff_inter_eq_empty.mp d, measure_empty]
  exact ⟨_, indicators K p hp μ s hm hpos hf hd⟩

end JointAnalysis.AN08.DisjointCopies
