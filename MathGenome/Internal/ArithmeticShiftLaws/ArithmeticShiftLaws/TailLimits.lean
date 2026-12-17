import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailLimits
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailCriteria
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter MeasureTheory TopologicalSpace Set
open scoped Topology ENNReal MeasureTheory ProbabilityTheory

namespace ArithmeticShiftLaws.TailLimits

noncomputable section

abbrev VanishingErrors := @TailLimitsSpec.VanishingErrors
abbrev VanishingSubtails := @TailLimitsSpec.VanishingSubtails
abbrev CauchyInProbability := @TailLimitsSpec.CauchyInProbability
abbrev liftSum := TailLimitsSpec.liftSum
abbrev ConditionalProduct := @TailLimitsSpec.ConditionalProduct

theorem continuous_liftSum : TailLimitsSpec.continuous_liftSumStatement := by
  intro J D
  unfold TailLimitsSpec.liftSum
  refine continuous_finsetSum _ fun d _ => ?_
  by_cases h : 0 < d
  · simp only [dite_eq_left h]
    exact continuous_const.mul (continuous_apply _)
  · simp only [dite_eq_right h]
    exact continuous_const

theorem liftSum_divisibility : TailLimitsSpec.liftSum_divisibilityStatement := by
  intro J f m D n hn
  classical
  by_cases hm : (m : ℕ) ∣ n
  · obtain ⟨k, rfl⟩ := hm
    have hk : k ≠ 0 := by rintro rfl; simp at hn
    simp only [TailLimitsSpec.liftSum, ShiftLawSpec.divisibilityLift,
      dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ m.pos,
      TailCriteriaSpec.truncatedConvolution]
    rw [← Finset.sum_subset (show k.divisors.filter (· ≤ D) ⊆ Finset.range (D + 1) from
      fun d hd => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hd).2))]
    · apply Finset.sum_congr rfl
      intro d hd
      have hdk := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hd := Nat.pos_of_dvd_of_pos hdk (Nat.pos_of_ne_zero hk)
      rw [dite_eq_left hd]
      change J d * (if (m : ℕ) * d ∣ (m : ℕ) * k then
        f ((m : ℕ) * k / ((m : ℕ) * d)) else 0) = _
      rw [ite_eq_left (Nat.mul_dvd_mul_iff_left m.pos |>.2 hdk), ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ m.pos]
    · intro d hd hd'
      by_cases hp : 0 < d
      · have hnd : ¬ d ∣ k := fun h =>
          hd' (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h, hk⟩,
            Nat.le_of_lt_succ (Finset.mem_range.mp hd)⟩)
        rw [dite_eq_left hp]
        change J d * (if (m : ℕ) * d ∣ (m : ℕ) * k then
          f ((m : ℕ) * k / ((m : ℕ) * d)) else 0) = 0
        simp [Nat.mul_dvd_mul_iff_left m.pos, hnd]
      · simp [hp]
  · simp only [TailLimitsSpec.liftSum, ShiftLawSpec.divisibilityLift, hm, ite_false]
    apply Finset.sum_eq_zero
    intro d _
    split
    · have h : ¬ (m : ℕ) * d ∣ n := fun h => hm ((dvd_mul_right _ _).trans h)
      change J d * (if (m : ℕ) * d ∣ n then f (n / ((m : ℕ) * d)) else 0) = 0
      rw [ite_eq_right h, mul_zero]
    · rfl

theorem tailEvents_iff : TailLimitsSpec.tailEvents_iffStatement := by
  intro N hN E
  let p := fun D j => prefixEventProbability (N j) (E j D)
  have hp (D j : ℕ) : p D j = ((CoreSpec.uniformPrefix (N j) (hN j) : Measure ℕ) (E j D)).toReal := by
    simp [p, prefixEventProbability, TailCriteriaSpec.prefixEventProbability, hN, measureReal_def]
  change Tendsto (fun D => limsup (p D) atTop) atTop (𝓝 0) ↔ _
  have hb (D : ℕ) : IsBoundedUnder (· ≤ ·) atTop (p D) :=
    isBoundedUnder_of ⟨1, fun j => prefixEventProbability_le_one (N j) (E j D)⟩
  have hc (D : ℕ) : IsBoundedUnder (· ≥ ·) atTop (p D) :=
    isBoundedUnder_of ⟨0, fun j => prefixEventProbability_nonneg (N j) (E j D)⟩
  have hn (D : ℕ) : 0 ≤ limsup (p D) atTop :=
    le_limsup_of_frequently_le (Eventually.of_forall
      (fun j => prefixEventProbability_nonneg (N j) (E j D))).frequently (hb D)
  constructor
  · intro h η hη
    by_cases htop : η = ∞
    · simp [htop]
    have hηr := ENNReal.toReal_pos hη.ne' htop
    filter_upwards [(tendsto_order.mp h).2 η.toReal hηr] with D hD
    filter_upwards [eventually_lt_of_limsup_lt hD (hb D)] with j hj
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp ((hp D j) ▸ hj.le)
  · intro h
    refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall (fun D => hr.trans_le (hn D)),
      fun r hr => ?_⟩
    filter_upwards [h (ENNReal.ofReal (r / 2)) (ENNReal.ofReal_pos.mpr (by positivity))] with D hD
    have hb' : ∀ᶠ j in atTop, p D j ≤ r / 2 := hD.mono fun j hj => by
      rw [hp, ← ENNReal.toReal_ofReal (show 0 ≤ r / 2 by positivity)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hj
    exact (limsup_le_of_le (hc D).isCoboundedUnder_le hb').trans_lt (by linarith)

private theorem probabilityMap_map {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply Subtype.ext
  exact Measure.map_map hg hf

theorem cauchy_of_subtails : TailLimitsSpec.cauchy_of_subtailsStatement := by
  intro Ω _ X _ _ _ ρ μ B T hB hT hlim ht ε hε η hη
  obtain ⟨D, hD⟩ := eventually_atTop.mp (ht ε hε η hη)
  have bound (a b : ℕ) (ha : D ≤ a) (hab : a ≤ b) :
      (μ : Measure X) {x | ε < dist (T b x) (T a x)} ≤ η := by
    let g : X → ℝ := fun x => dist (T b x) (T a x)
    have hg : Continuous g := (hT b).dist (hT a)
    have hconv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hg
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv
      (G := Ioi ε) isOpen_Ioi
    rw [ProbabilityMeasure.map_apply' _ hg.measurable.aemeasurable isOpen_Ioi.measurableSet] at hport
    refine hport.trans (liminf_le_of_frequently_le' ?_)
    apply Eventually.frequently
    filter_upwards [hD a ha b hab] with j hj
    rwa [probabilityMap_map _ (hB j) hg.measurable, ProbabilityMeasure.map_apply' _
      (hg.measurable.comp (hB j)).aemeasurable isOpen_Ioi.measurableSet]
  refine ⟨D, fun K hK L hL => ?_⟩
  rcases le_total K L with h | h
  · simpa only [dist_comm] using bound K L hK h
  · exact bound L K hL h

theorem localMaps_condIndep : TailLimitsSpec.localMaps_condIndepStatement := by
  intro Ω S V W _ _ _ m hm μ _ X L hX hL h K A hA
  exact h K (fun s => L s ⁻¹' A s) (fun s hs => (hL s) (hA s hs))


theorem exists_probabilityLimit : TailLimitsSpec.exists_probabilityLimitStatement := by
  intro Ω _ μ T hT hc
  classical
  let r : ℕ → ℝ := fun k => (1 / 2) ^ k
  let b : ℕ → ℝ≥0∞ := fun k => (2 : ℝ≥0∞)⁻¹ ^ k
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hb (k : ℕ) : 0 < b k := ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _
  choose cut hcut using fun k => hc (r k) (hr k) (b k) (hb k)
  let a : ℕ → ℕ := fun k => k + (Finset.range (k + 1)).sup cut
  have hca {k l : ℕ} (h : k ≤ l) : cut k ≤ a l :=
    (Finset.le_sup (f := cut) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans (Nat.le_add_left ..)
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k _) tendsto_id
  let bad : ℕ → Set Ω := fun k => {x | r k < dist (T (a k) x) (T (a (k+1)) x)}
  have hbad k : (μ : Measure Ω) (bad k) ≤ b k := hcut k _ (hca le_rfl) _ (hca (Nat.le_succ _))
  have hbc : ∀ᵐ x ∂(μ : Measure Ω), ∀ᶠ k in atTop, x ∉ bad k := by
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
    simp [b, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
  let L : Ω → ℂ := fun x => limUnder atTop (fun k => T (a k) x)
  have hL : Measurable L :=
    (StronglyMeasurable.limUnder (l := atTop) (fun k => (hT (a k)).stronglyMeasurable)).measurable
  have hsub_ae : ∀ᵐ x ∂(μ : Measure Ω), Tendsto (fun k => T (a k) x) atTop (𝓝 (L x)) := by
    filter_upwards [hbc] with x hx
    apply tendsto_nhds_limUnder
    obtain ⟨n, hn⟩ := eventually_atTop.mp hx
    have hs : Summable (fun k => dist (T (a k) x) (T (a (k + 1)) x)) := by
      rw [← summable_nat_add_iff n]
      have hr_sum : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      exact (hr_sum.comp_injective (add_left_injective n)).of_nonneg_of_le
        (fun _ => dist_nonneg) (fun k => le_of_not_gt (hn (k + n) (Nat.le_add_left ..)))
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hs)
  have hsub : TendstoInMeasure (μ : Measure Ω) (fun k x => T (a k) x) atTop L :=
    tendstoInMeasure_of_tendsto_ae (fun k => (hT (a k)).aestronglyMeasurable) hsub_ae
  refine ⟨L, hL, tendstoInMeasure_iff_dist.mpr (fun ε hε => ?_)⟩
  refine ENNReal.tendsto_atTop_zero.mpr fun η hη => ?_
  obtain ⟨D, hD⟩ := hc (ε / 3) (by positivity) (η / 2) (ENNReal.half_pos hη.ne')
  obtain ⟨k, hk, hsmall⟩ := ((ha.eventually_ge_atTop D).and
    ((ENNReal.nhds_zero_basis_Iic.tendsto_right_iff.mp
      (tendstoInMeasure_iff_dist.mp hsub (ε / 3) (by positivity))) (η / 2) (ENNReal.half_pos hη.ne'))).exists
  refine ⟨D, fun K hK => ?_⟩
  let A := {x | ε / 3 < dist (T K x) (T (a k) x)}
  let C := {x | ε / 3 ≤ dist (T (a k) x) (L x)}
  have hs : {x | ε ≤ dist (T K x) (L x)} ⊆ A ∪ C := by
    intro x hx
    by_contra hh
    have hh' : ¬ ε / 3 < dist (T K x) (T (a k) x) ∧
        ¬ ε / 3 ≤ dist (T (a k) x) (L x) := not_or.mp hh
    have ht := dist_triangle (T K x) (T (a k) x) (L x)
    exact (not_lt_of_ge (show ε ≤ dist (T K x) (L x) from hx))
      (by linarith [le_of_not_gt hh'.1, lt_of_not_ge hh'.2])
  calc
    _ ≤ (μ : Measure Ω) (A ∪ C) := measure_mono hs
    _ ≤ (μ : Measure Ω) A + (μ : Measure Ω) C := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add (hD K hK _ hk) hsmall
    _ = η := ENNReal.add_halves _


theorem tendsto_of_finiteProjections : TailLimitsSpec.tendsto_of_finiteProjectionsStatement := by
  intro M I E _ _ _ _ _ _ _ _ _ _ _ ρ μ h
  classical
  let p (K : Finset I) (x : M × (I → E)) : M × (K → E) := (x.1, fun i => x.2 i)
  have hp (K : Finset I) : Continuous (p K) :=
    continuous_fst.prodMk (continuous_pi fun i => (continuous_apply i.val).comp continuous_snd)
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  let C (K : Finset I) := interior {y | ∀ x, p K x = y → x ∈ G}
  let U (K : Finset I) := p K ⁻¹' C K
  have hU (K : Finset I) : U K ⊆ G := fun x hx =>
    (show ∀ z, p K z = p K x → z ∈ G from interior_subset hx) x rfl
  have hmono : Monotone U := by
    intro K H hKH
    let q (y : M × (H → E)) : M × (K → E) :=
      (y.1, fun i => y.2 ⟨i.val, hKH i.property⟩)
    have hq : Continuous q :=
      continuous_fst.prodMk (continuous_pi fun i => (continuous_apply _).comp continuous_snd)
    have hs : q ⁻¹' C K ⊆ {y | ∀ x, p H x = y → x ∈ G} := by
      intro y hy x hx
      have he : p K x = q y := congrArg q hx
      apply hU K
      change p K x ∈ C K
      rw [he]
      exact hy
    intro x hx
    exact interior_maximal hs (isOpen_interior.preimage hq) hx
  have hunion : (⋃ K, U K) = G := by
    refine Subset.antisymm (iUnion_subset hU) ?_
    rintro ⟨m, x⟩ hx
    obtain ⟨A, B, hAo, hm, hBo, hBx, hAB⟩ := mem_nhds_prod_iff'.mp (hG.mem_nhds hx)
    have hBx' := hBo.mem_nhds hBx
    rw [nhds_pi] at hBx'
    obtain ⟨K, s, hs, hsB⟩ := Filter.mem_pi'.mp hBx'
    let V : Set (M × (K → E)) := A ×ˢ Set.pi univ (fun i : K => interior (s i))
    have hVo : IsOpen V := hAo.prod (isOpen_set_pi finite_univ (fun i _ => isOpen_interior))
    have hVs : V ⊆ {y | ∀ z, p K z = y → z ∈ G} := by
      intro y hy z hz
      have hpre : p K z ∈ V := hz ▸ hy
      refine hAB ⟨hpre.1, hsB ?_⟩
      intro j hj
      exact interior_subset (hpre.2 ⟨j, hj⟩ (mem_univ _))
    refine mem_iUnion.mpr ⟨K, interior_maximal hVs hVo ⟨hm, ?_⟩⟩
    intro i _
    exact mem_interior_iff_mem_nhds.mpr (hs i)
  nth_rw 1 [← hunion]
  rw [(hmono.directed_le).measure_iUnion]
  refine iSup_le fun K => ?_
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h K)
    (G := C K) isOpen_interior
  have hpm : Measurable (p K) := measurable_fst.prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_snd)
  rw [ProbabilityMeasure.map_apply' _ hpm.aemeasurable
    isOpen_interior.measurableSet] at hlim
  refine hlim.trans (liminf_le_liminf (Eventually.of_forall fun j => ?_))
  rw [ProbabilityMeasure.map_apply' _ hpm.aemeasurable
    isOpen_interior.measurableSet]
  exact measure_mono (hU K)

private theorem measurable_continuous_pushforward {X Z : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {ρ : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto ρ atTop (𝓝 μ)) {g : X → Z} (hg : Continuous g) (hgm : Measurable g) :
    Tendsto (fun j => (ρ j).map g) atTop (𝓝 (μ.map g)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto] at h ⊢
  intro f
  convert! h (f.compContinuous ⟨g, hg⟩) <;>
    (simp only [ProbabilityMeasure.toMeasure_map, BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk]
     exact lintegral_map (ENNReal.continuous_coe.comp f.continuous).measurable hgm)

theorem tendsto_of_finiteLiftProjections :
    TailLimitsSpec.tendsto_of_finiteLiftProjectionsStatement := by
  intro M S A _ _ _ _ _ _ _ ρ μ h
  dsimp only
  apply measurable_continuous_pushforward (tendsto_of_finiteProjections ρ μ h)
  · exact continuous_fst.prodMk (continuous_pi fun s => continuous_pi fun a =>
      (continuous_apply (s, a)).comp continuous_snd)
  · exact measurable_fst.prodMk (Measurable.of_eval fun s => Measurable.of_eval fun a =>
      (measurable_pi_apply (s, a)).comp measurable_snd)

private theorem map_closed_le_of_close {X Z : Type*} [MeasurableSpace X]
    [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    (ν : ProbabilityMeasure X) {Y T : X → Z} (hY : Measurable Y) (hT : Measurable T)
    {F : Set Z} (hF : IsClosed F) (r : ℝ) :
    (ν.map Y : Measure Z) F ≤ (ν.map T : Measure Z) (Metric.cthickening r F) +
      (ν : Measure X) {x | r < dist (Y x) (T x)} := by
  rw [ProbabilityMeasure.map_apply' _ hY.aemeasurable hF.measurableSet,
    ProbabilityMeasure.map_apply' _ hT.aemeasurable Metric.isClosed_cthickening.measurableSet]
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  by_cases h : r < dist (Y x) (T x)
  · exact Or.inr h
  · exact Or.inl (Metric.mem_cthickening_of_dist_le _ _ _ _ hx
      (by simpa only [dist_comm] using le_of_not_gt h))

private theorem tendsto_of_truncations {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {X Z : Type*} [MeasurableSpace X] [PseudoMetricSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z]
    (ρ : ∀ j, ProbabilityMeasure (Ω j)) (μ : ProbabilityMeasure X)
    (Y : ∀ j, Ω j → Z) (T : ℕ → ∀ j, Ω j → Z) (L : X → Z) (A : ℕ → X → Z)
    (hY : ∀ j, Measurable (Y j)) (hT : ∀ D j, Measurable (T D j))
    (hL : Measurable L) (hA : ∀ D, Measurable (A D))
    (htr : ∀ D, Tendsto (fun j => (ρ j).map (T D j)) atTop (𝓝 (μ.map (A D))))
    (herror : VanishingErrors ρ Y T)
    (happrox : TendstoInMeasure (μ : Measure X) A atTop L) :
    Tendsto (fun j => (ρ j).map (Y j)) atTop (𝓝 (μ.map L)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  have hroom (r : ℝ) (hr : 0 < r) :
      limsup (fun j => ((ρ j).map (Y j) : Measure Z) F) atTop ≤
        (μ.map L : Measure Z) (Metric.cthickening (r + r) F) := by
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    let δ : ℝ≥0∞ := (η : ℝ≥0∞) / 2
    have hδ : 0 < δ := ENNReal.half_pos (by exact_mod_cast hη.ne')
    have hgood : ∀ᶠ D in atTop, (μ : Measure X) {x | r < dist (A D x) (L x)} ≤ δ := by
      have hh := (ENNReal.nhds_zero_basis_Iic.tendsto_right_iff.mp
        (tendstoInMeasure_iff_dist.mp happrox r hr)) δ hδ
      filter_upwards [hh] with D hD
      exact (measure_mono (show {x | r < dist (A D x) (L x)} ⊆
        {x | r ≤ dist (A D x) (L x)} from fun _ hx => Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx)))).trans hD
    obtain ⟨D, hD, hDa⟩ := ((herror r hr δ hδ).and hgood).exists
    let F' := Metric.cthickening r F
    have hF' : IsClosed F' := Metric.isClosed_cthickening
    have hupper := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (htr D) hF'
    have h₁ : limsup (fun j => ((ρ j).map (Y j) : Measure Z) F) atTop ≤
        limsup (fun j => ((ρ j).map (T D j) : Measure Z) F' + δ) atTop :=
      limsup_le_limsup (hD.mono fun j hj =>
        (map_closed_le_of_close (ρ j) (hY j) (hT D j) hF r).trans (add_le_add_right hj _))
    rw [limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)] at h₁
    have h₂ := map_closed_le_of_close μ (hA D) hL hF' r
    have h₃ : (μ.map L : Measure Z) (Metric.cthickening r F') ≤
        (μ.map L : Measure Z) (Metric.cthickening (r + r) F) :=
      measure_mono (Metric.cthickening_cthickening_subset hr.le hr.le F)
    calc
      _ ≤ (μ.map (A D) : Measure Z) F' + δ := h₁.trans (add_le_add_left hupper _)
      _ ≤ ((μ.map L : Measure Z) (Metric.cthickening (r + r) F) + δ) + δ :=
        add_le_add_left (h₂.trans (add_le_add h₃ hDa)) _
      _ = _ := by rw [add_assoc, ENNReal.add_halves]
  have ht := tendsto_measure_cthickening_of_isClosed
    (μ := (μ.map L : Measure Z)) ⟨1, by norm_num, measure_ne_top _ _⟩ hF
  have ht' : Tendsto (fun r : ℝ => (μ.map L : Measure Z) (Metric.cthickening (r + r) F))
      (𝓝[>] 0) (𝓝 ((μ.map L : Measure Z) F)) :=
    ht.comp (by
      have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using h0.add h0)
  exact ge_of_tendsto ht' (by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    exact hroom r hr)


private theorem measure_pi_bad_le {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (f g : Ω → J → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    μ {x | r < dist (f x) (g x)} ≤ ∑ i, μ {x | r < dist (f x i) (g x i)} := by
  classical
  refine (measure_mono (t := ⋃ i : J, {x | r < dist (f x i) (g x i)}) ?_).trans
    (measure_iUnion_fintype_le μ _)
  intro x hx
  have h := not_le.mpr (show r < dist (f x) (g x) from hx)
  rw [dist_pi_le_iff hr, not_forall] at h
  exact mem_iUnion.mpr (h.imp fun _ hi => lt_of_not_ge hi)

private theorem finiteErrors {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {J : Type*} [Fintype J] (ρ : ∀ j, ProbabilityMeasure (Ω j))
    (Y : ∀ j, Ω j → J → ℂ) (T : ℕ → ∀ j, Ω j → J → ℂ)
    (h : ∀ i, VanishingErrors ρ (fun j x => Y j x i) (fun D j x => T D j x i)) :
    VanishingErrors ρ Y T := by
  classical
  intro ε hε η hη
  let c : ℝ≥0∞ := Fintype.card J + 1
  let δ := η / c
  have hδ : 0 < δ := ENNReal.div_pos hη.ne' (by simp [c])
  have hb := eventually_all.mpr (fun i => h i ε hε δ hδ)
  filter_upwards [hb] with D hD
  filter_upwards [eventually_all.mpr hD] with j hj
  refine (measure_pi_bad_le (ρ j : Measure (Ω j)) _ _ hε.le).trans ?_
  calc
    _ ≤ ∑ _ : J, δ := Finset.sum_le_sum fun i _ => hj i
    _ ≤ c * δ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_left (show (Fintype.card J : ℝ≥0∞) ≤ c by simp [c]) _
    _ ≤ η := ENNReal.mul_div_le

private theorem finiteProbabilityLimit {X J : Type*} [MeasurableSpace X] [Fintype J]
    (μ : Measure X) (T : ℕ → X → J → ℂ) (L : X → J → ℂ)
    (h : ∀ i, TendstoInMeasure μ (fun D x => T D x i) atTop (fun x => L x i)) :
    TendstoInMeasure μ T atTop L := by
  classical
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  refine ENNReal.nhds_zero_basis_Iic.tendsto_right_iff.mpr fun η hη => ?_
  let c : ℝ≥0∞ := Fintype.card J + 1
  let δ := η / c
  have hδ : 0 < δ := ENNReal.div_pos hη.ne' (by simp [c])
  have hs (i : J) : ∀ᶠ D in atTop, μ {x | ε / 2 < dist (T D x i) (L x i)} ≤ δ := by
    have hlim := tendstoInMeasure_iff_dist.mp (h i)
      (ε / 2) (by positivity)
    filter_upwards [ENNReal.nhds_zero_basis_Iic.tendsto_right_iff.mp hlim δ hδ] with D hD
    exact (measure_mono (show {x | ε / 2 < dist (T D x i) (L x i)} ⊆
        {x | ε / 2 ≤ dist (T D x i) (L x i)} from fun _ hx => Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hx)))).trans hD
  filter_upwards [eventually_all.mpr hs] with D hD
  have he : {x | ε ≤ dist (T D x) (L x)} ⊆ {x | ε / 2 < dist (T D x) (L x)} :=
    fun _ hx => (show ε / 2 < ε by linarith).trans_le hx
  calc
    _ ≤ μ {x | ε / 2 < dist (T D x) (L x)} := measure_mono he
    _ ≤ ∑ i, μ {x | ε / 2 < dist (T D x i) (L x i)} :=
      measure_pi_bad_le μ _ _ (by positivity)
    _ ≤ ∑ _ : J, δ := Finset.sum_le_sum fun i _ => hD i
    _ ≤ c * δ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_left (show (Fintype.card J : ℝ≥0∞) ≤ c by simp [c]) _
    _ ≤ η := ENNReal.mul_div_le

theorem extendLiftLimits : TailLimitsSpec.extendLiftLimitsStatement := by
  intro Ω _ M S V I _ _ _ _ _ _ _ _ _ _ _ _ ρ μ B site T Y hB hT hY hBlim hsub herr
  classical
  let X := M × (S → V)
  have hlocal (i : I) : ∃ L : V → ℂ, Measurable L ∧
      TendstoInMeasure (μ : Measure X) (fun D x => T i D (x.2 (site i))) atTop
        (fun x => L (x.2 (site i))) := by
    let q : X → V := fun x => x.2 (site i)
    have hq : Continuous q := (continuous_apply _).comp continuous_snd
    have hqm : Measurable q := (measurable_pi_apply _).comp measurable_snd
    have hlim : Tendsto (fun j => (ρ j).map (q ∘ B j)) atTop (𝓝 (μ.map q)) := by
      simpa only [probabilityMap_map _ (hB _) hqm] using
        measurable_continuous_pushforward hBlim hq hqm
    have hc := cauchy_of_subtails ρ (μ.map q) (fun j => q ∘ B j) (T i)
      (fun j => hqm.comp (hB j)) (hT i) hlim (hsub i)
    obtain ⟨L, hL, htim⟩ := exists_probabilityLimit (μ.map q) (T i)
      (fun D => (hT i D).measurable) hc
    refine ⟨L, hL, fun ε hε => ?_⟩
    have eq D : (μ.map q : Measure V) {x | ε ≤ edist (T i D x) (L x)} =
        (μ : Measure X) {x | ε ≤ edist (T i D (q x)) (L (q x))} :=
      ProbabilityMeasure.map_apply' _ hqm.aemeasurable
        (measurableSet_le measurable_const ((hT i D).measurable.edist hL))
    simpa only [eq] using htim ε hε
  choose L hL hLlim using hlocal
  refine ⟨L, hL, hLlim, ?_⟩
  apply tendsto_of_finiteProjections
  intro K
  dsimp only
  let Q (x : X) : X × (K → ℂ) := (x, fun i => L i (x.2 (site i)))
  let R j (x : Ω j) : X × (K → ℂ) := (B j x, fun i => Y i j x)
  let A D (x : X) : X × (K → ℂ) := (x, fun i => T i D (x.2 (site i)))
  have hQ : Measurable Q := measurable_id.prodMk (Measurable.of_eval fun i =>
    (hL i).comp ((measurable_pi_apply _).comp measurable_snd))
  have hR j : Measurable (R j) := (hB j).prodMk (Measurable.of_eval fun i => hY i j)
  have hA D : Continuous (A D) := continuous_id.prodMk (continuous_pi fun i =>
    (hT i D).comp ((continuous_apply _).comp continuous_snd))
  have hAm D : Measurable (A D) := measurable_id.prodMk (Measurable.of_eval fun i =>
    (hT i D).measurable.comp ((measurable_pi_apply _).comp measurable_snd))
  let pp (x : X × (I → ℂ)) : X × (K → ℂ) := (x.1, fun i => x.2 i)
  have hpp : Measurable pp := measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply i.val).comp measurable_snd)
  rw [show (fun j => ((ρ j).map (fun x => (B j x, fun i => Y i j x))).map pp) =
        (fun j => (ρ j).map (R j)) from funext fun j =>
      probabilityMap_map _ ((hB j).prodMk (Measurable.of_eval fun i => hY i j)) hpp,
    show (μ.map (fun x : X => (x, fun i => L i (x.2 (site i))))).map pp = μ.map Q from
      probabilityMap_map _ (measurable_id.prodMk (Measurable.of_eval fun i =>
        (hL i).comp ((measurable_pi_apply _).comp measurable_snd))) hpp]
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have hv : TendstoInMeasure (μ : Measure X) (fun D x (i : K) => T i D (x.2 (site i)))
      atTop (fun x (i : K) => L i (x.2 (site i))) := finiteProbabilityLimit _ _ _ fun i => hLlim i
  have hAQ : TendstoInMeasure (μ : Measure X) A atTop Q := by
    apply tendstoInMeasure_iff_dist.mpr
    intro ε hε
    simpa only [A, Q, dist_prod_same_left] using tendstoInMeasure_iff_dist.mp hv ε hε
  have he := finiteErrors ρ (fun j x (i : K) => Y i j x)
    (fun D j x (i : K) => T i D ((B j x).2 (site i))) (fun i => herr i)
  have he' : VanishingErrors ρ R (fun D j => A D ∘ B j) := by
    simpa only [VanishingErrors, TailLimitsSpec.VanishingErrors, R, A,
      Function.comp_apply, dist_prod_same_left] using he
  apply tendsto_of_truncations ρ μ R (fun D j => A D ∘ B j) Q A hR
    (fun D j => (hAm D).comp (hB j)) hQ hAm _ he' hAQ
  intro D
  simpa only [probabilityMap_map _ (hB _) (hAm D)] using
    measurable_continuous_pushforward hBlim (hA D) (hAm D)


/-- Apply the extension to weighted divisor lifts at any positive sampling
arguments. The label can select a different input or further lift at each reading. -/
theorem extendDirichletConvolutions
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {M S A I : Type*}
    [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [SecondCountableTopology M] [PseudoMetrizableSpace M]
    [Countable S] [Countable A] [Countable I]
    (ρ : ∀ j, ProbabilityMeasure (Ω j)) (μ : ProbabilityMeasure (M × (S → A → ℂ)))
    (B : ∀ j, Ω j → M × (S → A → ℂ)) (site : I → S) (label : I → ℕ+ → A)
    (J : I → ℕ → ℂ) (f : I → ℕ → ℕ → ℂ) (m : I → ℕ+)
    (arg : I → ∀ j, Ω j → ℕ) (hB : ∀ j, Measurable (B j))
    (harg : ∀ i j, Measurable (arg i j)) (hpos : ∀ i j x, 0 < arg i j x)
    (hreading : ∀ i j x d, (B j x).2 (site i) (label i d) =
      ShiftLawSpec.divisibilityLift (m i * d) (f i j) (arg i j x))
    (hweak : Tendsto (fun j => (ρ j).map (B j)) atTop (𝓝 μ)) :
    let T := fun i D j x => ShiftLawSpec.divisibilityLift (m i)
      (TailCriteriaSpec.truncatedConvolution (J i) (f i j) D) (arg i j x)
    let Y := fun i j x => ShiftLawSpec.divisibilityLift (m i)
      (CoreSpec.dirichletConvolution (J i) (f i j)) (arg i j x)
    (∀ i, VanishingSubtails ρ (T i)) →
    (∀ i, VanishingErrors ρ (Y i) (T i)) →
    ∃ L : I → (A → ℂ) → ℂ, (∀ i, Measurable (L i)) ∧
      (∀ i, TendstoInMeasure (μ : Measure (M × (S → A → ℂ)))
        (fun D x => liftSum (J i) D (fun d => x.2 (site i) (label i d))) atTop
        (fun x => L i (x.2 (site i)))) ∧
      Tendsto (fun j => (ρ j).map (fun x => (B j x, fun i => Y i j x))) atTop
        (𝓝 (μ.map (fun x => (x, fun i => L i (x.2 (site i)))))) := by
  intro T Y hsub herr
  let sum (i : I) (D : ℕ) (v : A → ℂ) := liftSum (J i) D (fun d => v (label i d))
  have hsum (i : I) (D : ℕ) : Continuous (sum i D) :=
    (continuous_liftSum (J i) D).comp (continuous_pi fun d => continuous_apply (label i d))
  have heq (i : I) : (fun D j x => sum i D ((B j x).2 (site i))) = T i := by
    funext D j x
    simp only [sum, hreading]
    exact liftSum_divisibility (J i) (f i j) (m i) D _ (hpos i j x)
  exact extendLiftLimits ρ μ B site sum Y hB hsum
    (fun i j => (Measurable.of_discrete : Measurable (ShiftLawSpec.divisibilityLift (m i)
      (CoreSpec.dirichletConvolution (J i) (f i j)))).comp (harg i j))
    hweak (fun i => (heq i).symm ▸ hsub i) (fun i => (heq i).symm ▸ herr i)

end
end ArithmeticShiftLaws.TailLimits
