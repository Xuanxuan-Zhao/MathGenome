import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTRationalLaws
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCellMatching
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace A056.OT
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
  [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p} {D : Set X}

private lemma rationalApprox {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (B δ : ℝ) (hd : 0 < δ) :
    ∃ q : ι → ℚ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      (1 - ∑ i, min (w i) (q i : ℝ)) * B < δ := by
  choose a _ _ ha using fun i => Real.exists_seq_rat_strictMono_tendsto (w i)
  let b := fun (n : ℕ) i => |a i n|
  let t := fun n => ∑ i, b n i
  have hb (i : ι) : Tendsto (fun n => (b n i : ℝ)) atTop (𝓝 (w i)) := by
    simpa [Function.comp_def, b, abs_of_nonneg (hw i)] using (ha i).abs
  have ht : Tendsto (fun n => (t n : ℝ)) atTop (𝓝 1) := by
    simpa [t, hs] using tendsto_finsetSum Finset.univ (fun i _ => hb i)
  let q := fun n i => b n i / t n
  have hq (i : ι) : Tendsto (fun n => min (w i) (q n i : ℝ)) atTop (𝓝 (w i)) := by
    simpa [q] using (tendsto_const_nhds (x := w i)).min ((hb i).div ht one_ne_zero)
  have hc : Tendsto (fun n => (1 - ∑ i, min (w i) (q n i : ℝ)) * B) atTop (𝓝 0) := by
    simpa [hs] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_finsetSum Finset.univ (fun i _ => hq i))).mul_const B
  obtain ⟨n, hn, hn'⟩ := ((ht.eventually (lt_mem_nhds zero_lt_one)).and
    (hc.eventually (gt_mem_nhds hd))).exists
  have hn0 : 0 < t n := by exact_mod_cast hn
  exact ⟨q n, fun i => div_nonneg (abs_nonneg _) hn0.le,
    by simp only [q, ← Finset.sum_div]; exact div_self hn0.ne', hn'⟩

omit [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X] in
private lemma finiteMoment (μ : ProbabilityMeasure X) (s : Set X) (hs : s.Finite)
    (h : ∀ᵐ x ∂μ.toMeasure, x ∈ s) (o : X) (hp : 1 ≤ p) : HasFiniteMoment p μ := by
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨B,hB⟩ := (hs.image (fun x => dist o x ^ p)).bddAbove
  refine ⟨o, (integrable_const B).mono'
    ((continuous_const.dist continuous_id).rpow_const (fun _ => Or.inr hp0.le)).aestronglyMeasurable ?_⟩
  filter_upwards [h] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg _)]
  exact hB (mem_image_of_mem _ hx)

omit [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X] [BorelSpace X] in
private lemma wpSmall {μ ν : Pp X p hp} {π : ProbabilityMeasure (X × X)}
    (h : π ∈ couplings μ.law ν.law) {ε : ℝ} (he : 0 < ε)
    (hc : (∫ z, dist z.1 z.2 ^ p ∂π.toMeasure) < ε ^ p) : Wp μ ν < ε := by
  have hp0 := zero_lt_one.trans_le hp
  apply lt_of_le_of_lt (wp_le_coupling h)
  have hn : 0 ≤ ∫ z, dist z.1 z.2 ^ p ∂π.toMeasure :=
    integral_nonneg fun _ => Real.rpow_nonneg dist_nonneg _
  rw [one_div, ← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hn _) he.le hp0,
    Real.rpow_inv_rpow hn hp0.ne']
  exact hc


omit [Nonempty X] in
private lemma quantizers (o : D) (d : ℕ → D) (n : ℕ) :
    ∃ (T : X → X) (s : Finset D), Measurable T ∧
      (∀ x, T x ∈ range (fun i : ↥s => i.val.val)) ∧
      (∀ x, dist x (T x) ≤ dist x o.val) ∧
      ∀ k < n, ∀ x, dist x (T x) ≤ dist x (d k).val := by
  classical
  induction n with
  | zero =>
    exact ⟨fun _ => o.val, {o}, measurable_const, fun _ => ⟨⟨o, by simp⟩,rfl⟩,
      fun _ => le_rfl, fun k hk => by omega⟩
  | succ n ih =>
    obtain ⟨T,s,hT,hs,hb,hk⟩ := ih
    let U := fun x => if dist x (d n).val < dist x (T x) then (d n).val else T x
    have hu (x) : dist x (U x) ≤ dist x (T x) := by
      unfold U
      split <;> order
    refine ⟨U, insert (d n) s, Measurable.ite (measurableSet_lt
      (measurable_id.dist measurable_const) (measurable_id.dist hT)) measurable_const hT,
      ?_, fun x => (hu x).trans (hb x), ?_⟩
    · intro x
      unfold U
      split
      · exact ⟨⟨d n, by simp⟩,rfl⟩
      · obtain ⟨i,hi⟩ := hs x
        exact ⟨⟨i.val, Finset.mem_insert_of_mem i.property⟩,hi⟩
    · intro k h x
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h'|rfl
      · exact (hu x).trans (hk k h' x)
      · unfold U
        split <;> order

omit [Nonempty X] in
private lemma finiteApprox (o : D) (hd : Dense D) (hc : D.Countable)
    (μ : Pp X p hp) {ε : ℝ} (he : 0 < ε) :
    ∃ (ν : Pp X p hp) (s : Finset D), Wp μ ν < ε ∧
      ∀ᵐ x ∂ν.law.toMeasure, x ∈ range (fun i : ↥s => i.val.val) := by
  obtain ⟨f,hf⟩ := hc.exists_eq_range ⟨_,o.property⟩
  let d : ℕ → D := fun n => ⟨f n, hf.symm ▸ mem_range_self n⟩
  choose T s hT hs hb hk using quantizers o d
  have hp0 := zero_lt_one.trans_le hp
  let F := fun n x => dist x (T n x) ^ p
  have hlim : Tendsto (fun n => ∫ x, F n x ∂μ.law.toMeasure) atTop (𝓝 0) := by
    have hi := (momentAtIff hp μ.law o.val).mp μ.2
    suffices Tendsto (fun n => ∫ x, F n x ∂μ.law.toMeasure) atTop
        (𝓝 (∫ _ : X, (0 : ℝ) ∂μ.law.toMeasure)) by simpa using this
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      ((measurable_id.dist (hT n)).pow_const p).aestronglyMeasurable) hi ?_ ?_
    · intro n
      filter_upwards with x
      dsimp [F]
      rw [abs_of_nonneg (Real.rpow_nonneg dist_nonneg _), dist_comm o.val x]
      exact Real.rpow_le_rpow dist_nonneg (hb n x) hp0.le
    · filter_upwards with x
      have ht : Tendsto (fun n => dist x (T n x)) atTop (𝓝 0) := by
        refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le dist_nonneg,
          fun b h => ?_⟩
        obtain ⟨y,hy,hy'⟩ := hd.exists_dist_lt x h
        rw [hf] at hy
        obtain ⟨k,rfl⟩ := hy
        filter_upwards [eventually_gt_atTop k] with n hn
        exact (hk n k hn x).trans_lt hy'
      simpa [F, Real.zero_rpow hp0.ne'] using ht.rpow_const (p := p) (Or.inr hp0.le)
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds (Real.rpow_pos_of_pos he p))).exists
  let ν := μ.law.map (T n)
  have ha : ∀ᵐ x ∂ν.toMeasure, x ∈ range (fun i : ↥(s n) => i.val.val) := by
    unfold ν
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (hT n).aemeasurable (finite_range _).measurableSet).2
      (Eventually.of_forall (hs n))
  let η : Pp X p hp := ⟨ν,finiteMoment ν _ (finite_range _) ha o.val hp⟩
  refine ⟨η,s n,?_,ha⟩
  have hm : IsTransportMap μ.law η.law (T n) := ⟨hT n,rfl⟩
  apply wpSmall (graphLaw_mem_couplings hm) he
  unfold graphLaw
  erw [ProbabilityMeasure.toMeasure_map, MeasureTheory.integral_map
    (measurable_id.prodMk (hT n)).aemeasurable
    ((measurable_fst.dist measurable_snd).pow_const p).aestronglyMeasurable]
  exact hn

variable {ι : Type*} [Fintype ι]

omit [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [Fintype ι] in
private lemma atomDisjoint {e : ι → X} (he : Function.Injective e) :
    Pairwise (fun i j => Disjoint ({e i} : Set X) {e j}) :=
  fun _ _ h => disjoint_singleton.mpr (he.ne h)

omit [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X] in
private lemma sumAtoms (μ : ProbabilityMeasure X) {e : ι → X} (he : Function.Injective e)
    (h : ∀ᵐ x ∂μ.toMeasure, x ∈ range e) :
    ∑ i, μ.toMeasure {e i} = 1 := by
  have heq : (⋃ i, ({e i} : Set X)) = range e := by ext; simp [mem_range, eq_comm]
  have hm := (prob_compl_eq_zero_iff (μ := μ.toMeasure)
    (finite_range e).measurableSet).mp (ae_iff.mp h)
  rw [← heq, measure_iUnion (atomDisjoint he) (fun _ => measurableSet_singleton _),
    tsum_fintype] at hm
  exact hm

omit [CompleteSpace X] [Nonempty X] in
private lemma matchedSmall (μ ν : Pp X p hp) {e : ι → X} (he : Function.Injective e)
    (hu : ∀ᵐ x ∂μ.law.toMeasure, x ∈ range e)
    (hv : ∀ᵐ x ∂ν.law.toMeasure, x ∈ range e)
    (B : ℝ) (hB : ∀ i j, dist (e i) (e j) ^ p ≤ B)
    {ε : ℝ} (hε : 0 < ε)
    (hc : (1 - ∑ i, min (μ.law.toMeasure.real {e i})
      (ν.law.toMeasure.real {e i})) * B < ε ^ p) : Wp μ ν < ε := by
  obtain ⟨π,C,R,hπ,hde,hC,hR,hf,hs,-⟩ := cellMatching μ.law ν.law
    (fun i => {e i}) (fun _ => measurableSet_singleton _) (atomDisjoint he)
  apply wpSmall hπ hε
  let g := fun z : X × X => dist z.1 z.2 ^ p
  have hi : Integrable g π.toMeasure := couplingMoment hp μ.2 ν.2 hπ
  rw [hde, integrable_add_measure] at hi
  have hz (i : ι) : ∫ z, g z ∂C i = 0 := by
    have ha : ∀ᵐ z ∂C i, z ∈ ({e i} : Set X) ×ˢ ({e i} : Set X) :=
      ae_iff.mpr (hC i).2.2.1
    apply integral_eq_zero_of_ae
    filter_upwards [ha] with z h
    have h1 : z.1 = e i := h.1
    have h2 : z.2 = e i := h.2
    simp [g,h1,h2,Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  have hm : (∑ i, min (μ.law.toMeasure {e i}) (ν.law.toMeasure {e i})) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => min_le_left _ _).trans_eq (sumAtoms μ.law he hu)
  have hr : R.real univ = 1 - ∑ i, min (μ.law.toMeasure.real {e i})
      (ν.law.toMeasure.real {e i}) := by
    rw [Measure.real,hR, ENNReal.toReal_sub_of_le hm ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_sum (fun i _ =>
        ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (measure_lt_top _ _)))]
    exact congrArg (fun t : ℝ => 1 - t) (Finset.sum_congr rfl fun i _ =>
      ENNReal.toReal_min (measure_ne_top _ _) (measure_ne_top _ _))
  have : IsFiniteMeasure R := ⟨by rw [hR]; exact lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top⟩
  change (∫ z, g z ∂π.toMeasure) < _
  rw [hde, integral_add_measure hi.1 hi.2, integral_sum_measure hi.2]
  simp only [hz,tsum_zero,add_zero]
  have ha := ae_of_ae_map (μ := R) measurable_fst.aemeasurable (ae_mono hf hu)
  have hb := ae_of_ae_map (μ := R) measurable_snd.aemeasurable (ae_mono hs hv)
  refine lt_of_le_of_lt (MeasureTheory.integral_mono_ae hi.1 (integrable_const B) ?_) ?_
  · filter_upwards [ha,hb] with z hz₁ hz₂
    obtain ⟨i,hi'⟩ := hz₁
    obtain ⟨j,hj'⟩ := hz₂
    change dist z.1 z.2 ^ p ≤ B
    rw [← hi', ← hj']
    exact hB i j
  · rw [integral_const, smul_eq_mul, hr]
    exact hc

omit [CompleteSpace X] [Nonempty X] in
private lemma rationalOnFinite (o : X) (μ : Pp X p hp) (s : Finset D)
    (hu : ∀ᵐ x ∂μ.law.toMeasure, x ∈ range (fun i : ↥s => i.val.val))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν ∈ rationalLaws p hp D, Wp μ ν < ε := by
  classical
  let e := fun i : ↥s => i.val.val
  have he : Function.Injective e := fun _ _ h => Subtype.ext (Subtype.ext h)
  let w := fun i => μ.law.toMeasure.real {e i}
  have hw : ∑ i, w i = 1 := by
    simpa [w, Measure.real, ENNReal.toReal_sum (fun i _ => measure_ne_top μ.law.toMeasure {e i})]
      using congrArg ENNReal.toReal (sumAtoms μ.law he hu)
  let B := Metric.diam (range e) ^ p
  have hB (i j) : dist (e i) (e j) ^ p ≤ B :=
    Real.rpow_le_rpow dist_nonneg (Metric.dist_le_diam_of_mem (finite_range e).isBounded
      (mem_range_self i) (mem_range_self j)) (zero_le_one.trans hp)
  obtain ⟨q,hq,hq1,hc⟩ := rationalApprox w (fun _ => ENNReal.toReal_nonneg) hw B
    (ε ^ p) (Real.rpow_pos_of_pos hε p)
  have hq' (i) : 0 ≤ (q i : ℝ) := by exact_mod_cast hq i
  let v := ∑ i, ENNReal.ofReal (q i : ℝ) • Measure.dirac (e i)
  have hv : IsProbabilityMeasure v := by
    constructor
    simp only [v, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hq' i),
      ← Rat.cast_sum, hq1, Rat.cast_one, ENNReal.ofReal_one]
  have ha : ∀ᵐ x ∂v, x ∈ range e := by
    rw [ae_iff]
    unfold v
    rw [Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : e i ∉ {x | x ∉ range e} := fun h => h (mem_range_self i)
    rw [Measure.smul_apply, Measure.dirac_apply, indicator_of_notMem hn, smul_zero]
  let ν : Pp X p hp := ⟨⟨v,hv⟩, finiteMoment ⟨v,hv⟩ _ (finite_range e) ha o hp⟩
  refine ⟨ν,⟨s,q,hq,hq1,rfl⟩, matchedSmall μ ν he hu ha B hB hε ?_⟩
  have hvq (i) : ν.law.toMeasure.real {e i} = (q i : ℝ) := by
    change v.real {e i} = _
    unfold v
    rw [Measure.real, Measure.finsetSum_apply, Finset.sum_eq_single i]
    · simp [Measure.smul_apply, ENNReal.toReal_ofReal (hq' i)]
    · intro j _ hji
      simp [Measure.smul_apply, Set.indicator, he.ne hji]
    · simp
  simp_rw [hvq]
  exact hc

theorem rationalLawsDense : Spec.rationalLawsDense := by
  intro X _ _ _ _ _ _ p hp o D hc hd ho
  constructor
  · have : Countable D := hc.to_subtype
    let m := fun μ : Pp X p hp => μ.law.toMeasure
    have hm : Function.Injective m := fun _ _ h =>
      Subtype.ext (ProbabilityMeasure.toMeasure_injective h)
    let t := fun s : Finset D => range (fun q : ↥s → ℚ =>
      ∑ i, ENNReal.ofReal (q i : ℝ) • Measure.dirac (i.val.val : X))
    refine ((countable_iUnion (t := t) (fun s => countable_range _)).preimage hm).mono ?_
    rintro μ ⟨s,q,_,_,h⟩
    exact mem_iUnion.mpr ⟨s,q,h.symm⟩
  · intro μ ε hε
    obtain ⟨η,s,hη,ha⟩ := finiteApprox ⟨o,ho⟩ hd hc μ (half_pos hε)
    obtain ⟨ν,hν,hn⟩ := rationalOnFinite o η s ha (half_pos hε)
    exact ⟨ν,hν,(wp_triangle μ η ν).trans_lt
      ((add_lt_add hη hn).trans_eq (add_halves ε))⟩

end A056.OT
