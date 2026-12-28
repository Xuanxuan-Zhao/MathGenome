import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.IntervalSteps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology ENNReal symmDiff
namespace FourVolumeAnalysis.AN17

theorem periodicIntervalError : Specs.periodicIntervalError := by
  intro b M hb hM hp a c ε hac he
  have h0 : 0 ≤ M := by
    obtain ⟨x,hx⟩ := hM.exists
    exact (abs_nonneg _).trans hx
  have hi (u v : ℝ) : IntervalIntegrable b volume u v := by
    rw [intervalIntegrable_iff]
    let : IsFiniteMeasure (volume.restrict (uIoc u v)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    exact (integrable_const M).mono' hb.restrict
      (ae_restrict_of_ae (hM.mono fun x hx => by simpa using hx))
  have bound (u v : ℝ) : |∫ x in u..v, b x| ≤ M * |v-u| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (hM.mono fun x hx _ => by simpa using hx)
  let m := ∫ y in (0 : ℝ)..1, b y
  have hm : |m| ≤ M := by simpa [m] using bound 0 1
  let u := a / ε
  let v := c / ε
  let n := ⌊v - u⌋
  let w := u + (n : ℝ)
  have hw : |v-w| ≤ 1 := by
    have h : (n : ℝ) ≤ v-u := Int.floor_le _
    have h' : v-u < (n : ℝ)+1 := Int.lt_floor_add_one _
    dsimp [w]
    rw [abs_le]
    constructor <;> linarith
  have whole : (∫ x in u..w, b x) = (n : ℝ) * m := by
    have h := hp.intervalIntegral_add_zsmul_eq n u hi
    rw [hp.intervalIntegral_add_eq u 0] at h
    simpa [w, m, zsmul_eq_mul] using h
  have rem : |(∫ x in w..v, b x) - (v-w)*m| ≤ 4*M := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have h₁ := (bound w v).trans (mul_le_mul_of_nonneg_left hw h0)
    have h₂ := mul_le_mul hw hm (abs_nonneg _) zero_le_one
    linarith
  rw [← intervalIntegral.integral_of_le hac, intervalIntegral.integral_comp_div b he.ne',
    smul_eq_mul]
  change |ε * (∫ x in u..v, b x) - (c-a)*m| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi u w) (hi w v), whole]
  have heq : c-a = ε * (v-u) := by
    dsimp [v,u]
    field_simp
  rw [heq, show ε * (↑n*m + (∫ x in w..v, b x)) - ε*(v-u)*m =
    ε * ((∫ x in w..v, b x) - (v-w)*m) by dsimp [w]; ring,
    abs_mul, abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left rem he.le).trans_eq (by ring)

private theorem closedUnderDisjointUnion {μ : Measure ℝ} [IsFiniteMeasure μ]
    (V : Submodule ℝ (Lp ℝ 1 μ)) (hV : IsClosed (V : Set (Lp ℝ 1 μ)))
    (c : ℝ) (f : ℕ → Set ℝ) (hd : Pairwise fun i j => Disjoint (f i) (f j))
    (hf : ∀ i, MeasurableSet (f i))
    (h : ∀ i, indicatorConstLp 1 (hf i) (measure_ne_top μ _) c ∈ V) :
    indicatorConstLp 1 (.iUnion hf) (measure_ne_top μ _) c ∈ V := by
  let t (n : ℕ) := ⋃ k < n, f k
  let s := ⋃ i, f i
  have hs : MeasurableSet s := .iUnion hf
  have ht (n) : MeasurableSet (t n) :=
    .iUnion fun k => .iUnion fun _ => hf k
  have sub (n) : t n ⊆ s := iUnion_subset fun k => iUnion_subset fun _ => subset_iUnion f k
  have hm (n) : indicatorConstLp 1 (ht n) (measure_ne_top μ _) c ∈ V := by
    induction n with
    | zero =>
      have aux (u : Set ℝ) (hu : MeasurableSet u) (he : u = ∅) :
          indicatorConstLp 1 hu (measure_ne_top μ _) c ∈ V := by
        subst u
        rw [indicatorConstLp_empty]
        exact V.zero_mem
      exact aux _ _ (by simp [t])
    | succ n ih =>
      have dis : Disjoint (t n) (f n) :=
        disjoint_iUnion_left.mpr fun k => disjoint_iUnion_left.mpr fun hk => hd (Nat.ne_of_lt hk)
      have eq : indicatorConstLp 1 (ht (n+1)) (measure_ne_top μ _) c =
          indicatorConstLp 1 ((ht n).union (hf n)) (measure_ne_top μ _) c := by
        apply Lp.ext
        refine indicatorConstLp_coeFn.trans (EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm)
        rw [show t (n+1) = t n ∪ f n from biUnion_lt_succ f n]
      rw [eq, indicatorConstLp_disjoint_union (ht n) (hf n) (measure_ne_top μ _) (measure_ne_top μ _) dis]
      exact V.add_mem ih (h n)
  apply hV.mem_of_tendsto (f := fun n => indicatorConstLp 1 (ht n) (measure_ne_top μ _) c)
    (b := atTop) _ (Eventually.of_forall hm)
  apply tendsto_indicatorConstLp_set ENNReal.one_ne_top
  have anti : Antitone (fun n => s \ t n) := by
    intro i j hij
    exact sdiff_subset_sdiff_right (iUnion_subset fun k => iUnion_subset fun hk =>
      subset_iUnion₂ (s := fun k (_ : k < j) => f k) k (lt_of_lt_of_le hk hij))
  have empty : (⋂ n, s \ t n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hx 0).1
    exact (mem_iInter.mp hx (k+1)).2 (mem_iUnion₂.mpr ⟨k, Nat.lt_succ_self k, hk⟩)
  have lim := tendsto_measure_iInter_atTop
    (fun n => (hs.diff (ht n)).nullMeasurableSet) anti ⟨0, measure_ne_top μ _⟩
  rw [empty, measure_empty] at lim
  have e (n) : t n ∆ s = s \ t n := symmDiff_of_le (sub n)
  change Tendsto (fun n => μ (t n ∆ s)) atTop (𝓝 0)
  simp only [e]
  exact lim

private def steps : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {f | ∃ a c : ℝ, f = (Ioc a c).indicator (fun _ => (1 : ℝ))}

private def stepClasses (μ : Measure ℝ) : Submodule ℝ (Lp ℝ 1 μ) where
  carrier := {f | ∃ s ∈ steps, (f : ℝ → ℝ) =ᵐ[μ] s}
  zero_mem' := ⟨0, steps.zero_mem, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro f g ⟨s,hs,es⟩ ⟨t,ht,et⟩
    exact ⟨s+t, steps.add_mem hs ht, (Lp.coeFn_add f g).trans (es.add et)⟩
  smul_mem' := by
    rintro c f ⟨s,hs,es⟩
    exact ⟨c • s, steps.smul_mem c hs, (Lp.coeFn_smul c f).trans (es.const_smul c)⟩

private theorem stepsApprox {μ : Measure ℝ} [IsFiniteMeasure μ]
    {l r : ℝ} (hb : ∀ᵐ x ∂μ, x ∈ Ioc l r) (g : Lp ℝ 1 μ) :
    g ∈ (stepClasses μ).topologicalClosure := by
  let V := (stepClasses μ).topologicalClosure
  have hV : IsClosed (V : Set (Lp ℝ 1 μ)) := (stepClasses μ).isClosed_topologicalClosure
  refine Lp.induction ENNReal.one_ne_top (fun g : Lp ℝ 1 μ => g ∈ V) ?_
    (fun _ _ _ _ _ => V.add_mem) hV g
  intro c s hs hμ
  rw [Lp.simpleFunc.coe_indicatorConst]
  have interval (a b : ℝ) :
      indicatorConstLp 1 (measurableSet_Ioc (a := a) (b := b)) (measure_ne_top μ _) c ∈ V := by
    apply (stepClasses μ).le_topologicalClosure
    refine ⟨c • (Ioc a b).indicator (fun _ => (1 : ℝ)),
      steps.smul_mem c (Submodule.subset_span ⟨a,b,rfl⟩), indicatorConstLp_coeFn.trans ?_⟩
    exact Eventually.of_forall fun x => by
      by_cases h : x ∈ Ioc a b <;> simp [h]
  have univ : indicatorConstLp 1 MeasurableSet.univ (measure_ne_top μ _) c ∈ V := by
    convert interval l r using 1
    apply Lp.ext
    refine indicatorConstLp_coeFn.trans (EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm)
    filter_upwards [hb] with x hx
    simp [hx]
  refine MeasurableSpace.induction_on_inter
    (C := fun u hu => indicatorConstLp 1 hu (measure_ne_top μ _) c ∈ V)
    (borel_eq_generateFrom_Ioc ℝ) (isPiSystem_Ioc id id) ?_ ?_ ?_
    (closedUnderDisjointUnion V hV c) s hs
  · rw [indicatorConstLp_empty]
    exact V.zero_mem
  · rintro _ ⟨a,b,_,rfl⟩
    exact interval a b
  · intro t ht ih
    convert V.sub_mem univ ih using 1
    apply Lp.ext
    refine indicatorConstLp_coeFn.trans (EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm)
    refine EventuallyEq.trans ?_ (indicatorConstLp_coeFn.sub indicatorConstLp_coeFn).symm
    exact Eventually.of_forall fun x => by
      by_cases h : x ∈ t <;> simp [h]

theorem intervalStepsDense : Specs.intervalStepsDense := by
  rintro I ⟨l,hl⟩ ⟨r,hr⟩ g hg δ hδ
  let μ := volume.restrict I
  have sub : I ⊆ Ioc (l-1) r := fun x hx =>
    ⟨lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (hl hx), hr hx⟩
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono sub).trans_lt measure_Ioc_lt_top).ne
  have hb : ∀ᵐ x ∂μ, x ∈ Ioc (l-1) r :=
    (ae_restrict_mem measurableSet_Ioc).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))
  have h : MemLp g 1 μ := memLp_one_iff_integrable.mpr hg
  have hc : h.toLp g ∈ closure (stepClasses μ : Set (Lp ℝ 1 μ)) := stepsApprox hb _
  obtain ⟨f,hf,hd⟩ := Metric.mem_closure_iff.mp hc δ hδ
  obtain ⟨s,hs,he⟩ : ∃ s ∈ steps, (f : ℝ → ℝ) =ᵐ[μ] s := hf
  refine ⟨s,hs,(L1.integrable_coeFn f).congr he,?_⟩
  rw [dist_eq_norm, L1.norm_eq_integral_norm] at hd
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hd
  filter_upwards [Lp.coeFn_sub (h.toLp g) f, h.coeFn_toLp, he] with x hx hy hz
  simp only [hx, Pi.sub_apply, hy, hz, Real.norm_eq_abs]

end FourVolumeAnalysis.AN17
