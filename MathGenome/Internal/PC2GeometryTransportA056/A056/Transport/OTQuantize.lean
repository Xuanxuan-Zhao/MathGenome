import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTQuantize
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_01
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace A056.OT
namespace Quantizer
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {n m : ℕ}

theorem exists_small [MetricSpace X] [BorelSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] (μ : Measure X) [IsFiniteMeasure μ] {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (q : Quantizer X n), (∫ x, q.move x ∂μ) < ε := by
  classical
  let a : X := Classical.arbitrary X
  let f := SimpleFunc.approxOn (id : X → X) measurable_id Set.univ a (Set.mem_univ a)
  let g := fun k x => min (1 : ℝ) (dist x (f k x))
  have ht : Tendsto (fun k => ∫ x, g k x ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact fun k => (measurable_const.min (measurable_id.dist (f k).measurable)).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      exact ae_of_all _ fun x => by simp [g, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ min (1 : ℝ) (dist x (f k x)) from le_min zero_le_one dist_nonneg)]
    · refine ae_of_all _ fun x => ?_
      have h : Tendsto (fun k => f k x) atTop (𝓝 x) :=
        SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ a) (subset_closure (Set.mem_univ x))
      simpa [g] using (tendsto_const_nhds (x := (1 : ℝ))).min
        ((tendsto_const_nhds (x := x)).dist h)
  rw [integral_zero] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds he)).exists
  let e := Fintype.equivFin (f k).range
  let t : X → (f k).range := fun x => ⟨f k x, (f k).mem_range_self x⟩
  have hm : Measurable t := (f k).measurable.subtype_mk
  refine ⟨_, ⟨fun i => (e.symm i).val, e ∘ t, (measurable_of_finite e).comp hm⟩, ?_⟩
  simpa [move, t, g] using hk

variable (q : Quantizer X n) (r : Quantizer Y m) (μ : Measure X) (ν : Measure Y)

lemma cellMeas (i : Fin n) : MeasurableSet (q.cell ⁻¹' {i}) :=
  q.measurable (measurableSet_singleton _)

lemma project_feasible {a : ProbabilityMeasure X} {b : ProbabilityMeasure Y}
    {π : ProbabilityMeasure (X × Y)} (hp : π ∈ couplings a b) :
    q.feasible r a b (q.project r π) := by
  obtain ⟨h,k⟩ := mem_couplings_iff.mp hp
  refine ⟨fun _ _ => measureReal_nonneg, fun i => ?_, fun j => ?_⟩
  · unfold project mass
    rw [← measureReal_iUnion_fintype (fun j l hj => Set.disjoint_left.mpr
      (fun z hz hz' => hj (hz.2.symm.trans hz'.2))) (fun j => (q.cellMeas i).prod (r.cellMeas j))]
    unfold Measure.real
    rw [← h, Measure.map_apply measurable_fst (q.cellMeas i)]
    congr 2
    ext z
    simp
  · unfold project mass
    rw [← measureReal_iUnion_fintype (fun i l hi => Set.disjoint_left.mpr
      (fun z hz hz' => hi (hz.1.symm.trans hz'.1))) (fun i => (q.cellMeas i).prod (r.cellMeas j))]
    unfold Measure.real
    rw [← k, Measure.map_apply measurable_snd (r.cellMeas j)]
    congr 2
    ext z
    simp

lemma entry_le {w : Fin n → Fin m → ℝ} (hw : q.feasible r μ ν w) (i : Fin n) (j : Fin m) :
    w i j ≤ q.mass μ i ∧ w i j ≤ r.mass ν j := by
  rw [← hw.2.1 i, ← hw.2.2 j]
  exact ⟨Finset.single_le_sum (f := w i) (fun k _ => hw.1 i k) (Finset.mem_univ j),
    Finset.single_le_sum (f := fun k => w k j) (fun k _ => hw.1 k j) (Finset.mem_univ i)⟩

lemma minimum (c : X × Y → ℝ) (hne : {w | q.feasible r μ ν w}.Nonempty) :
    ∃ w, q.feasible r μ ν w ∧ ∀ v, q.feasible r μ ν v → q.value r c w ≤ q.value r c v := by
  have hc : IsClosed {w | q.feasible r μ ν w} := by
    simp only [feasible, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const
      (by fun_prop)).inter ((isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const))
  have hs : IsCompact {w | q.feasible r μ ν w} :=
    (isCompact_Icc (a := 0) (b := fun i (_ : Fin m) => q.mass μ i)).of_isClosed_subset hc
      (fun w hw => ⟨hw.1, fun i j => (entry_le q r μ ν hw i j).1⟩)
  exact hs.exists_isMinOn hne (f := q.value r c) (by unfold value; fun_prop)


variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma fiber_univ (i : Fin n) (hi : 0 < q.mass μ i) :
    q.fiber μ i Set.univ = 1 := by
  have hn : μ (q.cell ⁻¹' {i}) ≠ 0 := by
    intro h
    simp [mass, Measure.real, h] at hi
  simp [fiber, ENNReal.inv_mul_cancel hn (measure_ne_top μ _)]

instance fiber_finite (i : Fin n) : IsFiniteMeasure (q.fiber μ i) := by
  constructor
  by_cases h : μ (q.cell ⁻¹' {i}) = 0
  · simp [fiber, h]
  · simp [fiber, ENNReal.inv_mul_cancel h (measure_ne_top μ _)]

lemma fiber_cell (i k : Fin n) (hi : 0 < q.mass μ i) :
    q.fiber μ i (q.cell ⁻¹' {k}) = if i = k then 1 else 0 := by
  split
  · subst k
    simpa [fiber, Measure.restrict_apply (q.cellMeas i)] using q.fiber_univ μ i hi
  · rename_i h
    have hd : Disjoint (q.cell ⁻¹' {k}) (q.cell ⁻¹' {i}) :=
      Set.disjoint_left.mpr fun x hx hy => h (hy.symm.trans hx)
    simp [fiber, Measure.restrict_apply (q.cellMeas k), hd.inter_eq]

lemma mix (s : Set X) (hs : MeasurableSet s) :
    ∑ i, ENNReal.ofReal (q.mass μ i) * q.fiber μ i s = μ s := by
  have hu : (⋃ i, q.cell ⁻¹' {i}) = Set.univ := by ext; simp
  have hd : Pairwise (Function.onFun Disjoint (fun i => q.cell ⁻¹' {i})) :=
    fun _ _ h => Set.disjoint_left.mpr fun x hx hy => h (hx.symm.trans hy)
  have he := Measure.restrict_iUnion (μ := μ) hd q.cellMeas
  rw [hu, Measure.restrict_univ, Measure.sum_fintype] at he
  conv => rhs; rw [he, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mass, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _), fiber,
    Measure.smul_apply, smul_eq_mul, ← mul_assoc]
  by_cases h : μ (q.cell ⁻¹' {i}) = 0
  · simp [h, Measure.restrict_eq_zero.mpr h]
  · rw [ENNReal.mul_inv_cancel h (measure_ne_top μ _), one_mul]

lemma lift_rect (w : Fin n → Fin m → ℝ) (s : Set X) (t : Set Y) :
    q.lift r μ ν w (s ×ˢ t) =
    ∑ i, ∑ j, ENNReal.ofReal (w i j) * (q.fiber μ i s * r.fiber ν j t) := by
  simp only [lift, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.prod_prod]

lemma project_lift {w : Fin n → Fin m → ℝ} (hw : q.feasible r μ ν w) :
    q.project r (q.lift r μ ν w) = w := by
  funext k l
  unfold project Measure.real
  rw [lift_rect]
  have he : ∀ i j, ENNReal.ofReal (w i j) *
      (q.fiber μ i (q.cell ⁻¹' {k}) * r.fiber ν j (r.cell ⁻¹' {l})) =
      if i = k then (if j = l then ENNReal.ofReal (w i j) else 0) else 0 := by
    intro i j
    rcases (hw.1 i j).eq_or_lt with h|h
    · simp [← h]
    obtain ⟨a,b⟩ := entry_le q r μ ν hw i j
    rw [q.fiber_cell μ i k (h.trans_le a), r.fiber_cell ν j l (h.trans_le b)]
    split_ifs <;> simp
  simp [he, ENNReal.toReal_ofReal (hw.1 k l)]


lemma lift_plan (a : ProbabilityMeasure X) (b : ProbabilityMeasure Y)
    {w : Fin n → Fin m → ℝ} (hw : q.feasible r a b w) :
    ∃ π ∈ couplings a b, (π : Measure (X × Y)) = q.lift r a b w := by
  let ρ := q.lift r a b w
  have hf : ρ.map Prod.fst = (a : Measure X) := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs, show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Y) by
      ext; simp, lift_rect, ← q.mix a s hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw.2.1 i, ENNReal.ofReal_sum_of_nonneg (fun j _ => hw.1 i j), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases (hw.1 i j).eq_or_lt with h|h
    · simp [← h]
    rw [r.fiber_univ b j (h.trans_le (entry_le q r a b hw i j).2), mul_one]
  have hg : ρ.map Prod.snd = (b : Measure Y) := by
    ext t ht
    rw [Measure.map_apply measurable_snd ht, show Prod.snd ⁻¹' t = (Set.univ : Set X) ×ˢ t by
      ext; simp, lift_rect, Finset.sum_comm, ← r.mix b t ht]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hw.2.2 j, ENNReal.ofReal_sum_of_nonneg (fun i _ => hw.1 i j), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (hw.1 i j).eq_or_lt with h|h
    · simp [← h]
    rw [q.fiber_univ a i (h.trans_le (entry_le q r a b hw i j).1), one_mul]
  have hp : IsProbabilityMeasure ρ := by
    constructor
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using
      congrArg (fun σ : Measure X => σ Set.univ) hf
  exact ⟨⟨ρ,hp⟩, mem_couplings_iff.mpr ⟨hf,hg⟩, rfl⟩

lemma cost_project (ρ : Measure (X × Y)) [IsFiniteMeasure ρ]
    (c : X × Y → ℝ) {B : ℝ} (hb : ∀ z, |c z| ≤ B) :
    q.value r c (q.project r ρ) =
    ∫ z, c (q.point (q.cell z.1), r.point (r.cell z.2)) ∂ρ := by
  let T : X × Y → Fin n × Fin m := fun z => (q.cell z.1, r.cell z.2)
  let d : Fin n × Fin m → ℝ := fun z => c (q.point z.1, r.point z.2)
  have ht : Measurable T := (q.measurable.comp measurable_fst).prodMk
    (r.measurable.comp measurable_snd)
  have hi : Integrable d (ρ.map T) := Integrable.of_bound
    (measurable_of_finite d).aestronglyMeasurable B
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb _)
  change _ = ∫ z, d (T z) ∂ρ
  rw [← MeasureTheory.integral_map ht.aemeasurable hi.aestronglyMeasurable,
    integral_fintype hi, Fintype.sum_prod_type]
  unfold value project Measure.real
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Measure.map_apply ht (measurableSet_singleton _), smul_eq_mul,
    show T ⁻¹' {(i,j)} = (q.cell ⁻¹' {i}) ×ˢ (r.cell ⁻¹' {j}) by ext; simp [T]]

variable [MetricSpace X] [BorelSpace X] [TopologicalSpace.SeparableSpace X]
  [MetricSpace Y] [BorelSpace Y] [TopologicalSpace.SeparableSpace Y]

lemma move_integrable : Integrable q.move μ := by
  have hm : Measurable q.move := measurable_const.min
    (measurable_id.dist ((measurable_of_finite q.point).comp q.measurable))
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ q.move x from le_min zero_le_one dist_nonneg)]
    exact min_le_left _ _

lemma estimate {a : ProbabilityMeasure X} {b : ProbabilityMeasure Y}
    {π : ProbabilityMeasure (X × Y)} (hp : π ∈ couplings a b)
    (c : X × Y → ℝ) (hc : Measurable c) {B L δ : ℝ} (hb : ∀ z, |c z| ≤ B)
    (hl : 0 ≤ L)
    (hlip : ∀ z t, |c z - c t| ≤ L * (min 1 (dist z.1 t.1) + min 1 (dist z.2 t.2)))
    (hδ : (∫ x, q.move x ∂(a : Measure X)) + (∫ y, r.move y ∂(b : Measure Y)) ≤ δ) :
    |(∫ z, c z ∂(π : Measure (X × Y))) - q.value r c (q.project r π)| ≤ L * δ := by
  let ρ : Measure (X × Y) := π
  let d : X × Y → ℝ := fun z => c (q.point (q.cell z.1), r.point (r.cell z.2))
  have hd : Measurable d := hc.comp
    (((measurable_of_finite q.point).comp (q.measurable.comp measurable_fst)).prodMk
    ((measurable_of_finite r.point).comp (r.measurable.comp measurable_snd)))
  have hi : Integrable c ρ := Integrable.of_bound hc.aestronglyMeasurable B
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb _)
  have hj : Integrable d ρ := Integrable.of_bound hd.aestronglyMeasurable B
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb _)
  obtain ⟨hm,he⟩ := integral_marginal_sum hp (q.move_integrable a) (r.move_integrable b)
  rw [cost_project q r ρ c hb, ← integral_sub hi hj]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono (hi.sub hj).abs (hm.const_mul L) (fun z => hlip z
    (q.point (q.cell z.1), r.point (r.cell z.2)))).trans ?_
  rw [integral_const_mul, he]
  exact mul_le_mul_of_nonneg_left hδ hl

end Quantizer

theorem quantize : Spec.quantize := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν c L δ hl hd hb hlip
  obtain ⟨B,hb⟩ := hb
  have hc : Measurable c := by
    have h : LipschitzWith ⟨L + L, add_nonneg hl hl⟩ c := by
      apply LipschitzWith.of_dist_le_mul
      intro z t
      rw [Real.dist_eq]
      refine (hlip z t).trans ?_
      change _ ≤ (L + L) * dist z t
      rw [Prod.dist_eq, add_mul, ← mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add
        ((min_le_right _ _).trans (le_max_left _ _))
        ((min_le_right _ _).trans (le_max_right _ _))) hl
    exact h.continuous.measurable
  obtain ⟨n,q,hq⟩ := Quantizer.exists_small (μ : Measure X) (half_pos hd)
  obtain ⟨m,r,hr⟩ := Quantizer.exists_small (ν : Measure Y) (half_pos hd)
  have hδ := (add_lt_add hq hr).le.trans (show δ / 2 + δ / 2 ≤ δ by linarith)
  have hest := fun (π : ProbabilityMeasure (X × Y)) (hp : π ∈ couplings μ ν) =>
    q.estimate r hp c hc hb hl hlip hδ
  refine ⟨n,m,q,r,hδ,fun π hp => ⟨q.project_feasible r hp,hest π hp⟩,?_,?_⟩
  · intro w hw
    obtain ⟨π,hp,he⟩ := q.lift_plan r μ ν hw
    have hw' : q.project r π = w := by rw [he, q.project_lift r μ ν hw]
    exact ⟨π,hp,he,hw',hw' ▸ hest π hp⟩
  let π₀ : ProbabilityMeasure (X × Y) := ⟨(μ : Measure X).prod ν, inferInstance⟩
  have hp₀ : π₀ ∈ couplings μ ν := mem_couplings_iff.mpr (by simp [π₀])
  obtain ⟨w,hw,hmin⟩ := q.minimum r μ ν c ⟨_, q.project_feasible r hp₀⟩
  have hcost (π : ProbabilityMeasure (X × Y)) :
      planCost (fun z => (c z : EReal)) π = ((∫ z, c z ∂(π : Measure (X × Y)) : ℝ) : EReal) :=
    integral_real (Integrable.of_bound hc.aestronglyMeasurable B
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb _))
  refine ⟨w,hw,hmin,?_,?_⟩
  · apply le_iInf
    intro π
    apply le_iInf
    intro hp
    rw [hcost, EReal.coe_le_coe_iff]
    linarith [(abs_le.mp (hest π hp)).1, hmin _ (q.project_feasible r hp)]
  · obtain ⟨π,hp,he⟩ := q.lift_plan r μ ν hw
    refine iInf_le_of_le π (iInf_le_of_le hp ?_)
    rw [hcost, EReal.coe_le_coe_iff]
    have h := (abs_le.mp (hest π hp)).2
    have hw' : q.project r π = w := by rw [he, q.project_lift r μ ν hw]
    rw [hw'] at h
    linarith
end A056.OT
