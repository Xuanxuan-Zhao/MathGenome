import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.StepApproximation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkedLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PartitionLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Kernel.CondDistrib
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace ComplexShiftLimits

open NoiseSpec NoiseDataSpec MarkExtractionSpec MarkedLimitSpec StepApproximationSpec

noncomputable section

open private stepGraph_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction

private def sizeBand (a b : ℝ) : Set PartSize :=
  Subtype.val ⁻¹' Ioc a b

local instance (a b : ℝ) (x : PartSize) : Decidable (x ∈ sizeBand a b) :=
  inferInstanceAs (Decidable (a < (x : ℝ) ∧ (x : ℝ) ≤ b))

private theorem measurable_sizeBand (a b : ℝ) : MeasurableSet (sizeBand a b) :=
  measurable_subtype_coe measurableSet_Ioc

private theorem sizeBand_mass {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    NoiseDataSpec.sizeIntensity (sizeBand a b) = ENNReal.ofReal (Real.log (b / a)) := by
  change (((volume : Measure ℝ).comap (Subtype.val : PartSize → ℝ)).withDensity
    (fun x => ENNReal.ofReal ((x : ℝ)⁻¹))) (sizeBand a b) = _
  rw [withDensity_apply _ (measurable_sizeBand a b),
    setLIntegral_subtype (s := Ioc (0 : ℝ) 1) measurableSet_Ioc
      (sizeBand a b) (fun x : ℝ => ENNReal.ofReal x⁻¹)]
  have hband : Subtype.val '' sizeBand a b = Ioc a b := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, ha.trans hx.1, hx.2.trans hb⟩, hx, rfl⟩
  rw [hband]
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact continuousOn_id.inv₀ (fun x hx => (ha.trans_le hx.1).ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab)]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
  exact inv_nonneg.mpr (ha.trans hx.1).le

private theorem principalAngle_exp_of_mem {θ : Angle} (hθ : -Real.pi < (θ : ℝ)) :
    principalAngle (Circle.exp (θ : ℝ)) = θ := by
  apply Subtype.ext
  change Complex.arg (Circle.exp (θ : ℝ) : ℂ) = (θ : ℝ)
  rw [Circle.coe_exp, Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨hθ, by linarith [θ.property.2]⟩

/-- Put the entire prescribed logarithmic length immediately below its
upper endpoint, including length zero. -/
private def bandStart (b L : ℝ) : ℝ := b * Real.exp (-L)

private theorem bandStart_pos {b L : ℝ} (hb : 0 < b) : 0 < bandStart b L :=
  mul_pos hb (Real.exp_pos _)

private theorem bandStart_le {b L : ℝ} (hb : 0 < b) (hL : 0 ≤ L) :
    bandStart b L ≤ b := by
  unfold bandStart
  calc
    b * Real.exp (-L) ≤ b * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)) hb.le
    _ = b := mul_one _

private theorem bandStart_mass {b L : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hL : 0 ≤ L) :
    NoiseDataSpec.sizeIntensity (sizeBand (bandStart b L) b) = ENNReal.ofReal L := by
  rw [sizeBand_mass (bandStart_pos hb) (bandStart_le hb hL) hb']
  have hdiv : b / bandStart b L = Real.exp L := by
    rw [bandStart, Real.exp_neg]
    field_simp [hb.ne', (Real.exp_pos L).ne']
  rw [hdiv, Real.log_exp]

private theorem bandStart_add (b L R : ℝ) :
    bandStart (bandStart b L) R = bandStart b (L + R) := by
  simp only [bandStart, neg_add_rev, Real.exp_add]
  ring

private def totalLength (l : List (ℝ≥0 × Angle)) : ℝ :=
  ((l.map Prod.fst).sum : ℝ)

@[simp] private theorem totalLength_nil : totalLength [] = 0 := rfl

private theorem totalLength_nonneg (l : List (ℝ≥0 × Angle)) : 0 ≤ totalLength l :=
  ((l.map Prod.fst).sum).property

@[simp] private theorem totalLength_cons (u : ℝ≥0 × Angle) (l : List (ℝ≥0 × Angle)) :
    totalLength (u :: l) = (u.1 : ℝ) + totalLength l := rfl

private def paint (b : ℝ) : List (ℝ≥0 × Angle) → PartSize → Circle
  | [] => 1
  | u :: l => fun x =>
      if x ∈ sizeBand (bandStart b u.1) b then Circle.exp (u.2 : ℝ)
      else paint (bandStart b u.1) l x

private theorem paint_support (b : ℝ) (l : List (ℝ≥0 × Angle)) (x : PartSize)
    (hb : 0 < b) (hx : x ∉ sizeBand (bandStart b (totalLength l)) b) : paint b l x = 1 := by
  induction l generalizing b with
  | nil => rfl
  | cons u l ih =>
    let c := bandStart b u.1
    let a := bandStart c (totalLength l)
    have ha : a = bandStart b (totalLength (u :: l)) := by simp [a, c, bandStart_add]
    have hc : 0 < c := bandStart_pos hb
    have hab : a ≤ c := bandStart_le hc (totalLength_nonneg l)
    have hcb : c ≤ b := bandStart_le hb u.1.property
    have htop : x ∉ sizeBand c b := fun hy => hx ⟨ha ▸ hab.trans_lt hy.1, hy.2⟩
    have hbot : x ∉ sizeBand a c := fun hy => hx ⟨ha ▸ hy.1, hy.2.trans hcb⟩
    exact (ite_eq_right htop).trans (ih c hc hbot)

private theorem paint_isStep (b : ℝ) (l : List (ℝ≥0 × Angle)) (hb : 0 < b) :
    IsIntervalStepMark (paint b l) := by
  classical
  induction l generalizing b with
  | nil => exact ⟨⟨∅, fun _ _ _ => rfl⟩, 1, zero_lt_one, fun _ _ => rfl⟩
  | cons u l ih =>
    let c := bandStart b u.1
    obtain ⟨⟨cuts, hcuts⟩, d, hd, hz⟩ := ih c (bandStart_pos hb)
    refine ⟨⟨insert c (insert b cuts), ?_⟩, bandStart b (totalLength (u :: l)),
      bandStart_pos hb, fun x hx => paint_support b (u :: l) x hb (fun h => hx.not_gt h.1)⟩
    intro x y h
    have hc := (h c (by simp)).2
    have hb' := (h b (by simp)).2
    have hxy : x ∈ sizeBand c b ↔ y ∈ sizeBand c b := by
      change (c < (x : ℝ) ∧ (x : ℝ) ≤ b) ↔ (c < (y : ℝ) ∧ (y : ℝ) ≤ b)
      simpa only [not_lt] using and_congr hc (not_congr hb')
    change (if x ∈ sizeBand c b then _ else _) = (if y ∈ sizeBand c b then _ else _)
    by_cases hx : x ∈ sizeBand c b
    · rw [ite_eq_left hx, ite_eq_left (hxy.mp hx)]
    · rw [ite_eq_right hx, ite_eq_right (mt hxy.mpr hx)]
      exact hcuts x y (fun t ht => h t (by simp [ht]))

private def atomicLengths : List (ℝ≥0 × Angle) → Measure Angle
  | [] => 0
  | u :: l => (u.1 : ℝ≥0∞) • Measure.dirac u.2 + atomicLengths l

private theorem paint_angleLaw (b : ℝ) (l : List (ℝ≥0 × Angle))
    (hb : 0 < b) (hb' : b ≤ 1) (hangle : ∀ u ∈ l, -Real.pi < (u.2 : ℝ)) :
    (NoiseDataSpec.sizeIntensity.restrict (sizeBand (bandStart b (totalLength l)) b)).map
      (fun x => principalAngle (paint b l x)) = atomicLengths l := by
  induction l generalizing b with
  | nil =>
    simp [atomicLengths, totalLength, sizeBand, bandStart]
  | cons u l ih =>
    let c := bandStart b u.1
    let a := bandStart c (totalLength l)
    have hcb : c ≤ b := bandStart_le hb u.1.property
    have hc : 0 < c := bandStart_pos hb
    have hac : a ≤ c := bandStart_le hc (totalLength_nonneg l)
    have hl : ∀ v ∈ l, -Real.pi < (v.2 : ℝ) := fun v hv => hangle v (List.mem_cons_of_mem u hv)
    have hs : sizeBand (bandStart b (totalLength (u :: l))) b =
        sizeBand c b ∪ sizeBand a c := by
      simp only [totalLength_cons, ← bandStart_add]
      change Subtype.val ⁻¹' Ioc a b = Subtype.val ⁻¹' Ioc c b ∪ Subtype.val ⁻¹' Ioc a c
      rw [← preimage_union, union_comm, Ioc_union_Ioc_eq_Ioc hac hcb]
    have hd : Disjoint (sizeBand c b) (sizeBand a c) :=
      Set.disjoint_left.mpr (fun _ hx hy => hx.1.not_ge hy.2)
    have hmeas : Measurable (fun x => principalAngle (paint b (u :: l) x)) := by
      exact measurable_snd.comp (stepGraph_measurable (paint_isStep b (u :: l) hb))
    rw [hs, Measure.restrict_union hd (measurable_sizeBand a c), Measure.map_add _ _ hmeas,
      atomicLengths]
    congr 1
    · rw [Measure.map_congr (g := fun _ => u.2) ?_, Measure.map_const,
        Measure.restrict_apply_univ]
      change NoiseDataSpec.sizeIntensity (sizeBand (bandStart b u.1) b) • _ = _
      congr 1
      exact (bandStart_mass (L := (u.1 : ℝ)) hb hb' u.1.property).trans ENNReal.ofReal_coe_nnreal
      filter_upwards [ae_restrict_mem (μ := NoiseDataSpec.sizeIntensity) (measurable_sizeBand c b)] with x hx
      change principalAngle (if x ∈ sizeBand c b then Circle.exp (u.2 : ℝ) else paint c l x) = u.2
      rw [ite_eq_left hx, principalAngle_exp_of_mem (hangle u (by simp))]
    · rw [Measure.map_congr (g := fun x => principalAngle (paint c l x)) ?_]
      · exact ih c hc (hcb.trans hb') hl
      filter_upwards [ae_restrict_mem (μ := NoiseDataSpec.sizeIntensity) (measurable_sizeBand a c)] with x hx
      change principalAngle (if x ∈ sizeBand c b then Circle.exp (u.2 : ℝ) else paint c l x) = _
      rw [ite_eq_right (fun h => h.1.not_ge hx.2)]

private def markAllowed (θ : Angle) : Prop :=
  -Real.pi < (θ : ℝ) ∧ (θ : ℝ) ≠ 0

private theorem exists_close_allowed (ε : ℝ) (hε : 0 < ε) (θ : Angle) :
    ∃ u : Angle, markAllowed u ∧ dist θ u < ε := by
  let r := min (ε / 2) (Real.pi / 2)
  have hr : 0 < r := lt_min (by linarith) (by linarith [Real.pi_pos])
  have hrπ : r ≤ Real.pi / 2 := min_le_right _ _
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  by_cases hlow : (θ : ℝ) = -Real.pi
  · let u : Angle := ⟨-Real.pi + r, by constructor <;> linarith [Real.pi_pos]⟩
    refine ⟨u, ⟨by change -Real.pi < -Real.pi + r; linarith,
      by change -Real.pi + r ≠ 0; linarith [Real.pi_pos]⟩, ?_⟩
    change dist (θ : ℝ) (-Real.pi + r) < ε
    rw [hlow, Real.dist_eq, show -Real.pi - (-Real.pi + r) = -r by ring,
      abs_neg, abs_of_pos hr]
    exact hrε
  by_cases hz : (θ : ℝ) = 0
  · let u : Angle := ⟨r, by constructor <;> linarith [Real.pi_pos]⟩
    refine ⟨u, ⟨by change -Real.pi < r; linarith [Real.pi_pos], hr.ne'⟩, ?_⟩
    change dist (θ : ℝ) r < ε
    rw [hz, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hr]
    exact hrε
  · exact ⟨θ, ⟨lt_of_le_of_ne θ.property.1 (Ne.symm hlow), hz⟩, by simpa using hε⟩

/-- On a finite open ball covering use the first ball containing the angle. -/
private theorem chooseFromBalls (ε : ℝ) (u₀ : Angle) (l : List Angle) :
    ∃ q : Angle → Angle, Measurable q ∧ (∀ θ, q θ ∈ u₀ :: l) ∧
      ∀ θ, (∃ u ∈ l, dist θ u < ε) → dist θ (q θ) < ε := by
  classical
  induction l with
  | nil => exact ⟨fun _ => u₀, measurable_const, by simp, by simp⟩
  | cons u l ih =>
    obtain ⟨q, hq, hqr, hqd⟩ := ih
    refine ⟨(Metric.ball u ε).piecewise (fun _ => u) q,
      measurable_const.piecewise Metric.isOpen_ball.measurableSet hq, ?_, ?_⟩
    · intro θ
      by_cases h : θ ∈ Metric.ball u ε
      · rw [piecewise_eq_of_mem _ _ _ h]
        simp
      · rw [piecewise_eq_of_notMem _ _ _ h]
        rcases List.mem_cons.mp (hqr θ) with h0 | hl
        · exact List.mem_cons.mpr (Or.inl h0)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl)
    · intro θ ⟨v, hv, hd⟩
      by_cases h : θ ∈ Metric.ball u ε
      · rwa [piecewise_eq_of_mem _ _ _ h]
      · rw [piecewise_eq_of_notMem _ _ _ h]
        apply hqd θ
        rcases List.mem_cons.mp hv with rfl | hv
        · exact (h hd).elim
        · exact ⟨v, hv, hd⟩

private theorem exists_angleQuantizer (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset Angle) (q : Angle → Angle), Measurable q ∧
      (∀ u ∈ s, markAllowed u) ∧ (∀ θ, q θ ∈ s) ∧ (∀ θ, dist θ (q θ) < ε) := by
  classical
  choose u hu hdist using exists_close_allowed ε hε
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun θ => Metric.ball (u θ) ε)
    (fun θ => Metric.isOpen_ball.mem_nhds (hdist θ))
  let s := t.image u
  let u₀ : Angle := ⟨Real.pi, by constructor <;> linarith [Real.pi_pos]⟩
  have hu₀ : markAllowed u₀ := ⟨by change -Real.pi < Real.pi; linarith [Real.pi_pos],
    Real.pi_pos.ne'⟩
  obtain ⟨q, hq, hqr, hqd⟩ := chooseFromBalls ε u₀ s.toList
  refine ⟨insert u₀ s, q, hq, ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, s, Finset.mem_image]
    rintro θ (rfl | ⟨v, -, rfl⟩)
    · exact hu₀
    · exact hu v
  · intro θ
    simpa using hqr θ
  · intro θ
    have h : θ ∈ ⋃ x ∈ t, Metric.ball (u x) ε := by rw [ht]; trivial
    simp only [mem_iUnion] at h
    obtain ⟨v, hv, hd⟩ := h
    exact hqd θ ⟨u v, by simpa [s] using Finset.mem_image_of_mem u hv, hd⟩

private theorem atomicLengths_univ (l : List (ℝ≥0 × Angle)) :
    atomicLengths l univ = ENNReal.ofReal (totalLength l) := by
  induction l with
  | nil => simp [atomicLengths]
  | cons u l ih =>
    rw [atomicLengths, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one, ih, totalLength_cons]
    exact ((ENNReal.ofReal_add (show 0 ≤ (u.1 : ℝ) from u.1.property)
      (totalLength_nonneg l)).trans (congrArg (· + _) ENNReal.ofReal_coe_nnreal)).symm

private theorem exists_lengths_of_supported (m : Measure Angle) [IsFiniteMeasure m]
    (s : Finset Angle) (hm : ∀ᵐ θ ∂m, θ ∈ s) :
    ∃ l : List (ℝ≥0 × Angle), (∀ v ∈ l, v.2 ∈ s) ∧ atomicLengths l = m := by
  classical
  let f (θ : Angle) : ℝ≥0 × Angle := ((m {θ}).toNNReal, θ)
  refine ⟨s.toList.map f, ?_, ?_⟩
  · intro v hv
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hv
    simpa using hθ
  · have hsum (t : Finset Angle) :
        atomicLengths (t.toList.map f) = ∑ θ ∈ t, m {θ} • Measure.dirac θ := by
      induction t using Finset.cons_induction_on with
      | empty => simp [atomicLengths]
      | cons θ t hθ ih =>
        have hp (l : List Angle) :
            atomicLengths (l.map f) = (l.map (fun θ => m {θ} • Measure.dirac θ)).sum := by
          induction l with
          | nil => rfl
          | cons u l ih' =>
            simp [atomicLengths, f, ih', ENNReal.coe_toNNReal (measure_ne_top _ _)]
        rw [hp, Finset.sum_cons]
        rw [List.Perm.sum_eq ((Finset.toList_cons hθ).map
          (fun θ => m {θ} • Measure.dirac θ)), List.map_cons, List.sum_cons]
        rw [hp] at ih
        rw [ih]
    rw [hsum]
    simpa using (Measure.ae_mem_finset_iff (μ := m) (s := s)).mp hm |>.symm

/-- Realize a finite angle distribution on a specified band if its mass is
the logarithmic length of that band. -/
private theorem realizeBand {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (m : Measure Angle) [IsFiniteMeasure m]
    (s : Finset Angle) (hs : ∀ θ ∈ s, -Real.pi < (θ : ℝ))
    (hm : ∀ᵐ θ ∂m, θ ∈ s) (hlen : m univ = NoiseDataSpec.sizeIntensity (sizeBand a b)) :
    ∃ K : PartSize → Circle, IsIntervalStepMark K ∧
      (∀ x ∉ sizeBand a b, K x = 1) ∧
      (NoiseDataSpec.sizeIntensity.restrict (sizeBand a b)).map (fun x => principalAngle (K x)) = m := by
  obtain ⟨l, hl, hml⟩ := exists_lengths_of_supported m s hm
  have hb0 := ha.trans_le hab
  have hlog : totalLength l = Real.log (b / a) := by
    apply (ENNReal.ofReal_eq_ofReal_iff (totalLength_nonneg l)
      (Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa using hab)))).mp
    rw [← atomicLengths_univ, hml, hlen, sizeBand_mass ha hab hb]
  have hstart : bandStart b (totalLength l) = a := by
    rw [hlog, bandStart, Real.exp_neg, Real.exp_log (div_pos hb0 ha)]
    field_simp
  refine ⟨paint b l, paint_isStep b l hb0, ?_, ?_⟩
  · rw [← hstart]
    exact fun x hx => paint_support b l x hb0 hx
  · rw [← hstart, paint_angleLaw b l hb0 hb (fun u hu => hs _ (hl u hu)), hml]

/-- Couple two finite measures over a common measurable label, retaining
the label equality almost surely. -/
private theorem couple_same_label {X Y L : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace L]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableEq L]
    (m : Measure X) (n : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure n]
    {f : X → L} {g : Y → L} (hf : Measurable f) (hg : Measurable g)
    (hmn : m.map f = n.map g) :
    ∃ c : Measure (X × Y), c.map Prod.fst = m ∧ c.map Prod.snd = n ∧
      ∀ᵐ p ∂c, f p.1 = g p.2 := by
  let k := condDistrib (id : X → X) f m
  let l := condDistrib (id : Y → Y) g n
  let w := m.map f ⊗ₘ (k ×ₖ l)
  let unfoldPair (p : L × (X × Y)) := (p.1, p.2.1)
  let unfoldPair' (p : L × (X × Y)) := (p.1, p.2.2)
  have hp : Measurable unfoldPair := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hp' : Measurable unfoldPair' := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hw₁ : w.map unfoldPair = m.map (fun x => (f x, x)) := by
    change (m.map f ⊗ₘ (k ×ₖ l)).map (Prod.map id Prod.fst) = _
    rw [← Measure.compProd_map measurable_fst, show (k ×ₖ l).map Prod.fst = k from by simpa [Kernel.fst] using Kernel.fst_prod k l]
    exact compProd_map_condDistrib hf.aemeasurable measurable_id.aemeasurable
  have hw₂ : w.map unfoldPair' = n.map (fun y => (g y, y)) := by
    change (m.map f ⊗ₘ (k ×ₖ l)).map (Prod.map id Prod.snd) = _
    rw [← Measure.compProd_map measurable_snd, show (k ×ₖ l).map Prod.snd = l from by simpa [Kernel.snd] using Kernel.snd_prod k l,
      hmn]
    exact compProd_map_condDistrib hg.aemeasurable measurable_id.aemeasurable
  have ha₁ : ∀ᵐ p ∂w, f p.2.1 = p.1 := by
    have hs : MeasurableSet {q : L × X | f q.2 = q.1} :=
      measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst
    rw [← ae_map_iff hp.aemeasurable hs, hw₁]
    exact (ae_map_iff (hf.prodMk measurable_id).aemeasurable hs).mpr
      (Eventually.of_forall fun _ => rfl)
  have ha₂ : ∀ᵐ p ∂w, g p.2.2 = p.1 := by
    have hs : MeasurableSet {q : L × Y | g q.2 = q.1} :=
      measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst
    rw [← ae_map_iff hp'.aemeasurable hs, hw₂]
    exact (ae_map_iff (hg.prodMk measurable_id).aemeasurable hs).mpr
      (Eventually.of_forall fun _ => rfl)
  refine ⟨w.map Prod.snd, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_snd,
      ← show Prod.snd ∘ unfoldPair = Prod.fst ∘ (Prod.snd : L × (X × Y) → _) from rfl,
      ← Measure.map_map measurable_snd hp, hw₁]
    simpa [Measure.snd] using Measure.snd_map_prodMk (μ := m) hf measurable_id
  · rw [Measure.map_map measurable_snd measurable_snd,
      ← show Prod.snd ∘ unfoldPair' = Prod.snd ∘ (Prod.snd : L × (X × Y) → _) from rfl,
      ← Measure.map_map measurable_snd hp', hw₂]
    simpa [Measure.snd] using Measure.snd_map_prodMk (μ := n) hg measurable_id
  · apply (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd))).mpr
    filter_upwards [ha₁, ha₂] with p h₁ h₂
    exact h₁.trans h₂.symm

private theorem step_mul {K K' : PartSize → Circle}
    (hK : IsIntervalStepMark K) (hK' : IsIntervalStepMark K') :
    IsIntervalStepMark (fun x => K x * K' x) := by
  classical
  obtain ⟨⟨s, hs⟩, d, hd, hsmall⟩ := hK
  obtain ⟨⟨s', hs'⟩, d', hd', hsmall'⟩ := hK'
  refine ⟨⟨s ∪ s', ?_⟩, min d d', lt_min hd hd', ?_⟩
  · intro x y h
    change K x * K' x = K y * K' y
    rw [hs x y (fun t ht => h t (Finset.mem_union_left _ ht)),
      hs' x y (fun t ht => h t (Finset.mem_union_right _ ht))]
  · intro x hx
    change K x * K' x = 1
    rw [hsmall x (hx.trans (min_le_left _ _)), hsmall' x (hx.trans (min_le_right _ _)), mul_one]

private theorem step_finsetProd {ι : Type*} (s : Finset ι) (K : ι → PartSize → Circle)
    (hK : ∀ i ∈ s, IsIntervalStepMark (K i)) :
    IsIntervalStepMark (fun x => ∏ i ∈ s, K i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact paint_isStep 1 [] zero_lt_one
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact step_mul (hK i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hK j (Finset.mem_insert_of_mem hj)))

/-- A finite mesh of half-open bands. The lower endpoint of the strip is
excluded, so the bands are actually disjoint even before taking measures. -/
private theorem exists_sizeGrid {r η : ℝ} (hr : 0 < r) (hr' : r < 1) (hη : 0 < η) :
    ∃ (n : ℕ) (v : ℕ → ℝ),
      (∀ i ∈ Finset.range n, 0 < v i ∧ v i ≤ v (i + 1) ∧ v (i + 1) ≤ 1 ∧
        v (i + 1) - v i ≤ η) ∧
      (Finset.range n : Set ℕ).PairwiseDisjoint (fun i => sizeBand (v i) (v (i + 1))) ∧
      (⋃ i ∈ Finset.range n, sizeBand (v i) (v (i + 1))) = sizeStrip r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((1 - r) / η))
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hn)
  let v (i : ℕ) := r + (i : ℝ) * ((1 - r) / (n : ℝ))
  have hv : Monotone v := by
    intro i k hik
    have hik' : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
    have hnn : 0 ≤ (1 - r) / (n : ℝ) := div_nonneg (by linarith) hn0.le
    exact add_le_add_right (mul_le_mul_of_nonneg_right hik' hnn) r
  have h₀ : v 0 = r := by simp [v]
  have hₙ : v n = 1 := by dsimp [v]; field_simp; ring
  have hwidth : (1 - r) / (n : ℝ) ≤ η := by
    apply (div_le_iff₀ hn0).mpr
    have := (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt hn)
    nlinarith
  refine ⟨n, v, ?_, ?_, ?_⟩
  · intro i hi
    have h := Finset.mem_range.mp hi
    have hri : r ≤ v i := h₀ ▸ hv (Nat.zero_le i)
    have hni : v (i + 1) ≤ 1 := hₙ ▸ hv h
    refine ⟨hr.trans_le hri, hv (Nat.le_succ i), hni, ?_⟩
    convert hwidth using 1
    simp only [v, Nat.cast_add, Nat.cast_one]
    ring
  · intro i hi j hj hij
    wlog h : i < j generalizing i j
    · exact (this hj hi hij.symm (lt_of_le_of_ne (le_of_not_gt h) hij.symm)).symm
    exact Set.disjoint_left.mpr (fun _ hx hy => hy.1.not_ge (hx.2.trans (hv h)))
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi, hx⟩
      exact (show r ≤ v i from h₀ ▸ hv (Nat.zero_le i)).trans_lt hx.1
    · intro hx
      have hmem : (x : ℝ) ∈ Ioc (v 0) (v n) := by rw [h₀, hₙ]; exact ⟨hx, x.property.2⟩
      simpa only [mem_iUnion, sizeBand, mem_preimage] using Ioc_subset_biUnion_Ioc n v hmem

private theorem exists_upperStep (μ : Measure MarkedPart) (hμ : IsNoiseIntensity μ)
    {r η : ℝ} (hr : 0 < r) (hr' : r < 1) (hη : 0 < η) :
    ∃ (K : PartSize → Circle) (c : Measure (PartSize × MarkedPart)),
      IsIntervalStepMark K ∧ (∀ x : PartSize, (x : ℝ) ≤ r → K x = 1) ∧
      c.map Prod.fst = NoiseDataSpec.sizeIntensity.restrict (sizeStrip r) ∧
      c.map Prod.snd = μ.restrict (markStrip r) ∧
      (∀ᵐ p ∂c, dist (includePositive (p.1, principalAngle (K p.1)))
        (includePositive p.2) ≤ η) := by
  classical
  obtain ⟨n, v, hv, hd, hvcover⟩ := exists_sizeGrid hr hr' hη
  obtain ⟨s, q, hqm, hsa, hqs, hqd⟩ := exists_angleQuantizer η hη
  let E (i : ℕ) := sizeBand (v i) (v (i + 1))
  let F (i : ℕ) : Set MarkedPart := Prod.fst ⁻¹' E i
  have hE (i : ℕ) : MeasurableSet (E i) := measurable_sizeBand _ _
  have hF (i : ℕ) : MeasurableSet (F i) := measurable_fst (hE i)
  have hlocal (i : ℕ) (hi : i ∈ Finset.range n) :
      ∃ (K : PartSize → Circle) (c : Measure (PartSize × MarkedPart)),
        IsIntervalStepMark K ∧ (∀ x ∉ E i, K x = 1) ∧
        c.map Prod.fst = NoiseDataSpec.sizeIntensity.restrict (E i) ∧
        c.map Prod.snd = μ.restrict (F i) ∧
        ∀ᵐ p ∂c, p.1 ∈ E i ∧ p.2 ∈ F i ∧ principalAngle (K p.1) = q p.2.2 := by
    let a := NoiseDataSpec.sizeIntensity.restrict (E i)
    let b := μ.restrict (F i)
    have hba : b.map Prod.fst = a := by
      change (μ.restrict (Prod.fst ⁻¹' E i)).map Prod.fst =
        NoiseDataSpec.sizeIntensity.restrict (E i)
      rw [← Measure.restrict_map measurable_fst (hE i), hμ.1]
    have ham : a univ < ∞ := by
      change (NoiseDataSpec.sizeIntensity.restrict (E i)) univ < ∞
      rw [Measure.restrict_apply_univ]
      exact (sizeBand_mass (hv i hi).1 (hv i hi).2.1 (hv i hi).2.2.1).trans_lt
        ENNReal.ofReal_lt_top
    let : IsFiniteMeasure a := ⟨ham⟩
    let : IsFiniteMeasure b := ⟨by
      have h := Measure.map_apply (μ := b) measurable_fst MeasurableSet.univ
      rw [hba, preimage_univ] at h
      exact h ▸ ham⟩
    let m := b.map (q ∘ Prod.snd)
    have hm : Measurable (q ∘ (Prod.snd : MarkedPart → Angle)) := hqm.comp measurable_snd
    have hmfin : IsFiniteMeasure m := Measure.isFiniteMeasure_map b _
    let := hmfin
    have hms : ∀ᵐ θ ∂m, θ ∈ s := (ae_map_iff hm.aemeasurable s.measurableSet).mpr
      (Eventually.of_forall fun z => hqs z.2)
    have hmu : m univ = NoiseDataSpec.sizeIntensity (E i) := by
      rw [show m = b.map (q ∘ Prod.snd) from rfl, Measure.map_apply hm MeasurableSet.univ,
        preimage_univ]
      have h := Measure.map_apply (μ := b) measurable_fst MeasurableSet.univ
      rw [hba, preimage_univ, Measure.restrict_apply_univ] at h
      exact h.symm
    obtain ⟨K, hK, hKout, hKa⟩ := realizeBand (hv i hi).1 (hv i hi).2.1 (hv i hi).2.2.1
      m s (fun θ hθ => (hsa θ hθ).1) hms hmu
    have hkm := measurable_snd.comp (stepGraph_measurable hK)
    let : StandardBorelSpace PartSize := (measurableSet_Ioc (a := (0 : ℝ)) (b := 1)).standardBorel
    let : StandardBorelSpace Angle := (measurableSet_Icc (a := -Real.pi) (b := Real.pi)).standardBorel
    let : Nonempty PartSize := ⟨⟨1, zero_lt_one, le_rfl⟩⟩
    let : Nonempty Angle := ⟨⟨Real.pi, by constructor <;> linarith [Real.pi_pos]⟩⟩
    obtain ⟨c, hc₁, hc₂, hc⟩ := couple_same_label a b hkm hm hKa
    have h₁ : ∀ᵐ p ∂c, p.1 ∈ E i := by
      apply (ae_map_iff (μ := c) measurable_fst.aemeasurable (hE i)).mp
      rw [hc₁]
      exact ae_restrict_mem (hE i)
    have h₂ : ∀ᵐ p ∂c, p.2 ∈ F i := by
      apply (ae_map_iff (μ := c) measurable_snd.aemeasurable (hF i)).mp
      rw [hc₂]
      exact ae_restrict_mem (hF i)
    exact ⟨K, c, hK, hKout, hc₁, hc₂, by
      filter_upwards [h₁, h₂, hc] with p e f h using ⟨e, f, h⟩⟩
  choose K c hK hKout hc₁ hc₂ hca using
    fun i : {i // i ∈ Finset.range n} => hlocal i i.property
  let I := {i // i ∈ Finset.range n}
  let W (x : PartSize) := ∏ i : I, K i x
  let C : Measure (PartSize × MarkedPart) := Measure.sum c
  have hcover : (⋃ i : I, E i) = sizeStrip r := by
    rw [← hvcover]
    ext x
    simp [I, E]
  have hcover' : (⋃ i : I, F i) = markStrip r := by
    change (⋃ i : I, Prod.fst ⁻¹' E i) = Prod.fst ⁻¹' sizeStrip r
    rw [← hcover]
    simp only [preimage_iUnion]
  have hdis : Pairwise (fun i j : I => Disjoint (E i) (E j)) :=
    fun i j hij => hd i.property j.property (fun h => hij (Subtype.ext h))
  have hdis' : Pairwise (fun i j : I => Disjoint (F i) (F j)) :=
    fun i j hij => (hdis hij).preimage _
  have hW (i : I) (x : PartSize) (hx : x ∈ E i) : W x = K i x := by
    exact Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hji =>
      hKout j x (fun hxj => Set.disjoint_left.mp (hdis hji) hxj hx))
  refine ⟨W, C, step_finsetProd Finset.univ K (fun i _ => hK i), ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply Finset.prod_eq_one
    intro i _
    apply hKout
    intro hxi
    have h : x ∈ sizeStrip r := hcover ▸ mem_iUnion.mpr ⟨i, hxi⟩
    exact hx.not_gt h
  · rw [← hcover, Measure.restrict_iUnion hdis (fun i => hE i)]
    ext A hA
    simp only [C, Measure.map_apply measurable_fst hA, Measure.sum_apply _ (measurable_fst hA),
      Measure.sum_apply _ hA]
    exact tsum_congr (fun i => (Measure.map_apply measurable_fst hA).symm.trans
      (congrArg (fun m : Measure PartSize => m A) (hc₁ i)))
  · rw [← hcover', Measure.restrict_iUnion hdis' (fun i => hF i)]
    ext A hA
    simp only [C, Measure.map_apply measurable_snd hA, Measure.sum_apply _ (measurable_snd hA),
      Measure.sum_apply _ hA]
    exact tsum_congr (fun i => (Measure.map_apply measurable_snd hA).symm.trans
      (congrArg (fun m : Measure MarkedPart => m A) (hc₂ i)))
  · apply Measure.ae_sum_iff.mpr
    intro i
    filter_upwards [hca i] with p ⟨hp, hz, he⟩
    rw [hW i p.1 hp, he, Prod.dist_eq]
    apply max_le
    · change dist (p.1 : ℝ) (p.2.1 : ℝ) ≤ η
      have hx : (p.1 : ℝ) ∈ Ioc (v i) (v (i + 1)) := hp
      have hy : (p.2.1 : ℝ) ∈ Ioc (v i) (v (i + 1)) := hz
      have hw := (hv i i.property).2.2.2
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    · change dist (q p.2.2) p.2.2 ≤ η
      rw [dist_comm]
      exact (hqd p.2.2).le

private def squareWeight (θ : Angle) : ℝ≥0∞ :=
  ENNReal.ofReal ((θ : ℝ) ^ 2)

private theorem measurable_squareWeight : Measurable squareWeight := by
  unfold squareWeight
  fun_prop

private def graphMark (K : PartSize → Circle) (x : PartSize) : MarkedPart :=
  (x, principalAngle (K x))

private theorem measurable_graphMark {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    Measurable (graphMark K) := stepGraph_measurable hK

open private measurable_includePositive squaredAngleMeasure_eq map_withDensity_comp
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction

private theorem principalAngle_one_val : (principalAngle (1 : Circle) : ℝ) = 0 :=
  Complex.arg_one

private theorem exists_lowerStep (B : JumpMeasure) {r η : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hη : 0 < η) :
    ∃ (K : PartSize → Circle) (q : Angle → Angle),
      IsIntervalStepMark K ∧ (∀ x : PartSize, r < (x : ℝ) → K x = 1) ∧
      Measurable q ∧ (∀ θ, dist θ (q θ) < η) ∧
      (squaredAngleMeasure (stepMarkMeasure K)).map Prod.snd = (B : Measure Angle).map q ∧
      (∀ᵐ z ∂squaredAngleMeasure (stepMarkMeasure K), (z.1 : ℝ) ≤ r) := by
  classical
  obtain ⟨s, q, hq, hsa, hqs, hqd⟩ := exists_angleQuantizer η hη
  let β := (B : Measure Angle).map q
  let m := β.withDensity (fun θ => (squareWeight θ)⁻¹)
  have hsβ : ∀ᵐ θ ∂β, θ ∈ s := (ae_map_iff hq.aemeasurable s.measurableSet).mpr
    (Eventually.of_forall hqs)
  let w := fun θ : Angle => (squareWeight θ)⁻¹
  have hw : Measurable w := measurable_squareWeight.inv
  have hwfin : ∀ θ ∈ s, w θ < ∞ := fun θ hθ =>
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (hsa θ hθ).2))
  let bound := s.sup w
  have hbound : bound < ∞ := by
    rw [show (∞ : ℝ≥0∞) = ⊤ from rfl, Finset.sup_lt_iff]
    · exact hwfin
    · exact ENNReal.zero_lt_top
  have hmfin : IsFiniteMeasure m := by
    apply isFiniteMeasure_withDensity
    refine ((lintegral_mono_ae (g := fun _ => bound) ?_).trans_lt ?_).ne
    · filter_upwards [hsβ] with θ hθ
      exact Finset.le_sup (f := w) hθ
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top hbound (measure_lt_top β _)
  let := hmfin
  have hms : ∀ᵐ θ ∂m, θ ∈ s := (withDensity_absolutelyContinuous β w).ae_le hsβ
  have hexact : m.withDensity squareWeight = β := by
    have hz : ∀ᵐ θ ∂β, squareWeight θ ≠ 0 := by
      filter_upwards [hsβ] with θ hθ
      exact (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (hsa θ hθ).2)).ne'
    have ht : ∀ᵐ θ ∂β, squareWeight θ ≠ ∞ :=
      Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
    simpa only [m, w, inv_inv] using
      (withDensity_inv_same hw (ht.mono fun θ hθ => ENNReal.inv_ne_zero.mpr hθ)
        (hz.mono fun θ hθ => ENNReal.inv_ne_top.mpr hθ))
  let L := (m univ).toReal
  let a := bandStart r L
  have hlen : m univ = NoiseDataSpec.sizeIntensity (sizeBand a r) := by
    change m univ = NoiseDataSpec.sizeIntensity (sizeBand (bandStart r L) r)
    exact (ENNReal.ofReal_toReal (measure_ne_top m univ)).symm.trans
      (bandStart_mass (L := L) hr hr' ENNReal.toReal_nonneg).symm
  obtain ⟨K, hK, hout, hm⟩ := realizeBand (bandStart_pos hr) (bandStart_le hr ENNReal.toReal_nonneg)
    hr' m s (fun θ hθ => (hsa θ hθ).1) hms hlen
  let ν := NoiseDataSpec.sizeIntensity.restrict (sizeBand a r)
  let α := fun x : PartSize => principalAngle (K x)
  let e := includePositive ∘ graphMark K
  have hα : Measurable α := measurable_snd.comp (measurable_graphMark hK)
  have he : Measurable e := measurable_includePositive.comp (measurable_graphMark hK)
  have hwt : Measurable (squareWeight ∘ α) := measurable_squareWeight.comp hα
  have hν : NoiseDataSpec.sizeIntensity.withDensity (squareWeight ∘ α) =
      ν.withDensity (squareWeight ∘ α) := by
    rw [← withDensity_indicator (measurable_sizeBand a r)]
    congr 1
    funext x
    by_cases hx : x ∈ sizeBand a r
    · exact (indicator_of_mem hx _).symm
    · rw [indicator_of_notMem hx]
      change squareWeight (principalAngle (K x)) = 0
      rw [hout x hx, squareWeight, principalAngle_one_val, zero_pow (by decide), ENNReal.ofReal_zero]
  have heq : squaredAngleMeasure (stepMarkMeasure K) =
      (ν.withDensity (squareWeight ∘ α)).map e := by
    rw [← hν, squaredAngleMeasure_eq]
    change ((NoiseDataSpec.sizeIntensity.map (graphMark K)).map includePositive).withDensity _ = _
    rw [Measure.map_map measurable_includePositive (measurable_graphMark hK)]
    exact (map_withDensity_comp he _ (measurable_squareWeight.comp measurable_snd)).symm
  refine ⟨K, q, hK, (fun x hx => hout x (fun h => hx.not_ge h.2)), hq, hqd, ?_, ?_⟩
  · rw [heq, Measure.map_map measurable_snd he]
    change (ν.withDensity (squareWeight ∘ α)).map α = β
    rw [map_withDensity_comp hα ν measurable_squareWeight, hm, hexact]
  · rw [heq]
    apply (ae_map_iff he.aemeasurable (measurableSet_le
      (measurable_subtype_coe.comp measurable_fst) measurable_const)).mpr
    exact (withDensity_absolutelyContinuous ν (squareWeight ∘ α)).ae_le ((ae_restrict_mem (measurable_sizeBand a r)).mono
      (fun x hx => hx.2))

private theorem integrals_close {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [MetricSpace A] [BorelSpace A] [CompactSpace A]
    (ν : ℕ → Measure X) [∀ j, IsFiniteMeasure (ν j)]
    (F G : ℕ → X → A) (hF : ∀ j, Measurable (F j)) (hG : ∀ j, Measurable (G j))
    {D : ℝ} (hD : ∀ j, (ν j).real univ ≤ D)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hclose : ∀ j, ∀ᵐ x ∂ν j, dist (F j x) (G j x) ≤ d j)
    (f : A →ᵇ ℝ) :
    Tendsto (fun j => (∫ x, f (F j x) ∂ν j) - ∫ x, f (G j x) ∂ν j) atTop (𝓝 0) := by
  have hD0 : 0 ≤ D := measureReal_nonneg.trans (hD 0)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let τ := ε / (D + 1)
  have hτ : 0 < τ := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hδf⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous) τ hτ
  filter_upwards [(tendsto_order.mp hd).2 δ hδ] with j hj
  have hif : Integrable (fun x => f (F j x)) (ν j) :=
    Integrable.of_bound (f.continuous.measurable.comp (hF j)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x => f.norm_coe_le_norm (F j x))
  have hig : Integrable (fun x => f (G j x)) (ν j) :=
    Integrable.of_bound (f.continuous.measurable.comp (hG j)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun x => f.norm_coe_le_norm (G j x))
  rw [← integral_sub hif hig, dist_zero_right]
  have hbound : ∀ᵐ x ∂ν j, ‖f (F j x) - f (G j x)‖ ≤ τ := by
    filter_upwards [hclose j] with x hx
    rw [← dist_eq_norm]
    exact (hδf (hx.trans_lt hj)).le
  calc
    _ ≤ τ * (ν j).real univ := norm_integral_le_of_norm_le_const hbound
    _ ≤ τ * D := mul_le_mul_of_nonneg_left (hD j) hτ.le
    _ < τ * (D + 1) := mul_lt_mul_of_pos_left (lt_add_one D) hτ
    _ = ε := div_mul_cancel₀ ε (by linarith)

private def weightImage {X : Type*} [MeasurableSpace X]
    (w : Rectangle → ℝ) (ν : Measure X) (F : X → Rectangle) : Measure Rectangle :=
  (ν.withDensity (fun x => ENNReal.ofReal (w (F x)))).map F

private theorem integral_weightImage {X : Type*} [MeasurableSpace X]
    {w : Rectangle → ℝ} (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (ν : Measure X) {F : X → Rectangle} (hF : Measurable F) (f : Rectangle →ᵇ ℝ) :
    ∫ z, f z ∂weightImage w ν F = ∫ x, w (F x) * f (F x) ∂ν := by
  rw [weightImage, integral_map hF.aemeasurable f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun x => ENNReal.ofReal (w (F x))) from (hw.comp hF).ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]

private theorem finiteWeight {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {w : Rectangle →ᵇ ℝ} (F : X → Rectangle) :
    IsFiniteMeasure (ν.withDensity (fun x => ENNReal.ofReal (w (F x)))) := by
  apply isFiniteMeasure_withDensity
  refine ((lintegral_mono (g := fun _ => ENNReal.ofReal ‖w‖)
    (fun x => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (w.norm_coe_le_norm (F x))))).trans_lt ?_).ne
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)

/-- Measure the change in weights before using uniform continuity for the
change in the location of mass. This allows the unweighted masses to grow. -/
private theorem weightedImages_close {X : Type*} [MeasurableSpace X]
    (ν : ℕ → Measure X) [∀ j, IsFiniteMeasure (ν j)]
    (F G : ℕ → X → Rectangle) (hF : ∀ j, Measurable (F j)) (hG : ∀ j, Measurable (G j))
    (w : Rectangle →ᵇ ℝ) (hw0 : ∀ z, 0 ≤ w z)
    {L : ℝ≥0} (hw : LipschitzWith L w)
    {D : ℝ} (hD : ∀ j, (weightImage w (ν j) (G j)).real univ ≤ D)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hdm : Tendsto (fun j => d j * (ν j).real univ) atTop (𝓝 0))
    (hclose : ∀ j, ∀ᵐ x ∂ν j, dist (F j x) (G j x) ≤ d j)
    (f : Rectangle →ᵇ ℝ) :
    Tendsto (fun j => (∫ z, f z ∂weightImage w (ν j) (F j)) -
      ∫ z, f z ∂weightImage w (ν j) (G j)) atTop (𝓝 0) := by
  let ν' (j : ℕ) := (ν j).withDensity fun x => ENNReal.ofReal (w (G j x))
  let (j : ℕ) : IsFiniteMeasure (ν' j) := finiteWeight (ν j) (G j)
  have hD' (j : ℕ) : (ν' j).real univ ≤ D := by
    have h := hD j
    change ((ν' j).map (G j)).real univ ≤ D at h
    simpa [Measure.real, Measure.map_apply (hG j) MeasurableSet.univ] using h
  have hclose' (j : ℕ) : ∀ᵐ x ∂ν' j, dist (F j x) (G j x) ≤ d j :=
    (withDensity_absolutelyContinuous _ _).ae_le (hclose j)
  have h₁ := integrals_close ν' F G hF hG hD' hd hclose' f
  let e (j : ℕ) := ∫ x, (w (F j x) - w (G j x)) * f (F j x) ∂ν j
  have he (j : ℕ) : ‖e j‖ ≤ ((L : ℝ) * ‖f‖) * (d j * (ν j).real univ) := by
    have ha : ∀ᵐ x ∂ν j, ‖(w (F j x) - w (G j x)) * f (F j x)‖ ≤
        ((L : ℝ) * d j) * ‖f‖ := by
      filter_upwards [hclose j] with x hx
      rw [norm_mul, ← dist_eq_norm]
      exact mul_le_mul ((hw.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hx L.property))
        (f.norm_coe_le_norm _) (norm_nonneg _) (mul_nonneg L.property ((dist_nonneg).trans hx))
    convert norm_integral_le_of_norm_le_const ha using 1; ring
  have h₂ : Tendsto e atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim := hdm.const_mul ((L : ℝ) * ‖f‖)
    rw [mul_zero] at hlim
    exact squeeze_zero (fun _ => norm_nonneg _) he hlim
  have hi (j : ℕ) {H J : X → Rectangle} (hH : Measurable H) (hJ : Measurable J) :
      Integrable (fun x => w (H x) * f (J x)) (ν j) := by
    apply Integrable.of_bound ((w.continuous.measurable.comp hH).mul
      (f.continuous.measurable.comp hJ)).aestronglyMeasurable (‖w‖ * ‖f‖)
    exact Eventually.of_forall fun x => by
      change ‖w (H x) * f (J x)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (w.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg _)
  have hInt (j : ℕ) (H : X → Rectangle) (hH : Measurable H) :
      ∫ x, f (H x) ∂ν' j = ∫ x, w (G j x) * f (H x) ∂ν j := by
    dsimp [ν']
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun x => ENNReal.ofReal (w (G j x))) from
        (w.continuous.measurable.comp (hG j)).ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]
  have hsum := h₂.add h₁
  rw [add_zero] at hsum
  apply hsum.congr
  intro j
  rw [integral_weightImage w.continuous.measurable hw0 _ (hF j),
    integral_weightImage w.continuous.measurable hw0 _ (hG j),
    hInt j _ (hF j), hInt j _ (hG j)]
  dsimp [e]
  simp_rw [sub_mul]
  rw [integral_sub (hi j (hF j) (hF j)) (hi j (hG j) (hF j))]
  ring

private def sizeValue : Rectangle →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun z => (z.1 : ℝ), by fun_prop⟩

private def angleSquare : Rectangle →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun z => (z.2 : ℝ) ^ 2, by fun_prop⟩

private theorem sizeValue_nonneg (z : Rectangle) : 0 ≤ sizeValue z := z.1.property.1

private theorem angleSquare_nonneg (z : Rectangle) : 0 ≤ angleSquare z := sq_nonneg _

private theorem sizeValue_lip : LipschitzWith 1 sizeValue :=
  LipschitzWith.of_dist_le_mul (fun x y => by
    rw [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact le_max_left _ _)

private theorem angleSquare_lip : LipschitzWith ⟨2 * Real.pi, by positivity⟩ angleSquare := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hdist : |(x.2 : ℝ) - (y.2 : ℝ)| ≤ dist x y := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have hsum : |(x.2 : ℝ) + (y.2 : ℝ)| ≤ 2 * Real.pi := by
    calc
      _ ≤ |(x.2 : ℝ)| + |(y.2 : ℝ)| := abs_add_le _ _
      _ ≤ Real.pi + Real.pi := add_le_add (abs_le.mpr x.2.property) (abs_le.mpr y.2.property)
      _ = _ := by ring
  change dist ((x.2 : ℝ) ^ 2) ((y.2 : ℝ) ^ 2) ≤ (2 * Real.pi) * dist x y
  rw [Real.dist_eq, sq_sub_sq, abs_mul]
  exact (mul_le_mul hsum hdist (abs_nonneg _) (by positivity))

open private range_includePositive includePositive_embedding sizeWeighted sizeWeight measurable_sizeWeight stepSizeWeighted_marginal referenceSize
  realSize continuous_realSize unweight_sizeWeighted ambientStrip_tendsto
  ξ_fiber_null squaredAngleMeasure_univ from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction

private theorem weightImage_angle (μ : Measure MarkedPart) :
    weightImage angleSquare μ includePositive = squaredAngleMeasure μ := rfl

private theorem weightImage_size (μ : Measure MarkedPart) :
    weightImage sizeValue μ includePositive = sizeWeighted μ := by
  exact map_withDensity_comp (e := includePositive) (w := sizeWeight)
    measurable_includePositive μ measurable_sizeWeight

private theorem weightImage_via_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (w : Rectangle →ᵇ ℝ) (m : Measure X) {g : X → Y} {h : Y → Rectangle}
    (hg : Measurable g) (hh : Measurable h) :
    weightImage w m (h ∘ g) = weightImage w (m.map g) h := by
  unfold weightImage
  have hpush := map_withDensity_comp hg m (show Measurable (fun x => ENNReal.ofReal (w (h x)))
    from (w.continuous.measurable.comp hh).ennreal_ofReal)
  rw [← hpush, Measure.map_map hh hg]
  rfl

private theorem weightImage_restrict {X : Type*} [MeasurableSpace X]
    (w : Rectangle →ᵇ ℝ) (m : Measure X) {F : X → Rectangle} (hF : Measurable F)
    {s : Set Rectangle} (hs : MeasurableSet s) :
    weightImage w (m.restrict (F ⁻¹' s)) F = (weightImage w m F).restrict s := by
  unfold weightImage
  rw [Measure.restrict_map hF hs, restrict_withDensity (hF hs)]

private theorem weightImage_congr {X : Type*} [MeasurableSpace X]
    (w : Rectangle →ᵇ ℝ) (m : Measure X) {F G : X → Rectangle} (h : F =ᵐ[m] G) :
    weightImage w m F = weightImage w m G := by
  unfold weightImage
  have hd : (fun x => ENNReal.ofReal (w (F x))) =ᵐ[m] (fun x => ENNReal.ofReal (w (G x))) :=
    h.mono (fun x hx => congrArg (fun z => ENNReal.ofReal (w z)) hx)
  rw [withDensity_congr_ae hd]
  exact Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le h)

private theorem weightImage_add {X : Type*} [MeasurableSpace X]
    (w : Rectangle →ᵇ ℝ) (m n : Measure X) {F : X → Rectangle} (hF : Measurable F) :
    weightImage w (m + n) F = weightImage w m F + weightImage w n F := by
  simp only [weightImage, withDensity_add_measure, Measure.map_add _ _ hF]

private theorem sizeMarginal_of_intensity (μ : Measure MarkedPart)
    (hμ : μ.map Prod.fst = NoiseDataSpec.sizeIntensity) :
    (sizeWeighted μ).map realSize = (referenceSize : Measure ℝ) := by
  let K : PartSize → Circle := fun _ => 1
  have hK : IsIntervalStepMark K := paint_isStep 1 [] zero_lt_one
  rw [← stepSizeWeighted_marginal hK]
  have he (m : Measure MarkedPart) :
      (sizeWeighted m).map realSize =
        ((m.map Prod.fst).map (Subtype.val : PartSize → ℝ)).withDensity ENNReal.ofReal := by
    rw [sizeWeighted]
    change (((m.map includePositive).withDensity (ENNReal.ofReal ∘ realSize)).map realSize) = _
    rw [map_withDensity_comp continuous_realSize.measurable _
      (show Measurable ENNReal.ofReal from measurable_id.ennreal_ofReal),
      Measure.map_map continuous_realSize.measurable measurable_includePositive,
      Measure.map_map measurable_subtype_coe measurable_fst]
    rfl
  rw [he, he, hμ]
  change _ = (((NoiseDataSpec.sizeIntensity.map (graphMark K)).map Prod.fst).map
    (Subtype.val : PartSize → ℝ)).withDensity _
  rw [Measure.map_map measurable_fst (measurable_graphMark hK)]
  simp [graphMark, Function.comp_def]

private theorem sizeBand_toOne (r : ℝ) : sizeBand r 1 = sizeStrip r := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, x.property.2⟩⟩

private def rectangleStrip (r : ℝ) : Set Rectangle := {z | r < (z.1 : ℝ)}

private theorem measurable_rectangleStrip (r : ℝ) : MeasurableSet (rectangleStrip r) :=
  measurableSet_lt measurable_const continuous_realSize.measurable

set_option maxHeartbeats 1000000 in
private theorem weight_upper_tendsto (w : Rectangle →ᵇ ℝ)
    {μ : Measure MarkedPart} [IsFiniteMeasure (weightImage w μ includePositive)]
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (ha : Antitone r) (hr₀ : ∀ j, 0 < r j) :
    ShiftLimits.BinIntensitySpec.WeakLimit
      (fun j => weightImage w (μ.restrict (markStrip (r j))) includePositive)
      (weightImage w μ includePositive) := by
  let M := weightImage w μ includePositive
  have hmono : Monotone (fun j => rectangleStrip (r j)) :=
    fun j k hjk _ hx => (ha hjk).trans_lt hx
  have hcover : (⋃ j, rectangleStrip (r j)) = range includePositive := by
    rw [range_includePositive]
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact not_le.mpr ((hr₀ j).trans (show r j < (z.1 : ℝ) from hj))
    · intro hz
      have hpos : 0 < (z.1 : ℝ) := lt_of_not_ge hz
      obtain ⟨j, hj⟩ := ((tendsto_order.mp hr).2 (z.1 : ℝ) hpos).exists
      exact ⟨j, hj⟩
  intro f
  let : IsFiniteMeasure M := inferInstanceAs (IsFiniteMeasure (weightImage w μ includePositive))
  have hf : Integrable (fun z => f z) M := f.integrable (μ := M)
  have hrange : M.restrict (range includePositive) = M := by
    apply Measure.restrict_eq_self_of_ae_mem
    change ∀ᵐ z ∂(μ.withDensity (fun z => ENNReal.ofReal (w (includePositive z)))).map
      includePositive, z ∈ range includePositive
    apply (includePositive_embedding.ae_map_iff (p := fun z => z ∈ range includePositive)).mpr
    exact Eventually.of_forall fun z => mem_range_self z
  have hlim := tendsto_setIntegral_of_monotone
    (fun j => measurable_rectangleStrip (r j)) hmono (μ := M) (f := fun z => f z) hf.integrableOn
  rw [hcover, hrange] at hlim
  apply hlim.congr
  intro j
  have h := weightImage_restrict w μ measurable_includePositive (measurable_rectangleStrip (r j))
  change weightImage w (μ.restrict (markStrip (r j))) includePositive =
    M.restrict (rectangleStrip (r j)) at h
  change (∫ z, f z ∂M.restrict (rectangleStrip (r j))) =
    ∫ z, f z ∂weightImage w (μ.restrict (markStrip (r j))) includePositive
  rw [h]

open ShiftLimits.BinIntensitySpec (WeakLimit)

private def stepRectangle (K : PartSize → Circle) : PartSize → Rectangle :=
  includePositive ∘ graphMark K

private theorem measurable_stepRectangle {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    Measurable (stepRectangle K) := measurable_includePositive.comp (measurable_graphMark hK)

private theorem weightImage_step (w : Rectangle →ᵇ ℝ) (K : PartSize → Circle)
    (hK : IsIntervalStepMark K) :
    weightImage w NoiseDataSpec.sizeIntensity (stepRectangle K) =
      weightImage w (stepMarkMeasure K) includePositive :=
  weightImage_via_map w _ (measurable_graphMark hK) measurable_includePositive

private theorem weightImage_step_restrict (w : Rectangle →ᵇ ℝ) (K : PartSize → Circle)
    (hK : IsIntervalStepMark K) (r : ℝ) :
    weightImage w (NoiseDataSpec.sizeIntensity.restrict (sizeStrip r)ᶜ) (stepRectangle K) =
      (weightImage w (stepMarkMeasure K) includePositive).restrict (rectangleStrip r)ᶜ := by
  rw [← weightImage_step w K hK]
  have h := weightImage_restrict w NoiseDataSpec.sizeIntensity (measurable_stepRectangle hK)
    (measurable_rectangleStrip r).compl
  exact h

private theorem weightImage_step_mul (w : Rectangle →ᵇ ℝ) {A K : PartSize → Circle}
    (hA : IsIntervalStepMark A) (hK : IsIntervalStepMark K) (r : ℝ)
    (hA0 : ∀ x : PartSize, (x : ℝ) ≤ r → A x = 1)
    (hK0 : ∀ x : PartSize, r < (x : ℝ) → K x = 1) :
    weightImage w (stepMarkMeasure (fun x => A x * K x)) includePositive =
      weightImage w (NoiseDataSpec.sizeIntensity.restrict (sizeStrip r)) (stepRectangle A) +
      weightImage w (NoiseDataSpec.sizeIntensity.restrict (sizeStrip r)ᶜ) (stepRectangle K) := by
  let M := NoiseDataSpec.sizeIntensity
  have hs : MeasurableSet (sizeStrip r) := measurableSet_lt measurable_const measurable_subtype_coe
  have hm : M.restrict (sizeStrip r) + M.restrict (sizeStrip r)ᶜ = M :=
    Measure.restrict_add_restrict_compl hs
  rw [← weightImage_step w _ (step_mul hA hK)]
  change weightImage w M _ = _
  conv_lhs => rw [← hm]
  rw [weightImage_add w _ _ (measurable_stepRectangle (step_mul hA hK))]
  congr 1
  · apply weightImage_congr
    filter_upwards [ae_restrict_mem (μ := M) hs] with x hx
    change includePositive (x, principalAngle (A x * K x)) = includePositive (x, principalAngle (A x))
    rw [hK0 x hx, mul_one]
  · apply weightImage_congr
    filter_upwards [ae_restrict_mem (μ := M) hs.compl] with x hx
    change includePositive (x, principalAngle (A x * K x)) = includePositive (x, principalAngle (K x))
    rw [hA0 x (le_of_not_gt hx), one_mul]

private theorem weakLimit_upper_images (w : Rectangle →ᵇ ℝ) (hw0 : ∀ z, 0 ≤ w z)
    {L : ℝ≥0} (hw : LipschitzWith L w) {μ : Measure MarkedPart}
    [IsFiniteMeasure (weightImage w μ includePositive)]
    {r d : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hra : Antitone r) (hr₀ : ∀ j, 0 < r j)
    (hd : Tendsto d atTop (𝓝 0)) (A : ℕ → PartSize → Circle)
    (hA : ∀ j, IsIntervalStepMark (A j)) (c : ℕ → Measure (PartSize × MarkedPart))
    [∀ j, IsFiniteMeasure (c j)]
    (hc₁ : ∀ j, (c j).map Prod.fst = NoiseDataSpec.sizeIntensity.restrict (sizeStrip (r j)))
    (hc₂ : ∀ j, (c j).map Prod.snd = μ.restrict (markStrip (r j)))
    (hc : ∀ j, ∀ᵐ p ∂c j, dist (stepRectangle (A j) p.1) (includePositive p.2) ≤ d j)
    (hdm : Tendsto (fun j => d j * (c j).real univ) atTop (𝓝 0)) :
    WeakLimit (fun j => weightImage w (NoiseDataSpec.sizeIntensity.restrict (sizeStrip (r j)))
      (stepRectangle (A j))) (weightImage w μ includePositive) := by
  let F (j : ℕ) := stepRectangle (A j) ∘
    (Prod.fst : PartSize × MarkedPart → PartSize)
  let G (_ : ℕ) := includePositive ∘ (Prod.snd : PartSize × MarkedPart → MarkedPart)
  have hF (j : ℕ) : Measurable (F j) := (measurable_stepRectangle (hA j)).comp measurable_fst
  have hG (j : ℕ) : Measurable (G j) := measurable_includePositive.comp measurable_snd
  have h₁ (j : ℕ) : weightImage w (c j) (F j) =
      weightImage w (NoiseDataSpec.sizeIntensity.restrict (sizeStrip (r j))) (stepRectangle (A j)) := by
    dsimp only [F]
    rw [weightImage_via_map w _ measurable_fst (measurable_stepRectangle (hA j)), hc₁]
  have h₂ (j : ℕ) : weightImage w (c j) (G j) =
      weightImage w (μ.restrict (markStrip (r j))) includePositive := by
    dsimp only [G]
    rw [weightImage_via_map w _ measurable_snd measurable_includePositive, hc₂]
  have hD (j : ℕ) : (weightImage w (c j) (G j)).real univ ≤
      (weightImage w μ includePositive).real univ := by
    rw [h₂]
    have h := weightImage_restrict w μ measurable_includePositive (measurable_rectangleStrip (r j))
    change weightImage w (μ.restrict (markStrip (r j))) includePositive =
      (weightImage w μ includePositive).restrict (rectangleStrip (r j)) at h
    rw [h, Measure.real, Measure.restrict_apply_univ]
    change (weightImage w μ includePositive).real (rectangleStrip (r j)) ≤ _
    exact measureReal_mono (subset_univ _)
  intro f
  have herr := weightedImages_close c F G hF hG w hw0 hw hD hd hdm hc f
  have href := weight_upper_tendsto w (μ := μ) hr hra hr₀ f
  have h := herr.add href
  rw [zero_add] at h
  exact h.congr fun j => by rw [h₁, h₂, sub_add_cancel]

open private atZero_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MarkExtraction

private theorem lower_angle_tendsto (B : JumpMeasure)
    (ν : ℕ → Measure Rectangle) {r d : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hr₀ : ∀ j, 0 ≤ r j)
    (hd : Tendsto d atTop (𝓝 0)) (q : ℕ → Angle → Angle)
    (hq : ∀ j, Measurable (q j)) (hqd : ∀ j θ, dist θ (q j θ) ≤ d j)
    (hproj : ∀ j, (ν j).map Prod.snd = (B : Measure Angle).map (q j))
    (hsupp : ∀ j, ∀ᵐ z ∂ν j, (z.1 : ℝ) ≤ r j) :
    WeakLimit ν ((B : Measure Angle).map atZero) := by
  have hm (j : ℕ) : ν j univ = (B : Measure Angle) univ := by
    have hmj := congrArg (fun m : Measure Angle => m univ) (hproj j)
    simpa only [Measure.map_apply measurable_snd MeasurableSet.univ,
      Measure.map_apply (hq j) MeasurableSet.univ, preimage_univ] using hmj
  let (j : ℕ) : IsFiniteMeasure (ν j) := ⟨(hm j).trans_lt (measure_lt_top _ _)⟩
  let (j : ℕ) : IsFiniteMeasure (B : Measure Angle) := inferInstance
  let F := fun (_ : ℕ) => (id : Rectangle → Rectangle)
  let G := fun (_ : ℕ) => atZero ∘ (Prod.snd : Rectangle → Angle)
  have hclose (j : ℕ) : ∀ᵐ z ∂ν j, dist (F j z) (G j z) ≤ r j := by
    filter_upwards [hsupp j] with z hz
    change dist z (atZero z.2) ≤ r j
    rw [Prod.dist_eq]
    apply max_le
    · change dist (z.1 : ℝ) 0 ≤ r j
      simpa [Real.dist_eq, abs_of_nonneg z.1.property.1] using hz
    · change dist z.2 z.2 ≤ r j
      simpa using hr₀ j
  intro f
  have h₁ := integrals_close ν F G (fun _ => measurable_id)
    (fun _ => atZero_measurable.comp measurable_snd)
    (fun j => le_of_eq (congrArg ENNReal.toReal (hm j))) hr hclose f
  have h₂ := integrals_close (fun (_ : ℕ) => (B : Measure Angle))
    (fun j => atZero ∘ q j) (fun _ => atZero)
    (fun j => atZero_measurable.comp (hq j)) (fun _ => atZero_measurable)
    (fun _ => le_rfl) hd (fun j => Eventually.of_forall fun θ => by
      rw [Prod.dist_eq]
      change max (dist (0 : ℝ) 0) (dist (q j θ) θ) ≤ d j
      rw [dist_self, max_eq_right dist_nonneg, dist_comm]
      exact hqd j θ) f
  have he (j : ℕ) : ∫ z, f (G j z) ∂ν j = ∫ θ, f (atZero (q j θ)) ∂(B : Measure Angle) := by
    change ∫ z, (fun θ => f (atZero θ)) z.2 ∂ν j = _
    have hfm : Measurable (fun θ => f (atZero θ)) := f.continuous.measurable.comp atZero_measurable
    rw [← integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable, hproj,
      integral_map (hq j).aemeasurable hfm.aestronglyMeasurable]
  have h := (h₁.add h₂).add (tendsto_const_nhds (x := ∫ θ, f (atZero θ) ∂(B : Measure Angle)))
  rw [zero_add, zero_add, ← integral_map atZero_measurable.aemeasurable
    f.continuous.aestronglyMeasurable] at h
  exact h.congr fun j => by simp only [F, id_eq, he, Function.comp_apply]; ring

private theorem weakLimit_add_images {νj τj : ℕ → Measure Rectangle} {ν τ : Measure Rectangle}
    [∀ j, IsFiniteMeasure (νj j)] [∀ j, IsFiniteMeasure (τj j)]
    [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (hν : WeakLimit νj ν) (hτ : WeakLimit τj τ) :
    WeakLimit (fun j => νj j + τj j) (ν + τ) := by
  intro f
  have h (m n : Measure Rectangle) [IsFiniteMeasure m] [IsFiniteMeasure n] :
      ∫ z, f z ∂(m + n) = (∫ z, f z ∂m) + ∫ z, f z ∂n :=
    integral_add_measure (f.integrable (μ := m)) (f.integrable (μ := n))
  rw [h ν τ]
  exact ((hν f).add (hτ f)).congr fun j => (h (νj j) (τj j)).symm

private theorem stepMark_marginal {K : PartSize → Circle} (hK : IsIntervalStepMark K) :
    (stepMarkMeasure K).map Prod.fst = NoiseDataSpec.sizeIntensity := by
  change (NoiseDataSpec.sizeIntensity.map (graphMark K)).map Prod.fst = _
  rw [Measure.map_map measurable_fst (measurable_graphMark hK)]
  exact Measure.map_id

private theorem sizeWeighted_finite {μ : Measure MarkedPart}
    (hμ : μ.map Prod.fst = NoiseDataSpec.sizeIntensity) :
    IsFiniteMeasure (sizeWeighted μ) := by
  constructor
  have h := Measure.map_apply (μ := sizeWeighted μ) continuous_realSize.measurable MeasurableSet.univ
  rw [sizeMarginal_of_intensity μ hμ, preimage_univ] at h
  exact h ▸ measure_lt_top (referenceSize : Measure ℝ) univ

private theorem lower_sizeMass {K : PartSize → Circle} (hK : IsIntervalStepMark K)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (weightImage sizeValue (NoiseDataSpec.sizeIntensity.restrict (sizeStrip r)ᶜ)
      (stepRectangle K)).real univ = r := by
  rw [weightImage_step_restrict sizeValue K hK r, weightImage_size,
    Measure.real, Measure.restrict_apply_univ]
  have hset : (rectangleStrip r)ᶜ = realSize ⁻¹' Iic r := by
    ext z
    simp [rectangleStrip, realSize, not_lt]
  rw [hset, ← Measure.map_apply continuous_realSize.measurable measurableSet_Iic,
    sizeMarginal_of_intensity _ (stepMark_marginal hK)]
  change ((volume : Measure ℝ).restrict (Icc 0 1) (Iic r)).toReal = r
  have hI : Iic r ∩ Icc 0 1 = Icc 0 r := by
    ext x
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hr'⟩⟩
  rw [Measure.restrict_apply measurableSet_Iic, hI, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hr]

set_option maxHeartbeats 1000000 in
theorem stepApproximation : stepApproximationStatement := by
  classical
  intro μ B hμ
  let r (j : ℕ) : ℝ := 1 / ((j : ℝ) + 2)
  let d (j : ℕ) : ℝ := (r j) ^ 2
  have hr₀ (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hr₁ (j : ℕ) : r j < 1 := by
    dsimp [r]
    exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hra : Antitone r := by
    intro j k hjk
    have h : (j : ℝ) ≤ k := by exact_mod_cast hjk
    simpa only [r, one_div] using inv_anti₀ (show 0 < (j : ℝ) + 2 by positivity) (by linarith :
      (j : ℝ) + 2 ≤ (k : ℝ) + 2)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [r, Function.comp_def, Nat.cast_add, add_assoc, show (1 + 1 : ℝ) = 2 by norm_num] using h
  have hd₀ (j : ℕ) : 0 < d j := sq_pos_of_pos (hr₀ j)
  have hd : Tendsto d atTop (𝓝 0) := by simpa [d] using hr.pow 2
  choose A c hA hA0 hc₁ hc₂ hca using fun j =>
    exists_upperStep μ hμ (hr₀ j) (hr₁ j) (hd₀ j)
  choose P q hP hP0 hq hqd hproj hsupp using fun j =>
    exists_lowerStep B (hr₀ j) (hr₁ j).le (hd₀ j)
  let K (j : ℕ) (x : PartSize) := A j x * P j x
  have hK (j : ℕ) : IsIntervalStepMark (K j) := step_mul (hA j) (hP j)
  have hcMass (j : ℕ) : c j univ =
      ENNReal.ofReal (Real.log (1 / r j)) := by
    have h := Measure.map_apply (μ := c j) measurable_fst MeasurableSet.univ
    rw [hc₁, preimage_univ, Measure.restrict_apply_univ, ← sizeBand_toOne,
      sizeBand_mass (hr₀ j) (hr₁ j).le le_rfl] at h
    exact h.symm
  let (j : ℕ) : IsFiniteMeasure (c j) := ⟨(hcMass j).trans_lt ENNReal.ofReal_lt_top⟩
  have hdm : Tendsto (fun j => d j * (c j).real univ) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => mul_nonneg (hd₀ j).le measureReal_nonneg) (fun j => ?_) hr
    rw [Measure.real, hcMass, ENNReal.toReal_ofReal (Real.log_nonneg
      ((le_div_iff₀ (hr₀ j)).mpr (by simpa using (hr₁ j).le)))]
    calc
      _ ≤ d j * (1 / r j) := mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos (one_div_pos.mpr (hr₀ j))).trans (sub_le_self _ zero_le_one))
        (hd₀ j).le
      _ = r j := by dsimp [d]; field_simp [(hr₀ j).ne']
  let mA (w : Rectangle →ᵇ ℝ) (j : ℕ) :=
    weightImage w (NoiseDataSpec.sizeIntensity.restrict (sizeStrip (r j))) (stepRectangle (A j))
  let mP (w : Rectangle →ᵇ ℝ) (j : ℕ) :=
    weightImage w (NoiseDataSpec.sizeIntensity.restrict (sizeStrip (r j))ᶜ) (stepRectangle (P j))
  have hAp (w : Rectangle →ᵇ ℝ) (j : ℕ) : IsFiniteMeasure (mA w j) := by
    have hma : mA w j = weightImage w (c j) (stepRectangle (A j) ∘ Prod.fst) := by
      rw [weightImage_via_map w _ measurable_fst (measurable_stepRectangle (hA j)), hc₁]
    rw [hma]
    exact @Measure.isFiniteMeasure_map _ _ _ _ _ (finiteWeight (c j) _) _
  let (j : ℕ) : IsFiniteMeasure (mA sizeValue j) := hAp sizeValue j
  let (j : ℕ) : IsFiniteMeasure (mA angleSquare j) := hAp angleSquare j
  let : IsFiniteMeasure (weightImage sizeValue μ includePositive) := by
    rw [weightImage_size]
    exact sizeWeighted_finite hμ.1
  let : IsFiniteMeasure (weightImage angleSquare μ includePositive) :=
    ⟨by rw [weightImage_angle, squaredAngleMeasure_univ]; exact hμ.2⟩
  have hAl (w : Rectangle →ᵇ ℝ) [IsFiniteMeasure (weightImage w μ includePositive)]
      (hw₀ : ∀ z, 0 ≤ w z) {L : ℝ≥0} (hw : LipschitzWith L w) :
      WeakLimit (mA w) (weightImage w μ includePositive) :=
    weakLimit_upper_images w hw₀ hw hr hra hr₀ hd A hA c hc₁ hc₂ hca hdm
  have hmP (j : ℕ) : mP angleSquare j = squaredAngleMeasure (stepMarkMeasure (P j)) := by
    dsimp only [mP]
    rw [weightImage_step_restrict angleSquare _ (hP j) (r j), weightImage_angle]
    exact Measure.restrict_eq_self_of_ae_mem ((hsupp j).mono fun z hz => not_lt.mpr hz)
  let (j : ℕ) : IsFiniteMeasure (mP angleSquare j) := ⟨by
    have h := congrArg (fun m : Measure Angle => m univ) (hproj j)
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ] at h
    rw [hmP, h]
    exact measure_lt_top _ _⟩
  let (j : ℕ) : IsFiniteMeasure (mP sizeValue j) := by
    dsimp only [mP]
    rw [weightImage_step_restrict sizeValue _ (hP j) (r j), weightImage_size]
    let : IsFiniteMeasure (sizeWeighted (stepMarkMeasure (P j))) :=
      sizeWeighted_finite (stepMark_marginal (hP j))
    infer_instance
  have hPl : WeakLimit (mP angleSquare) ((B : Measure Angle).map atZero) := by
    rw [show mP angleSquare = (fun j => squaredAngleMeasure (stepMarkMeasure (P j))) from
      funext hmP]
    exact lower_angle_tendsto B
      (fun j => squaredAngleMeasure (stepMarkMeasure (P j))) hr (fun j => (hr₀ j).le)
      hd q hq (fun j θ => (hqd j θ).le) hproj hsupp
  have hPs : WeakLimit (mP sizeValue) 0 := by
    intro f
    simp only [integral_zero_measure]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun j => ‖f‖ * r j) (fun j => norm_nonneg _) (fun j => ?_) ?_
    · have hh := norm_integral_le_of_norm_le_const (μ := mP sizeValue j)
        (Eventually.of_forall f.norm_coe_le_norm)
      have hm : (mP sizeValue j).real univ = r j :=
        lower_sizeMass (hP j) (hr₀ j).le (hr₁ j).le
      simpa only [hm] using hh
    · simpa using hr.const_mul ‖f‖
  have hspl (w : Rectangle →ᵇ ℝ) (j : ℕ) :
      weightImage w (stepMarkMeasure (K j)) includePositive = mA w j + mP w j :=
    weightImage_step_mul w (hA j) (hP j) (r j) (hA0 j) (hP0 j)
  have hsq : WeakLimit (fun j => squaredAngleMeasure (stepMarkMeasure (K j)))
      (squaredAngleMeasure μ + (B : Measure Angle).map atZero) := by
    simpa only [← hspl, weightImage_angle] using
      weakLimit_add_images (hAl angleSquare angleSquare_nonneg angleSquare_lip) hPl
  have hsz : WeakLimit (fun j => sizeWeighted (stepMarkMeasure (K j))) (sizeWeighted μ) := by
    simpa only [← hspl, weightImage_size, add_zero] using
      weakLimit_add_images (hAl sizeValue sizeValue_nonneg sizeValue_lip) hPs
  let (j : ℕ) : IsFiniteMeasure (sizeWeighted (stepMarkMeasure (K j))) :=
    sizeWeighted_finite (stepMark_marginal (hK j))
  let : IsFiniteMeasure (sizeWeighted μ) := sizeWeighted_finite hμ.1
  let ξ (j : ℕ) : FiniteMeasure Rectangle := ⟨sizeWeighted (stepMarkMeasure (K j)), inferInstance⟩
  let ξ₀ : FiniteMeasure Rectangle := ⟨sizeWeighted μ, inferInstance⟩
  have hξ : Tendsto ξ atTop (𝓝 ξ₀) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr hsz
  have hstrip : ∀ ε > 0, WeakLimit (fun j => ambientStrip (stepMarkMeasure (K j)) ε)
      (ambientStrip μ ε) := by
    intro ε hε
    have h := ambientStrip_tendsto hξ ε hε
      (ξ_fiber_null ξ₀ (sizeMarginal_of_intensity μ hμ.1) ε)
    simpa only [ξ, ξ₀, FiniteMeasure.toMeasure_mk, unweight_sizeWeighted] using h
  let (j : ℕ) : IsFiniteMeasure (squaredAngleMeasure (stepMarkMeasure (K j))) := by
    rw [← weightImage_angle, hspl]
    infer_instance
  have hmass : Tendsto (fun j => (squaredAngleMeasure (stepMarkMeasure (K j))).real univ)
      atTop (𝓝 ((squaredAngleMeasure μ + (B : Measure Angle).map atZero).real univ)) := by
    simpa only [BoundedContinuousFunction.coe_one, Pi.one_apply, integral_const, smul_eq_mul,
      mul_one] using hsq (1 : Rectangle →ᵇ ℝ)
  obtain ⟨C, hC⟩ := hmass.bddAbove_range
  have hbound (j : ℕ) : stepEnergy (K j) ≤ (Real.toNNReal C : ℝ≥0∞) := by
    change NoiseDataSpec.angleEnergy (stepMarkMeasure (K j)) ≤ _
    rw [← squaredAngleMeasure_univ, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal,
      ← ENNReal.ofReal_toReal (measure_ne_top (squaredAngleMeasure (stepMarkMeasure (K j))) univ)]
    · exact ENNReal.ofReal_le_ofReal (hC (mem_range_self j))
    · exact measureReal_nonneg.trans (hC (mem_range_self j))
  obtain ⟨γ, φ, hφ, hγ⟩ := CompactSpace.tendsto_subseq (fun j => noiseRotation (stepMarkMeasure (K j)))
  refine ⟨K ∘ φ, γ, fun j => hK (φ j), ⟨Real.toNNReal C, fun j => hbound (φ j)⟩,
    hμ, ?_, ?_, hγ⟩
  · exact fun ε hε f => (hstrip ε hε f).comp hφ.tendsto_atTop
  · exact fun f => (hsq f).comp hφ.tendsto_atTop

private theorem rotatedNoiseLaw_rotate (v γ : Circle) (J : ProbabilityMeasure Circle)
    (κ : Kernel PartSize Angle) [IsMarkovKernel κ] (Q : MarkedPartition → ℝ)
    (hQ : IsCompensatedPartitionSum μ 1 κ Q) :
    rotateLaw v (rotatedNoiseLaw γ J κ Q) = rotatedNoiseLaw (v * γ) J κ Q := by
  let ν := (markedPartitionLaw 1 κ : Measure MarkedPartition)
  let M := (J : Measure Circle).prod ν
  let f : Circle × MarkedPartition → Circle := fun a => γ * a.1 * Circle.exp (Q a.2)
  have hs : AEMeasurable (Prod.snd : Circle × MarkedPartition → MarkedPartition) M :=
    measurable_snd.aemeasurable
  have hmap : M.map Prod.snd = ν := by simp [M]
  have hqm : AEMeasurable (fun a : Circle × MarkedPartition => Q a.2) M := by
    have h : AEMeasurable Q ν := hQ.1.aemeasurable
    rw [← hmap] at h
    exact h.comp_aemeasurable hs
  have he : Measurable Circle.exp := Circle.exp.continuous.measurable
  have hf : AEMeasurable f M :=
    (measurable_const.mul measurable_fst).aemeasurable.mul (he.comp_aemeasurable hqm)
  have hv : Measurable (fun z : Circle => v * z) := measurable_const.mul measurable_id
  apply ProbabilityMeasure.toMeasure_injective
  change (M.map f).map (fun z => v * z) = _
  rw [AEMeasurable.map_map_of_aemeasurable hv.aemeasurable hf]
  congr 1
  funext a
  simp [f, mul_assoc]

private theorem representedNoise_of_stepApproximation (approx : stepApproximationStatement) :
    representedNoiseMemCircleNoiseStatement := by
  intro ρ hρ
  obtain ⟨μ, B, γ, κ, hκinst, Q, J, hμ, hκ, hQ, hJ, rfl⟩ := hρ
  let := hκinst
  obtain ⟨K, v, hK, hE, hlim⟩ := approx μ B hμ
  have h := stepMarkedLimit K hK hE μ B v hlim κ Q J hκ hQ hJ
  have hm : rotatedNoiseLaw v J κ Q ∈ circleNoise := by
    exact mem_closure_of_tendsto h (Eventually.of_forall fun j => ⟨K j, hK j, rfl⟩)
  have hr := rotateLawMemCircleNoise (γ * v⁻¹) _ hm
  simpa [rotatedNoiseLaw_rotate (γ * v⁻¹) v J κ Q hQ, mul_assoc] using hr

theorem representedNoiseMemCircleNoise : representedNoiseMemCircleNoiseStatement :=
  representedNoise_of_stepApproximation stepApproximation

end

end ComplexShiftLimits
