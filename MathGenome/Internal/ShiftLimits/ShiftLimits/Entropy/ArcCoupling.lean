import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcCoupling
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.CodingError
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.BinaryConcavity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.CodingError
open MeasureTheory Set
open scoped ENNReal symmDiff

namespace ShiftLimits

noncomputable section

open ArcCouplingSpec

local notation "haar" => (ProcessSpec.circleHaar : Measure Circle)

open private haar_isHaar circleExp_measurePreserving continuous_circleExp
  measurableSet_halfOpenArc mem_translatedArc_iff from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity

private theorem circleExp_add_turns (s t : ℝ) :
    circleExp (s + t) = circleExp s * circleExp t := by
  unfold circleExp ProcessSpec.circleExp
  rw [mul_add, Circle.exp_add]

private theorem circleExp_interval_translate (a b : ℝ) :
    circleExp '' Ico a (a + b) = (fun x => circleExp a * x) '' halfOpenArc b := by
  ext z
  change (∃ y ∈ Ico a (a + b), circleExp y = z) ↔
    ∃ v ∈ circleExp '' Ico 0 b, circleExp a * v = z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨circleExp (y - a), ⟨y - a, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩, ?_⟩
    rw [← circleExp_add_turns]
    congr 1
    ring
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨a + y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, circleExp_add_turns a y⟩

private theorem haar_short_arc (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) :
    (haar).real (halfOpenArc b) = b := by
  rcases hb.eq_or_lt with rfl | hb
  · simp [halfOpenArc, ArcSpec.halfOpenArc]
  let D : Set ℝ := Ioc (-1 / 4) (-1 / 4 + 1)
  have hsub : Ico (0 : ℝ) b ⊆ D := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hinj : InjOn circleExp D := by
    intro x hx y hy hxy
    have heq (t : ℝ) : circleExp t = AddCircle.toCircle (t : UnitAddCircle) := by
      simp [circleExp, ProcessSpec.circleExp, AddCircle.toCircle_apply_mk]
    simp_rw [heq] at hxy
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hx hy).mp
      (AddCircle.injective_toCircle one_ne_zero hxy)
  have hpre : circleExp ⁻¹' halfOpenArc b ∩ D = Ico 0 b := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      exact hinj (hsub hy) hx hyx ▸ hy
    · intro hx
      exact ⟨mem_image_of_mem _ hx, hsub hx⟩
  change (haar (halfOpenArc b)).toReal = b
  rw [← circleExp_measurePreserving.map_eq, Measure.map_apply continuous_circleExp.measurable
    (measurableSet_halfOpenArc hb), Measure.restrict_apply
      ((measurableSet_halfOpenArc hb).preimage continuous_circleExp.measurable)]
  change (volume (circleExp ⁻¹' halfOpenArc b ∩ D)).toReal = b
  rw [hpre, Real.volume_Ico]
  simp [ENNReal.toReal_ofReal hb.le]

private theorem haar_exp_interval (a b : ℝ) (hb : 0 ≤ b - a) (hb' : b - a ≤ 1 / 2) :
    (haar).real (circleExp '' Ico a b) = b - a := by
  rcases hb.eq_or_lt with he | hp
  · have : a = b := by linarith
    subst b
    simp
  let e := MeasurableEquiv.mulLeft (circleExp a)
  have hpres : MeasurePreserving e haar haar := measurePreserving_mul_left haar _
  have hei : circleExp '' Ico a b = e '' halfOpenArc (b - a) := by
    change _ = (fun x => circleExp a * x) '' _
    convert circleExp_interval_translate a (b - a) using 3
    ring
  rw [hei]
  refine (congrArg ENNReal.toReal ?_).trans (haar_short_arc _ hb hb')
  calc
    haar (e '' halfOpenArc (b - a)) = (Measure.map e haar) (e '' halfOpenArc (b - a)) :=
      congrArg (fun μ : Measure Circle => μ _) hpres.map_eq.symm
    _ = haar (halfOpenArc (b - a)) := by
      rw [Measure.map_apply e.measurable
        (e.measurableSet_image.mpr (measurableSet_halfOpenArc hp)), e.injective.preimage_image]

/-- The two end strips cover the disagreements even after projecting to the circle. -/
private theorem arc_interval_disagreement (α t : ℝ) :
    ((circleExp '' Ico 0 α) ∆ (circleExp '' Ico t (t + α))) ⊆
      (circleExp '' Ico (min 0 t) (max 0 t)) ∪
      (circleExp '' Ico (min α (t + α)) (max α (t + α))) := by
  intro z hz
  rcases hz with ⟨⟨x, hx, rfl⟩, hn⟩ | ⟨⟨x, hx, rfl⟩, hn⟩
  · have hn' : x ∉ Ico t (t + α) := fun h => hn (mem_image_of_mem _ h)
    by_cases ht : x < t
    · exact Or.inl (mem_image_of_mem _ ⟨(min_le_left _ _).trans hx.1,
        ht.trans_le (le_max_right _ _)⟩)
    · exact Or.inr (mem_image_of_mem _ ⟨(min_le_right _ _).trans
        (le_of_not_gt fun h => hn' ⟨le_of_not_gt ht, h⟩), hx.2.trans_le (le_max_left _ _)⟩)
  · have hn' : x ∉ Ico 0 α := fun h => hn (mem_image_of_mem _ h)
    by_cases ht : x < 0
    · exact Or.inl (mem_image_of_mem _ ⟨(min_le_right _ _).trans hx.1,
        ht.trans_le (le_max_left _ _)⟩)
    · exact Or.inr (mem_image_of_mem _ ⟨(min_le_left _ _).trans
        (le_of_not_gt fun h => hn' ⟨le_of_not_gt ht, h⟩), hx.2.trans_le (le_max_right _ _)⟩)

private theorem haar_arc_disagreement (α : ℝ) (hα : ArcSpec.IsArcLength α) (z w : Circle) :
    (haar).real {u | ¬ (z ∈ translatedArc α u ↔ w ∈ translatedArc α u)} ≤
      2 * angularDistance z w := by
  classical
  let t := Complex.arg (↑(z / w) : ℂ) / (2 * Real.pi)
  have hpos : 0 < 2 * Real.pi := by positivity
  have ht : |t| ≤ 1 / 2 := by
    dsimp [t]
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    convert Complex.abs_arg_le_pi ((z : ℂ) / (w : ℂ)) using 1
    ring
  have he : circleExp t = z / w := by
    unfold circleExp ProcessSpec.circleExp
    rw [mul_div_cancel₀ _ hpos.ne']
    exact Circle.exp_arg _
  let e := MeasurableEquiv.divLeft z
  have hep : MeasurePreserving e haar haar := Measure.measurePreserving_div_left haar z
  have hset : {u | ¬ (z ∈ translatedArc α u ↔ w ∈ translatedArc α u)} =
      e ⁻¹' (halfOpenArc α ∆ (circleExp '' Ico t (t + α))) := by
    ext u
    have h1 : z ∈ translatedArc α u ↔ e u ∈ halfOpenArc α := by
      rw [mem_translatedArc_iff]
      change u⁻¹ * z ∈ halfOpenArc α ↔ z / u ∈ halfOpenArc α
      rw [div_eq_mul_inv, mul_comm z]
    have h2 : w ∈ translatedArc α u ↔ e u ∈ circleExp '' Ico t (t + α) := by
      rw [mem_translatedArc_iff, circleExp_interval_translate, he]
      have hprod : (z / w) * (u⁻¹ * w) = e u := by
        change (z / w) * (u⁻¹ * w) = z / u
        calc
          _ = (z * u⁻¹) * (w⁻¹ * w) := by simp only [div_eq_mul_inv]; ac_rfl
          _ = _ := by simp [div_eq_mul_inv]
      constructor
      · exact fun h => ⟨_, h, hprod⟩
      · rintro ⟨x, hx, hx'⟩
        exact (mul_left_cancel (hx'.trans hprod.symm)) ▸ hx
    simp only [mem_ofPred_eq, h1, h2, mem_preimage, mem_symmDiff]
    tauto
  have hmeas : MeasurableSet (halfOpenArc α ∆ (circleExp '' Ico t (t + α))) := by
    rw [circleExp_interval_translate]
    exact (measurableSet_halfOpenArc hα.2.1).symmDiff
      ((MeasurableEquiv.mulLeft (circleExp t)).measurableSet_image.mpr
        (measurableSet_halfOpenArc hα.2.1))
  rw [hset, Measure.real, ← Measure.map_apply hep.measurable hmeas, hep.map_eq]
  change (haar).real ((circleExp '' Ico 0 α) ∆ (circleExp '' Ico t (t + α))) ≤ _
  have hlen₁ : max 0 t - min 0 t = |t| := by
    rcases le_total 0 t with h | h
    · simp [max_eq_right h, min_eq_left h, abs_of_nonneg h]
    · simp [max_eq_left h, min_eq_right h, abs_of_nonpos h]
  have hlen₂ : max α (t + α) - min α (t + α) = |t| := by
    rcases le_total 0 t with h | h
    · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_of_nonneg h]
      ring
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_of_nonpos h]
      ring
  refine (measureReal_mono (arc_interval_disagreement α t)).trans
    ((measureReal_union_le _ _).trans ?_)
  rw [haar_exp_interval _ _ (by rw [hlen₁]; positivity) (hlen₁ ▸ ht),
    haar_exp_interval _ _ (by rw [hlen₂]; positivity) (hlen₂ ▸ ht), hlen₁, hlen₂]
  have ht' : angularDistance z w = |t| := by
    change _ = |Complex.arg (↑(z / w) : ℂ) / (2 * Real.pi)|
    rw [abs_div, abs_of_pos hpos]
    rfl
  rw [ht']
  linarith

private theorem measurable_angularDistance :
    Measurable (fun p : Circle × Circle => angularDistance p.1 p.2) := by
  change Measurable (fun p : Circle × Circle =>
    |Complex.arg (↑(p.1 / p.2) : ℂ)| / (2 * Real.pi))
  have hcont : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have harg : Measurable (fun p : Circle × Circle => Complex.arg (↑(p.1 / p.2) : ℂ)) :=
    Complex.measurable_arg.comp (hcont.measurable.comp (measurable_fst.div measurable_snd))
  exact (continuous_abs.measurable.comp harg).div_const _

private theorem measurable_angularDistance_pair {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → Circle} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun x => angularDistance (X x) (Y x)) := by
  change Measurable ((fun p : Circle × Circle => angularDistance p.1 p.2) ∘
    (fun x => (X x, Y x)))
  exact measurable_angularDistance.comp (hX.prodMk hY)

private theorem angularDistance_mem (z w : Circle) :
    angularDistance z w ∈ Icc 0 (1 / 2 : ℝ) := by
  change |Complex.arg (↑(z / w) : ℂ)| / (2 * Real.pi) ∈ Icc 0 (1/2 : ℝ)
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
  convert Complex.abs_arg_le_pi (↑(z / w) : ℂ) using 1
  ring

private theorem integrable_of_mem_interval {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {a b : ℝ}
    (hf : Measurable f) (hb : ∀ x, f x ∈ Icc a b) : Integrable f μ := by
  refine (integrable_const (max (-a) b)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hb x).1, le_max_left (-a) b],
    (hb x).2.trans (le_max_right _ _)⟩

private theorem integrable_angularDistance {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → Circle}
    (hX : Measurable X) (hY : Measurable Y) :
    Integrable (fun x => angularDistance (X x) (Y x)) μ :=
  integrable_of_mem_interval (μ := μ) (f := fun x => angularDistance (X x) (Y x))
    (a := 0) (b := 1 / 2) (measurable_angularDistance_pair hX hY)
    (fun x => angularDistance_mem (X x) (Y x))

private def arcError {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (α : ℝ) (X Y : Ω → Circle) (u : Circle) : ℝ :=
  μ.real {x | ¬ (X x ∈ translatedArc α u ↔ Y x ∈ translatedArc α u)}

private theorem arcError_average {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {α : ℝ} (hα : ArcSpec.IsArcLength α)
    {X Y : Ω → Circle} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (arcError μ α X Y) ∧
      (∫ u, arcError μ α X Y u ∂haar) ≤ 2 * ∫ x, angularDistance (X x) (Y x) ∂μ := by
  let S : Set (Circle × Ω) :=
    {p | ¬ (X p.2 ∈ translatedArc α p.1 ↔ Y p.2 ∈ translatedArc α p.1)}
  have hS : MeasurableSet S := by
    have hx := (measurable_arc_hit α hα).preimage
      (measurable_fst.prodMk (hX.comp measurable_snd))
    have hy := (measurable_arc_hit α hα).preimage
      (measurable_fst.prodMk (hY.comp measurable_snd))
    convert hx.symmDiff hy using 1
    ext p
    simp only [S, mem_ofPred_eq, mem_symmDiff, mem_preimage]
    tauto
  let f : Circle → Ω → ℝ := fun u x => S.indicator 1 (u, x)
  have hi : Integrable (Function.uncurry f) ((haar).prod μ) :=
    (integrable_const (1 : ℝ)).indicator hS
  have hu (u : Circle) : (∫ x, f u x ∂μ) = arcError μ α X Y u := by
    change (∫ x, (Prod.mk u ⁻¹' S).indicator (1 : Ω → ℝ) x ∂μ) = _
    exact integral_indicator_one (hS.preimage (measurable_const.prodMk measurable_id))
  have hx (x : Ω) : (∫ u, f u x ∂haar) =
      (haar).real {u | ¬ (X x ∈ translatedArc α u ↔ Y x ∈ translatedArc α u)} := by
    change (∫ u, ((fun u => (u, x)) ⁻¹' S).indicator (1 : Circle → ℝ) u ∂haar) = _
    exact integral_indicator_one (hS.preimage (measurable_id.prodMk measurable_const))
  constructor
  · have hf : Measurable (Function.uncurry f) := measurable_const.indicator hS
    simpa only [hu] using (hf.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  · simp_rw [← hu]
    rw [integral_integral_swap hi]
    simp_rw [hx]
    rw [← integral_const_mul]
    exact integral_mono (by simpa only [Function.uncurry, hx] using hi.integral_prod_right)
      ((integrable_angularDistance hX hY).const_mul 2)
      (fun x => haar_arc_disagreement α hα (X x) (Y x))

open private letterEntropyBits_sum exists_negMulLog_bound from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity

private theorem letterEntropyBits_map {Ω B D : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace D] [MeasurableSingletonClass D] [Fintype D]
    (μ : ProbabilityMeasure Ω) {f : Ω → B} {g : B → D}
    (hf : Measurable f) (hg : Measurable g) :
    EntropySpec.letterEntropyBits (μ.map f : Measure B) g =
      EntropySpec.letterEntropyBits (μ : Measure Ω) (g ∘ f) := by
  rw [letterEntropyBits_sum, letterEntropyBits_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  exact congrArg ENNReal.toReal (μ.map_apply' hf.aemeasurable
    (hg (measurableSet_singleton b)))

private theorem integrable_arc_word_entropies (α : ℝ) (hα : ArcSpec.IsArcLength α)
    {m : ℕ} (μ : ProbabilityMeasure (Fin m → Circle))
    [IsFiniteMeasure (arcWordHaar m)] :
    Integrable (fun u => EntropySpec.letterEntropyBits (μ : Measure (Fin m → Circle))
      (arcWordBits α u)) (arcWordHaar m) := by
  obtain ⟨C, hC⟩ := exists_negMulLog_bound
  refine (integrable_const ((Fintype.card (Fin m → Bool) : ℝ) * C / Real.log 2)).mono'
    (((measurable_arc_word_entropy_integrand α hα m).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun u => by
    rw [letterEntropyBits_sum, norm_div, Real.norm_eq_abs (Real.log 2),
      abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_le_sum fun _ _ => hC _ ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩).trans_eq
      (by simp)

private theorem integrable_binary_cost {T : Type*} [MeasurableSpace T]
    {ν : Measure T} [IsFiniteMeasure ν] {d : T → ℝ} (hd : Measurable d)
    (hmem : ∀ x, d x ∈ Icc 0 1) :
    Integrable (fun x => EntropySpec.binaryEntropy (d x)) ν := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    continuous_binaryEntropy.norm.continuousOn (K := Icc (0 : ℝ) 1)
  exact (integrable_const C).mono'
    (continuous_binaryEntropy.measurable.comp hd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC (mem_image_of_mem _ (hmem x)))

/-- Average the binary correction bound over the independent Haar starts. -/
theorem arcWordEntropyCoupling_conditional
    (coding : CodingErrorSpec.binaryWordCodingErrorStatement.{0})
    (average : CodingErrorSpec.averageCodingCostStatement.{0}) :
    arcWordEntropyCouplingStatement := by
  classical
  intro α hα m P hδ
  let μ := (P : Measure ((Fin m → Circle) × (Fin m → Circle)))
  let ν := arcWordHaar m
  let : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin m => haar))
  let X (u : Fin m → Circle) := arcWordBits α u ∘
    (Prod.fst : (Fin m → Circle) × (Fin m → Circle) → (Fin m → Circle))
  let Y (u : Fin m → Circle) := arcWordBits α u ∘
    (Prod.snd : (Fin m → Circle) × (Fin m → Circle) → (Fin m → Circle))
  let d (u : Fin m → Circle) := CodingErrorSpec.meanWordError μ (X u) (Y u)
  let q (i : Fin m) := arcError μ α (fun w => w.1 i) (fun w => w.2 i)
  have hq (i : Fin m) := arcError_average μ hα
    ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  have hdeq (u : Fin m → Circle) : d u = (∑ i : Fin m, q i (u i)) / m := by
    unfold d CodingErrorSpec.meanWordError
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change μ.real {w | X u w i ≠ Y u w i} =
      μ.real {w | ¬ (w.1 i ∈ translatedArc α (u i) ↔ w.2 i ∈ translatedArc α (u i))}
    congr 1
    ext w
    change (decide (w.1 i ∈ translatedArc α (u i)) ≠
      decide (w.2 i ∈ translatedArc α (u i))) ↔ _
    simp
  have hqmem (i : Fin m) (u : Circle) : q i u ∈ Icc 0 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hd : Measurable d := by
    rw [funext hdeq]
    exact (Finset.measurable_fun_sum _ fun i _ =>
      (hq i).1.comp (measurable_pi_apply i)).div_const _
  have hdmem (u : Fin m → Circle) : d u ∈ Icc 0 1 := by
    rw [hdeq]
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hqmem i _).1) (by positivity), ?_⟩
    apply div_le_one_of_le₀ _ (by positivity)
    calc
      ∑ i : Fin m, q i (u i) ≤ ∑ _ : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => (hqmem i _).2
      _ = m := by simp
  have hiq (i : Fin m) : Integrable (q i) haar :=
    integrable_of_mem_interval (hq i).1 (hqmem i)
  have hpi (i : Fin m) : MeasurePreserving (fun u : Fin m → Circle => u i) ν haar :=
    measurePreserving_eval (fun _ : Fin m => haar) i
  have hmean : (∫ u, d u ∂ν) ≤ 2 * meanAngularDistance P := by
    simp_rw [hdeq]
    have heval (i : Fin m) : (∫ u, q i (u i) ∂ν) = ∫ u, q i u ∂haar := by
      have hq' : AEStronglyMeasurable (q i) (ν.map fun u => u i) := by
        rw [(hpi i).map_eq]
        exact (hiq i).aestronglyMeasurable
      rw [← integral_map (hpi i).measurable.aemeasurable hq', (hpi i).map_eq]
    have hint (i : Fin m) : Integrable (fun u => q i (u i)) ν :=
      (hpi i).integrable_comp_of_integrable (hiq i)
    rw [integral_div, integral_finsetSum _ (fun i _ => hint i)]
    simp_rw [heval]
    unfold meanAngularDistance
    rw [← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (hq i).2) (by positivity)
  have hmean0 : 0 ≤ ∫ u, d u ∂ν := integral_nonneg fun u => (hdmem u).1
  have hmean1 : 2 * meanAngularDistance P ≤ 1 / 2 := by linarith
  have hcost := average ν hd.aemeasurable (Filter.Eventually.of_forall hdmem) 0
  simp only [mul_zero, add_zero] at hcost
  have hmono : EntropySpec.binaryEntropy (∫ u, d u ∂ν) ≤
      EntropySpec.binaryEntropy (2 * meanAngularDistance P) :=
    binaryEntropy_monotoneOn ⟨hmean0, hmean.trans hmean1⟩
      ⟨hmean0.trans hmean, hmean1⟩ hmean
  let H₁ (u : Fin m → Circle) := EntropySpec.letterEntropyBits
    (P.map Prod.fst : Measure (Fin m → Circle)) (arcWordBits α u)
  let H₂ (u : Fin m → Circle) := EntropySpec.letterEntropyBits
    (P.map Prod.snd : Measure (Fin m → Circle)) (arcWordBits α u)
  have hfixed (u : Fin m → Circle) : |H₁ u - H₂ u| ≤
      m * EntropySpec.binaryEntropy (d u) := by
    have hpair : Measurable (fun w : Fin m → Circle => (u, w)) :=
      measurable_const.prodMk measurable_id
    have hbit : Measurable (arcWordBits α u) :=
      (measurable_arc_word_bits α hα m).comp hpair
    simp only [H₁, H₂, letterEntropyBits_map P measurable_fst hbit,
      letterEntropyBits_map P measurable_snd hbit]
    exact (coding μ (hbit.comp measurable_fst) (hbit.comp measurable_snd)).2
  have hH₁ : Integrable H₁ ν := integrable_arc_word_entropies α hα (P.map Prod.fst)
  have hH₂ : Integrable H₂ ν := integrable_arc_word_entropies α hα (P.map Prod.snd)
  change |(∫ u, H₁ u ∂ν) - (∫ u, H₂ u ∂ν)| ≤ _
  rw [← integral_sub hH₁ hH₂]
  calc
    _ ≤ ∫ u, |H₁ u - H₂ u| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ u, (m : ℝ) * EntropySpec.binaryEntropy (d u) ∂ν :=
      integral_mono (hH₁.sub hH₂).abs ((integrable_binary_cost hd hdmem).const_mul _) hfixed
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hcost.trans hmono) (by positivity)

/-- Apply the word bound at length one after the common rotation. -/
theorem arcEntropySharedRotationCoupling_conditional
    (coding : CodingErrorSpec.binaryWordCodingErrorStatement.{0})
    (average : CodingErrorSpec.averageCodingCostStatement.{0}) :
    arcEntropySharedRotationCouplingStatement := by
  intro α hα P
  dsimp only
  intro hδ
  let X (w : Circle × Circle × Circle) := w.1 * w.2.2
  let Y (w : Circle × Circle × Circle) := w.2.1 * w.2.2
  let g (w : Circle × Circle × Circle) : (Fin 1 → Circle) × (Fin 1 → Circle) :=
    (fun _ => X w, fun _ => Y w)
  have hX : Measurable X := measurable_fst.mul (measurable_snd.comp measurable_snd)
  have hY : Measurable Y :=
    (measurable_fst.comp measurable_snd).mul (measurable_snd.comp measurable_snd)
  have hg : Measurable g :=
    (measurable_pi_iff.mpr fun _ => hX).prodMk (measurable_pi_iff.mpr fun _ => hY)
  let Q := P.map g
  have hdist : meanAngularDistance Q =
      ∫ w, angularDistance w.1 w.2.1 ∂(P : Measure (Circle × Circle × Circle)) := by
    unfold meanAngularDistance
    rw [Fin.sum_univ_one]
    simp only [Nat.cast_one, div_one, Q, ProbabilityMeasure.toMeasure_map]
    have hzero : Measurable (fun w : Fin 1 → Circle => w 0) := measurable_pi_apply _
    have ha : Measurable (fun w : (Fin 1 → Circle) × (Fin 1 → Circle) => w.1 0) :=
      hzero.comp measurable_fst
    have hb : Measurable (fun w : (Fin 1 → Circle) × (Fin 1 → Circle) => w.2 0) :=
      hzero.comp measurable_snd
    have hmeas := measurable_angularDistance_pair ha hb
    rw [integral_map hg.aemeasurable hmeas.aestronglyMeasurable]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => by
      change angularDistance (X w) (Y w) = angularDistance w.1 w.2.1
      unfold X Y angularDistance ArcSpec.angularDistance
      rw [mul_div_mul_right_eq_div]
  have hword := arcWordEntropyCoupling_conditional coding average α hα Q (by rwa [hdist])
  have hfst : ((Q.map Prod.fst).map fun w => w (0 : Fin 1)) = P.map X := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Q, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst hg,
      Measure.map_map (measurable_pi_apply _) (measurable_fst.comp hg)]
    rfl
  have hsnd : ((Q.map Prod.snd).map fun w => w (0 : Fin 1)) = P.map Y := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Q, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd hg,
      Measure.map_map (measurable_pi_apply _) (measurable_snd.comp hg)]
    rfl
  rw [arc_word_entropy_one α hα, arc_word_entropy_one α hα, hfst, hsnd, hdist] at hword
  simpa only [Nat.cast_one, one_mul] using hword

end

end ShiftLimits

theorem _root_.«ShiftLimits».«arcEntropySharedRotationCoupling» : _root_.«ShiftLimits».«ArcCouplingSpec».«arcEntropySharedRotationCouplingStatement» :=
  @_root_.«ShiftLimits».«arcEntropySharedRotationCoupling_conditional» (@_root_.«ShiftLimits».«binaryWordCodingError».{0}) (@_root_.«ShiftLimits».«averageCodingCost».{0})
theorem _root_.«ShiftLimits».«arcWordEntropyCoupling» : _root_.«ShiftLimits».«ArcCouplingSpec».«arcWordEntropyCouplingStatement» :=
  @_root_.«ShiftLimits».«arcWordEntropyCoupling_conditional» (@_root_.«ShiftLimits».«binaryWordCodingError».{0}) (@_root_.«ShiftLimits».«averageCodingCost».{0})
