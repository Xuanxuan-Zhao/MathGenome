import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.DuplicatedSigns
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Structure
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcExamples
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate
import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ShiftLimits.DuplicatedSigns

noncomputable section

abbrev fairBit := DuplicatedSignsSpec.fairBit
abbrev sampleLaw := DuplicatedSignsSpec.sampleLaw
abbrev pairIndex := DuplicatedSignsSpec.pairIndex
abbrev sign := DuplicatedSignsSpec.sign
abbrev samplePath := DuplicatedSignsSpec.samplePath
abbrev law := DuplicatedSignsSpec.law

private abbrev Sample := DuplicatedSignsSpec.Sample
private abbrev bits : Measure (Path Bool) := iid fairBit

@[fun_prop]
theorem measurable_sign : Measurable sign := measurable_of_countable _

@[fun_prop]
theorem measurable_samplePath : Measurable samplePath := by
  apply measurable_pi_iff.mpr
  intro i
  have h (o : Bool) : Measurable (fun x : Sample => sign (x.2 (pairIndex o i))) :=
    measurable_sign.comp ((measurable_pi_apply _).comp measurable_snd)
  have he : (fun p : Sample => samplePath p i) =
      fun p => if p.1 = true then sign (p.2 (pairIndex true i))
        else sign (p.2 (pairIndex false i)) := by
    funext p
    rcases p with ⟨o, x⟩
    cases o <;> rfl
  rw [he]
  exact (h true).ite (measurable_fst (measurableSet_singleton true)) (h false)

private theorem fairBit_eq :
    (fairBit : Measure Bool) = (1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true := by
  change bernoulliMeasure false true ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩ = _
  rw [bernoulliMeasure_def]
  have h₁ : unitInterval.toNNReal ⟨1 / 2, by constructor <;> norm_num⟩ = (1 / 2 : ℝ≥0) := by
    ext
    simp
  have h₂ : unitInterval.toNNReal (unitInterval.symm ⟨1 / 2, by constructor <;> norm_num⟩) =
      (1 / 2 : ℝ≥0) := by
    ext
    norm_num
  rw [h₁, h₂]
  change ((↑(1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false + (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true) = _
  have hc : (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by norm_num
  rw [hc]

private theorem fairBit_singleton (b : Bool) : (fairBit : Measure Bool) {b} = 1 / 2 := by
  cases b <;> simp [fairBit_eq, smul_eq_mul]

private theorem law_toMeasure :
    (law : Measure (Path Circle)) =
      (1 / 2 : ℝ≥0∞) • bits.map (fun x => samplePath (false, x)) +
      (1 / 2 : ℝ≥0∞) • bits.map (fun x => samplePath (true, x)) := by
  change ((fairBit : Measure Bool).prod bits).map samplePath = _
  rw [fairBit_eq, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.dirac_prod, Measure.dirac_prod, Measure.map_add _ _ measurable_samplePath,
    Measure.map_smul, Measure.map_smul, Measure.map_map measurable_samplePath (by fun_prop),
    Measure.map_map measurable_samplePath (by fun_prop)]
  all_goals try exact measurable_samplePath.aemeasurable
  rfl

private theorem shift_false (x : Path Bool) : shift (samplePath (false, x)) =
    samplePath (true, x) := by
  funext i
  change sign (x (pairIndex false (i + 1))) = sign (x (pairIndex true i))
  congr 2
  simp [pairIndex, DuplicatedSignsSpec.pairIndex]

private theorem shift_true (x : Path Bool) : shift (samplePath (true, x)) =
    samplePath (false, shift x) := by
  funext i
  change sign (x (pairIndex true (i + 1))) = sign (x (pairIndex false i + 1))
  congr 2
  simp [pairIndex, DuplicatedSignsSpec.pairIndex]
  omega

theorem stationary : DuplicatedSignsSpec.stationaryStatement := by
  change Stationary law
  rw [stationary_iff_measurePreserving]
  refine ⟨measurable_shift, ?_⟩
  rw [law_toMeasure, Measure.map_add _ _ measurable_shift, Measure.map_smul, Measure.map_smul]
  have h (o : Bool) : Measurable (fun x : Path Bool => samplePath (o, x)) :=
    measurable_samplePath.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_map measurable_shift (h false), Measure.map_map measurable_shift (h true)]
  simp only [Function.comp_def, shift_false, shift_true]
  rw [← Function.comp_def (fun x : Path Bool => samplePath (false, x)) shift,
      ← Measure.map_map (h false) measurable_shift,
      ((stationary_iff_measurePreserving _).mp (stationary_iid fairBit)).map_eq, add_comm]
  all_goals exact measurable_shift.aemeasurable

private theorem bits_indep : iIndepFun (fun (j : ℤ) (x : Path Bool) => x j) bits :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

private theorem firstSignFreshAux (o : Bool) (i : ℤ) (hi : pairIndex o (i - 1) ≠ pairIndex o i) :
    IndepFun (fun x : Path Bool => x (pairIndex o i))
      (fun (x : Path Bool) (j : {j : ℤ // j < i}) => samplePath (o, x) j) bits := by
  let S : Set ℤ := {pairIndex o i}
  let T : Set ℤ := Set.range (fun j : {j : ℤ // j < i} => pairIndex o j)
  have hdis : Disjoint S T := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨j, hj⟩
    have hj' := j.property
    cases o <;> simp [pairIndex, DuplicatedSignsSpec.pairIndex] at hi hj <;> omega
  have h := bits_indep.indepFun_set S T hdis (fun k => measurable_pi_apply k)
  let select : (S → Bool) → Bool := fun x => x ⟨pairIndex o i, rfl⟩
  let decode (x : T → Bool) (j : {j : ℤ // j < i}) :=
    sign (x ⟨pairIndex o j, ⟨j, rfl⟩⟩)
  have hs : Measurable select := measurable_pi_apply _
  have hd : Measurable decode :=
    measurable_pi_iff.mpr fun _ => measurable_sign.comp (measurable_pi_apply _)
  exact h.comp hs hd

theorem firstSignFresh : DuplicatedSignsSpec.firstSignFreshStatement :=
  firstSignFreshAux

private theorem eval_mass (j : ℤ) (b : Bool) :
    bits ((fun x : Path Bool => x j) ⁻¹' {b}) = 1 / 2 := by
  rw [← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton b)]
  exact (congrArg (fun μ : ProbabilityMeasure Bool => (μ : Measure Bool) {b})
    (marginal_iid fairBit j)).trans (fairBit_singleton b)

private theorem ae_tail_occurs (k : ℤ) (b : Bool) :
    ∀ᵐ x ∂bits, ∃ n : ℕ, x (k - n) = b := by
  let f (n : ℕ) (x : Path Bool) := x (k - n)
  let s (n : ℕ) := f n ⁻¹' {b}
  have hs (n : ℕ) : MeasurableSet (s n) :=
    measurable_pi_apply _ (measurableSet_singleton b)
  have hi : iIndepFun f bits :=
    bits_indep.precomp (g := fun n : ℕ => k - (n : ℤ)) (by
      intro a c hac
      change k - (a : ℤ) = k - (c : ℤ) at hac
      omega)
  have hins : iIndepSet s bits := (iIndepSet_iff_meas_biInter hs).2
    fun u => hi.measure_inter_preimage_eq_mul u (fun _ _ => measurableSet_singleton b)
  have hsum : (∑' n, bits (s n)) = ∞ := by
    simp_rw [show ∀ n, bits (s n) = 1 / 2 from fun n => eval_mass _ b]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  have hm : MeasurableSet (Filter.limsup s atTop) := MeasurableSet.measurableSet_limsup hs
  have hfull := (mem_ae_iff_prob_eq_one hm).2 (measure_limsup_eq_one hs hins hsum)
  filter_upwards [hfull] with x hx
  exact (mem_limsup_iff_frequently_mem.mp hx).exists

private theorem ae_tail_change (k : ℤ) :
    ∀ᵐ x ∂bits, ∃ n : ℕ, x (k - n - 1) ≠ x (k - n) := by
  filter_upwards [ae_tail_occurs k false, ae_tail_occurs k true] with x hf ht
  by_contra! hn
  have he (n : ℕ) : x (k - n) = x k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : k - (↑(n + 1) : ℤ) = k - n - 1 := by omega
      rw [h, hn n, ih]
  obtain ⟨n, h₁⟩ := hf
  obtain ⟨m, h₂⟩ := ht
  rw [he n] at h₁
  rw [he m, h₁] at h₂
  contradiction

private theorem sample_measure :
    (sampleLaw : Measure Sample) =
      (1 / 2 : ℝ≥0∞) • bits.map (Prod.mk false) +
      (1 / 2 : ℝ≥0∞) • bits.map (Prod.mk true) := by
  change (fairBit : Measure Bool).prod bits = _
  rw [fairBit_eq, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.dirac_prod, Measure.dirac_prod]

private theorem ae_sample_iff {P : Sample → Prop} (hP : MeasurableSet {p | P p}) :
    (∀ᵐ p ∂(sampleLaw : Measure Sample), P p) ↔
      ∀ o, ∀ᵐ x ∂bits, P (o, x) := by
  rw [sample_measure, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0),
    Measure.ae_ennreal_smul_measure_iff (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0),
    ae_map_iff (by fun_prop : Measurable (Prod.mk false : Path Bool → Sample)).aemeasurable hP,
    ae_map_iff (by fun_prop : Measurable (Prod.mk true : Path Bool → Sample)).aemeasurable hP]
  constructor
  · intro h o
    cases o
    · exact h.1
    · exact h.2
  · exact fun h => ⟨h false, h true⟩

private theorem sign_injective : Function.Injective sign := by
  have h : (1 : Circle) ≠ -1 := by
    intro he
    have hc := congrArg (fun x : Circle => (x : ℂ)) he
    norm_num at hc
  intro a b hab
  cases a <;> cases b <;> simp_all [sign, DuplicatedSignsSpec.sign, Ne.symm h]

private abbrev Past (i : ℤ) := {j : ℤ // j < i} → Circle
private abbrev evenBoundaries (i : ℤ) := {j : ℤ // j % 2 = 0 ∧ j + 1 < i}

private def hasEvenChange (i : ℤ) (x : Past i) : Prop :=
  ∃ j : evenBoundaries i,
    x ⟨j, by have := j.property.2; omega⟩ ≠ x ⟨(j : ℤ) + 1, j.property.2⟩

private def detectOffset (i : ℤ) (x : Past i) : Bool := by
  classical
  exact if hasEvenChange i x then true else false

@[fun_prop]
private theorem measurable_detectOffset (i : ℤ) : Measurable (detectOffset i) := by
  classical
  unfold detectOffset
  apply measurable_const.ite _ measurable_const
  unfold hasEvenChange
  have h (j : evenBoundaries i) : MeasurableSet {x : Past i |
      x ⟨j, by have := j.property.2; omega⟩ ≠ x ⟨(j : ℤ) + 1, j.property.2⟩} :=
    (measurableSet_eq_fun
      (measurable_pi_apply (⟨j, by have := j.property.2; omega⟩ : {j : ℤ // j < i}))
      (measurable_pi_apply (⟨(j : ℤ) + 1, j.property.2⟩ : {j : ℤ // j < i}))).compl
  simpa only [Set.ofPred_exists] using MeasurableSet.iUnion h

private theorem detectOffset_ae (i : ℤ) :
    ∀ᵐ p ∂(sampleLaw : Measure Sample),
      detectOffset i (observedPath {j | j < i} samplePath p) = p.1 := by
  have hf : Measurable (fun p : Sample =>
      detectOffset i (observedPath {j | j < i} samplePath p)) :=
    (measurable_detectOffset i).comp (measurable_observedPath measurable_samplePath)
  refine (ae_sample_iff (measurableSet_eq_fun hf measurable_fst)).2 ?_
  intro o
  classical
  cases o
  · refine ae_of_all _ fun x => ?_
    unfold detectOffset
    apply ite_eq_right
    rintro ⟨j, hne⟩
    have h : pairIndex false j = pairIndex false ((j : ℤ) + 1) := by
      have := j.property.1
      simp [pairIndex, DuplicatedSignsSpec.pairIndex]
      omega
    exact hne (congrArg (fun k => sign (x k)) h)
  · filter_upwards [ae_tail_change ((i - 1) / 2)] with x hx
    obtain ⟨n, hn⟩ := hx
    let k : ℤ := (i - 1) / 2 - n - 1
    have h₀ : 2 * k + 1 < i := by dsimp [k]; omega
    have h₁ : pairIndex true (2 * k) = k := by
      simp [pairIndex, DuplicatedSignsSpec.pairIndex]; omega
    have h₂ : pairIndex true (2 * k + 1) = k + 1 := by
      simp [pairIndex, DuplicatedSignsSpec.pairIndex]; omega
    unfold detectOffset
    apply ite_eq_left
    refine ⟨⟨2 * k, by omega, h₀⟩, ?_⟩
    change sign (x (pairIndex true (2 * k))) ≠ sign (x (pairIndex true (2 * k + 1)))
    rw [h₁, h₂]
    exact fun he => hn (by simpa [k] using sign_injective he)

theorem pastReadsOffset : DuplicatedSignsSpec.pastReadsOffsetStatement :=
  fun i => ⟨detectOffset i, measurable_detectOffset i, detectOffset_ae i⟩

private def restrictPast (i : ℤ) (x : {j : ℤ // j ≠ i} → Circle) : Past i :=
  fun j => x ⟨j, ne_of_lt j.property⟩

private def mate (i : ℤ) (o : Bool) : ℤ :=
  if pairIndex o (i - 1) = pairIndex o i then i - 1 else i + 1

private theorem mate_ne (i : ℤ) (o : Bool) : mate i o ≠ i := by unfold mate; split <;> omega

private theorem mate_index (i : ℤ) (o : Bool) : pairIndex o (mate i o) = pairIndex o i := by
  unfold mate
  split
  · assumption
  · cases o <;> simp [pairIndex, DuplicatedSignsSpec.pairIndex] at * <;> omega

theorem erasure : DuplicatedSignsSpec.erasureStatement := by
  intro i
  let past (x : {j : ℤ // j ≠ i} → Circle) := restrictPast i x
  let f (x : {j : ℤ // j ≠ i} → Circle) := x ⟨mate i (detectOffset i (past x)), mate_ne _ _⟩
  have hd : Measurable (fun x => detectOffset i (past x)) :=
    (measurable_detectOffset i).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have hm : Measurable f := by
    have he : f = fun x => if detectOffset i (past x) = true then
        x ⟨mate i true, mate_ne i true⟩ else x ⟨mate i false, mate_ne i false⟩ := by
      funext x
      dsimp [f]
      cases detectOffset i (past x) <;> rfl
    rw [he]
    exact (measurable_pi_apply _).ite (hd (measurableSet_singleton true)) (measurable_pi_apply _)
  refine ⟨f, hm, ?_⟩
  change ∀ᵐ x ∂(sampleLaw : Measure Sample).map samplePath,
    f (observedPath {j | j ≠ i} id x) = x i
  have hf : Measurable (fun x : Path Circle => f (observedPath {j | j ≠ i} id x)) :=
    hm.comp (measurable_observedPath measurable_id)
  refine (ae_map_iff measurable_samplePath.aemeasurable
    (measurableSet_eq_fun hf (measurable_pi_apply i))).2 ?_
  filter_upwards [detectOffset_ae i] with p hp
  have hpa : past (observedPath {j | j ≠ i} id (samplePath p)) =
      observedPath {j | j < i} samplePath p := rfl
  dsimp [f]
  rw [hpa, hp]
  change sign (p.2 (pairIndex p.1 (mate i p.1))) = sign (p.2 (pairIndex p.1 i))
  rw [mate_index]

theorem pastInsufficient : DuplicatedSignsSpec.pastInsufficientStatement := by
  intro i f hf h
  have hp : Measurable (fun x : Path Circle => f (observedPath {j | j < i} id x)) :=
    hf.comp (measurable_observedPath measurable_id)
  have hm : MeasurableSet {x : Path Circle | f (observedPath {j | j < i} id x) = x i} :=
    measurableSet_eq_fun hp (measurable_pi_apply i)
  have h' := (ae_map_iff (μ := (sampleLaw : Measure Sample))
    measurable_samplePath.aemeasurable hm).1 h
  have ho : ∀ o, ∀ᵐ x ∂bits, f (observedPath {j | j < i} samplePath (o, x)) =
      samplePath (o, x) i :=
    (ae_sample_iff (measurable_samplePath hm)).1 h'
  let o : Bool := decide (i % 2 = 1)
  have hb : pairIndex o (i - 1) ≠ pairIndex o i := by
    dsimp [o]
    by_cases h₁ : i % 2 = 1 <;> simp [h₁, pairIndex, DuplicatedSignsSpec.pairIndex] <;> omega
  have hi := (firstSignFreshAux o i hb).comp measurable_sign hf
  let Y (x : Path Bool) := sign (x (pairIndex o i))
  have hij : IndepFun Y Y bits :=
    hi.congr (Filter.EventuallyEq.rfl) (ho o)
  have he := hij.measure_inter_preimage_eq_mul {sign false} {sign false}
      (measurableSet_singleton _) (measurableSet_singleton _)
  rw [Set.inter_self] at he
  have hpre : Y ⁻¹' {sign false} = (fun x : Path Bool => x (pairIndex o i)) ⁻¹' {false} := by
    ext x
    simp [Y, sign_injective.eq_iff]
  rw [hpre, eval_mass] at he
  have hn := congrArg ENNReal.toReal he
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div] at hn

open ArcSpec ArcExamplesSpec EntropySpec Set
open private entropy_map arcbits_measurable wordIntegrand_integrable wordHaar_probability
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate
open private letterEntropyBits_sum from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity
open private measurableSet_hitStarts from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcExamples

private theorem entropy_fair : EntropySpec.letterEntropyBits (fairBit : Measure Bool) id = 1 := by
  rw [letterEntropyBits_sum fairBit, Fintype.sum_bool]
  simp only [preimage_id, measureReal_def, fairBit_singleton]
  norm_num [ENNReal.toReal_div, Real.negMulLog, Real.log_div, Real.log_ne_zero_of_pos_of_ne_one]
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  norm_num

private theorem entropy_fair_map {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B]
    [Finite B] [DecidableEq B] (g : Bool → B) :
    EntropySpec.letterEntropyBits (fairBit : Measure Bool) g = if g false = g true then 0 else 1 := by
  classical
  by_cases he : g false = g true
  · rw [ite_eq_left he]
    have hr : range g = {g false} := by
      ext b
      simp only [mem_range, mem_singleton_iff]
      exact ⟨by rintro ⟨(_ | _), rfl⟩ <;> simp [he], fun hb => ⟨false, hb.symm⟩⟩
    have h := letterEntropyRangeBound (fairBit : Measure Bool) (measurable_of_countable g)
    exact le_antisymm (by simpa [hr] using h.2) h.1
  · rw [ite_eq_right he, ← entropy_fair]
    have hi : Function.Injective g := by intro a b hab; cases a <;> cases b <;> simp_all
    have hl := conditionalEntropyLossless (fairBit : Measure Bool) (G := ⊥) (A := id)
      (f := g) bot_le measurable_id hi.injOn
    rwa [conditionalEntropyBot _ (measurable_of_countable _), conditionalEntropyBot _ measurable_id] at hl

private def detects (α : ℝ) : Set Circle :=
  hitStarts α 1 ∪ hitStarts α (-1)

private theorem measurableSet_detects {α : ℝ} (hα : ArcSpec.IsArcLength α) : MeasurableSet (detects α) :=
  (measurableSet_hitStarts hα _).union (measurableSet_hitStarts hα _)

private theorem detects_mass {α : ℝ} (hα : ArcSpec.IsArcLength α) :
    (circleHaar : Measure Circle).real (detects α) = 2 * α := by
  obtain ⟨hd, h₀, h₁⟩ := antipodal_hit_starts α hα 1
  rw [detects, measureReal_union hd (measurableSet_hitStarts hα _), h₀, h₁]
  ring

private theorem bits_detect_iff {m : ℕ} {α : ℝ} (hα : ArcSpec.IsArcLength α)
    (u : Fin m → Circle) (i : Fin m) :
    ArcSpec.arcWordBits α u (fun _ => sign false) i ≠ ArcSpec.arcWordBits α u (fun _ => sign true) i ↔
      u i ∈ detects α := by
  classical
  have hd := (antipodal_hit_starts α hα 1).1
  by_cases h₀ : u i ∈ hitStarts α 1 <;> by_cases h₁ : u i ∈ hitStarts α (-1)
  · exact False.elim (Set.disjoint_left.mp hd h₀ h₁)
  all_goals
    change (decide (_ ∈ ArcSpec.translatedArc α (u i)) ≠ decide (_ ∈ ArcSpec.translatedArc α (u i))) ↔ _
    change ((decide (u i ∈ hitStarts α 1) : Bool) ≠ decide (u i ∈ hitStarts α (-1))) ↔ _
    simp [detects, h₀, h₁]

private def hitGroup {m n : ℕ} (α : ℝ) (q : Fin m → Fin n) (j : Fin n) :
    Set (Fin m → Circle) :=
  {u | ∃ i, q i = j ∧ u i ∈ detects α}

private theorem hitGroup_compl {m n : ℕ} (α : ℝ) (q : Fin m → Fin n) (j : Fin n) :
    (hitGroup α q j)ᶜ = (↑(Finset.univ.filter (fun i => q i = j)) : Set (Fin m)).pi
      (fun _ => (detects α)ᶜ) := by
  ext u
  simp [hitGroup, Set.mem_pi, not_exists, not_and]

private theorem measurableSet_hitGroup {m n : ℕ} {α : ℝ} (hα : ArcSpec.IsArcLength α)
    (q : Fin m → Fin n) (j : Fin n) : MeasurableSet (hitGroup α q j) :=
  .of_compl (by
    rw [hitGroup_compl]
    exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => (measurableSet_detects hα).compl))

private theorem hitGroup_mass {m n : ℕ} {α : ℝ} (hα : ArcSpec.IsArcLength α)
    (q : Fin m → Fin n) (j : Fin n) :
    (ArcSpec.arcWordHaar m).real (hitGroup α q j) =
      1 - (1 - 2 * α) ^ (Finset.univ.filter (fun i => q i = j)).card := by
  let s := Finset.univ.filter (fun i => q i = j)
  have hh := measureReal_compl (μ := ArcSpec.arcWordHaar m) (measurableSet_hitGroup hα q j)
  rw [probReal_univ, hitGroup_compl] at hh
  have hp : (ArcSpec.arcWordHaar m).real ((↑s : Set (Fin m)).pi (fun _ => (detects α)ᶜ)) =
      (1 - 2 * α) ^ s.card := by
    change ((Measure.pi fun _ : Fin m => (circleHaar : Measure Circle))
      ((↑s : Set (Fin m)).pi (fun _ => (detects α)ᶜ))).toReal = _
    rw [Measure.pi_pi_finset, Finset.prod_const, ENNReal.toReal_pow]
    rw [← measureReal_def, measureReal_compl (measurableSet_detects hα), probReal_univ, detects_mass hα]
  change (ArcSpec.arcWordHaar m).real ((↑s : Set (Fin m)).pi (fun _ => (detects α)ᶜ)) = _ at hh
  rw [hp] at hh
  linarith

/-- Group the sites by their underlying bit before averaging over arc starts. -/
private theorem block_entropy_by_groups {m n : ℕ} {α : ℝ} (hα : ArcSpec.IsArcLength α)
    (q : Fin m → Fin n) (k : Fin n → ℤ) (hk : Function.Injective k) :
    ArcSpec.arcWordEntropy α ((iid fairBit).map (fun x i => sign (x (k (q i))))) =
      ∑ j : Fin n, (1 - (1 - 2 * α) ^ (Finset.univ.filter (fun i => q i = j)).card) := by
  let X (x : Path Bool) (i : Fin m) := sign (x (k (q i)))
  have hX : Measurable X := measurable_pi_iff.mpr fun _ =>
    measurable_sign.comp (measurable_pi_apply _)
  let ν : ProbabilityMeasure (Fin m → Circle) := (iid fairBit).map X
  let G (u : Fin m → Circle) (j : Fin n) : ℝ :=
    (hitGroup α q j).indicator (fun _ => 1) u
  have hG (u : Fin m → Circle) :
      EntropySpec.letterEntropyBits (ν : Measure _) (ArcSpec.arcWordBits α u) = ∑ j, G u j := by
    change EntropySpec.letterEntropyBits (↑((iid fairBit).map X)) (ArcSpec.arcWordBits α u) = _
    rw [ProbabilityMeasure.toMeasure_map _, entropy_map bits hX (arcbits_measurable hα u)]
    let recode (w : Fin m → Bool) (j : Fin n) (i : {i : Fin m // q i = j}) := w i
    have hrec : Function.Injective recode := by
      intro v w h
      funext i
      exact congrFun (congrFun h (q i)) ⟨i, rfl⟩
    let W := ArcSpec.arcWordBits α u ∘ X
    have hW : Measurable W := (arcbits_measurable hα u).comp hX
    have h := conditionalEntropyLossless bits (G := ⊥) (A := W) (f := recode) bot_le hW hrec.injOn
    rw [conditionalEntropyBot _ ((measurable_of_countable recode).comp hW),
      conditionalEntropyBot _ hW] at h
    rw [← h]
    let g (j : Fin n) (b : Bool) (i : {i : Fin m // q i = j}) :=
      ArcSpec.arcWordBits α u (fun _ => sign b) i
    have hg : (recode ∘ W) = fun x j => g j (x (k j)) := by
      funext x j i
      have hi := i.property
      simp only [Function.comp_apply, recode, W, X, g, ArcSpec.arcWordBits]
      simp [hi]
    have hmeas (j : Fin n) : Measurable (fun x : Path Bool => g j (x (k j))) :=
      (measurable_of_countable (g j)).comp (measurable_pi_apply _)
    rw [hg, (letterEntropyWordEqIff bits hmeas).2 ?_]
    · apply Finset.sum_congr rfl
      intro j _
      have hme : Measurable (fun x : Path Bool => x (k j)) := measurable_pi_apply _
      have hmap : bits.map (fun x : Path Bool => x (k j)) = (fairBit : Measure Bool) :=
        congrArg ProbabilityMeasure.toMeasure (marginal_iid fairBit (k j))
      change EntropySpec.letterEntropyBits bits (g j ∘ fun x => x (k j)) = _
      rw [← entropy_map bits hme (measurable_of_countable (g j)), hmap, entropy_fair_map]
      have hiff : g j false ≠ g j true ↔ u ∈ hitGroup α q j := by
        constructor
        · intro hne
          by_contra! hn
          apply hne
          funext i
          exact not_not.mp (fun hdiff => hn ⟨i, i.property, (bits_detect_iff hα u i).mp hdiff⟩)
        · rintro ⟨i, hij, hi⟩ heq
          exact (bits_detect_iff hα u i).mpr hi (congrFun heq ⟨i, hij⟩)
      by_cases hj : u ∈ hitGroup α q j
      · simp [G, hj, hiff.mpr hj]
      · simp [G, hj, not_not.mp (mt hiff.mp hj)]
    · exact (bits_indep.precomp hk).comp g (fun _ => measurable_of_countable _)
  change (∫ u, EntropySpec.letterEntropyBits (ν : Measure _) (ArcSpec.arcWordBits α u) ∂ArcSpec.arcWordHaar m) = _
  simp_rw [hG]
  rw [integral_finsetSum]
  · simp [G, measurableSet_hitGroup hα, hitGroup_mass hα]
  · intro j _
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_hitGroup hα q j)

private def oddGroup (o : Bool) (n : ℕ) (i : Fin (2 * n + 1)) : Fin (n + 1) :=
  ⟨(i.val + if o then 1 else 0) / 2, by
    have := i.isLt
    cases o <;> simp <;> omega⟩

private theorem oddGroup_int (o : Bool) (n : ℕ) (i : Fin (2 * n + 1)) :
    (oddGroup o n i : ℕ) = pairIndex o (i : ℕ) := by
  cases o <;> simp [oddGroup, pairIndex, DuplicatedSignsSpec.pairIndex, Nat.cast_add]

private theorem oddGroup_false_complete (n : ℕ) (j : Fin n) :
    (Finset.univ.filter (fun i => oddGroup false n i = j.castSucc)).card = 2 := by
  classical
  let a : Fin (2 * n + 1) := ⟨2 * j.val, by omega⟩
  let b : Fin (2 * n + 1) := ⟨2 * j.val + 1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  have he : Finset.univ.filter (fun i => oddGroup false n i = j.castSucc) = {a, b} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    simp only [Fin.ext_iff, oddGroup, Bool.false_eq_true, ite_false, Nat.add_zero, Fin.val_castSucc, a, b]
    omega
  simp [he, hab]

private theorem oddGroup_true_complete (n : ℕ) (j : Fin n) :
    (Finset.univ.filter (fun i => oddGroup true n i = j.succ)).card = 2 := by
  classical
  let a : Fin (2 * n + 1) := ⟨2 * j.val + 1, by omega⟩
  let b : Fin (2 * n + 1) := ⟨2 * j.val + 2, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [a, b] at hv
    omega
  have he : Finset.univ.filter (fun i => oddGroup true n i = j.succ) = {a, b} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    simp only [Fin.ext_iff, oddGroup, ite_true, Fin.val_succ, a, b]
    omega
  simp [he, hab]

private theorem oddGroup_false_end (n : ℕ) :
    (Finset.univ.filter (fun i => oddGroup false n i = Fin.last n)).card = 1 := by
  classical
  let a : Fin (2 * n + 1) := ⟨2 * n, by omega⟩
  have he : Finset.univ.filter (fun i => oddGroup false n i = Fin.last n) = {a} := by
    ext i
    have hi := i.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      oddGroup, Bool.false_eq_true, ite_false, Nat.add_zero, Fin.val_last, a]
    omega
  simp [he]

private theorem oddGroup_true_end (n : ℕ) :
    (Finset.univ.filter (fun i => oddGroup true n i = 0)).card = 1 := by
  classical
  have he : Finset.univ.filter (fun i => oddGroup true n i = 0) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      oddGroup, ite_true, Fin.val_zero]
    omega
  simp [he]

private def offsetWordLaw (m : ℕ) (o : Bool) : ProbabilityMeasure (Fin m → Circle) :=
  (iid fairBit).map (fun x => word m (samplePath (o, x)))

/-- Odd words have one singleton and the same number of full pairs at either offset. -/
private theorem odd_offset_entropy {α : ℝ} (hα : ArcSpec.IsArcLength α) (o : Bool) (n : ℕ) :
    ArcSpec.arcWordEntropy α (offsetWordLaw (2 * n + 1) o) =
      n * (1 - (1 - 2 * α) ^ 2) + 2 * α := by
  let k (j : Fin (n + 1)) : ℤ := j.val
  have hk : Function.Injective k := by
    intro i j h
    apply Fin.ext
    change (i.val : ℤ) = j.val at h
    exact_mod_cast h
  have he : offsetWordLaw (2 * n + 1) o =
      (iid fairBit).map (fun x i => sign (x (k (oddGroup o n i)))) := by
    unfold offsetWordLaw
    congr 1
    funext x i
    change sign (x (pairIndex o (i : ℕ))) = sign (x (k (oddGroup o n i)))
    rw [← oddGroup_int o n i]
  rw [he, block_entropy_by_groups hα _ _ hk]
  cases o
  · rw [Fin.sum_univ_castSucc]
    simp only [oddGroup_false_complete, oddGroup_false_end, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, pow_one]
    ring
  · rw [Fin.sum_univ_succ]
    simp only [oddGroup_true_complete, oddGroup_true_end, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, pow_one]
    ring

private theorem wordLaw_mixture (m : ℕ) :
    (wordLaw m law : Measure (Fin m → Circle)) =
      (1 / 2 : ℝ≥0∞) • (offsetWordLaw m false : Measure _) +
      (1 / 2 : ℝ≥0∞) • (offsetWordLaw m true : Measure _) := by
  change (law : Measure (Path Circle)).map (word m) = _
  have h (o : Bool) : Measurable (fun x : Path Bool => samplePath (o, x)) :=
    measurable_samplePath.comp (measurable_const.prodMk measurable_id)
  rw [law_toMeasure, Measure.map_add _ _ (measurable_word m), Measure.map_smul, Measure.map_smul,
    Measure.map_map (measurable_word m) (h false), Measure.map_map (measurable_word m) (h true)]
  · rfl
  all_goals exact (measurable_word m).aemeasurable

open OrdinaryV89.ApEntropyDefsSpec in
private theorem entropy_half_mixture {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (μ : ProbabilityMeasure Ω) (μo : Bool → ProbabilityMeasure Ω)
    (hmix : (μ : Measure Ω) = (1 / 2 : ℝ≥0∞) • (μo false : Measure Ω) +
      (1 / 2 : ℝ≥0∞) • (μo true : Measure Ω)) {f : Ω → A} (hf : Measurable f) :
    (EntropySpec.letterEntropyBits (μo false : Measure Ω) f +
      EntropySpec.letterEntropyBits (μo true : Measure Ω) f) / 2 ≤
      EntropySpec.letterEntropyBits (μ : Measure Ω) f ∧
    EntropySpec.letterEntropyBits (μ : Measure Ω) f ≤
      (EntropySpec.letterEntropyBits (μo false : Measure Ω) f +
        EntropySpec.letterEntropyBits (μo true : Measure Ω) f) / 2 + 1 := by
  let w (b : Bool) := letterLaw (fairBit : Measure Bool) id b
  let p (b : Bool) := letterLaw (μo b : Measure Ω) f
  have hw : IsProbabilityVector w :=
    OrdinaryV89.letterLaw_isProbabilityVector _ measurable_id
  have hp (b : Bool) : IsProbabilityVector (p b) :=
    OrdinaryV89.letterLaw_isProbabilityVector _ hf
  have hwv (b : Bool) : w b = 1 / 2 := by
    simp [w, letterLaw, fairBit_singleton]
  have hpv : (fun a => ∑ b, w b * p b a) = letterLaw (μ : Measure Ω) f := by
    funext a
    rw [Fintype.sum_bool, hwv, hwv]
    simp only [p, letterLaw, hmix, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    exact add_comm _ _
  have hh := entropyMixtureBounds hw hp
  rw [hpv, Fintype.sum_bool, hwv, hwv] at hh
  have he : EntropySpec.entropyBits w = 1 := entropy_fair
  change (1 / 2 * EntropySpec.letterEntropyBits (μo true : Measure Ω) f +
    1 / 2 * EntropySpec.letterEntropyBits (μo false : Measure Ω) f ≤
    EntropySpec.letterEntropyBits (μ : Measure Ω) f) ∧
    (EntropySpec.letterEntropyBits (μ : Measure Ω) f ≤ EntropySpec.entropyBits w +
    (1 / 2 * EntropySpec.letterEntropyBits (μo true : Measure Ω) f +
    1 / 2 * EntropySpec.letterEntropyBits (μo false : Measure Ω) f)) at hh
  rw [he] at hh
  constructor <;> linarith [hh.1, hh.2]

private theorem block_half_mixture {α : ℝ} (hα : ArcSpec.IsArcLength α) (m : ℕ) :
    let E := (ArcSpec.arcWordEntropy α (offsetWordLaw m false) +
      ArcSpec.arcWordEntropy α (offsetWordLaw m true)) / 2
    E ≤ ArcSpec.arcBlockEntropy α law m ∧ ArcSpec.arcBlockEntropy α law m ≤ E + 1 := by
  dsimp only
  let g (u : Fin m → Circle) :=
    EntropySpec.letterEntropyBits (wordLaw m law : Measure _) (ArcSpec.arcWordBits α u)
  let f (o : Bool) (u : Fin m → Circle) :=
    EntropySpec.letterEntropyBits (offsetWordLaw m o : Measure _) (ArcSpec.arcWordBits α u)
  let v := ArcSpec.arcWordHaar m
  have hf (o : Bool) : Integrable (f o) v := wordIntegrand_integrable hα _
  have hg : Integrable g v := wordIntegrand_integrable hα _
  have hmean : Integrable (fun u => (f false u + f true u) / 2) v :=
    ((hf false).add (hf true)).div_const 2
  have hb (u : Fin m → Circle) :=
    entropy_half_mixture (wordLaw m law) (offsetWordLaw m) (wordLaw_mixture m)
      (arcbits_measurable hα u)
  change ((∫ u, f false u ∂v) + (∫ u, f true u ∂v)) / 2 ≤ (∫ u, g u ∂v) ∧
    (∫ u, g u ∂v) ≤ ((∫ u, f false u ∂v) + (∫ u, f true u ∂v)) / 2 + 1
  have he : (∫ u, (f false u + f true u) / 2 ∂v) =
      ((∫ u, f false u ∂v) + (∫ u, f true u ∂v)) / 2 := by
    rw [integral_div, integral_add (hf false) (hf true)]
  rw [← he]
  refine ⟨integral_mono hmean hg (fun u => (hb u).1), ?_⟩
  have hh := integral_mono hg (hmean.add (integrable_const 1)) (fun u => (hb u).2)
  change (∫ u, g u ∂v) ≤ ∫ u, (f false u + f true u) / 2 + 1 ∂v at hh
  rwa [integral_add hmean (integrable_const 1), integral_const, probReal_univ, one_smul] at hh

theorem arcRate : DuplicatedSignsSpec.arcRateStatement := by
  intro α hα
  let c : ℝ := 1 - (1 - 2 * α) ^ 2
  let M (n : ℕ) := 2 * n + 1
  have hM : Tendsto M atTop atTop := tendsto_atTop_mono
    (fun n => show n ≤ M n by dsimp [M]; omega) tendsto_id
  have hden : Tendsto (fun n => (M n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  have hden_pos (n : ℕ) : (0 : ℝ) < M n := by dsimp [M]; positivity
  have hblock (n : ℕ) :
      n * c + 2 * α ≤ ArcSpec.arcBlockEntropy α law (M n) ∧
      ArcSpec.arcBlockEntropy α law (M n) ≤ n * c + 2 * α + 1 := by
    have h := block_half_mixture hα (M n)
    dsimp [M] at h
    rw [odd_offset_entropy hα false, odd_offset_entropy hα true] at h
    change (_ + _) / 2 ≤ _ ∧ _ ≤ (_ + _) / 2 + 1 at h
    exact ⟨by dsimp [M, c]; linarith [h.1], by dsimp [M, c]; linarith [h.2]⟩
  have hlims (a : ℝ) :
      Tendsto (fun n : ℕ => (n * c + a) / (M n : ℝ)) atTop (𝓝 (c / 2)) := by
    have h := (hden.const_div_atTop (a - c / 2)).const_add (c / 2)
    rw [add_zero] at h
    refine h.congr fun n => ?_
    field_simp [ne_of_gt (hden_pos n)]
    simp [M]
    ring
  have hr := (arcBlockEntropy_limit α hα law stationary).comp hM
  have hq : Tendsto (fun n => ArcSpec.arcBlockEntropy α law (M n) / (M n : ℝ))
      atTop (𝓝 (c / 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (hlims (2 * α)) (hlims (2 * α + 1))
      (fun n => div_le_div_of_nonneg_right (hblock n).1 (hden_pos n).le)
      (fun n => div_le_div_of_nonneg_right (by linarith [(hblock n).2]) (hden_pos n).le)
  have he := tendsto_nhds_unique hr hq
  change ArcSpec.arcEntropyRate α law = _
  rw [he]
  dsimp [c]
  ring

end

end ShiftLimits.DuplicatedSigns
