import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.CodingError
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace ShiftLimits

open CodingErrorSpec (WordBound RateBound wordCodingErrorStatement binaryWordCodingErrorStatement
  rateCodingErrorStatement binaryRateCodingErrorStatement averageCodingCostStatement
  codingCostMonotoneStatement)

noncomputable section

abbrev disagreementProbability := @CodingErrorSpec.disagreementProbability
abbrev meanWordError := @CodingErrorSpec.meanWordError

private theorem logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem binaryEntropy_eq (p : ℝ) : binaryEntropy p = Real.binEntropy p / Real.log 2 := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rfl

private theorem codingCostConcave (c : ℝ) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun p => binaryEntropy p + p * c) := by
  have hb : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
    have he : binaryEntropy = (Real.log 2)⁻¹ • Real.binEntropy := by
      funext p
      rw [binaryEntropy_eq, div_eq_mul_inv, mul_comm]
      rfl
    rw [he]
    exact Real.strictConcave_binEntropy.concaveOn.smul
      (inv_nonneg.mpr logTwoPos.le)
  have hl : ConcaveOn ℝ (Set.Icc 0 1) (fun p : ℝ => p * c) :=
    ⟨convex_Icc _ _, by intros; simp only [smul_eq_mul]; ring_nf; rfl⟩
  exact hb.add hl

theorem codingCostMonotone : codingCostMonotoneStatement := by
  intro c hc x hx y hy hxy
  change binaryEntropy x + x * c ≤ binaryEntropy y + y * c
  rw [binaryEntropy_eq, binaryEntropy_eq]
  apply add_le_add _ (mul_le_mul_of_nonneg_right hxy hc)
  apply div_le_div_of_nonneg_right _ logTwoPos.le
  exact Real.binEntropy_strictMonoOn.monotoneOn
    (by simpa [one_div] using hx) (by simpa [one_div] using hy) hxy

private theorem integrable_comp_probability {T : Type*} [MeasurableSpace T]
    {ν : Measure T} [IsProbabilityMeasure ν] {d : T → ℝ} (hd : AEMeasurable d ν)
    (hr : ∀ᵐ t ∂ν, d t ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun t => f (d t)) ν := by
  obtain ⟨b, hb⟩ := ((isCompact_Icc.image (hf.norm)).bddAbove :
    BddAbove ((fun p : ℝ => ‖f p‖) '' Set.Icc 0 1))
  apply (integrable_const b).mono' ((hf.measurable.comp_aemeasurable hd).aestronglyMeasurable)
  filter_upwards [hr] with t ht
  exact hb ⟨d t, ht, rfl⟩

theorem averageCodingCost : averageCodingCostStatement := by
  intro T _ ν _ d hd hr c
  have hc : Continuous (fun p => binaryEntropy p + p * c) := by
    simp_rw [binaryEntropy_eq]
    exact (Real.binEntropy_continuous.div_const _).add (continuous_id.mul continuous_const)
  exact (codingCostConcave c).le_map_integral hc.continuousOn isClosed_Icc hr
    (integrable_comp_probability hd hr continuous_id) (integrable_comp_probability hd hr hc)

private theorem disagreement_mem {Ω A : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → A) :
    disagreementProbability μ X Y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, by
    change (μ {x | X x ≠ Y x}).toReal ≤ 1
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one⟩

private theorem mean_cost_bound {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (c : ℝ) :
    (∑ i, (binaryEntropy (p i) + p i * c)) ≤
      n * (binaryEntropy ((∑ i, p i) / n) + ((∑ i, p i) / n) * c) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hw : (∑ _i : Fin n, (n : ℝ)⁻¹) = 1 := by simp [hpos.ne']
  have hj := (codingCostConcave c).le_map_sum (t := Finset.univ)
    (w := fun _ : Fin n => (n : ℝ)⁻¹) (p := p)
    (fun _ _ => inv_nonneg.mpr hpos.le) hw (fun i _ => hp i)
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← div_eq_inv_mul, ← div_eq_inv_mul] at hj
  exact (div_le_iff₀ hpos).mp hj |>.trans_eq (mul_comm _ _)

section Word

variable {Ω A : Type*} [m : MeasurableSpace Ω] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Finite A]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem conditional_word_le_of_decode
    {C : Type*} [MeasurableSpace C] [MeasurableSingletonClass C] [Finite C]
    {n : ℕ} {X Y : Ω → Fin n → A} (hY : Measurable[m] Y) {G : MeasurableSpace Ω}
    (hG : G ≤ m) {Z : Ω → Fin n → C} (hZ : Measurable[m] Z) (decode : A → C → A)
    (hdecode : ∀ x i, decode (Y x i) (Z x i) = X x i) :
    conditionalEntropyBits (m := m) μ (G ⊔ MeasurableSpace.comap Y inferInstance) X ≤
      ∑ i, @EntropySpec.letterEntropyBits _ _ m _ μ (fun x => Z x i) := by
  let F : MeasurableSpace Ω := G ⊔ MeasurableSpace.comap Y inferInstance
  have hF : F ≤ m := sup_le hG hY.comap_le
  have hdecodeM : Measurable[F ⊔ MeasurableSpace.comap Z inferInstance] X := by
    have hY' : Measurable[F ⊔ MeasurableSpace.comap Z inferInstance] Y :=
      Measurable.of_comap_le (le_sup_right.trans le_sup_left)
    have hZ' : Measurable[F ⊔ MeasurableSpace.comap Z inferInstance] Z :=
      Measurable.of_comap_le le_sup_right
    let : MeasurableSpace Ω := F ⊔ MeasurableSpace.comap Z inferInstance
    apply measurable_pi_iff.mpr
    intro i
    have hpair := ((measurable_pi_apply i).comp hY').prodMk ((measurable_pi_apply i).comp hZ')
    have hf : Measurable (fun p : A × C => decode p.1 p.2) := measurable_of_countable _
    have he : (fun x => X x i) = (fun p : A × C => decode p.1 p.2) ∘
        (fun x => (Y x i, Z x i)) := funext fun x => (hdecode x i).symm
    rw [he]
    exact hf.comp hpair
  let _ : MeasurableSpace Ω := m
  calc
    _ ≤ conditionalEntropyBits (m := m) μ F Z := conditionalEntropyDetermined μ hF hZ hdecodeM
    _ ≤ conditionalEntropyBits (m := m) μ ⊥ Z :=
      conditionalEntropyDecreases μ bot_le hF hZ
    _ ≤ ∑ i, conditionalEntropyBits (m := m) μ ⊥ (fun x => Z x i) :=
      conditionalEntropyBlockSubadditive μ bot_le fun i => (measurable_pi_apply i).comp hZ
    _ = _ := Finset.sum_congr rfl fun i _ =>
      conditionalEntropyBot μ ((measurable_pi_apply i).comp hZ)

private theorem word_bound_of_correction {cost : ℝ → ℝ}
    (h : ∀ {n : ℕ} {X Y : Ω → Fin n → A}, Measurable[m] X → Measurable[m] Y →
      ∀ {G : MeasurableSpace Ω}, G ≤ m →
      conditionalEntropyBits (m := m) μ (G ⊔ MeasurableSpace.comap Y inferInstance) X ≤
        n * cost (meanWordError (inst := m) μ X Y))
    {n : ℕ} {X Y : Ω → Fin n → A} (hX : Measurable[m] X) (hY : Measurable[m] Y) :
    (∀ {G : MeasurableSpace Ω}, G ≤ m →
      conditionalEntropyBits (m := m) μ (G ⊔ MeasurableSpace.comap Y inferInstance) X ≤
          n * cost (meanWordError (inst := m) μ X Y) ∧
      |conditionalEntropyBits (m := m) μ G X - conditionalEntropyBits (m := m) μ G Y| ≤
          n * cost (meanWordError (inst := m) μ X Y)) ∧
    |@EntropySpec.letterEntropyBits _ _ m _ μ X - @EntropySpec.letterEntropyBits _ _ m _ μ Y| ≤ n * cost (meanWordError (inst := m) μ X Y) := by
  have hs : meanWordError (inst := m) μ Y X = meanWordError (inst := m) μ X Y := by
    simp only [meanWordError, CodingErrorSpec.meanWordError, CodingErrorSpec.disagreementProbability,
      ne_comm]
  have oneSide : ∀ {U V : Ω → Fin n → A}, Measurable[m] U → Measurable[m] V →
      ∀ {G : MeasurableSpace Ω}, G ≤ m →
      conditionalEntropyBits (m := m) μ G U - conditionalEntropyBits (m := m) μ G V ≤
        n * cost (meanWordError (inst := m) μ U V) := by
    intro U V hU hV G hG
    let _ : MeasurableSpace Ω := m
    have hm : Measurable[G ⊔ MeasurableSpace.comap (fun x => (V x, U x)) inferInstance] U :=
      measurable_snd.comp (Measurable.of_comap_le le_sup_right)
    have hd := conditionalEntropyDetermined μ hG (hV.prodMk hU) hm
    rw [conditionalEntropyChainRule μ hG hV hU] at hd
    exact (sub_le_iff_le_add').mpr (hd.trans (add_le_add_right (h hU hV hG) _))
  have habs (G : MeasurableSpace Ω) (hG : G ≤ m) :
      |conditionalEntropyBits (m := m) μ G X - conditionalEntropyBits (m := m) μ G Y| ≤
        n * cost (meanWordError (inst := m) μ X Y) := by
    rw [abs_sub_le_iff]
    exact ⟨oneSide hX hY hG, hs ▸ oneSide hY hX hG⟩
  refine ⟨fun hG => ⟨h hX hY hG, habs _ hG⟩, ?_⟩
  simpa only [conditionalEntropyBot μ hX, conditionalEntropyBot μ hY] using habs ⊥ bot_le

private theorem entropy_error_bit {X Y : Ω → A} (hX : Measurable[m] X) (hY : Measurable[m] Y) :
    letI := Classical.propDecidable
    @EntropySpec.letterEntropyBits _ _ m _ μ (fun x => decide (X x ≠ Y x)) =
      binaryEntropy (disagreementProbability μ X Y) := by
  classical
  let D := {x | X x ≠ Y x}
  have hD : MeasurableSet D := (measurableSet_eq_fun hX hY).compl
  let E : Ω → Bool := fun x => @decide (x ∈ D) (Classical.propDecidable _)
  have hbit : Measurable E := measurable_to_countable' fun b => by
    cases b
    · have he : E ⁻¹' {false} = Dᶜ := by ext x; simp [E]
      rw [he]
      exact hD.compl
    · have he : E ⁻¹' {true} = D := by ext x; simp [E]
      rw [he]
      exact hD
  change EntropySpec.letterEntropyBits μ E = binaryEntropy (disagreementProbability μ X Y)
  rw [← conditionalEntropyBot μ hbit, show E = _ from rfl, conditionalBinaryEntropy μ bot_le hD, condExp_bot]
  simp [D, disagreementProbability, CodingErrorSpec.disagreementProbability, measureReal_def,
    integral_indicator hD]

/-- A masked symbol costs information only on the error fibre. -/
private theorem masked_entropy_given_bit {E : Ω → Bool} {C : Ω → A}
    (hE : Measurable E) (hC : Measurable C) (a₀ : A) (hconst : ∀ x, E x = false → C x = a₀) :
    conditionalEntropyGivenBits μ C E ≤
      (μ (E ⁻¹' {true})).toReal * (Real.log (Nat.card A) / Real.log 2) := by
  classical
  let S (b : Bool) := E ⁻¹' {b}
  let q (b : Bool) (a : A) := (μ (S b ∩ C ⁻¹' {a})).toReal / (μ (S b)).toReal
  have hq (b : Bool) (hb : μ (S b) ≠ 0) : OrdinaryV89.IsProbabilityVector (q b) := by
    let ν : Measure Ω := (μ (S b))⁻¹ • μ.restrict (S b)
    have hν : IsProbabilityMeasure ν := ⟨by
      simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hb (measure_ne_top μ _)⟩
    have he : OrdinaryV89.letterLaw ν C = q b := by
      funext a
      change (ν (C ⁻¹' {a})).toReal = _
      rw [show ν (C ⁻¹' {a}) = (μ (S b))⁻¹ * μ (C ⁻¹' {a} ∩ S b) by
        simp [ν, Measure.restrict_apply (hC (measurableSet_singleton a)), smul_eq_mul]]
      simp [q, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul, Set.inter_comm]
    rw [← he]
    exact OrdinaryV89.letterLaw_isProbabilityVector ν hC
  have hfalse : (μ (S false)).toReal * entropyBits (q false) ≤ 0 := by
    by_cases hb : μ (S false) = 0
    · simp [hb]
    have hs : Function.support (q false) ⊆ {a₀} := by
      intro a ha
      by_contra hne
      have hempty : S false ∩ C ⁻¹' {a} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx, hxa⟩
        exact hne (Set.mem_singleton_iff.mpr
          ((Set.mem_singleton_iff.mp hxa).symm.trans (hconst x (Set.mem_singleton_iff.mp hx))))
      exact ha (by simp [q, hempty])
    have hk : (Function.support (q false)).ncard ≤ 1 := by
      simpa using Set.ncard_le_ncard hs
    have he : entropyBits (q false) ≤ 0 :=
      (entropySupportBound (hq false hb)).trans
        (div_nonpos_of_nonpos_of_nonneg
          ((Real.log_nonpos_iff (Nat.cast_nonneg _)).mpr (by exact_mod_cast hk)) logTwoPos.le)
    exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg he
  have htrue : (μ (S true)).toReal * entropyBits (q true) ≤
      (μ (S true)).toReal * (Real.log (Nat.card A) / Real.log 2) := by
    by_cases hb : μ (S true) = 0
    · simp [hb]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    refine (entropySupportBound (hq true hb)).trans ?_
    apply div_le_div_of_nonneg_right _ logTwoPos.le
    by_cases hk : (Function.support (q true)).ncard = 0
    · rw [hk, Nat.cast_zero, Real.log_zero]
      let : Nonempty A := ⟨a₀⟩
      exact Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α := A)))
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk)
        (by exact_mod_cast Set.ncard_le_card (Function.support (q true)))
  change EntropySpec.conditionalEntropyGivenBits μ C E ≤ _
  rw [conditionalEntropyGivenFibres μ hC hE, Fintype.sum_bool]
  change (μ (S true)).toReal * entropyBits (q true) +
      (μ (S false)).toReal * entropyBits (q false) ≤ _
  exact (add_le_add htrue hfalse).trans_eq (add_zero _)

private theorem measurable_error_bit {X Y : Ω → A} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (fun x => @decide (X x ≠ Y x) (Classical.propDecidable _)) :=
  (measurable_of_countable
    (fun p : A × A => @decide (p.1 ≠ p.2) (Classical.propDecidable _))).comp (hX.prodMk hY)

private theorem entropy_correction_letter {X Y : Ω → A} (hX : Measurable X) (hY : Measurable Y)
    (a₀ : A) :
    let E : Ω → Bool := fun x => @decide (X x ≠ Y x) (Classical.propDecidable _)
    letterEntropyBits μ (fun x => (E x, if E x then X x else a₀)) ≤
      binaryEntropy (disagreementProbability μ X Y) +
        disagreementProbability μ X Y * (Real.log (Nat.card A) / Real.log 2) := by
  intro E
  let C : Ω → A := fun x => if E x then X x else a₀
  have hE : Measurable E := measurable_error_bit hX hY
  have hC : Measurable C := Measurable.ite (hE (measurableSet_singleton true)) hX measurable_const
  change EntropySpec.letterEntropyBits μ (fun x => (E x, C x)) ≤ _
  rw [← conditionalEntropyBot μ (hE.prodMk hC), conditionalEntropyChainRule μ bot_le hE hC,
    bot_sup_eq, conditionalEntropyBot μ hE]
  have hb : EntropySpec.letterEntropyBits μ E =
      binaryEntropy (disagreementProbability μ X Y) := entropy_error_bit μ hX hY
  rw [hb]
  apply add_le_add_right
  change conditionalEntropyGivenBits μ C E ≤ _
  have htrue : E ⁻¹' {true} = {x | X x ≠ Y x} := by ext x; simp [E]
  simpa only [htrue, disagreementProbability, CodingErrorSpec.disagreementProbability] using
    masked_entropy_given_bit μ hE hC a₀ (fun x hx => by simp [C, hx])


private theorem word_correction {n : ℕ} {X Y : Ω → Fin n → A}
    (hX : Measurable[m] X) (hY : Measurable[m] Y) {G : MeasurableSpace Ω} (hG : G ≤ m) :
    conditionalEntropyBits (m := m) μ (G ⊔ MeasurableSpace.comap Y inferInstance) X ≤
      n * (binaryEntropy (meanWordError (inst := m) μ X Y) +
        meanWordError (inst := m) μ X Y * (Real.log (Nat.card A) / Real.log 2)) := by
  let _ : MeasurableSpace Ω := m
  classical
  by_cases hn : n = 0
  · subst n
    simpa using conditionalEntropyBlockSubadditive μ (sup_le hG hY.comap_le)
      (A := fun i x => X x i) (fun i => i.elim0)
  let x₀ := (nonempty_of_isProbabilityMeasure μ).some
  let a₀ := X x₀ ⟨0, Nat.pos_of_ne_zero hn⟩
  let E (x : Ω) (i : Fin n) := @decide (X x i ≠ Y x i) (Classical.propDecidable _)
  let Z (x : Ω) (i : Fin n) := (E x i, if E x i then X x i else a₀)
  have hXi (i : Fin n) : Measurable (fun x => X x i) := (measurable_pi_apply i).comp hX
  have hYi (i : Fin n) : Measurable (fun x => Y x i) := (measurable_pi_apply i).comp hY
  have hZ : Measurable Z := measurable_pi_iff.mpr fun i => by
    have hE : Measurable (fun x => E x i) := measurable_error_bit (hXi i) (hYi i)
    exact hE.prodMk (Measurable.ite (hE (measurableSet_singleton true)) (hXi i) measurable_const)
  refine (conditional_word_le_of_decode μ hY hG hZ (fun y z => if z.1 then z.2 else y) ?_).trans ?_
  · intro x i
    by_cases hxy : X x i = Y x i <;> simp [Z, E, hxy]
  · refine (Finset.sum_le_sum fun i _ => entropy_correction_letter μ (hXi i) (hYi i) a₀).trans ?_
    exact mean_cost_bound _ (fun i => disagreement_mem μ _ _) _

private theorem binary_word_correction {n : ℕ} {X Y : Ω → Fin n → Bool}
    (hX : Measurable[m] X) (hY : Measurable[m] Y) {G : MeasurableSpace Ω} (hG : G ≤ m) :
    conditionalEntropyBits (m := m) μ (G ⊔ MeasurableSpace.comap Y inferInstance) X ≤
      n * binaryEntropy (meanWordError (inst := m) μ X Y) := by
  let _ : MeasurableSpace Ω := m
  let E (x : Ω) (i : Fin n) := @decide (X x i ≠ Y x i) (Classical.propDecidable _)
  have hXi (i : Fin n) : Measurable (fun x => X x i) := (measurable_pi_apply i).comp hX
  have hYi (i : Fin n) : Measurable (fun x => Y x i) := (measurable_pi_apply i).comp hY
  have hE : Measurable E := measurable_pi_iff.mpr fun i => measurable_error_bit (hXi i) (hYi i)
  refine (conditional_word_le_of_decode μ hY hG hE (fun y e => if e then !y else y) ?_).trans ?_
  · intro x i
    have h : ∀ a b : Bool, (if @decide (a ≠ b) (Classical.propDecidable _) then !b else b) = a := by
      intro a b
      cases a <;> cases b <;> simp
    exact h (X x i) (Y x i)
  · have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (entropy_error_bit μ (hXi i) (hYi i)).le
    refine hb.trans ?_
    simpa only [mul_zero, add_zero, meanWordError, CodingErrorSpec.meanWordError] using
      mean_cost_bound _ (fun i => disagreement_mem μ (fun x => X x i) (fun x => Y x i)) 0


end Word
theorem wordCodingError : wordCodingErrorStatement := by
  intro A _ _ _ Ω m μ _ n X Y hX hY
  refine word_bound_of_correction μ
    (cost := fun d => binaryEntropy d + d * (Real.log (Nat.card A) / Real.log 2))
    (fun {_ _ _} hU hV {G} hG => ?_) hX hY
  let _ : MeasurableSpace Ω := m
  exact word_correction μ hU hV hG

theorem binaryWordCodingError : binaryWordCodingErrorStatement := by
  intro Ω m μ _ n X Y hX hY
  refine word_bound_of_correction μ (cost := binaryEntropy)
    (fun {_ _ _} hU hV {G} hG => ?_) hX hY
  let _ : MeasurableSpace Ω := m
  exact binary_word_correction μ hU hV hG

open private letterEntropy_map measurePreserving_translate translate symbolMeasurePreserving
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PastRate

universe u

private theorem stationary_disagreement {A : Type u} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] (μ : ProcessLaw (A × A))
    (hμ : Stationary μ) (j : ℤ) :
    disagreementProbability (μ : Measure (Path (A × A))) (fun x => (x j).1) (fun x => (x j).2) =
      disagreementProbability (μ : Measure (Path (A × A))) (fun x => (x 0).1) (fun x => (x 0).2) := by
  let D := {x : Path (A × A) | (x 0).1 ≠ (x 0).2}
  have hD : MeasurableSet D := (measurableSet_eq_fun
    (measurable_fst.comp (measurable_pi_apply 0))
    (measurable_snd.comp (measurable_pi_apply 0))).compl
  have hm := (measurePreserving_translate μ hμ j).measure_preimage hD.nullMeasurableSet
  simpa [translate, D, CodingErrorSpec.disagreementProbability] using congrArg ENNReal.toReal hm

private theorem stationary_block_bound {A : Type u} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] {cost : ℝ → ℝ}
    (hword : WordBound.{u,u} (A := A) cost)
    (μ : ProcessLaw (A × A)) (hμ : Stationary μ) {n : ℕ} (hn : 0 < n) :
    |letterEntropyBits (firstProcessMarginal μ : Measure (Path A)) (word n) / n -
      letterEntropyBits (secondProcessMarginal μ : Measure (Path A)) (word n) / n| ≤
      cost (disagreementProbability (μ : Measure (Path (A × A)))
        (fun x => (x 0).1) (fun x => (x 0).2)) := by
  let M : Measure (Path (A × A)) := μ
  let ν : Measure (Path A) := firstProcessMarginal μ
  let ρ : Measure (Path A) := secondProcessMarginal μ
  let δ := disagreementProbability M (fun x => (x 0).1) (fun x => (x 0).2)
  let X : Path (A × A) → Fin n → A := word n ∘ symbolCoding Prod.fst
  let Y : Path (A × A) → Fin n → A := word n ∘ symbolCoding Prod.snd
  have hX : Measurable X := (measurable_word n).comp (measurable_symbolCoding measurable_fst)
  have hY : Measurable Y := (measurable_word n).comp (measurable_symbolCoding measurable_snd)
  have hx : letterEntropyBits M X = letterEntropyBits ν (word n) :=
    letterEntropy_map (symbolMeasurePreserving μ measurable_fst) (measurable_word n)
  have hy : letterEntropyBits M Y = letterEntropyBits ρ (word n) :=
    letterEntropy_map (symbolMeasurePreserving μ measurable_snd) (measurable_word n)
  have he (i : Fin n) : disagreementProbability M
      (fun x => X x i) (fun x => Y x i) = δ :=
    stationary_disagreement μ hμ (i : ℕ)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : meanWordError M X Y = δ := by
    unfold meanWordError CodingErrorSpec.meanWordError
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ δ hn'.ne'
  let : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (μ : Measure (Path (A × A))))
  have hb : |letterEntropyBits M X - letterEntropyBits M Y| ≤ n * cost (meanWordError M X Y) :=
    (hword M hX hY).2
  change |letterEntropyBits ν (word n) / n - letterEntropyBits ρ (word n) / n| ≤ cost δ
  rw [← hx, ← hy, ← sub_div, abs_div, abs_of_pos hn']
  apply (div_le_iff₀ hn').mpr
  rw [hd, mul_comm] at hb
  exact hb

private theorem rate_bound_of_word {A : Type u} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Finite A] {cost : ℝ → ℝ}
    (hword : WordBound.{u,u} (A := A) cost) : RateBound (A := A) cost := by
  intro μ hμ
  have hν : Stationary (firstProcessMarginal μ) := stationary_symbolCoding hμ measurable_fst
  have hρ : Stationary (secondProcessMarginal μ) := stationary_symbolCoding hμ measurable_snd
  have hlim := ((entropyRateTendsto _ hν).sub (entropyRateTendsto _ hρ)).abs
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact stationary_block_bound hword μ hμ hn

theorem rateCodingError : rateCodingErrorStatement := by
  intro A _ _ _
  exact rate_bound_of_word wordCodingError

theorem binaryRateCodingError : binaryRateCodingErrorStatement :=
  rate_bound_of_word binaryWordCodingError


end
end ShiftLimits
