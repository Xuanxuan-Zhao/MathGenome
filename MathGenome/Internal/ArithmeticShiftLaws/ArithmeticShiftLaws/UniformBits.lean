import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UniformBits
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BitRanges
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BitApprox
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Disjoint
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSampling
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators ENNReal NNReal

namespace ArithmeticShiftLaws

noncomputable section

open UniformBitsSpec
open Specs.OrdinaryV89.ApSampling (unitLaw fairBit digitValue binaryValue)
open ShiftLimits.ProcessSpec (Path ProcessLaw iid empiricalLaw shiftedRow
  firstProcessMarginal secondProcessMarginal)
open private map_map tightPair from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
open private value_law measurable_value from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApSampling

private abbrev BitPosition := ℕ+ × ℤ
private abbrev BitArray := BitPosition → Bool

/-- Padding with false digits keeps every truncated row in the same compact bit space. -/
private def sampledBits (N J n : ℕ) : BitArray := fun a =>
  decide ((a.1 : ℕ) ≤ J ∧ CoreSpec.signedExtension 0
    (BitDataSpec.divisibilityBit N a.1) ((n : ℤ) + a.2) = 1)

private def bitLaw (N : ℕ+) (J : ℕ) : ProbabilityMeasure BitArray :=
  (ShiftLimits.ProcessSpec.uniformPrefix N).map (sampledBits N J)

private def fairArray : ProbabilityMeasure BitArray :=
  ⟨Measure.infinitePi (fun _ : BitPosition => fairBit), inferInstance⟩

private theorem signedBit_zero_or_one (N : ℕ) (a : ℕ+) (z : ℤ) :
    CoreSpec.signedExtension 0 (BitDataSpec.divisibilityBit N a) z = 0 ∨
    CoreSpec.signedExtension 0 (BitDataSpec.divisibilityBit N a) z = 1 := by
  classical
  unfold CoreSpec.signedExtension
  split
  · unfold BitDataSpec.divisibilityBit
    split <;> simp
  · simp

private theorem patternMass (N : ℕ → ℕ+) (J : ℕ → ℕ)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (hJ : Tendsto J atTop atTop)
    (S : Finset BitPosition) (w : BitArray) :
    Tendsto (fun j => (bitLaw (N j) (J j) : Measure BitArray) (Set.pi ↑S (fun a => {w a})))
      atTop (𝓝 ((1 / 2 : ℝ≥0∞) ^ S.card)) := by
  classical
  let P : Set BitArray := Set.pi ↑S (fun a => {w a})
  have hP : MeasurableSet P := MeasurableSet.pi S.countable_toSet (fun _ _ => measurableSet_singleton _)
  have hlarge : ∀ᶠ j in atTop, ∀ a ∈ S, (a.1 : ℕ) ≤ J j := by
    filter_upwards [(tendsto_atTop.1 hJ) (S.sup fun a => (a.1 : ℕ))] with j hj a ha
    exact (Finset.le_sup (f := fun a : BitPosition => (a.1 : ℕ)) ha).trans hj
  have ht := (fairBitPatterns (fun _ => 0) S w).comp hN
  have ht' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)] at ht'
  simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at ht'
  refine ht'.congr' ?_
  filter_upwards [hlarge] with j hj
  simp only [Function.comp_apply]
  change _ = (bitLaw (N j) (J j) : Measure BitArray) P
  rw [bitLaw, ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_of_countable _) hP]
  let F : ℕ → ℝ := fun n => if ∀ a ∈ S, CoreSpec.signedExtension 0
      (BitDataSpec.divisibilityBit (N j) a.1) ((n : ℤ) + a.2) =
      (if w a then (1 : ℝ) else 0) then 1 else 0
  change ENNReal.ofReal (CoreSpec.prefixAverage (N j) F) = _
  have hmean : CoreSpec.prefixAverage (N j) F =
      ∫ n, F n ∂(ShiftLimits.ProcessSpec.uniformPrefix (N j) : Measure ℕ) :=
    prefixAverage_eq_integral (N j) (N j).2 F
  rw [hmean]
  let E := sampledBits (N j) (J j) ⁻¹' P
  have hE : MeasurableSet E := (measurable_of_countable _) hP
  have heq : F = E.indicator 1 := by
    ext n
    have hmem : n ∈ E ↔ ∀ a ∈ S, CoreSpec.signedExtension 0
        (BitDataSpec.divisibilityBit (N j) a.1) ((n : ℤ) + a.2) =
        (if w a then (1 : ℝ) else 0) := by
      change (∀ a ∈ S, sampledBits (N j) (J j) n a ∈ {w a}) ↔ _
      refine forall₂_congr fun a ha => ?_
      rcases signedBit_zero_or_one (N j) a.1 ((n : ℤ) + a.2) with hz | hz <;>
        cases w a <;> simp [sampledBits, hj a ha, hz]
    simp [F, Set.indicator, hmem]
  rw [heq, integral_indicator_one hE, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem fairBit_singleton (b : Bool) : fairBit {b} = 1 / 2 := by
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
    rw [ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_two]
  cases b <;> simp only [fairBit, bernoulliMeasure_apply, measurableSet_singleton,
    mem_singleton_iff, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;>
    rw [← hhalf, ENNReal.coe_inj] <;>
    apply Subtype.ext <;> norm_num [unitInterval.toNNReal, unitInterval.symm]

private theorem eq_fairArray {μ : ProbabilityMeasure BitArray}
    (h : ∀ (S : Finset BitPosition) (w : BitArray),
      (μ : Measure BitArray) (Set.pi ↑S (fun a => {w a})) = (1 / 2 : ℝ≥0∞) ^ S.card) :
    μ = fairArray := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.eq_infinitePi
  intro S t _
  by_cases he : ∃ a ∈ S, t a = ∅
  · obtain ⟨a, ha, ht⟩ := he
    rw [Finset.prod_eq_zero ha (by simp [ht])]
    have hz : Set.pi (↑S : Set BitPosition) t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      simpa [ht] using hx a ha
    rw [hz, measure_empty]
  · let T := S.filter fun a => t a ≠ univ
    have hs : ∀ a ∈ T, ∃ b : Bool, t a = {b} := by
      intro a ha
      have hne := (Finset.mem_filter.mp ha).2
      have hn : t a ≠ ∅ := fun e => he ⟨a, (Finset.mem_filter.mp ha).1, e⟩
      by_cases h0 : false ∈ t a <;> by_cases h1 : true ∈ t a
      · exact (hne (by ext b; cases b <;> simp [h0, h1])).elim
      · exact ⟨false, by ext b; cases b <;> simp [h0, h1]⟩
      · exact ⟨true, by ext b; cases b <;> simp [h0, h1]⟩
      · exact (hn (by ext b; cases b <;> simp [h0, h1])).elim
    let w : BitArray := fun a => if ha : a ∈ T then (hs a ha).choose else false
    have hw (a) (ha : a ∈ T) : t a = {w a} := by
      simpa [w, ha] using (hs a ha).choose_spec
    have hbox : Set.pi (↑S : Set BitPosition) t = Set.pi ↑T (fun a => {w a}) := by
      ext x
      constructor
      · intro hx a ha
        change x a ∈ {w a}
        rw [← hw a ha]
        exact hx a (Finset.mem_filter.mp ha).1
      · intro hx a ha
        by_cases hu : t a = univ
        · simp [hu]
        · have ht : a ∈ T := Finset.mem_filter.mpr ⟨ha, hu⟩
          rw [hw a ht]
          exact hx a ht
    rw [hbox, h, ← Finset.prod_filter_mul_prod_filter_not S (fun a => t a ≠ univ)]
    have h1 : ∏ a ∈ S.filter (fun a => ¬t a ≠ univ), fairBit (t a) = 1 := by
      apply Finset.prod_eq_one
      intro a ha
      rw [not_ne_iff.mp (Finset.mem_filter.mp ha).2, measure_univ]
    rw [h1, mul_one]
    change _ = ∏ a ∈ T, fairBit (t a)
    rw [Finset.prod_congr rfl (fun a ha => by rw [hw a ha, fairBit_singleton]), Finset.prod_const]

/-- Cylinder masses identify all subsequential limits on the compact bit space. -/
private theorem bits_tendsto (N : ℕ → ℕ+) (J : ℕ → ℕ)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (hJ : Tendsto J atTop atTop) :
    Tendsto (fun j => bitLaw (N j) (J j)) atTop (𝓝 fairArray) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨μ, _, φ, hφ, hμ⟩ := (isCompact_univ (X := ProbabilityMeasure BitArray)).tendsto_subseq
    (x := fun j => bitLaw (N (ns j)) (J (ns j))) (fun _ => mem_univ _)
  refine ⟨φ, ?_⟩
  have heq : μ = fairArray := by
    apply eq_fairArray
    intro S w
    let P : Set BitArray := Set.pi ↑S (fun a => {w a})
    have hP : IsClopen P := by
      have heq : P = ⋂ a ∈ S, (fun x : BitArray => x a) ⁻¹' {w a} := by ext x; simp [P]
      rw [heq]
      exact S.finite_toSet.isClopen_biInter fun a _ =>
        (isClopen_discrete {w a}).preimage (continuous_apply a)
    have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hμ hP
    have ht' := ENNReal.continuous_coe.continuousAt.tendsto.comp ht
    have hlim : Tendsto (fun j => (bitLaw (N (ns (φ j))) (J (ns (φ j))) :
        Measure BitArray) P) atTop (𝓝 ((μ : Measure BitArray) P)) := by
      have heq : (ENNReal.ofNNReal ∘ fun j => bitLaw (N (ns (φ j))) (J (ns (φ j))) P) =
          (fun j => (bitLaw (N (ns (φ j))) (J (ns (φ j))) : Measure BitArray) P) := by
        funext j
        exact ENNReal.coe_toNNReal (measure_ne_top _ _)
      rw [show (μ : Measure BitArray) P = (μ P : ℝ≥0∞) from
        (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm, ← heq]
      exact ht'
    exact tendsto_nhds_unique hlim ((patternMass N J hN hJ S w).comp (hns.comp hφ.tendsto_atTop))
  exact heq ▸ hμ

private def digitIndex (i : ℕ) : ℕ+ := ⟨i + 1, i.succ_pos⟩

private def decode (w : BitArray) : Path ℝ :=
  fun h => binaryValue (fun i => w (digitIndex i, h))

private theorem continuous_decode : Continuous decode := by
  apply continuous_pi
  intro h
  unfold decode binaryValue
  apply continuous_tsum (u := fun i => (1 / 2 : ℝ) ^ (i + 1))
  · intro i
    exact ((continuous_of_discreteTopology (f := fun b : Bool => (digitValue b : ℝ))).comp
      (continuous_apply (digitIndex i, h))).mul continuous_const
  · simpa only [pow_succ] using
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2)
  · intro i w
    cases hw : w (digitIndex i, h) <;>
      simp [hw, digitValue]

private theorem decode_sample (N J n : ℕ) :
    decode (sampledBits N J n) = shiftedRow (CoreSpec.signedExtension 0
      (BitDataSpec.binaryRow N J)) n := by
  classical
  ext h
  let z : ℤ := (n : ℤ) + h
  change (∑' i : ℕ, (digitValue (sampledBits N J n (digitIndex i, h)) : ℝ) *
    (1 / 2 : ℝ) ^ (i + 1)) = CoreSpec.signedExtension 0 (BitDataSpec.binaryRow N J) z
  rw [tsum_eq_sum (s := Finset.range J)]
  · by_cases hz : 0 < z
    · simp only [CoreSpec.signedExtension, hz, ↓reduceIte, BitDataSpec.binaryRow]
      apply Finset.sum_congr rfl
      intro i hi
      have hj : (digitIndex i : ℕ) ≤ J := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      have he : (digitValue (sampledBits N J n (digitIndex i, h)) : ℝ) =
          BitDataSpec.divisibilityBit N (digitIndex i) z.toNat := by
        have hb := signedBit_zero_or_one N (digitIndex i) z
        simp only [CoreSpec.signedExtension, hz, ↓reduceIte] at hb
        rcases hb with hb | hb <;>
          simp [sampledBits, digitValue, ← show z = (n : ℤ) + h from rfl, hj,
            CoreSpec.signedExtension, hz, hb]
      rw [he, mul_comm]
      rfl
    · simp [sampledBits, digitValue, ← show z = (n : ℤ) + h from rfl,
        CoreSpec.signedExtension, hz]
  · intro i hi
    have hj : ¬ (digitIndex i : ℕ) ≤ J := by
      simpa [digitIndex, Finset.mem_range, Nat.succ_le_iff] using hi
    simp [sampledBits, digitValue, hj]

private theorem decode_fairArray : fairArray.map decode = iid uniformLetter := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  let read : (ℕ+ → Bool) → (ℕ → Bool) := fun w i => w (digitIndex i)
  let regroup : BitArray → (ℤ → ℕ+ → Bool) := fun w h a => w (a, h)
  have hr : Measurable read := by fun_prop
  have hreg : Measurable regroup := by fun_prop
  have hv : Measurable binaryValue := measurable_value
  have hread : (Measure.infinitePi (fun _ : ℕ+ => fairBit)).map read =
      Measure.infinitePi (fun _ : ℕ => fairBit) :=
    Measure.map_infinitePi_infinitePi_of_inj (f := digitIndex) (by
      intro a b hab
      have := congrArg PNat.val hab
      dsimp [digitIndex] at this
      omega)
  have hregroup : (fairArray : Measure BitArray).map regroup =
      Measure.infinitePi (fun _ : ℤ => Measure.infinitePi (fun _ : ℕ+ => fairBit)) := by
    let swap : BitArray → (ℤ × ℕ+ → Bool) := fun w a => w a.swap
    have hs : Measurable swap := by fun_prop
    let curry := MeasurableEquiv.curry ℤ ℕ+ Bool
    change (fairArray : Measure BitArray).map (curry ∘ swap) = _
    rw [← Measure.map_map curry.measurable hs]
    have hswap : (fairArray : Measure BitArray).map swap =
        Measure.infinitePi (fun _ : ℤ × ℕ+ => fairBit) :=
      Measure.map_infinitePi_infinitePi_of_inj (f := Prod.swap) Prod.swap_injective
    rw [hswap]
    exact Measure.infinitePi_map_curry (fun (_ : ℤ) (_ : ℕ+) => fairBit)
  change (fairArray : Measure BitArray).map
    ((fun x : ℤ → ℕ+ → Bool => fun h => (binaryValue ∘ read) (x h)) ∘ regroup) = _
  have hm : Measurable (fun x : ℤ → ℕ+ → Bool => fun h => (binaryValue ∘ read) (x h)) :=
    measurable_pi_iff.2 fun h => (hv.comp hr).comp (measurable_pi_apply h)
  rw [← Measure.map_map hm hreg, hregroup,
    Measure.infinitePi_map_pi _ (fun _ => hv.comp hr)]
  simp only [← Measure.map_map hv hr, hread, value_law]
  rfl

theorem binaryRowLimit : binaryRowLimitStatement := by
  intro N J d hN hJ
  let rows := fun j => BitDataSpec.binaryRow (N j) (J j)
  have h0 : ShiftLawSpec.IsOrdinaryShiftLimitAlong 0 rows N (iid uniformLetter) := by
    refine ⟨hN, ?_⟩
    have h := (ProbabilityMeasure.continuous_map continuous_decode).continuousAt.tendsto.comp
      (bits_tendsto N J hN hJ)
    rw [decode_fairArray] at h
    have hemp (j) : (bitLaw (N j) (J j)).map decode =
        ShiftLawSpec.ordinaryEmpiricalLaw 0 (rows j) (N j) := by
      rw [bitLaw, map_map _ (measurable_of_countable _) continuous_decode.measurable]
      unfold ShiftLawSpec.ordinaryEmpiricalLaw empiricalLaw
      congr 1
      funext n
      exact decode_sample (N j) (J j) n
    exact h.congr fun j => hemp j
  apply (ComplexShiftLimits.ShiftLaws.nonpositiveConvention
    (fun j => CoreSpec.signedExtension 0 (rows j))
    (fun j => CoreSpec.signedExtension d (rows j)) N (iid uniformLetter)
    (fun j z hz => by simp [CoreSpec.signedExtension, hz])).mp h0

private theorem empirical_letterMap {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : A → B) (hf : Measurable f) (a : A) (r : ℕ → A) (N : ℕ+) :
    (ShiftLawSpec.ordinaryEmpiricalLaw a r N).map (fun x h => f (x h)) =
      ShiftLawSpec.ordinaryEmpiricalLaw (f a) (f ∘ r) N := by
  unfold ShiftLawSpec.ordinaryEmpiricalLaw empiricalLaw
  have hmap : Measurable (fun (x : Path A) h => f (x h)) :=
    measurable_pi_iff.2 fun h => hf.comp (measurable_pi_apply h)
  rw [map_map _ (measurable_of_countable _) hmap]
  congr 1
  funext n h
  by_cases hh : 0 < (n : ℤ) + h <;>
    simp [shiftedRow, CoreSpec.signedExtension, hh]

theorem binaryRowJointLimit : binaryRowJointLimitStatement := by
  intro A _ _ _ _ N J d a rows ρ hJ hρ hz
  open ShiftLawSpec (ordinaryEmpiricalLaw) in
  let L j := ordinaryEmpiricalLaw (d, a)
    (fun n => (BitDataSpec.binaryRow (N j) (J j) n, rows j n)) (N j)
  let f : Path (ℝ × A) → Path ℝ := fun x h => (x h).1
  let g : Path (ℝ × A) → Path A := fun x h => (x h).2
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have hN := hρ.1
  have hfst : Tendsto (fun j => (L j).map f) atTop (𝓝 (iid uniformLetter)) := by
    have H := (binaryRowLimit N J d hN hJ).2
    exact H.congr fun j => (empirical_letterMap Prod.fst measurable_fst (d, a) _ (N j)).symm
  have hsnd : Tendsto (fun j => (L j).map g) atTop (𝓝 ρ) :=
    hρ.2.congr fun j => (empirical_letterMap Prod.snd measurable_snd (d, a) _ (N j)).symm
  have ht : ExtractSpec.TightLaws L := by
    let m := ShiftLimits.ProcessSpec.marginal (E := ℝ × A) 0
    let m₁ := ShiftLimits.ProcessSpec.marginal (E := ℝ) 0
    let m₂ := ShiftLimits.ProcessSpec.marginal (E := A) 0
    have h₁ : Tendsto (fun j => (m (L j)).map Prod.fst) atTop
        (𝓝 (m₁ (iid uniformLetter))) := by
      have H := (ProbabilityMeasure.continuous_map (continuous_apply (0 : ℤ))).continuousAt.tendsto.comp hfst
      refine H.congr fun j => ?_
      change (m₁ ((L j).map f)) = _
      dsimp only [m, m₁, ShiftLimits.ProcessSpec.marginal]
      rw [map_map _ hf.measurable (measurable_pi_apply _),
        map_map _ (measurable_pi_apply (0 : ℤ)) measurable_fst]
      rfl
    have h₂ : Tendsto (fun j => (m (L j)).map Prod.snd) atTop (𝓝 (m₂ ρ)) := by
      have H := (ProbabilityMeasure.continuous_map (continuous_apply (0 : ℤ))).continuousAt.tendsto.comp hsnd
      refine H.congr fun j => ?_
      change (m₂ ((L j).map g)) = _
      dsimp only [m, m₂, ShiftLimits.ProcessSpec.marginal]
      rw [map_map _ hg.measurable (measurable_pi_apply _),
        map_map _ (measurable_pi_apply (0 : ℤ)) measurable_snd]
      rfl
    exact (Extract.ordinaryExtraction N (d, a)
      (fun j n => (BitDataSpec.binaryRow (N j) (J j) n, rows j n)) hN
      (tightPair _ (Extract.weakLimitTight _ _ h₁) (Extract.weakLimitTight _ _ h₂))).1
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ A ℤ
  let p := ((iid uniformLetter : Measure (Path ℝ)).prod (ρ : Measure (Path A)))
  let μ : ProcessLaw (ℝ × A) := ProbabilityMeasure.map (⟨p, inferInstance⟩ : ProbabilityMeasure (Path ℝ × Path A)) e.symm
  have hμ : (μ : Measure (Path (ℝ × A))).map e = p := by
    rw [show (μ : Measure (Path (ℝ × A))) = p.map e.symm from rfl,
      Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  -- Tightness gives a stationary joining on a further subsequence.
  have hL : Tendsto L atTop (𝓝 μ) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    have htns : ExtractSpec.TightLaws (L ∘ ns) := by
      apply IsTightMeasureSet.subset ht
      rintro _ ⟨j, rfl⟩
      exact mem_range_self (ns j)
    obtain ⟨φ, ν, hφ, hν⟩ := Extract.probabilitySubsequence (L ∘ ns) htns
    let k := ns ∘ φ
    have hk : Tendsto k atTop atTop := hns.comp hφ.tendsto_atTop
    have hstat : ShiftLimits.ProcessSpec.Stationary ν :=
      ComplexShiftLimits.ShiftLaws.stationary
        (fun j => CoreSpec.signedExtension (d, a)
          (fun n => (BitDataSpec.binaryRow (N (k j)) (J (k j)) n, rows (k j) n)))
        (N ∘ k) ν ⟨hN.comp hk, hν⟩
    have hfirst : firstProcessMarginal ν = iid uniformLetter :=
      tendsto_nhds_unique ((ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp hν)
        (hfst.comp hk)
    have hsecond : secondProcessMarginal ν = ρ :=
      tendsto_nhds_unique ((ProbabilityMeasure.continuous_map hg).continuousAt.tendsto.comp hν)
        (hsnd.comp hk)
    have hp := ComplexShiftLimits.iidZeroEntropyJoining ν uniformLetter ρ
      ⟨hstat, hfirst, hsecond⟩ hz
    have he : ν = μ :=
      ProbabilityMeasure.toMeasure_injective
        (e.map_measurableEquiv_injective (hp.trans hμ.symm))
    exact ⟨φ, he ▸ hν⟩
  refine ⟨μ, ⟨hN, hL⟩, ?_, ?_, hμ⟩
  · exact tendsto_nhds_unique ((ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp hL) hfst
  · exact tendsto_nhds_unique ((ProbabilityMeasure.continuous_map hg).continuousAt.tendsto.comp hL) hsnd

theorem binaryRowPA : binaryRowPAStatement :=
  binaryRow_tests_phaseApproximable

end
end ArithmeticShiftLaws
