import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.JointFull
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CharacterNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CharacterSufficiency
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CharacterNecessity
open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.JointFull

open ShiftSpec (Positive Phase Path ProcessLaw extend jointRow empiricalLaw uniformPrefix
  IsFullShiftLimit IsMultiplicative)
open JointTestSpec JointFullSpec
open ShiftLimits.ProcessSpec (shiftedRow)
open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private attachZeroWord from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CharacterSufficiency

theorem characterCriterion_conditional
    (necessity : CharacterNecessitySpec.fullCharactersStatement)
    (primeTests : CharacterNecessitySpec.primeTestsStatement) : characterCriterionStatement := by
  intro s f hm hmod
  have h₁ := necessity f hm hmod
  have h₂ := primeTests f hm hmod
  have sufficiency := ComplexShiftLimits.characterSufficiency f hm hmod
  have h₃ : JointPrimeCharacterTests f → FullJointWords f :=
    fun h => (sufficiency h).imp fun _ hh => hh.1
  refine ⟨⟨h₁, fun h => h₃ (h₂ h)⟩, ⟨h₂, fun h => h₁ (h₃ h)⟩,
    ⟨fun h => h₂ (h₁ h), h₃⟩, ?_⟩
  intro μ hμ
  obtain ⟨ν, hν, herg⟩ := sufficiency (h₂ (h₁ ⟨μ, hμ⟩))
  have heq : μ = ν := tendsto_nhds_unique hμ hν
  exact heq ▸ herg

theorem discardZero_conditional : discardZeroStatement := by
  classical
  intro s f
  let I := retainedCoordinates f
  constructor
  · rintro ⟨μ, hμ⟩
    let R : Path (Fin s → ℂ) → Path (I → ℂ) := fun x h i => x h i
    have hR : Continuous R :=
      continuous_pi fun h => continuous_pi fun i => (continuous_apply i.val).comp (continuous_apply h)
    refine ⟨μ.map R, ?_⟩
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hR
    change Tendsto (empiricalLaw (jointRow (retainedTuple f))) atTop _
    change Tendsto (fun N => ((uniformPrefix N).map (shiftedRow (jointRow f))).map R)
      atTop _ at ht
    have hrow : R ∘ shiftedRow (jointRow f) = shiftedRow (jointRow (retainedTuple f)) := rfl
    simp_rw [probability_map_comp _ (measurable_of_countable _) hR.measurable, hrow] at ht
    exact ht
  · rintro ⟨μ, hμ⟩
    let X (S : Finset (Fin s)) (n : ℕ) : Path (Fin s → ℂ) :=
      fun h i => if i ∈ I ∪ S then shiftedRow (extend (f i)) n h else 0
    let P (x : Path (I → ℂ)) : Path (Fin s → ℂ) :=
      fun h i => if hi : i ∈ I then x h ⟨i, hi⟩ else 0
    have hP : Continuous P := by
      refine continuous_pi fun h => continuous_pi fun i => ?_
      by_cases hi : i ∈ I
      · simpa only [P, dite_eq_left hi, Function.comp_def] using
          (continuous_apply (⟨i, hi⟩ : I)).comp (continuous_apply h)
      · simpa only [P, dite_eq_right hi] using (continuous_const (y := (0 : ℂ)))
    have hseq : map Nat.succPNat atTop = atTop := OrderIso.pnatIsoNat.symm.map_atTop
    suffices h : ∀ S : Finset (Fin s), Disjoint I S →
        Tendsto (fun j => (uniformPrefix (Nat.succPNat j)).map (X S)) atTop (𝓝 (μ.map P)) by
      refine ⟨μ.map P, ?_⟩
      change Tendsto (empiricalLaw (jointRow f)) atTop _
      rw [← hseq, tendsto_map'_iff]
      change Tendsto (fun j => (uniformPrefix (Nat.succPNat j)).map (shiftedRow (jointRow f)))
        atTop _
      have hrow : X (Finset.univ \ I) = shiftedRow (jointRow f) := by
        funext n h i
        by_cases hi : i ∈ I <;> simp [X, hi, ShiftSpec.jointRow, shiftedRow,
          ShiftLimits.ProcessSpec.jointPath]
      rw [← hrow]
      exact h (Finset.univ \ I) Finset.disjoint_sdiff
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hμ.comp hseq.le) hP
      change Tendsto (fun j => ((uniformPrefix (Nat.succPNat j)).map
        (shiftedRow (jointRow (retainedTuple f)))).map P) atTop _ at ht
      have hrow : P ∘ shiftedRow (jointRow (retainedTuple f)) = X ∅ := by
        funext n h i
        by_cases hi : i ∈ I <;> simp [P, X, hi, ShiftSpec.jointRow,
          ShiftLimits.ProcessSpec.jointPath, JointTestSpec.retainedTuple, shiftedRow]
      simpa only [probability_map_comp _ (measurable_of_countable _) hP.measurable,
        hrow] using ht
    | insert i S hiS ih =>
      intro hdisj
      have hiI : i ∉ I := fun hi => Finset.disjoint_left.mp hdisj hi (Finset.mem_insert_self _ _)
      have hzero : ModulusWordTendsToZero (f i) :=
        not_not.mp (fun hh => hiI ((mem_retainedCoordinates f i).mpr hh))
      have hsmall : Disjoint I S :=
        hdisj.mono_right (Finset.subset_insert _ _)
      let U (p : Path (Fin s → ℂ) × Path ℂ) : Path (Fin s → ℂ) :=
        fun h k => if k = i then p.2 h else p.1 h k
      have hU : Continuous U := by
        refine continuous_pi fun h => continuous_pi fun k => ?_
        by_cases hk : k = i
        · simpa only [U, hk, ite_true, Function.comp_def] using (continuous_apply h).comp continuous_snd
        · simpa only [U, ite_eq_right hk, Function.comp_def] using
            (continuous_apply k).comp ((continuous_apply h).comp continuous_fst)
      have ht := attachZeroWord Nat.succPNat (fun _ => X S) (μ.map P) (f i) hzero
        hseq.le (ih hsmall)
      have hu := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hU
      have hgraph : Continuous (fun p : Path (Fin s → ℂ) => (p, (0 : Path ℂ))) :=
        continuous_id.prodMk continuous_const
      simp_rw [probability_map_comp _ (measurable_of_countable _) hU.measurable] at hu
      rw [probability_map_comp _ hgraph.measurable hU.measurable,
        probability_map_comp _ hP.measurable (hU.measurable.comp hgraph.measurable)] at hu
      have hrow (n : ℕ) :
          U (X S n, shiftedRow (extend (f i)) n) = X (insert i S) n := by
        funext h k
        by_cases hk : k = i
        · subst k
          simp [U, X]
        · simp [U, X, hk]
      have hpad (x : Path (I → ℂ)) : U (P x, 0) = P x := by
        funext h k
        by_cases hk : k = i
        · subst k
          simp [U, P, hiI]
        · simp [U, hk]
      simpa only [Function.comp_def, hrow, hpad] using hu

theorem phaseCriterion_conditional
    (necessity : CharacterNecessitySpec.fullCharactersStatement)
    (primeTests : CharacterNecessitySpec.primeTestsStatement) : phaseCriterionStatement := by
  classical
  intro s g
  let f (i : Fin s) (n : Positive) : ℂ := (g i n.val : ℂ)
  have hmul (i : Fin s) : IsMultiplicative (f i) := by
    intro m n _
    change (g i (m.val * n.val) : ℂ) = _
    exact (congrArg (fun z : Circle => (z : ℂ)) ((g i).map_mul m.property n.property)).trans
      (Circle.coe_mul _ _)
  have hnorm (i : Fin s) : extend (fun n => ‖f i n‖) = (1 : Path ℝ) := by
    funext h
    by_cases hh : 0 < h <;> simp [ShiftSpec.extend, hh, f]
  let δ₁ : ProcessLaw ℝ := ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩
  have hfullNorm (i : Fin s) : IsFullShiftLimit (extend (fun n => ‖f i n‖)) δ₁ := by
    have he (N : Positive) : empiricalLaw (extend (fun n => ‖f i n‖)) N = δ₁ := by
      rw [hnorm]
      apply ProbabilityMeasure.toMeasure_injective
      change (((uniformPrefix N).map (fun _ : ℕ => (1 : Path ℝ))) : Measure (Path ℝ)) = _
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_const]
      simp [δ₁]
    change Tendsto (empiricalLaw (extend (fun n => ‖f i n‖))) atTop _
    simp_rw [show empiricalLaw (extend (fun n => ‖f i n‖)) = fun _ => δ₁ from funext he]
    exact tendsto_const_nhds
  have hall (i : Fin s) : i ∈ retainedCoordinates f := by
    apply (mem_retainedCoordinates f i).mpr
    intro hzero
    have he := tendsto_nhds_unique (hfullNorm i) hzero
    have he' := congrArg (fun μ : ProcessLaw ℝ => (μ : Measure (Path ℝ)) {1}) he
    have hne : (0 : Path ℝ) ≠ 1 := fun hh => zero_ne_one (congrFun hh 0)
    simp [δ₁, hne] at he'
  have hmask (v : Fin s → ℤ) (n : Positive) :
      maskedCharacter (retainedTuple f) (fun i => v i.val) n = ∏ i, f i n ^ v i := by
    rw [maskedCharacter_of_common_live _ _ _ (fun i => Circle.coe_ne_zero _)]
    simp only [JointTestSpec.retainedTuple, f, Circle.norm_coe, Complex.ofReal_one, div_one]
    exact (Finset.prod_subtype (p := fun i => i ∈ retainedCoordinates f) Finset.univ
      (fun i => by simp [hall i]) (fun i => (g i n.val : ℂ) ^ v i)).symm
  have hwords : FullMaskedCharacterWords f ↔
      ∀ v : Fin s → ℤ, ∃ μ : ProcessLaw ℂ,
        IsFullShiftLimit (extend (fun n : Positive => ∏ i, f i n ^ v i)) μ := by
    constructor
    · intro h v
      have hh := h (fun i => v i.val)
      rw [show JointTestSpec.maskedCharacter (JointTestSpec.retainedTuple f) (fun i => v i.val) =
        (fun n => ∏ i, f i n ^ v i) from funext (hmask v)] at hh
      exact hh
    · intro h v
      let w (i : Fin s) := v ⟨i, hall i⟩
      have he : (fun i : ↥(retainedCoordinates f) => w i.val) = v := rfl
      simpa only [← hmask w, he] using h w
  exact (characterCriterion_conditional necessity primeTests f hmul
    (fun i => ⟨δ₁, hfullNorm i⟩)).1.trans hwords

end ComplexShiftLimits.JointFull

theorem _root_.«ComplexShiftLimits».«JointFull».«characterCriterion» : _root_.«ComplexShiftLimits».«JointFullSpec».«characterCriterionStatement» :=
  @_root_.«ComplexShiftLimits».«JointFull».«characterCriterion_conditional» (@_root_.«ComplexShiftLimits».«CharacterNecessity».«fullCharacters») (@_root_.«ComplexShiftLimits».«CharacterNecessity».«primeTests»)
theorem _root_.«ComplexShiftLimits».«JointFull».«discardZero» : _root_.«ComplexShiftLimits».«JointFullSpec».«discardZeroStatement» :=
  @_root_.«ComplexShiftLimits».«JointFull».«discardZero_conditional»
theorem _root_.«ComplexShiftLimits».«JointFull».«phaseCriterion» : _root_.«ComplexShiftLimits».«JointFullSpec».«phaseCriterionStatement» :=
  @_root_.«ComplexShiftLimits».«JointFull».«phaseCriterion_conditional» (@_root_.«ComplexShiftLimits».«CharacterNecessity».«fullCharacters») (@_root_.«ComplexShiftLimits».«CharacterNecessity».«primeTests»)
