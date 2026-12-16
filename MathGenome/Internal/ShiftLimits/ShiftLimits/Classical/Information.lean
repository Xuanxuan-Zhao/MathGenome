import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Information
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApInformationSum

import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace ShiftLimits.Classical.Information
universe u v w x

open OrdinaryV89

theorem posteriorTower : Specs.PosteriorTower.{u, v} := ApInformation.posteriorTower
theorem posteriorZero : Specs.PosteriorZero.{u, v} := ApInformation.posteriorZero
theorem expectedDivergence : Specs.ExpectedDivergence.{u, v} := ApInformation.expectedDivergence
theorem expectedPosteriorDivergence : Specs.ExpectedPosteriorDivergence.{u, v, w} :=
  ApMutual.expectedPosteriorDivergence
theorem nonnegative : Specs.Nonnegative.{u, v, w} := ApMutual.nonnegative
theorem chainRule : Specs.ChainRule.{u, v, w, x} := ApMutual.chainRule
theorem expectedJointDivergence : Specs.ExpectedJointDivergence.{u, v, w} := ApMutual.expectedJointDivergence
theorem symmetry : Specs.Symmetry.{u, v, w} := ApMutual.symmetry
theorem finiteLetters : Specs.FiniteLetters.{u, v, w, x} := ApInformationSum.finiteLetters
theorem finiteFields : Specs.FiniteFields.{u, v, w} := ApInformationSum.finiteFields
theorem countableFields : Specs.CountableFields.{u, v, w} := ApInformationSum.countableFields
theorem countableLetters : Specs.CountableLetters.{u, v, w, x} := ApInformationSum.countableLetters
theorem separateIndependenceExample : Specs.SeparateIndependenceExample :=
  ApInformationSum.separateIndependenceExample

theorem posteriorSupportAndExpectation : Specs.PosteriorSupportAndExpectation.{u, v} := by
  intro α Ω m _ _ _ μ _ F G C hFG hG hC
  let _ : MeasurableSpace Ω := m
  have hD := ApInformation.expectedDivergence μ hFG hG hC
  have hH : 0 ≤ @conditionalEntropyReal α Ω m μ F C - @conditionalEntropyReal α Ω m μ G C :=
    sub_nonneg.mpr (ENNReal.toReal_mono (conditionalEntropy_ne_top_of_finite μ F C)
      (ApEntropy.conditioningDecreases μ hFG hG hC))
  refine ⟨?_, hD.trans_ne ENNReal.ofReal_ne_top, ?_⟩
  · filter_upwards [ApInformation.posteriorZero μ hFG hG hC] with ω hz
    intro a ha
    exact lt_of_le_of_ne ENNReal.toReal_nonneg (fun he => (ne_of_gt ha) (hz a he.symm))
  · exact (congrArg ENNReal.toReal hD).trans (ENNReal.toReal_ofReal hH)

theorem countablyManyFiniteLetters : Specs.CountablyManyFiniteLetters.{u, v, w, x} := by
  intro Ω ι α m _ _ _ _ β _ mβ _ μ _ G W R hG hW hR hind
  let _ : MeasurableSpace Ω := m
  refine ApInformationSum.countableLetters μ hG hW hR ?_ hind
  intro i
  exact ⟨_, le_rfl, MeasurableSpace.CountablyGenerated.comap (R i),
    fun E hE => ⟨E, hE, Filter.EventuallyEq.rfl⟩⟩

open private law_eq_condExp from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApEntropy

private theorem fairPosterior {μ : Measure (Bool × Bool)} [IsProbabilityMeasure μ]
    {A B : Bool × Bool → Bool} (hind : IndepFun A B μ) (a : Bool)
    (ha : μ (A ⁻¹' {a}) = (2 : ℝ≥0∞)⁻¹) :
    (fun ω => @conditionalLaw Bool (Bool × Bool) Prod.instMeasurableSpace μ
      ((inferInstance : MeasurableSpace Bool).comap B) A ω a) =ᵐ[μ] fun _ => 1 / 2 := by
  let G := (inferInstance : MeasurableSpace Bool).comap B
  let _ : MeasurableSpace (Bool × Bool) := Prod.instMeasurableSpace
  have hA : Measurable A := measurable_of_countable A
  have hB : Measurable B := measurable_of_countable B
  have hs : MeasurableSet (A ⁻¹' {a}) := hA (measurableSet_singleton a)
  refine (law_eq_condExp (μ := μ) (G := G) hA a).trans ?_
  change μ[(A ⁻¹' {a}).indicator (1 : Bool × Bool → ℝ) | G] =ᵐ[μ] fun _ => 1 / 2
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hB.comap_le
    ((integrable_const (1 : ℝ)).indicator hs)
    (fun _ _ _ => (integrable_const (1 / 2 : ℝ)).integrableOn) ?_
    stronglyMeasurable_const.aestronglyMeasurable
  rintro s ⟨t, ht, rfl⟩ _
  have he := hind.measure_inter_preimage_eq_mul {a} t (measurableSet_singleton a) ht
  rw [setIntegral_indicator hs, setIntegral_const]
  change _ = ∫ _ in B ⁻¹' t ∩ A ⁻¹' {a}, (1 : ℝ) ∂μ
  rw [setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_one, Set.inter_comm, measureReal_def, measureReal_def, he, ENNReal.toReal_mul, ha,
    ENNReal.toReal_inv]
  simp [div_eq_inv_mul, mul_comm]

theorem xorExample : Specs.XorExample := by
  classical
  let ν := Specs.fairBitLaw
  have hν (a : Bool) : ν {a} = (2 : ℝ≥0∞)⁻¹ := by simp [ν, Specs.fairBitLaw]
  have : IsProbabilityMeasure ν := ⟨by
    rw [show ν = Measure.uniformOfFinset Finset.univ from rfl, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.div_self (by simp) (by simp)⟩
  let μ := ν.prod ν
  let X : Bool × Bool → Bool := Prod.fst
  let Y : Bool × Bool → Bool := Prod.snd
  let Z : Bool × Bool → Bool := fun ω => xor (X ω) (Y ω)
  have hm (f : Bool × Bool → Bool) : Measurable f := measurable_of_countable f
  have h_atom (a b : Bool) : μ {(a, b)} = (4 : ℝ≥0∞)⁻¹ := by
    calc
      μ {(a, b)} = ν {a} * ν {b} := by
        rw [← Set.singleton_prod_singleton]
        exact Measure.prod_prod _ _
      _ = (4 : ℝ≥0∞)⁻¹ := by
        rw [hν, hν, ← ENNReal.mul_inv (by simp) (by simp)]
        norm_num
  have hZX (a b : Bool) : Z ⁻¹' {a} ∩ X ⁻¹' {b} = {(b, xor a b)} := by
    ext ⟨u, v⟩
    cases a <;> cases b <;> cases u <;> cases v <;> simp [Set.preimage, X, Y, Z, Bool.xor]
  have hZY (a b : Bool) : Z ⁻¹' {a} ∩ Y ⁻¹' {b} = {(xor a b, b)} := by
    ext ⟨u, v⟩
    cases a <;> cases b <;> cases u <;> cases v <;> simp [Set.preimage, X, Y, Z, Bool.xor]
  have hXY (a b : Bool) : X ⁻¹' {a} ∩ Y ⁻¹' {b} = {(a, b)} := by
    ext ⟨u, v⟩
    simp [X, Y, Prod.mk.injEq]
  have hmapPair (f g : Bool × Bool → Bool)
      (h : ∀ a b, μ (f ⁻¹' {a} ∩ g ⁻¹' {b}) = (4 : ℝ≥0∞)⁻¹) :
      μ.map (fun ω => (f ω, g ω)) = μ := by
    apply Measure.ext_of_singleton
    rintro ⟨a, b⟩
    rw [Measure.map_apply ((hm f).prodMk (hm g)) (measurableSet_singleton _), h_atom]
    have he : (fun ω => (f ω, g ω)) ⁻¹' {(a, b)} = f ⁻¹' {a} ∩ g ⁻¹' {b} := by
      ext ω
      simp [Prod.mk.injEq]
    rw [he]
    exact h a b
  have hmapZX := hmapPair Z X fun a b => by rw [hZX, h_atom]
  have hmapZY := hmapPair Z Y fun a b => by rw [hZY, h_atom]
  have hmapX : μ.map X = ν := by
    change (ν.prod ν).map Prod.fst = ν
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmapY : μ.map Y = ν := by
    change (ν.prod ν).map Prod.snd = ν
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmapZ : μ.map Z = ν := by
    have he := congrArg (Measure.map (Prod.fst : Bool × Bool → Bool)) hmapZX
    rw [Measure.map_map measurable_fst ((hm Z).prodMk (hm X))] at he
    exact he.trans hmapX
  have hsingle (f : Bool × Bool → Bool) (h : μ.map f = ν) (a : Bool) :
      μ (f ⁻¹' {a}) = (2 : ℝ≥0∞)⁻¹ := by
    rw [← Measure.map_apply (hm f) (measurableSet_singleton a), h, hν]
  have hind (f g : Bool × Bool → Bool) (hf : μ.map f = ν) (hg : μ.map g = ν)
      (h : μ.map (fun ω => (f ω, g ω)) = μ) : IndepFun f g μ := by
    apply (indepFun_iff_map_prod_eq_prod_map_map (hm f).aemeasurable (hm g).aemeasurable).2
    rw [hf, hg, h]
  have hIXY := hind X Y hmapX hmapY (hmapPair X Y fun a b => by rw [hXY, h_atom])
  have hIZX := hind Z X hmapZ hmapX hmapZX
  have hIZY := hind Z Y hmapZ hmapY hmapZY
  have htriple (a b c : Bool) :
      (X ⁻¹' {a} ∩ Y ⁻¹' {b}) ∩ Z ⁻¹' {c} =
        if c = xor a b then {(a, b)} else ∅ := by
    rw [hXY]
    ext ⟨u, v⟩
    cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> simp [Set.preimage, X, Y, Z, Bool.xor]
  change IsProbabilityMeasure μ ∧ _
  refine ⟨inferInstance, h_atom, fun a => ⟨hsingle X hmapX a, hsingle Y hmapY a,
    hsingle Z hmapZ a⟩, ?_, ?_, ?_, ?_, hIXY, hIZX, hIZY, ?_⟩
  · intro a b
    exact ⟨by rw [hXY, h_atom], by rw [hZX, h_atom], by rw [hZY, h_atom]⟩
  · intro a b c
    change μ ((X ⁻¹' {a} ∩ Y ⁻¹' {b}) ∩ Z ⁻¹' {c}) =
      if c = xor a b then (4 : ℝ≥0∞)⁻¹ else 0
    rw [htriple]
    split
    · exact h_atom a b
    · exact measure_empty
  · rw [ae_all_iff]
    intro a
    exact (fairPosterior hIZX.symm a (hsingle X hmapX a)).and
      (fairPosterior hIZY.symm a (hsingle Y hmapY a))
  · rintro ⟨u, v⟩
    cases u <;> cases v <;> decide
  · intro h
    have he := h.measure_inter_preimage_eq_mul {true} {(false, false)}
      (measurableSet_singleton _) (by
        rw [← Set.singleton_prod_singleton]
        exact (measurableSet_singleton _).prod (measurableSet_singleton _))
    have hId : (fun ω => (X ω, Y ω)) ⁻¹' {(false, false)} = {(false, false)} := rfl
    have hImpossible : Z ⁻¹' {true} ∩ {(false, false)} = ∅ := by
      rw [Set.inter_comm, ← hXY]
      exact htriple false false true
    rw [hId, hImpossible, measure_empty, hsingle Z hmapZ, h_atom] at he
    exact (mul_ne_zero (by simp) (by simp)) he.symm

end ShiftLimits.Classical.Information
