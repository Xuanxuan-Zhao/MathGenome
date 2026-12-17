import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RestrictedExclusion
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ComponentFrequencies
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RestrictedPhases
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Inadmissible
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open Filter MeasureTheory
open scoped Topology

namespace ArithmeticShiftLaws

open CharacterDataSpec ComponentFrequencySpec InadmissibleSpec RestrictedExclusionSpec

noncomputable section

set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false

open private comparison_sub from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Stabilize
open private continuous_moment norm_moment from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Inadmissible

theorem restrictedComparisonRemoval : restrictedComparisonRemovalStatement := by
  intro N f l hl C
  obtain ⟨_, B, t, ht⟩ := hl
  obtain ⟨L, hL⟩ := exists_nat_ge B
  let E := max 1 L
  have hE : 1 ≤ E := le_max_left _ _
  have hBE : B ≤ (E : ℝ) := hL.trans (Nat.cast_le.mpr (le_max_right _ _))
  have htest (j : ℕ) : ComparisonSucceeds (N j) (l j) E := by
    refine ⟨hE, 1, 1, t j, hE, ?_, ?_⟩
    · have hn : (1 : ℝ) ≤ (N j : ℝ) := by exact_mod_cast (N j).pos
      exact (ht j).1.trans (hBE.trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hn)))
    · change CharacterPhaseSpec.primeDistance (N j) (fun n => l j n) (fun n =>
        (CharacterPhaseSpec.characterStar (1 : DirichletCharacter ℂ 1) *
          CharacterPhaseSpec.twist (t j)) n) ≤ (E : ℝ)
      rw [show CharacterPhaseSpec.characterStar (1 : DirichletCharacter ℂ 1) = 1 from
        characterStar_modulus_one _, one_mul]
      exact (ht j).2.trans hBE
  let K := C + E + 4 * (C * E) + 3
  refine ⟨K ^ 2 + C + E + C * E + 1, by omega, fun j hj => ?_⟩
  have hs := comparison_sub (N j).pos hj (htest j)
  change CharacterDataSpec.ComparisonSucceeds
    (⟨(N j : ℕ), (N j).pos⟩ : ℕ+) ((f j * l j) / l j) (K ^ 2 + C + E + C * E + 1) at hs
  have hN : (⟨(N j : ℕ), (N j).pos⟩ : ℕ+) = N j := PNat.eq rfl
  rw [mul_div_cancel_right, hN] at hs
  exact hs

private theorem restrictedCharacter {I : Type*} {N : ℕ → ℕ+}
    (l : ℕ → I → CoreSpec.CompletePhase)
    (hl : ∀ i, IsRestrictedPhaseRow (fun j => (N j : ℕ)) (fun j n => l j i n))
    (b : CharacterExponent I) :
    IsRestrictedPhaseRow (fun j => (N j : ℕ)) (fun j n => characterMonomial (l j) b n) := by
  have hpow (i : I) (z : ℤ) :
      IsRestrictedPhaseRow (fun j => (N j : ℕ)) (fun j n => l j i n ^ z) := by
    have hnat (k : ℕ) :
        IsRestrictedPhaseRow (fun j => (N j : ℕ)) (fun j n => l j i n ^ k) := by
      induction k with
      | zero =>
        simpa using IsRestrictedPhaseRow.prod (N := fun j => (N j : ℕ))
          (∅ : Finset I) (fun i j n => l j i n) (fun i _ => hl i)
      | succ k ih =>
        simpa only [pow_succ] using ih.mul (hl i)
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · simpa using hnat k
    · simpa using (hnat k).conj
  have hp := IsRestrictedPhaseRow.prod b.support (fun i j n => l j i n ^ b i)
    (fun i _ => hpow i (b i))
  have he (j n : ℕ) : CharacterDataSpec.characterMonomial (l j) b n =
      ∏ i ∈ b.support, l j i n ^ b i :=
    ArithmeticShiftLaws.characterMonomial_eval (l j) b n
  simpa only [he] using hp

private theorem augmentedCharacter {s : ℕ} {I : Type*}
    (v : Fin s → CoreSpec.CompletePhase) (t : ℕ → Fin s → ℝ)
    (l : ℕ → I → CoreSpec.CompletePhase) (j : ℕ) (b : CharacterExponent (Fin s ⊕ I)) :
    characterMonomial (augmentedRow v t l j) b =
      characterMonomial (removeComponentFrequencies v t j) (Finsupp.sumFinsuppEquivProdFinsupp b).1 *
        characterMonomial (l j) (Finsupp.sumFinsuppEquivProdFinsupp b).2 := by
  unfold ArithmeticShiftLaws.characterMonomial CharacterDataSpec.characterMonomial
  conv_lhs => rw [← Finsupp.comapDomain_sumElim_comapDomain b, Finsupp.prod_sumElim]
  rfl

private theorem integral_with_background {Ω Y : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {bg : Ω → Y} (hbg : Measurable bg)
    {f : Ω → ℂ} (hf : Measurable f) (hfn : ∀ x, ‖f x‖ ≤ 1)
    (hzero : P.completion[f | ComplexShiftLimits.EntropySpec.completedField P
      (MeasurableSpace.comap bg inferInstance)] =ᵐ[P.completion] 0)
    {W : Y → ℂ} (hW : Measurable W) (K : ℝ) (hWK : ∀ y, ‖W y‖ ≤ K) :
    ∫ x, W (bg x) * f x ∂P = 0 := by
  let M := @NullMeasurableSpace.instMeasurableSpace Ω mΩ P
  let Pc : @Measure Ω M := P.completion
  let G := MeasurableSpace.comap bg inferInstance
  let B := @ComplexShiftLimits.EntropySpec.completedField Ω mΩ P G
  have hM : mΩ ≤ M := fun _ h => h.nullMeasurableSet
  have hB : B ≤ M := fun _ ⟨s, hs, he⟩ => ⟨s, hbg.comap_le _ hs, he⟩
  have hGB : G ≤ B := fun s hs => ⟨s, hs, EventuallyEq.rfl⟩
  have ht : Pc.trim hM = P :=
    @Measure.ext Ω mΩ _ _ fun _ hs => trim_measurableSet_eq hM hs
  have hWG : @Measurable Ω ℂ G _ (W ∘ bg) :=
    hW.comp (show @Measurable Ω Y G _ bg from Measurable.of_comap_le le_rfl)
  have hWc : StronglyMeasurable[B] (W ∘ bg) := hWG.stronglyMeasurable.mono hGB
  have : IsFiniteMeasure Pc := ⟨@measure_lt_top Ω mΩ P _ Set.univ⟩
  have hfc : Integrable f Pc :=
    Integrable.of_bound (hf.stronglyMeasurable.mono hM).aestronglyMeasurable 1
      (Eventually.of_forall hfn)
  have : SigmaFinite (Pc.trim hB) := (isFiniteMeasure_trim (μ := Pc) hB).toSigmaFinite
  have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
    hB hWc hfc K (Eventually.of_forall fun x => hWK (bg x))
  let F : Ω → ℂ := fun x => W (bg x) * f x
  have hF : @Measurable Ω ℂ mΩ _ F := (hW.comp hbg).mul hf
  change ∫ x, F x ∂P = 0
  calc
    _ = ∫ x, F x ∂Pc := ht ▸ (integral_trim (μ := Pc) hM hF.stronglyMeasurable).symm
    _ = ∫ x, Pc[F | B] x ∂Pc := (integral_condExp hB).symm
    _ = 0 := ?_
  refine (integral_congr_ae (hpull.trans ?_)).trans (integral_zero _ _)
  filter_upwards [hzero] with x hx
  change W (bg x) * Pc[f | B] x = 0
  rw [show Pc[f | B] x = 0 from hx, mul_zero]

theorem restrictedConditionalMoment : restrictedConditionalMomentStatement := by
  intro s I J _ _ N v t Γ l r μ hI hout hl hr hlim k h a hh ⟨i, hi⟩
  have hInv : APhaseEstimatesSpec.PhaseInverseEstimate := by
    rcases hI with hInv | htop
    · exact hInv
    · simp [htop] at hi
  let f := augmentedRow v t l
  let b := (Finsupp.sumFinsuppEquivProdFinsupp (a i)).1
  let c := (Finsupp.sumFinsuppEquivProdFinsupp (a i)).2
  have hfail (C : ℕ) : ∀ᶠ j in atTop, ¬ ComparisonSucceeds (N j)
      (characterMonomial (f j) (a i)) C := by
    obtain ⟨D, _, hD⟩ := restrictedComparisonRemoval N
      (fun j => characterMonomial (removeComponentFrequencies v t j) b)
      (fun j => characterMonomial (l j) c) (restrictedCharacter l hl c) C
    filter_upwards [hout b hi D] with j hj hc
    apply hj (hD j ?_)
    simpa only [f, augmentedCharacter, b, c] using hc
  obtain ⟨φ, hφ, hstable⟩ := stabilizeComparisonTests N f
  have hna : a i ∉ admissibleExponents (N ∘ φ) (f ∘ φ) := by
    rintro ⟨C, _, hC⟩
    obtain ⟨j, hj, hj'⟩ := (hC.and (hφ.tendsto_atTop.eventually (hfail C))).exists
    exact hj' hj
  have hr' : BackgroundSpec.HasPolynomialFrequencyGrowth (N ∘ φ) (r ∘ φ) := by
    intro j
    obtain ⟨C, hC, hb⟩ := hr j
    exact ⟨C, hC, fun n => hb (φ n)⟩
  have hlim' : ShiftLawSpec.IsPrefixLimitAlong (N ∘ φ)
      (fun j => ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
        (jointRow ((f ∘ φ) j) ((r ∘ φ) j)) ((N ∘ φ) j)) μ :=
    ⟨hlim.1.comp hφ.tendsto_atTop, hlim.2.comp hφ.tendsto_atTop⟩
  have hz := inadmissibleConditionalMoment (N ∘ φ) (f ∘ φ) (r ∘ φ) μ
    hInv hstable hr' hlim' k h a hh ⟨i, hna⟩
  refine ⟨hz, ?_⟩
  intro q ψ A hA m coords g hg ⟨K, hK⟩
  let W (y : BackgroundSpec.Point J) :=
    A.indicator (fun _ => (1 : ℂ)) y.2.1 *
      ψ (ResidueSpecs.residueValue (q : ℕ) y.1) *
      g (fun i => y.2.2 (coords i).1 (coords i).2)
  have hbg : Measurable (@background (Fin s ⊕ I) J) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      (Measurable.of_eval fun u =>
        measurable_snd.comp ((measurable_pi_apply u).comp measurable_snd.snd)))
  have hψ : Measurable ψ := Measurable.of_discrete
  have hW : Measurable W :=
    (((measurable_const.indicator hA).comp measurable_snd.fst).mul
      (hψ.comp ((OrdinaryV89.ProfiniteInt.continuous_residue (q : ℕ)).measurable.comp
        measurable_fst))).mul (hg.comp (Measurable.of_eval fun j =>
          (measurable_pi_apply (coords j).2).comp
            ((measurable_pi_apply (coords j).1).comp measurable_snd.snd)))
  let L := ∑ u : ZMod (q : ℕ), ‖ψ u‖
  have hL (u : ZMod (q : ℕ)) : ‖ψ u‖ ≤ L :=
    Finset.single_le_sum (fun v _ => norm_nonneg (ψ v)) (Finset.mem_univ u)
  have hWK (y : BackgroundSpec.Point J) : ‖W y‖ ≤ L * K := by
    have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK (fun _ => 1))
    have hU : ‖A.indicator (fun _ => (1 : ℂ)) y.2.1‖ ≤ 1 := by
      by_cases hy : y.2.1 ∈ A <;> simp [Set.indicator, hy]
    simp only [W, norm_mul]
    calc
      _ ≤ 1 * L * K := mul_le_mul
        (mul_le_mul hU (hL _) (norm_nonneg _) zero_le_one) (hK _) (norm_nonneg _)
        (mul_nonneg zero_le_one ((norm_nonneg _).trans (hL (0 : ZMod (q : ℕ)))))
      _ = _ := by rw [one_mul]
  exact integral_with_background hbg (continuous_moment h a).measurable
    (fun x => (norm_moment h a x).le) hz hW (L * K) hWK

end

end ArithmeticShiftLaws
