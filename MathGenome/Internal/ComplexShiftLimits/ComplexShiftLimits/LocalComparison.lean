import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalComparison
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GoodLocalAgreement
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalRatio
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits

open LocalComparisonSpec ResidueSpec LocalPairsSpec RadialSpec CosetTestSpec
open LocalRatioSpec TopCoordinatesSpec LiveModulusSpec LiveProgressionsSpec
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

open private positive_live_run diff_iter_div from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GoodLocalAgreement
open private residue_translate from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveProgressions

noncomputable section

private theorem ratio_of_signal {d₁ d₂ p₁ p₂ : Circle}
    (h : d₁ * p₁ = d₂ * p₂) : p₂ / p₁ = d₁ / d₂ := by
  apply (div_eq_div_iff_mul_eq_mul).2
  simpa only [mul_comm p₂ d₂, mul_comm p₁ d₁] using h.symm

private theorem leading_power_of_live_run (B : Set Nat.Primes) (k : ℕ) (q : ℕ+)
    (z : ProfiniteInt) (P₁ P₂ : ShiftSpec.Path Circle)
    (hP₁ : IsPhasePolynomial k P₁) (hP₂ : IsPhasePolynomial k P₂)
    (hk : 1 ≤ k)
    (hrun : ∀ x ∈ liveResidues B k q, ∃ h : ℤ,
      residue (liveModulus B k q : ℕ) (translate h z) = x ∧
      translate h z ∈ liveRun B (liveModulus B k q) (k + 1))
    (hclass : ∀ h j : ℤ,
      (h : ZMod (liveModulus B k q : ℕ)) = (j : ZMod (liveModulus B k q : ℕ)) →
      translate h z ∈ radialLiveSet B → translate j z ∈ radialLiveSet B →
      P₂ h / P₁ h = P₂ j / P₁ j) :
    leadingDifference k P₁ ^ ((liveModulus B k q).val ^ k) =
      leadingDifference k P₂ ^ ((liveModulus B k q).val ^ k) := by
  let L := liveModulus B k q
  let _ : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  obtain ⟨h, _, hlive⟩ := hrun 1 isUnit_one
  have hstart : translate h z ∈ radialLiveSet B := by
    simpa [ResidueSpec.translate, ResidueSpec.diagonal] using hlive (0 : Fin (k + 1))
  let F : ℤ → Circle := fun n => P₂ (h + n * (L.val : ℤ))
  let G : ℤ → Circle := fun n => P₁ (h + n * (L.val : ℤ))
  have hF := phasePolynomialProgression k P₂ h (L.val : ℤ) hP₂
  have hG := phasePolynomialProgression k P₁ h (L.val : ℤ) hP₁
  have hQ : IsPhasePolynomial k (fun n => F n / G n) := by
    change (phaseDifference 1)^[k + 1] (fun n => F n / G n) = 1
    rw [diff_iter_div]
    change (iteratedPhaseDifference (k + 1) F / iteratedPhaseDifference (k + 1) G) = 1
    rw [show iteratedPhaseDifference (k + 1) F = 1 from hF.1,
        show iteratedPhaseDifference (k + 1) G = 1 from hG.1, div_self']
  have hvals (i : Fin (k + 1)) : F i.val / G i.val = P₂ h / P₁ h := by
    apply hclass (h + (i.val : ℤ) * (L.val : ℤ)) h
    · simp [Int.cast_add, Int.cast_mul, Int.cast_natCast, L]
    · have hi := hlive i
      let t := (i.val : ℤ) * (L.val : ℤ)
      change (z + (h : ProfiniteInt)) + (t : ProfiniteInt) ∈ radialLiveSet B at hi
      rw [add_assoc, ← Int.cast_add] at hi
      exact hi
    · exact hstart
  have hconst : (fun n => F n / G n) = fun _ => P₂ h / P₁ h := by
    funext n
    simpa using phasePolynomialProgressionConstant k (fun n => F n / G n) 0 1
      (P₂ h / P₁ h) hQ (by simpa using hvals) n
  have hdiff : leadingDifference k (fun n => F n / G n) = 1 := by
    rw [hconst]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    change ((TopCoordinatesSpec.phaseDifference 1)^[m + 1] (fun _ => P₂ h / P₁ h)) 0 = 1
    have hconstDiff (c : Circle) :
        TopCoordinatesSpec.phaseDifference 1 (fun _ => c) = 1 := by
      funext n
      simp [TopCoordinatesSpec.phaseDifference]
    rw [Function.iterate_succ_apply, hconstDiff]
    have hf : TopCoordinatesSpec.phaseDifference 1 (1 : ShiftSpec.Path Circle) = 1 :=
      hconstDiff 1
    rw [Function.iterate_fixed hf]
    rfl
  have he : leadingDifference k F = leadingDifference k G := by
    apply div_eq_one.mp
    change ((phaseDifference 1)^[k] F) 0 / ((phaseDifference 1)^[k] G) 0 = 1
    rw [← congrFun (diff_iter_div k F G) 0]
    exact hdiff
  change leadingDifference k P₁ ^ (L.val ^ k) = leadingDifference k P₂ ^ (L.val ^ k)
  simpa only [← Int.natCast_pow, zpow_natCast] using (hG.2.symm.trans (he.symm.trans hF.2))

theorem localComparison : localComparisonStatement := by
  intro Ω _ μ _ T Z₁ Z₂ B χ₁ χ₂ w₁ w₂ k P₁ P₂ hT hZ₁ hZ₂ h₁ h₂ hB hw₁ hw₂ hP hm hs
  dsimp only
  let a := fun x => Z₂ x - Z₁ x
  let q := χ₁.level.lcm χ₂.level
  let L := comparisonModulus B k χ₁ χ₂
  let _ : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  have ha : AEMeasurable a μ := hZ₂.sub hZ₁
  have hg := GoodLocalAgreement.goodLocalAgreement μ T Z₁ Z₂ B χ₁ χ₂ w₁ w₂ k P₁ P₂
    hT hZ₁ hZ₂ h₁ h₂ hB hw₁ hw₂ hP hm hs
  have hp : 0 < residueHaar (radialLiveSet B) := by
    apply lt_of_lt_of_le (positive_live_run B k q hB) (measure_mono ?_)
    intro z hz
    simpa [ResidueSpec.translate, ResidueSpec.diagonal] using hz (0 : Fin (k + 2))
  have hb := (HaarDisplacement.maskAtAllSites μ T Z₁ Z₂ B B
    hT hZ₁ hZ₂ h₁ h₂ hp hp).mp hm |>.2
  have hpair : ∀ p ∉ B, localPhasePair χ₁ w₁ p = localPhasePair χ₂ w₂ p := by
    obtain ⟨x, hx⟩ := hg.exists
    exact fun p hp => (hx p hp).2.1
  have hadm : ∀ᵐ x ∂μ, AdmissibleDisplacement B χ₁ w₁ (a x) := by
    filter_upwards [hg, hb] with x hx hxb
    refine ⟨hxb, fun p hp => ?_⟩
    by_contra hn
    exact hp.2 ((hx p hp.1).2.2 hn).1
  have hj := HaarDisplacement.conditionalHaar μ T Z₁ a hT hZ₁ ha h₁
    (HaarDisplacement.displacementInvariant μ T Z₁ Z₂ h₁ h₂)
  unfold Disintegrates at hj
  rw [Measure.compProd_const] at hj
  let _ : IsProbabilityMeasure (μ.map a) := (Measure.isProbabilityMeasure_map_iff ha).2 inferInstance
  have hadmMeas : MeasurableSet {d | AdmissibleDisplacement B χ₁ w₁ d} := by
    classical
    change MeasurableSet ({d | ∀ p : B, residue p.val.val d = 0} ∩
      {d | ∀ p, PhaseActive B χ₁ w₁ p → d p = 0})
    apply MeasurableSet.inter
    · rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun p => measurableSet_eq_fun
        (OrdinaryV89.ProfiniteInt.continuous_residue p.val.val).measurable measurable_const
    · rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun p => ?_
      by_cases hp : PhaseActive B χ₁ w₁ p
      · simpa only [hp, true_implies] using
          measurableSet_eq_fun (measurable_pi_apply p : Measurable (fun d : ProfiniteInt => d p))
            (measurable_const (a := 0))
      · simp [hp]
  have hr := localRatioRandom B k χ₁ χ₂ w₁ w₂ hB hw₁ hw₂ hpair (μ.map a)
    ((ae_map_iff ha hadmMeas).2 hadm)
  rw [hj] at hr
  have hratio := ae_of_ae_map (ha.prodMk hZ₁) hr
  have hrun := existsLiveProgression B k q hB
  have hrun' := (measurePreserving_snd (μ := μ.map a) (ν := residueHaar)).quasiMeasurePreserving.ae hrun
  rw [hj] at hrun'
  have hprog := ae_of_ae_map (ha.prodMk hZ₁) hrun'
  filter_upwards [hadm, hratio, hprog, hP, hs] with x hxa hxratio hxprog hxP hxs
  have hz : Z₁ x + a x = Z₂ x := by dsimp only [a]; abel
  have heval (h : ℤ) (hh : translate h (Z₁ x) ∈ radialLiveSet B) :
      P₂ x h / P₁ x h = badCentre B w₁ w₂ *
        comparisonRatio B k χ₁ χ₂ w₁ w₂ (residue (L : ℕ) (a x))
          (residue (L : ℕ) (translate h (Z₁ x))) := by
    rw [ratio_of_signal (hxs h hh)]
    have hx := hxratio h hh
    change localFactorPath χ₁ w₁ (Z₁ x) h / localFactorPath χ₂ w₂ (Z₁ x + a x) h = _ at hx
    rwa [hz] at hx
  have hc (h j : ℤ) (he : (h : ZMod (L : ℕ)) = (j : ZMod (L : ℕ)))
      (hh : translate h (Z₁ x) ∈ radialLiveSet B) (hj' : translate j (Z₁ x) ∈ radialLiveSet B) :
      P₂ x h / P₁ x h = P₂ x j / P₁ x j := by
    rw [heval h hh, heval j hj', residue_translate, residue_translate, he]
  refine ⟨fun p => (HaarDisplacement.primeDivisibility p.val (a x)).1 (hxa.1 p), hpair, hxa.2,
    hc, fun hk => leading_power_of_live_run B k q (Z₁ x) (P₁ x) (P₂ x) hxP.1 hxP.2 hk hxprog hc, ?_⟩
  rintro rfl rfl rfl
  have hlive (h : ℤ) : translate h (Z₁ x) ∈ radialLiveSet ∅ := fun p => p.prop.elim
  have hD : localFactorPath χ₁ w₁ (Z₁ x) = localFactorPath χ₁ w₁ (Z₂ x) := by
    funext h
    have hrh := hxratio h (hlive h)
    change localFactorPath χ₁ w₁ (Z₁ x) h / localFactorPath χ₁ w₁ (Z₁ x + a x) h = _ at hrh
    rw [hz] at hrh
    apply div_eq_one.mp
    have hempty : LiveModulusSpec.liveModulusPrimes ∅ k (χ₁.level.lcm χ₁.level) = ∅ := by
      unfold LiveModulusSpec.liveModulusPrimes
      exact @Finset.filter_false_of_mem Nat.Primes (fun p => p ∈ (∅ : Set Nat.Primes))
        (fun p => Classical.propDecidable (p ∈ (∅ : Set Nat.Primes))) _ (fun _ _ hp => hp.elim)
    simpa [badCentre, badCentreTerm, CosetTestSpec.comparisonRatio, CosetTestSpec.comparisonCentre,
      hempty] using hrh
  refine ⟨hD, ?_⟩
  funext h
  have hh := hxs h (hlive h)
  change localFactorPath χ₁ w₁ (Z₁ x) h * P₁ x h =
    localFactorPath χ₁ w₁ (Z₂ x) h * P₂ x h at hh
  rw [congrFun hD h] at hh
  exact mul_left_cancel hh

end
end ComplexShiftLimits
