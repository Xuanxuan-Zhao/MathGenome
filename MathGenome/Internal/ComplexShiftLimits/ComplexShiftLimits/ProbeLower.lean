import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseNecessity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ProbeLower
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalStrength
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueFourier
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits

noncomputable section

set_option backward.isDefEq.respectTransparency false

open ShiftSpec (Positive Path ProcessLaw)
open ProbeSpec (IsProbeTest probeScore harmonicProbe phaseHarmonic)
open ProbeLowerSpec (observedHarmonicNorm)

open private probeScore_le_one probeScores_nonempty from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Probe

private theorem score_le_probe {b : ℤ} {J N : Positive} {f : Positive → ℂ}
    {t : ℝ} {ψ : ℕ → ℂ} (ht : IsProbeTest J N t ψ) :
    probeScore b f N t ψ ≤ harmonicProbe b J f N := by
  apply le_csSup (a := probeScore b f N t ψ) (show BddAbove _ from ⟨1, ?_⟩)
  · exact ⟨t, ψ, ht, rfl⟩
  · rintro _ ⟨t', ψ', ht', rfl⟩
    exact probeScore_le_one ht'

private theorem probe_nonneg (b : ℤ) (J N : Positive) (f : Positive → ℂ) :
    0 ≤ harmonicProbe b J f N := by
  obtain ⟨_, t, ψ, ht, rfl⟩ := probeScores_nonempty b J N f
  exact (norm_nonneg _).trans (score_le_probe ht)

private theorem eventually_probeTest {N J : ℕ → Positive}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hJ : Tendsto (fun j => (J j : ℕ)) atTop atTop)
    {t : ℕ → ℝ} {C : ℝ}
    (ht : ∀ᶠ j in atTop, |t j| ≤ ((N j : ℕ) : ℝ) ^ C)
    (m : ℤ) {q : ℕ} (hq : 0 < q) {ψ : ℕ → ℂ}
    (hψ : Function.Periodic ψ q) (hψ₁ : ∀ n, ‖ψ n‖ ≤ 1) :
    ∀ᶠ j in atTop, IsProbeTest (J j) (N j) ((m : ℝ) * t j) ψ := by
  let k : ℕ := ⌈max (C + 1) 0⌉₊
  have hk : C + 1 ≤ (k : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  filter_upwards [ht, hN.eventually_ge_atTop m.natAbs, hJ.eventually_ge_atTop q,
    hJ.eventually_ge_atTop k] with j hj hNm hJq hJk
  have hN₁ : (1 : ℝ) ≤ ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).pos
  have hm : |(m : ℝ)| ≤ ((N j : ℕ) : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hNm
  refine ⟨?_, ?_, hψ₁⟩
  · calc
      |(m : ℝ) * t j| = |(m : ℝ)| * |t j| := abs_mul _ _
      _ ≤ ((N j : ℕ) : ℝ) * ((N j : ℕ) : ℝ) ^ C :=
        mul_le_mul hm hj (abs_nonneg _) (by positivity)
      _ = ((N j : ℕ) : ℝ) ^ (C + 1) := by
        rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
      _ ≤ ((N j : ℕ) : ℝ) ^ ((J j : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN₁ (hk.trans (by exact_mod_cast hJk))
      _ = ((N j : ℕ) : ℝ) ^ (J j : ℕ) := Real.rpow_natCast _ _
  · obtain ⟨k', hk'⟩ := Nat.dvd_factorial hq hJq
    rw [hk', Nat.mul_comm]
    exact hψ.nat_mul k'

open private measurableHarmonic from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalStrength
open private norm_phaseHarmonic_le_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Probe

/-- Saturating a conditioning field by ambient null sets leaves its projection unchanged. -/
private theorem condExp_completed {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    (hG : G ≤ mΩ)
    {Y : Ω → ℂ} (hY : Integrable Y μ) :
    μ[Y | G] =ᵐ[μ.completion] μ.completion[Y | @EntropySpec.completedField Ω mΩ μ G] := by
  let Ωc := @NullMeasurableSpace Ω mΩ μ
  let M : MeasurableSpace Ωc := @NullMeasurableSpace.instMeasurableSpace Ω mΩ μ
  letI : MeasurableSpace Ω := mΩ
  let Pc : @Measure Ωc M := μ.completion
  have hM : mΩ ≤ M := fun _ h => h.nullMeasurableSet
  have htrim : @Measure.trim Ω mΩ M Pc hM = μ :=
    @Measure.ext Ω mΩ _ _ fun _ h => trim_measurableSet_eq hM h
  let : IsFiniteMeasure Pc := ⟨@measure_lt_top Ω mΩ μ _ Set.univ⟩
  let Gc := @EntropySpec.completedField Ω mΩ μ G
  have hGc : Gc ≤ M := fun _ ⟨B, hB, he⟩ => ⟨B, hG B hB, he⟩
  let : SigmaFinite (Pc.trim hGc) := (isFiniteMeasure_trim (μ := Pc) hGc).toSigmaFinite
  have hGGc : G ≤ Gc := fun B hB => ⟨B, hB, Filter.EventuallyEq.rfl⟩
  have hZ : Integrable (μ[Y | G]) μ := integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq (μ := Pc) hGc
    (integrable_of_integrable_trim hM (htrim.symm ▸ hY))
    (fun _ _ _ => (integrable_of_integrable_trim hM (htrim.symm ▸ hZ)).integrableOn) ?_ ?_
  · rintro A ⟨B, hB, he⟩ _
    have he' : A =ᵐ[Pc] B := he
    have changeMeasure (q : Ω → ℂ) (hq : Integrable q μ) :
        (∫ x in B, q x ∂Pc) = ∫ x in B, q x ∂μ := by
      calc
        _ = ∫ x, B.indicator q x ∂Pc := (integral_indicator (hM B (hG B hB))).symm
        _ = ∫ x, B.indicator q x ∂μ :=
          (integral_trim_ae hM (htrim.symm ▸
            (hq.indicator (hG B hB)).aestronglyMeasurable)).trans
            (congrArg (fun ν : @Measure Ω mΩ => @integral Ω ℂ _ _ mΩ ν (B.indicator q)) htrim)
        _ = _ := integral_indicator (hG B hB)
    calc
      _ = ∫ x in B, μ[Y | G] x ∂Pc := setIntegral_congr_set he'
      _ = ∫ x in B, μ[Y | G] x ∂μ := changeMeasure _ hZ
      _ = ∫ x in B, Y x ∂μ := setIntegral_condExp hG hY hB
      _ = ∫ x in B, Y x ∂Pc := (changeMeasure _ hY).symm
      _ = _ := (setIntegral_congr_set he').symm
  · exact (stronglyMeasurable_condExp.mono hGGc).aestronglyMeasurable

private theorem condExp_pullback {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : Ω → Ω'} (hT : MeasurePreserving T μ ν) {G : MeasurableSpace Ω'}
    (hG : G ≤ mΩ') {Y : Ω' → ℂ} (hY : Integrable Y ν) :
    ν[Y | G] ∘ T =ᵐ[μ] μ[Y ∘ T | G.comap T] := by
  letI : MeasurableSpace Ω := mΩ
  letI : MeasurableSpace Ω' := mΩ'
  have hle : G.comap T ≤ mΩ :=
    (MeasurableSpace.comap_mono hG).trans hT.measurable.comap_le
  have hZ : Integrable (ν[Y | G]) ν := integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq hle (hT.integrable_comp_of_integrable hY)
    (fun _ _ _ => (hT.integrable_comp_of_integrable hZ).integrableOn) ?_ ?_
  · rintro A ⟨B, hB, rfl⟩ _
    have pull (q : Ω' → ℂ) (hq : Integrable q ν) :
        (∫ x in T ⁻¹' B, q (T x) ∂μ) = ∫ x in B, q x ∂ν := by
      have hm : AEStronglyMeasurable q (μ.map T) := hT.map_eq.symm ▸ hq.aestronglyMeasurable
      rw [← setIntegral_map (hG B hB) hm hT.measurable.aemeasurable, hT.map_eq]
    change (∫ x in T ⁻¹' B, ν[Y | G] (T x) ∂μ) = ∫ x in T ⁻¹' B, Y (T x) ∂μ
    rw [pull _ hZ, pull _ hY]
    exact setIntegral_condExp hG hY hB
  · exact (stronglyMeasurable_condExp.measurable.comp (comap_measurable T)
      ).stronglyMeasurable.aestronglyMeasurable

open ResidueSpec (ProfiniteInt residue residueHaar localFactor ModelCharacter)
open ShiftSpec (Phase)

open ResidueFourierSpec

private theorem finiteMultiplier (D : ProfiniteInt → ℂ) (hD : Measurable D)
    (hD₁ : ∀ z, ‖D z‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (_ : NeZero q) (ψ : ZMod q → ℂ),
      (∀ a, ‖ψ a‖ ≤ 1) ∧ (∫ z, ‖D z - ψ (residue q z)‖ ∂residueHaar) < ε := by
  obtain ⟨e, he, _, hpres, hproj⟩ := ResidueFourier.profiniteModel
  have hf : Measurable (D ∘ e) := hD.comp he.measurable
  have hi : Integrable (D ∘ e) (ResidueFourierSpec.haar (fun _ => none)) :=
    (hpres.integrable_comp_of_integrable
      ((integrable_const (μ := residueHaar) (1 : ℝ)).mono' hD.aestronglyMeasurable
        (ae_of_all _ hD₁)))
  obtain ⟨q, hq, hb⟩ := ResidueFourier.l1Approximation _ _ hi ε hε
  let ψ := ResidueFourierSpec.fiberMean q (D ∘ e)
  refine ⟨q.val, inferInstance, ψ, hb 1 (ae_of_all _ fun x => hD₁ (e x)), ?_⟩
  have heq (x : ResidueFourierSpec.Residues (fun _ => none)) :
      residue q.val (e x) = ResidueFourierSpec.finiteResidue q x := by
    obtain ⟨z, hz⟩ := x.property
    have hx : project (fun _ => none) z = x := Subtype.ext hz
    rw [← hx, hproj]
    rfl
  have ht : Measurable (fun z => ‖D z - ψ (residue q.val z)‖) :=
    (hD.sub ((show Measurable ψ from Measurable.of_discrete).comp
      (OrdinaryV89.ProfiniteInt.continuous_residue q.val).measurable)).norm
  change (∫ z, ‖D z - ψ (residue q.val z)‖ ∂ResidueSpec.residueHaar) < ε
  rw [← hpres.map_eq, integral_map he.measurable.aemeasurable ht.aestronglyMeasurable]
  simpa only [Function.comp_def, heq, ψ] using hq


private theorem integralNorm_condExp_completed {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    (hG : G ≤ mΩ) {Y : Ω → ℂ} (hY : Integrable Y μ) :
    (∫ x, ‖μ.completion[Y | @EntropySpec.completedField Ω mΩ μ G] x‖ ∂μ.completion) =
      ∫ x, ‖μ[Y | G] x‖ ∂μ := by
  letI : MeasurableSpace Ω := mΩ
  have hM : mΩ ≤ (inferInstanceAs (MeasurableSpace (@NullMeasurableSpace Ω mΩ μ))) :=
    fun _ h => h.nullMeasurableSet
  have htrim : @Measure.trim Ω mΩ _ μ.completion hM = μ :=
    Measure.ext fun _ h => trim_measurableSet_eq hM h
  calc
    _ = ∫ x, ‖μ[Y | G] x‖ ∂μ.completion :=
      integral_congr_ae ((condExp_completed hG hY).symm.fun_comp norm)
    _ = _ := (integral_trim_ae hM (htrim.symm ▸
      (integrable_condExp (μ := μ) (m := G) (f := Y)).aestronglyMeasurable.norm)).trans
      (congrArg (fun ν : Measure Ω => ∫ x, ‖μ[Y | G] x‖ ∂ν) htrim)

private theorem observedNorm_of_joint {A : Type*} [MeasurableSpace A]
    (μ : ProcessLaw (A × ℂ)) (I : Set ℤ) (b : ℤ) :
    observedHarmonicNorm (μ.map ConditionalStrengthSpec.observe) I b =
      ConditionalStrengthSpec.conditionalNorm μ I b := by
  let X := μ.map ConditionalStrengthSpec.observe
  let P : Measure (Path (A × ℂ)) := μ
  let Q : Measure (Path ℂ) := X
  let T : Path (A × ℂ) → Path ℂ := ConditionalStrengthSpec.observe
  have hm : Measurable T := Measurable.of_eval fun i => (measurable_pi_apply i).snd
  have hT : MeasurePreserving T P Q := ⟨hm, rfl⟩
  let V (x : Path ℂ) := phaseHarmonic b (x 0)
  let restrictPath (x : Path ℂ) (i : I) := x i.val
  have hr : Measurable restrictPath := Measurable.of_eval fun i => measurable_pi_apply i.val
  let G := MeasurableSpace.comap restrictPath MeasurableSpace.pi
  letI : MeasurableSpace (Path ℂ) := MeasurableSpace.pi
  have hG : G ≤ MeasurableSpace.pi := hr.comap_le
  have hV : Integrable V Q :=
    (integrable_const (μ := Q) (1 : ℝ)).mono'
      ((measurableHarmonic b).comp (measurable_pi_apply 0)).aestronglyMeasurable
      (ae_of_all _ fun x => norm_phaseHarmonic_le_one b (x 0))
  change (∫ x, ‖Q.completion[V | EntropySpec.completedField Q G] x‖ ∂Q.completion) =
    ∫ x, ‖P.completion[V ∘ T | EntropySpec.completedField P
      (MeasurableSpace.comap (restrictPath ∘ T) MeasurableSpace.pi)] x‖ ∂P.completion
  rw [← MeasurableSpace.comap_comp]
  change (∫ x, ‖Q.completion[V | EntropySpec.completedField Q G] x‖ ∂Q.completion) =
    ∫ x, ‖P.completion[V ∘ T | EntropySpec.completedField P (G.comap T)] x‖ ∂P.completion
  rw [integralNorm_condExp_completed hG hV, integralNorm_condExp_completed
    ((MeasurableSpace.comap_mono hG).trans hm.comap_le) (hT.integrable_comp_of_integrable hV)]
  have hp := condExp_pullback hT hG hV
  calc
    _ = ∫ x, ‖Q[V | G] (T x)‖ ∂P := by
      have hZ : AEStronglyMeasurable (fun y => ‖Q[V | G] y‖) Q :=
        (integrable_condExp (μ := Q) (m := G) (f := V)).aestronglyMeasurable.norm
      rw [← hT.map_eq, integral_map hm.aemeasurable (hT.map_eq.symm ▸ hZ)]
    _ = _ := integral_congr_ae (hp.fun_comp norm)

set_option maxHeartbeats 700000 in
/-- On the live set, a bounded finite-residue approximation to the inverse
phase loses at most its Haar L¹ error in the demodulated mean. -/
private theorem localMultiplierBound (B : Set Nat.Primes)
    (hB : Summable (fun p : B => 1 / (p.val.val : ℝ)))
    (χ : ModelCharacter) (w : Phase) (m : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (_ : NeZero q) (ψ : ZMod q → ℂ),
      (∀ a, ‖ψ a‖ ≤ 1) ∧
      RadialSpec.radialDensity B - ε ≤
        ‖∫ z in RadialSpec.radialLiveSet B,
          (localFactor χ w z : ℂ) ^ m * ψ (residue q z) ∂residueHaar‖ := by
  let F (z : ProfiniteInt) : ℂ := ((localFactor χ w z ^ m : Circle) : ℂ)
  let D (z : ProfiniteInt) : ℂ := ((localFactor χ w z ^ (-m) : Circle) : ℂ)
  have hL : Measurable (localFactor χ w) := by
    have h := (measurable_pi_apply (0 : ℤ)).comp (measurableLocalFactorPath χ w)
    simpa [Function.comp_def, ResidueSpec.localFactorPath, ResidueSpec.translate,
      ResidueSpec.diagonal] using h
  have hF : Measurable F := measurable_subtype_coe.comp ((continuous_zpow (G := Circle) m).measurable.comp hL)
  have hD : Measurable D := measurable_subtype_coe.comp ((continuous_zpow (G := Circle) (-m)).measurable.comp hL)
  have hf (z) : ‖F z‖ = 1 := Circle.norm_coe _
  have hd (z) : ‖D z‖ = 1 := Circle.norm_coe _
  obtain ⟨q, hq, ψ, hψ, happrox⟩ := finiteMultiplier D hD (fun z => (hd z).le) hε
  refine ⟨q, hq, ψ, hψ, ?_⟩
  let L := RadialSpec.radialLiveSet B
  let g (z : ProfiniteInt) := F z * ψ (residue q z)
  have hψm : Measurable (fun z => ψ (residue q z)) :=
    (show Measurable ψ from Measurable.of_discrete).comp (OrdinaryV89.ProfiniteInt.continuous_residue q).measurable
  have hg : Integrable g (residueHaar.restrict L) :=
    ((integrable_const (μ := residueHaar) (1 : ℝ)).mono'
      (hF.mul hψm).aestronglyMeasurable
      (ae_of_all _ fun z => by simpa [g, norm_mul, hf] using hψ (residue q z))).integrableOn
  have h1 : Integrable (fun _ : ProfiniteInt => (1 : ℂ)) (residueHaar.restrict L) :=
    integrable_const _
  have he (z : ProfiniteInt) : ‖(1 : ℂ) - g z‖ = ‖D z - ψ (residue q z)‖ := by
    have hinv : F z * D z = 1 := by
      simp only [F, D, Circle.coe_zpow]
      rw [← zpow_add₀ (localFactor χ w z).coe_ne_zero, add_neg_cancel, zpow_zero]
    calc
      _ = ‖F z * (D z - ψ (residue q z))‖ := by simp only [g, mul_sub, hinv]
      _ = _ := by rw [norm_mul, hf, one_mul]
  have herr : ‖(∫ z in L, (1 : ℂ) ∂residueHaar) - ∫ z in L, g z ∂residueHaar‖ ≤ ε := by
    rw [← integral_sub h1 hg]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp_rw [he]
    have hI : Integrable (fun z => ‖D z - ψ (residue q z)‖) residueHaar :=
      ((integrable_const (μ := residueHaar) (2 : ℝ)).mono'
        (hD.sub hψm).norm.aestronglyMeasurable (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by rw [hd]; linarith [hψ (residue q z)])))
    exact (setIntegral_le_integral hI
      (ae_of_all _ fun _ => norm_nonneg _)).trans happrox.le
  have hone : ‖∫ _ in L, (1 : ℂ) ∂residueHaar‖ = RadialSpec.radialDensity B := by
    rw [setIntegral_const, norm_smul, Real.norm_of_nonneg (measureReal_nonneg (μ := residueHaar) (s := L)),
      norm_one, mul_one]
    exact (RadialSeries.liveDensity B hB).1
  have htriangle := norm_le_norm_sub_add (∫ _ in L, (1 : ℂ) ∂residueHaar)
    (∫ z in L, g z ∂residueHaar)
  rw [hone] at htriangle
  simp only [g, F, Circle.coe_zpow] at htriangle herr
  linarith


open ConditionalStrengthSpec (strictPast otherSites rootedMagnitude)
open ComplexModelSpec (IsAdmissibleComplexModel complexModelLaw)
open PhaseModelSpec (PhaseModelData)

private def modelMagnitude (B : Set Nat.Primes) (b : ℤ) : PhaseModelData → ℝ
  | .haar => 0
  | .fixed r _ _ _ _ => rootedMagnitude B r ComplexAsMaskSpec.fixedNoise b
  | .moving r _ _ _ _ ρ => rootedMagnitude B r ρ b

private theorem observedNorm_model {B a ℓ} {phase : PhaseModelData}
    (hadm : IsAdmissibleComplexModel (.nonzero B a ℓ phase))
    {I : Set ℤ} (hI : I ∈ ({strictPast, otherSites} : Set (Set ℤ)))
    {b : ℤ} (hb : b ≠ 0) :
    observedHarmonicNorm (ComplexModelSpec.complexModelLaw (.nonzero B a ℓ phase)) I b =
      modelMagnitude B b phase := by
  cases phase with
  | haar =>
    have hp := (prediction (.nonzero B a ℓ .haar) hadm).1.1
    have hn := (ConditionalStrength.haarStrength B a ℓ hadm I hI).1 b hb
    change observedHarmonicNorm (ComplexModelSpec.complexModelLaw (.nonzero B a ℓ .haar)) I b = 0
    rw [← hp]
    exact (observedNorm_of_joint _ I b).trans hn.2
  | fixed r χ w t η =>
    obtain ⟨μ, hμ, h⟩ := ConditionalStrength.fixedStrength B a ℓ r χ w t η hadm
    obtain ⟨⟨ν, hν, C⟩, _, _⟩ := prediction (.nonzero B a ℓ (.fixed r χ w t η)) hadm
    have hEq : μ = ν := ProbabilityMeasure.toMeasure_injective (hμ.trans hν.symm)
    subst μ
    change observedHarmonicNorm (ComplexModelSpec.complexModelLaw (.nonzero B a ℓ (.fixed r χ w t η))) I b = _
    rw [← C.1]
    exact (observedNorm_of_joint ν I b).trans ((h I hI).1 b hb).2
  | moving r χ w d β ρ =>
    obtain ⟨μ, hμ, h⟩ := ConditionalStrength.movingStrength B a ℓ r χ w d β ρ hadm
    obtain ⟨⟨ν, hν, C⟩, _, _⟩ := prediction (.nonzero B a ℓ (.moving r χ w d β ρ)) hadm
    have hEq : μ = ν := ProbabilityMeasure.toMeasure_injective (hμ.trans hν.symm)
    subst μ
    change observedHarmonicNorm (ComplexModelSpec.complexModelLaw (.nonzero B a ℓ (.moving r χ w d β ρ))) I b = _
    rw [← C.1]
    exact (observedNorm_of_joint ν I b).trans ((h I hI).1 b hb).2

/-- It suffices to produce an eventual lower bound above any given threshold
on a further extraction of each subsequence. -/
private theorem le_liminf_of_extraction (u : ℕ → ℝ) (a : ℝ)
    (h0 : ∀ j, 0 ≤ u j) (h1 : ∀ j, u j ≤ 1)
    (hex : ∀ c < a, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ᶠ j in atTop, c ≤ u (σ (τ j))) :
    a ≤ liminf u atTop := by
  have hu : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of_eventually_le (Eventually.of_forall h1)
  have hl : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of_eventually_ge (Eventually.of_forall h0)
  apply (le_liminf_iff hu.isCoboundedUnder_flip hl).2
  intro c hc
  by_contra! hn
  have hf : ∃ᶠ j in atTop, u j ≤ c := by simpa [Filter.Frequently] using hn
  obtain ⟨σ, hσ, hs⟩ := extraction_of_frequently_atTop hf
  have hc' : (c + a) / 2 < a := by linarith
  obtain ⟨τ, _, hτ⟩ := hex ((c + a) / 2) hc' σ hσ
  obtain ⟨j, hj⟩ := hτ.exists
  linarith [hs (τ j)]


open private integral_uniformPrefix from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

private abbrev ProbeSample := ProfiniteInt × Circle × Circle × ℝ

private def demodulatedLaw (B : Set Nat.Primes) (χ : ModelCharacter) (w : Phase)
    (ρ : ProbabilityMeasure Circle) : ProbabilityMeasure ProbeSample :=
  (ProbabilityMeasure.prod (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt) ρ).map
    (fun (z, v) => (z, localFactor χ w z, v, RadialSpec.radialMask B z))

set_option maxHeartbeats 1200000 in
private theorem probeScore_tendsto_of_joint
    {f : Positive → ℂ} {b m : ℤ} {N : ℕ → Positive} {t : ℕ → ℝ}
    {c : ℕ → Circle} {B : Set Nat.Primes} {χ : ModelCharacter} {w : Phase}
    {ρ : ProbabilityMeasure Circle} {x : ℕ → ℕ → ProbeSample}
    (hx : Tendsto (fun j => (ShiftSpec.uniformPrefix (N j)).map (x j)) atTop
      (𝓝 (demodulatedLaw B χ w ρ)))
    (hz : ∀ j n, (x j n).1 = (n : ProfiniteInt))
    (hmask : ∀ j n, (x j n).2.2.2 ∈ Set.Icc (0 : ℝ) 1)
    (hword : ∀ j (n : Positive),
      phaseHarmonic b (f n) * (ShiftSpec.twist (-(m : ℝ) * t j) n.val : ℂ) =
        (c j : ℂ) * ((x j n.val).2.2.2 : ℂ) *
          ((x j n.val).2.1 : ℂ) ^ m * ((x j n.val).2.2.1 : ℂ) ^ m)
    {q : ℕ} [NeZero q] {ψ : ZMod q → ℂ} (hψ : ∀ k, ‖ψ k‖ ≤ 1) :
    Tendsto (fun j => probeScore b f (N j) ((m : ℝ) * t j) (fun n => ψ n)) atTop
      (𝓝 (‖∫ z in RadialSpec.radialLiveSet B,
        (localFactor χ w z : ℂ) ^ m * ψ (residue q z) ∂residueHaar‖ *
          ‖NoiseSpec.fourierMoment ρ m‖)) := by
  let mask (s : ℝ) := max 0 (min 1 s)
  have hmaskc : Continuous mask := continuous_const.max (continuous_const.min continuous_id)
  have hmask₁ (a : ℝ) : ‖(mask a : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have mask_eq {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) : mask a = a := by
    simp only [mask, min_eq_right ha.2, max_eq_right ha.1]
  let F (y : ProbeSample) : ℂ :=
    (mask y.2.2.2 : ℂ) * (y.2.1 : ℂ) ^ m * (y.2.2.1 : ℂ) ^ m * ψ (residue q y.1)
  have hψc : Continuous ψ := continuous_of_discreteTopology
  have hp : Continuous (fun z => ψ (residue q z)) :=
    hψc.comp (OrdinaryV89.ProfiniteInt.continuous_residue q)
  have hcoe : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have hpow : Continuous (fun z : Circle => (z : ℂ) ^ m) := by
    simpa only [Circle.coe_zpow, Function.comp_def] using hcoe.comp (continuous_zpow (G := Circle) m)
  have hFc : Continuous F := ((Complex.continuous_ofReal.comp
      (hmaskc.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).mul
      (hpow.comp (continuous_fst.comp continuous_snd))).mul
      (hpow.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))) |>.mul
      (hp.comp continuous_fst)
  have hF₁ (y : ProbeSample) : ‖F y‖ ≤ 1 := by
    simp only [F, norm_mul, Complex.norm_zpow, Circle.norm_coe, one_zpow, mul_one]
    exact (mul_le_mul_of_nonneg_right (hmask₁ _) (norm_nonneg _)).trans (by simpa using hψ (residue q y.1))
  let Fb : BoundedContinuousFunction ProbeSample ℂ := BoundedContinuousFunction.mkOfBound ⟨F, hFc⟩ 2 (fun y z => by
    change dist (F y) (F z) ≤ 2
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hF₁ y, hF₁ z]))
  have hwk := ((ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hx Fb).norm
  change Tendsto (fun j => ‖∫ y, F y ∂((ShiftSpec.uniformPrefix (N j)).map (x j)).toMeasure‖)
    atTop (𝓝 ‖∫ y, F y ∂(demodulatedLaw B χ w ρ).toMeasure‖) at hwk
  have hs j : probeScore b f (N j) ((m : ℝ) * t j) (fun n => ψ n) =
      ‖∫ y, F y ∂((ShiftSpec.uniformPrefix (N j)).map (x j)).toMeasure‖ := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_of_countable _).aemeasurable
      hFc.measurable.aestronglyMeasurable, integral_uniformPrefix]
    have hsum :
        (∑ n ∈ Finset.Icc 1 (N j : ℕ), F (x j n)) =
          ∑ k ∈ Finset.range (N j : ℕ), F (x j (k + 1)) := by
      apply Finset.sum_bij (fun n _ => n - 1)
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b' hb' hab
        simp only [Finset.mem_Icc] at ha hb'
        omega
      · intro k hk
        exact ⟨k + 1, by simpa using Nat.succ_le_of_lt (Finset.mem_range.mp hk), by omega⟩
      · intro n hn
        rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hn).1]
    rw [hsum, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    unfold ComplexShiftLimits.probeScore ProbeSpec.probeScore
    let K := ((N j : ℕ) : ℂ)⁻¹
    have hterm (k : ℕ) :
        phaseHarmonic b (f k.succPNat) * ψ (↑(k + 1)) *
          (ShiftSpec.twist (-((m : ℝ) * t j)) (k + 1) : ℂ) = (c j : ℂ) * F (x j (k + 1)) := by
      have h := hword j k.succPNat
      change phaseHarmonic b (f k.succPNat) * (ShiftSpec.twist (-(m : ℝ) * t j) (k + 1) : ℂ) =
        (c j : ℂ) * ((x j (k + 1)).2.2.2 : ℂ) *
          ((x j (k + 1)).2.1 : ℂ) ^ m * ((x j (k + 1)).2.2.1 : ℂ) ^ m at h
      rw [mul_right_comm, ← neg_mul, h]
      simp only [F, hz, map_natCast, mask_eq (hmask _ _)]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    change ‖K * ((c j : ℂ) * _)‖ = ‖K * _‖
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, norm_mul]
  have hh := hwk.congr' (Eventually.of_forall fun j => (hs j).symm)
  convert hh using 2
  symm
  let L := RadialSpec.radialLiveSet B
  let H (z : ProfiniteInt) : ℂ := (localFactor χ w z : ℂ) ^ m * ψ (residue q z)
  let U (z : ProfiniteInt × Circle) : ProbeSample :=
    (z.1, localFactor χ w z.1, z.2, RadialSpec.radialMask B z.1)
  have hU : Measurable U := by
    refine measurable_fst.prodMk ?_
    refine ((show Measurable (localFactor χ w) by
      simpa [Function.comp_def, ResidueSpec.localFactorPath, ResidueSpec.translate, ResidueSpec.diagonal]
        using (measurable_pi_apply (0 : ℤ)).comp (measurableLocalFactorPath χ w)).comp measurable_fst).prodMk ?_
    exact measurable_snd.prodMk ((measurableRadialMask B).comp measurable_fst)
  change ‖∫ y, F y ∂((ProbabilityMeasure.prod (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt) ρ).map U).toMeasure‖ = _
  rw [ProbabilityMeasure.toMeasure_map, integral_map hU.aemeasurable hFc.measurable.aestronglyMeasurable,
    ProbabilityMeasure.toMeasure_prod]
  have hF' (y : ProfiniteInt × Circle) : F (U y) = L.indicator H y.1 * (y.2 : ℂ) ^ m := by
    by_cases hy : y.1 ∈ L
    · simp only [F, U, L, RadialSpec.radialMask, Set.indicator_of_mem hy,
        mask_eq (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩),
        Complex.ofReal_one, one_mul, H]
      ring
    · simp only [F, U, L, RadialSpec.radialMask, Set.indicator_of_notMem hy,
        mask_eq (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩),
        Complex.ofReal_zero, zero_mul]
  have hFun : (fun y => F (U y)) = fun y => L.indicator H y.1 * (y.2 : ℂ) ^ m := funext hF'
  rw [hFun]
  calc
    _ = ‖(∫ z, L.indicator H z ∂residueHaar) * ∫ v : Circle, (v : ℂ) ^ m ∂ρ.toMeasure‖ :=
      congrArg norm (integral_prod_mul (μ := residueHaar) (ν := ρ.toMeasure)
        (L.indicator H) (fun v : Circle => (v : ℂ) ^ m))
    _ = _ := by
      rw [norm_mul, integral_indicator (measurableRadialLiveSet B)]
      rfl


open ComplexNecessitySpec (supportPhase badPrimeSet goodPrimeLogs)
open ShiftSpec (IsCompletelyMultiplicative uniformPrefix)

private theorem supportPhase_apply {f : Positive → ℂ} (hf : IsCompletelyMultiplicative f)
    (n : Positive) (hn : f n ≠ 0) :
    (supportPhase f n.val : ℂ) = f n / (‖f n‖ : ℂ) := by
  let P (k : ℕ) := ∀ hk : 0 < k, f ⟨k, hk⟩ ≠ 0 →
    (supportPhase f k : ℂ) = f ⟨k, hk⟩ / (‖f ⟨k, hk⟩‖ : ℂ)
  have h : ∀ k, P k := by
    apply Nat.recOnMul (motive := P)
    · intro hk
      omega
    · intro hk h
      change f 1 ≠ 0 at h
      have h₁ : f 1 = 1 := mul_left_cancel₀ h (by simpa using (hf 1 1).symm)
      simp [h₁]
    · intro p hp hp₀ h
      unfold supportPhase ShiftSpec.ofPrimeValues
      rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp]
      simp [hp₀, h]
    · intro k l hk hl hkl h
      have hk₀ : 0 < k := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hkl)
      have hl₀ : 0 < l := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hkl)
      have hmul : f ⟨k * l, hkl⟩ = f ⟨k, hk₀⟩ * f ⟨l, hl₀⟩ := hf ⟨k, hk₀⟩ ⟨l, hl₀⟩
      rw [hmul, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]
      rw [(supportPhase f).map_mul hk₀ hl₀, Circle.coe_mul,
        hk hk₀ (fun hz => h (by simp [hmul, hz])),
        hl hl₀ (fun hz => h (by simp [hmul, hz]))]
  exact h n.val n.pos hn

private theorem arithmeticProbeWord {f : Positive → ℂ} (hf : IsCompletelyMultiplicative f)
    {χ : ModelCharacter} {w W : Phase} {r : Positive} {m : ℤ} {t : ℝ} {N n : Positive}
    (hfact : (supportPhase f n.val) ^ (r : ℕ) =
      ResidueSpec.characterStar χ n.val * w n.val * ShiftSpec.twist t n.val * W n.val) :
    phaseHarmonic ((r : ℤ) * m) (f n) * (ShiftSpec.twist (-(m : ℝ) * t) n.val : ℂ) =
      (ResidueSpec.centreRotation w N.val ^ m : Circle).val *
        ((if f n = 0 then 0 else 1 : ℝ) : ℂ) *
        (CentredLocalSpec.integerLocalFactor χ w N.val (n.val : ℤ) : ℂ) ^ m * (W n.val : ℂ) ^ m := by
  classical
  by_cases hz : f n = 0
  · simp [ProbeSpec.phaseHarmonic, hz]
  have hn : 0 < (n.val : ℤ) := by exact_mod_cast n.pos
  have htw : ShiftSpec.twist (-(m : ℝ) * t) n.val = ShiftSpec.twist t n.val ^ (-m) := by
    change Circle.exp (_ * Real.log _) = Circle.exp (_ * Real.log _) ^ (-m)
    rw [← Circle.exp_intCast_mul, Int.cast_neg]
    ring_nf
  rw [htw]
  have hi : CentredLocalSpec.integerLocalFactor χ w N.val (n.val : ℤ) =
      ResidueSpec.characterStar χ n.val * w n.val / ResidueSpec.centreRotation w N.val := by
    simp only [CentredLocalSpec.integerLocalFactor, ShiftSpec.extend, dite_eq_left hn, Int.toNat_natCast]
    rfl
  have hcircle :
      supportPhase f n.val ^ ((r : ℤ) * m) * ShiftSpec.twist t n.val ^ (-m) =
        ResidueSpec.centreRotation w N.val ^ m *
          (ResidueSpec.characterStar χ n.val * w n.val / ResidueSpec.centreRotation w N.val) ^ m *
          W n.val ^ m := by
    rw [zpow_mul, zpow_natCast, hfact]
    simp only [mul_zpow, div_zpow]
    have hcancel (a b c d e : Circle) : a * b * c * d * c⁻¹ = e * (a * b / e) * d := by
      calc
        _ = (a * b * d) * (c * c⁻¹) := by ac_rfl
        _ = a * b * d := by rw [mul_inv_cancel, mul_one]
        _ = _ := by rw [mul_div_cancel]
    rw [show ShiftSpec.twist t n.val ^ (-m) = (ShiftSpec.twist t n.val ^ m)⁻¹ from zpow_neg _ _]
    exact hcancel _ _ _ _ _
  simpa only [ProbeSpec.phaseHarmonic, hz, ite_false, Complex.ofReal_one, mul_one, hi,
    ← supportPhase_apply hf n hz, Circle.coe_mul, Circle.coe_zpow] using
    congrArg (fun v : Circle => (v : ℂ)) hcircle


private theorem rootedProbeExtraction
    {f : Positive → ℂ} (hf : IsCompletelyMultiplicative f)
    {N J : ℕ → Positive} (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hJ : Tendsto (fun j => (J j : ℕ)) atTop atTop)
    {t : ℕ → ℝ} (ht : ∃ C : ℝ, ∀ᶠ j in atTop, |t j| ≤ ((N j : ℕ) : ℝ) ^ C)
    {B : Set Nat.Primes} (hB : Summable (fun p : B => 1 / (p.val.val : ℝ)))
    {r : Positive} {b : ℤ} (hd : (r : ℤ) ∣ b)
    {χ : ModelCharacter} {w : Phase} {ρ : ProbabilityMeasure Circle}
    {W : ℕ → Phase} (hfactor : ∀ j (n : Positive), supportPhase f n.val ^ (r : ℕ) =
      ResidueSpec.characterStar χ n.val * w n.val * ShiftSpec.twist (t j) n.val * W j n.val)
    {x : ℕ → ℕ → ProbeSample}
    (hjoint : Tendsto (fun j => (uniformPrefix (N j)).map (x j)) atTop
      (𝓝 (demodulatedLaw B χ w ρ)))
    (hres : ∀ j n, (x j n).1 = (n : ProfiniteInt))
    (hmask : ∀ j n, (x j n).2.2.2 ∈ Set.Icc (0 : ℝ) 1)
    (hsample : ∀ j (n : Positive), (x j n.val).2 =
      (CentredLocalSpec.integerLocalFactor χ w (N j).val (n.val : ℤ),
        W j n.val, (if f n = 0 then 0 else 1)))
    {a : ℝ} (ha : a < rootedMagnitude B r ρ b) :
    ∀ᶠ j in atTop, a ≤ harmonicProbe b (J j) f (N j) := by
  let m : ℤ := b / (r : ℤ)
  let δ := RadialSpec.radialDensity B
  let k := ‖NoiseSpec.fourierMoment ρ m‖
  have hk : 0 ≤ k := norm_nonneg _
  have hm : (r : ℤ) * m = b := Int.mul_ediv_cancel' hd
  have hak : a < δ * k := by simpa only [rootedMagnitude, ite_eq_left hd] using ha
  let ε := (δ * k - a) / (2 * (k + 1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hak) (by positivity)
  have hεk : a < (δ - ε) * k := by
    have ht₀ : ε * (2 * (k + 1)) = δ * k - a := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨q, hq, ψ, hψ, hlimit⟩ := localMultiplierBound B hB χ w m hε
  obtain ⟨C, hC⟩ := ht
  have hperiod : Function.Periodic (fun n : ℕ => ψ (n : ZMod q)) q := by
    intro n
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
  have htest := eventually_probeTest hN hJ hC m (Nat.pos_of_ne_zero hq.out) hperiod
    (fun n => hψ (n : ZMod q))
  have hword j (n : Positive) :
      phaseHarmonic b (f n) * (ShiftSpec.twist (-(m : ℝ) * t j) n.val : ℂ) =
        ((ResidueSpec.centreRotation w (N j).val ^ m : Circle) : ℂ) *
          ((x j n.val).2.2.2 : ℂ) * ((x j n.val).2.1 : ℂ) ^ m * ((x j n.val).2.2.1 : ℂ) ^ m := by
    rw [hsample]
    exact hm ▸ arithmeticProbeWord hf (hfactor j n)
  have hscore := probeScore_tendsto_of_joint hjoint hres hmask hword hψ
  have hlt := hεk.trans_le (mul_le_mul_of_nonneg_right hlimit hk)
  filter_upwards [htest, hscore.eventually (lt_mem_nhds hlt)] with j hj hj'
  exact hj'.le.trans (score_le_probe hj)






open RadialLimit (adjoinRadial normRadialData)

open private probabilityMapComp probabilityMapId from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord

open private observation_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit


set_option maxHeartbeats 1000000 in
private theorem adjoinProbeSample {f : Positive → ℂ} (hf : IsCompletelyMultiplicative f)
    {N : ℕ → Positive} {χ : ModelCharacter} {w : Phase}
    {ρ : ProbabilityMeasure Circle}
    (hB : RadialSpec.AdmissibleRadial (badPrimeSet f) (goodPrimeLogs f))
    (hw : ResidueSpec.AdmissiblePhase w) (W : ℕ → Phase)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hbase : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n => (W j n, (n : ProfiniteInt)))) atTop
      (𝓝 (ρ.prod (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt)))) :
    ∃ x : ℕ → ℕ → ProbeSample,
      Tendsto (fun j => (uniformPrefix (N j)).map (x j)) atTop
        (𝓝 (demodulatedLaw (badPrimeSet f) χ w ρ)) ∧
      (∀ j n, (x j n).1 = (n : ProfiniteInt)) ∧
      (∀ j n, (x j n).2.2.2 ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ j (n : Positive), (x j n.val).2 =
        (CentredLocalSpec.integerLocalFactor χ w (N j).val (n.val : ℤ),
          W j n.val, (if f n = 0 then 0 else 1)) := by
  classical
  let P : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  haveI : PolishSpace Circle := (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  let D (j n : ℕ) := CentredLocalSpec.integerLocalFactor χ w (N j).val (n : ℤ)
  have hjoin := CentredLocal.adjoinLocalFactor N (fun j n => W j n) (ρ.prod P) χ w hw hN hbase
  let pick (x : (Circle × ProfiniteInt) × Path Circle) := ((x.2 0, x.1.1), x.1.2)
  have hpick : Continuous pick := by fun_prop
  let μ := ((ρ.prod P).map (fun y => (y, ResidueSpec.localFactorPath χ w y.2))).map pick
  have hPD : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n => ((D j n, W j n), (n : ProfiniteInt)))) atTop (𝓝 μ) := by
    convert ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoin hpick using 1
    funext j
    rw [probabilityMapComp _ (measurable_of_countable _) hpick.measurable]
    rfl
  let B := badPrimeSet f
  let a := goodPrimeLogs f
  have hr := normRadialData f hf
  have hrad := adjoinRadial N (fun j n => (D j n, W j n)) μ (fun n => ‖f n‖) B a
    hr.1 hr.2 hB hN hPD
  let read (x : ((Circle × Circle) × ProfiniteInt) × Path (ℝ × ℝ)) : ProbeSample :=
    (x.1.2, x.1.1.1, x.1.1.2, (x.2 0).1)
  have hread : Continuous read := by fun_prop
  let mask (j n : ℕ) := (RadialLimitSpec.normalizedObservation (fun k => ‖f k‖) B a (N j) (n : ℤ)).1
  let x (j n : ℕ) : ProbeSample := ((n : ProfiniteInt), D j n, W j n, mask j n)
  have hpos (j n : ℕ) (hn : 0 < n) : mask j n = (if f ⟨n, hn⟩ = 0 then 0 else 1) := by
    simp [mask, RadialLimitSpec.normalizedObservation, ShiftSpec.extend, hn]
  have hmask (j n : ℕ) : mask j n ∈ Set.Icc (0 : ℝ) 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [mask, RadialLimitSpec.normalizedObservation, ShiftSpec.extend]
    · rw [hpos j n hn]
      split <;> simp
  refine ⟨x, ?_, fun _ _ => rfl, hmask, fun j n => ?_⟩
  · have hv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hrad hread
    simp_rw [probabilityMapComp _ (measurable_of_countable _) hread.measurable] at hv
    have hmu : μ = (ρ.prod P).map (fun y => ((localFactor χ w y.2, y.1), y.2)) := by
      dsimp [μ]
      have hmμ : Measurable (fun y : Circle × ProfiniteInt =>
          (y, ResidueSpec.localFactorPath χ w y.2)) :=
        measurable_id.prodMk ((measurableLocalFactorPath χ w).comp measurable_snd)
      rw [probabilityMapComp _ hmμ hpick.measurable]
      apply congrArg (fun F : (Circle × ProfiniteInt) → ((Circle × Circle) × ProfiniteInt) =>
        (ρ.prod P).map F)
      funext y
      simp [pick, ResidueSpec.localFactorPath, ResidueSpec.translate, ResidueSpec.diagonal]
    have heq : (μ.map (fun y => (y, RadialLimitSpec.radialObservation B a y.2))).map read =
        demodulatedLaw B χ w ρ := by
      have hmR : Measurable (RadialLimitSpec.radialObservation B a) :=
        observation_measurable B a
      have hmD : Measurable (localFactor χ w) := by
        simpa [Function.comp_def, ResidueSpec.localFactorPath, ResidueSpec.translate, ResidueSpec.diagonal]
          using (measurable_pi_apply (0 : ℤ)).comp (measurableLocalFactorPath χ w)
      let R (y : (Circle × Circle) × ProfiniteInt) := (y, RadialLimitSpec.radialObservation B a y.2)
      let S (y : Circle × ProfiniteInt) := ((localFactor χ w y.2, y.1), y.2)
      have hR : Measurable R := measurable_id.prodMk (hmR.comp measurable_snd)
      have hS : Measurable S :=
        ((hmD.comp measurable_snd).prodMk measurable_fst).prodMk measurable_snd
      change (μ.map R).map read = demodulatedLaw B χ w ρ
      rw [probabilityMapComp _ hR hread.measurable, hmu, probabilityMapComp _ hS (hread.measurable.comp hR),
        ← ProbabilityMeasure.prod_swap P ρ, probabilityMapComp _ measurable_swap
          ((hread.measurable.comp hR).comp hS)]
      change (P.prod ρ).map _ = (P.prod ρ).map _
      apply congrArg (fun F : (ProfiniteInt × Circle) → ProbeSample => (P.prod ρ).map F)
      funext y
      simp [read, R, S, RadialLimitSpec.radialObservation, Function.comp_def,
        ResidueSpec.translate, ResidueSpec.diagonal]
    have hl : Tendsto (fun j => (uniformPrefix (N j)).map (x j)) atTop
        (𝓝 ((μ.map (fun y => (y, RadialLimitSpec.radialObservation B a y.2))).map read)) := by
      convert hv using 1
      funext j
      apply congrArg (fun F : ℕ → ProbeSample => (uniformPrefix (N j)).map F)
      funext n
      simp only [x, read, mask, Function.comp_def, add_zero]
    exact heq ▸ hl
  · exact Prod.ext rfl (Prod.ext rfl (hpos j n.val n.pos))


open ShiftSpec (IsMarkedShiftLimitAlong IsShiftLimitAlong uniformPrefix)
open ShiftLimits.ProcessSpec (iid)
open ApproximationSpec (IsExactPretence IsFixedCharacterApproximation movingResidual)
open PhaseModelSpec (phaseModelMarkedLaw phaseModelRootOrder IsAdmissiblePhaseModel)
open PolynomialSpec (fixedPhasePositionLaw polynomialPhasePositionLaw)
open private modelParts fixedPartsLimit movingPartsLimit movingParts retainOrdinary liftParts
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseNecessity
open private phaseMarginalPrefix from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord

/-- In a positive-power branch the extraction keeps the residual row, with its
arithmetic factorization and its joint limit with the sampling residues. -/
private theorem extractProbePhase (g : Phase) (N : ℕ → Positive) (Y : ProcessLaw Circle)
    (hY : IsShiftLimitAlong (fun _ => g.circleExtend) N Y) :
    ∃ (σ : ℕ → ℕ) (p : PhaseModelData),
      StrictMono σ ∧ IsAdmissiblePhaseModel p ∧
      IsMarkedShiftLimitAlong (fun _ => g.circleExtend) (N ∘ σ) (phaseModelMarkedLaw p) ∧
      match p with
      | .haar => True
      | .fixed r χ w t η =>
          IsExactPretence (g ^ (r : ℕ)) χ w t ∧
          Tendsto (fun j => PhaseModelSpec.fixedPhaseCentre w t (N (σ j))) atTop (𝓝 η) ∧
          IsMarkedShiftLimitAlong (fun _ i => ((1 : Circle), (g ^ (r : ℕ)).circleExtend i))
            (N ∘ σ) (modelParts χ w (fixedPhasePositionLaw t η) ComplexAsMaskSpec.fixedNoise)
      | .moving r χ w d β ρ =>
          ∃ t : ℕ → ℝ,
            IsFixedCharacterApproximation (g ^ (r : ℕ)) (N ∘ σ) χ t ∧
            IsMarkedShiftLimitAlong (movingParts (g ^ (r : ℕ)) χ w t)
              (N ∘ σ) (modelParts χ w (polynomialPhasePositionLaw d β) ρ) := by
  obtain ⟨σ, p, hσ, hr, hp, _, hmarked, hdata⟩ := phaseNecessity g N Y hY
  cases p with
  | haar => exact ⟨σ, .haar, hσ, hp, hmarked, trivial⟩
  | fixed r χ w t η =>
    exact ⟨σ, .fixed r χ w t η, hσ, hp, hmarked, hdata.1, hdata.2,
      fixedPartsLimit _ _ χ w t η hmarked.1 hdata.1 hdata.2⟩
  | moving r χ w d β ρ₀ =>
    obtain ⟨t, ht, hscale, _, hrow⟩ := hdata
    let K := N ∘ σ
    let v := g ^ (r : ℕ)
    let W := movingResidual v χ w t
    obtain ⟨ρ, φ, hφ, hρ⟩ := probabilityMeasureSubsequence
      (fun j => (uniformPrefix (K j)).map (fun n => W j n))
    have hnoise := noiseRepresentationMemCircleNoise ρ
      (primeNoiseRepresentation K W ht.1 hrow.2.2.1 hrow.2.2.2 ρ φ hφ hρ)
    let J := K ∘ φ
    let s := t ∘ φ
    have htJ : IsFixedCharacterApproximation v J χ s := by
      obtain ⟨C, hC⟩ := ht.2
      exact ⟨ht.1.comp hφ.tendsto_atTop, C, hφ.tendsto_atTop.eventually hC⟩
    have hsJ : PolynomialSpec.HasPolynomialScale d β J s :=
      ⟨hscale.1.comp hφ.tendsto_atTop, hscale.2.comp hφ.tendsto_atTop⟩
    have hW := MixedResidual.shiftLimitOfMarginal (W ∘ φ) J ρ htJ.1
      (fun p hp => (hrow.2.2.1 p hp).comp hφ.tendsto_atTop)
      (by obtain ⟨C, hC⟩ := hrow.2.2.2; exact ⟨C, fun j => hC (φ j)⟩)
      (by
        simp only [phaseMarginalPrefix]
        exact hρ)
    have hW' : IsShiftLimitAlong (fun j => (movingResidual v χ w s j).circleExtend) J (iid ρ) := by
      change IsShiftLimitAlong (fun j => (W (φ j)).circleExtend) J (iid ρ)
      have he : (fun j => ShiftSpec.extend (fun n => (W ∘ φ) j (n : ℕ))) =
          (fun j => (W (φ j)).circleExtend) :=
        funext fun j => ComplexShiftLimits.phaseExtension (W (φ j))
      rwa [he] at hW
    obtain ⟨c, ψ, hψ, hc⟩ := CompactSpace.tendsto_subseq
      (fun j => ResidueSpec.centreRotation w (J j : ℕ))
    let L := J ∘ ψ
    let u := s ∘ ψ
    have hu : IsFixedCharacterApproximation v L χ u := by
      obtain ⟨C, hC⟩ := htJ.2
      exact ⟨htJ.1.comp hψ.tendsto_atTop, C, hψ.tendsto_atTop.eventually hC⟩
    have hsu : PolynomialSpec.HasPolynomialScale d β L u :=
      ⟨hsJ.1.comp hψ.tendsto_atTop, hsJ.2.comp hψ.tendsto_atTop⟩
    have hWu : IsShiftLimitAlong (fun j => (movingResidual v χ w u j).circleExtend) L (iid ρ) :=
      ⟨hW'.1.comp hψ.tendsto_atTop, hW'.2.comp hψ.tendsto_atTop⟩
    have hparts := movingPartsLimit v L χ w u d β ρ c hu hsu hp.1 hc hWu
    have hYL := retainOrdinary (retainOrdinary (retainOrdinary hY hσ) hφ) hψ
    obtain ⟨htriv, ξ, hξ, hlift⟩ := liftParts g L Y hYL r hr χ w
      (polynomialPhasePositionLaw d β) ρ (Or.inr ⟨d, β, rfl⟩) _ hparts (fun j i => by
        change g i.toNat ^ (r : ℕ) = v i.toNat / movingResidual v χ w u j i.toNat *
          movingResidual v χ w u j i.toNat
        rw [div_mul_cancel]
        rfl)
    refine ⟨σ ∘ φ ∘ ψ ∘ ξ, .moving r χ w d β ρ, hσ.comp (hφ.comp (hψ.comp hξ)),
      ⟨hp.1, hnoise, htriv⟩, hlift, u ∘ ξ, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hu.2
      exact ⟨hu.1.comp hξ.tendsto_atTop, C, hξ.tendsto_atTop.eventually hC⟩
    · exact ⟨hparts.1.comp hξ.tendsto_atTop, hparts.2.comp hξ.tendsto_atTop⟩
open ShiftLimits.ProcessSpec (shiftedRow)
open ShiftLimits (marginal_iid)
open private markedParts_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseNecessity
private theorem residueResidualLimit {N : ℕ → Positive} {χ : ModelCharacter} {w : Phase}
    {ν : ProbabilityMeasure (ℝ × Path Circle)} {ρ : ProbabilityMeasure Circle}
    (W : ℕ → Phase) {rows : ℕ → Path (Circle × Circle)}
    (hW : ∀ j (n : ℕ), (rows j (n : ℤ)).1 = W j n)
    (hparts : IsMarkedShiftLimitAlong rows N (modelParts χ w ν ρ)) :
    Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n => (W j n, (n : ProfiniteInt)))) atTop
      (𝓝 (ρ.prod (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt))) := by
  let P : ProbabilityMeasure ProfiniteInt := ⟨residueHaar, inferInstance⟩
  let select (x : ProfiniteInt × ℝ × Path (Circle × Circle)) := ((x.2.2 0).1, x.1)
  have hselect : Continuous select := by fun_prop
  have he (j : ℕ) :
      (ShiftSpec.markedEmpiricalLaw (rows j) (N j)).map select =
      (uniformPrefix (N j)).map (fun n => (W j n, (n : ProfiniteInt))) := by
    rw [ShiftSpec.markedEmpiricalLaw, probabilityMapComp _ (measurable_of_countable _) hselect.measurable]
    congr 1
    funext n
    simp [select, shiftedRow, hW]
  have hmarg : (modelParts χ w ν ρ).map select = ρ.prod P := by
    let take (x : ProfiniteInt × ((ℝ × Path Circle) × Path Circle)) :=
      (x.1, x.2.1.1, fun i => (x.2.2 i, ResidueSpec.localFactorPath χ w x.1 i * x.2.1.2 i))
    have htake : Measurable take := markedParts_measurable χ w
    change ((P.prod (ν.prod (iid ρ))).map take).map select = _
    rw [probabilityMapComp _ htake hselect.measurable]
    let G (x : (ℝ × Path Circle) × Path Circle) := x.2 0
    have hG : Measurable G := (measurable_pi_apply _).comp measurable_snd
    change (P.prod (ν.prod (iid ρ))).map (Prod.swap ∘ Prod.map id G) = _
    rw [← probabilityMapComp _ (measurable_id.prodMap hG) measurable_swap,
      ← ProbabilityMeasure.map_prod_map _ _ measurable_id hG, probabilityMapId]
    have hGmap : (ν.prod (iid ρ)).map G = ρ := by
      change (ν.prod (iid ρ)).map ((fun z : Path Circle => z 0) ∘ Prod.snd) = ρ
      rw [← probabilityMapComp _ measurable_snd (measurable_pi_apply _),
        ProbabilityMeasure.map_snd_prod]
      exact marginal_iid ρ 0
    rw [hGmap, ProbabilityMeasure.prod_swap]
  have hbase : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n => (W j n, (n : ProfiniteInt)))) atTop (𝓝 (ρ.prod P)) := by
    simpa only [he, hmarg] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hparts.2 hselect
  exact hbase



private def FixedCentreOK (N : ℕ → Positive) : PhaseModelData → Prop
  | .fixed _ _ w t η => Tendsto (fun j => PhaseModelSpec.fixedPhaseCentre w t (N j)) atTop (𝓝 η)
  | _ => True

set_option maxHeartbeats 1200000 in
theorem probeLower_conditional
    (complexNecessity : ComplexNecessitySpec.complexNecessityStatement)
    (normalizePhase : ComplexNecessitySpec.normalizeComplexPhaseStatement) :
    ProbeLowerSpec.probeLowerStatement := by
  intro f N J X hf hX hzero hJ b hb I hI
  apply le_liminf_of_extraction
    _ _ (fun j => probe_nonneg b (J j) (N j) f) (fun j => harmonicProbeLeOne b (J j) f (N j))
  intro c hc σ hσ
  by_cases hc₀ : c ≤ 0
  · exact ⟨id, strictMono_id, Eventually.of_forall fun j => hc₀.trans (probe_nonneg b _ _ f)⟩
  let M := N ∘ σ
  have hXM : ShiftSpec.IsOrdinaryShiftLimitAlong f M X :=
    ⟨hX.1.comp hσ.tendsto_atTop, hX.2.comp hσ.tendsto_atTop⟩
  obtain ⟨ha, _, _, ℓ, p, raw, φ, hℓ, hφ, _, hmarked, hEq, _, hXmod⟩ :=
    complexNecessity f M X hf hXM hzero
  let K := M ∘ φ
  let B := badPrimeSet f
  let a := goodPrimeLogs f
  let g := supportPhase f
  let Y := PhaseModelSpec.phaseModelLaw raw
  let project (y : ProfiniteInt × ℝ × Path Circle) := y.2.2
  have hproject : Continuous project := continuous_snd.comp continuous_snd
  have hYK : IsShiftLimitAlong (fun _ => g.circleExtend) K Y := by
    refine ⟨hmarked.1, ?_⟩
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmarked.2 hproject
    exact h.congr' (Eventually.of_forall fun j =>
      ComplexShiftLimits.markedMarginal g.circleExtend (K j))
  obtain ⟨ψ, raw', hψ, hraw', hmarked', hdata⟩ := extractProbePhase g K Y hYK
  let L := K ∘ ψ
  have hsame : phaseModelMarkedLaw raw' = phaseModelMarkedLaw raw :=
    tendsto_nhds_unique hmarked'.2 (hmarked.2.comp hψ.tendsto_atTop)
  have hℓ' : Tendsto (fun j => RadialSpec.radialCentre B a (L j)) atTop (𝓝 ℓ) :=
    hℓ.comp (hφ.comp hψ).tendsto_atTop
  have hfixed : FixedCentreOK L raw' := by
    cases raw' <;> first | trivial | exact hdata.2.1
  obtain ⟨p', hp', hEq', hpEq⟩ := normalizePhase B a ℓ L raw' ha hraw' hmarked'.1 hℓ' hfixed
  have hX' : X = ComplexModelSpec.complexModelLaw (.nonzero B a ℓ p') := by
    rw [hXmod]
    change (ComplexModelSpec.radialPhaseMarkedLaw B a ℓ (phaseModelMarkedLaw p)).map _ =
      (ComplexModelSpec.radialPhaseMarkedLaw B a ℓ _).map _
    exact congrArg (fun μ : ShiftSpec.MarkedLaw ℂ => μ.map (fun x => x.2.2))
      (hEq.symm.trans ((congrArg (ComplexModelSpec.radialPhaseMarkedLaw B a ℓ) hsame.symm).trans hEq'))
  have hex := observedNorm_model (B := B) (a := a) (ℓ := ℓ) (phase := p') ⟨ha, hp'⟩ hI hb
  rw [← hX', hpEq] at hex
  rw [hex] at hc
  let J' := J ∘ σ ∘ φ ∘ ψ
  have hJ' : Tendsto (fun j => (J' j : ℕ)) atTop atTop :=
    hJ.comp (hσ.comp (hφ.comp hψ)).tendsto_atTop
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  change ∀ᶠ j in atTop, c ≤ harmonicProbe b (J' j) f (L j)
  cases raw' with
  | haar => exact (hc₀ hc.le).elim
  | fixed r χ w t η =>
      obtain ⟨hpret, _, hparts⟩ := hdata
      by_cases hd : (r : ℤ) ∣ b
      · have ht : ∃ C : ℝ, ∀ᶠ j in atTop, |t| ≤ ((L j : ℕ) : ℝ) ^ C := by
          refine ⟨1, ?_⟩
          have hNreal : Tendsto (fun j => ((L j : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp hmarked'.1
          simpa only [Real.rpow_one] using hNreal.eventually_ge_atTop |t|
        let W : ℕ → Phase := fun _ => 1
        have hfact j (n : Positive) :
            supportPhase f n.val ^ (r : ℕ) =
              ResidueSpec.characterStar χ n.val * w n.val * ShiftSpec.twist t n.val * W j n.val := by
          have h := congrArg (fun u : Phase => u n.val) hpret.2
          simpa [W] using h
        obtain ⟨x, hx, hz, hmask, hs⟩ :=
          adjoinProbeSample hf ha hpret.1 W hparts.1
            (residueResidualLimit W (fun _ _ => by simp [W]) hparts)
        exact rootedProbeExtraction hf hmarked'.1 hJ' ht ha.1 hd hfact hx hz hmask hs hc
      · simp [modelMagnitude, rootedMagnitude, hd] at hc
        exact ((not_lt_of_ge (le_of_not_ge hc₀)) hc).elim
  | moving r χ w d β ρ =>
      obtain ⟨t, ht, hparts⟩ := hdata
      by_cases hd : (r : ℤ) ∣ b
      · let W := movingResidual (g ^ (r : ℕ)) χ w t
        have hfact j (n : Positive) :
            supportPhase f n.val ^ (r : ℕ) =
              ResidueSpec.characterStar χ n.val * w n.val * ShiftSpec.twist (t j) n.val * W j n.val := by
          change g n.val ^ (r : ℕ) = _ * (_ / _)
          simp only [ShiftLimits.Phase.mul_eval, ShiftLimits.Phase.npow_eval, mul_div_cancel]
        obtain ⟨x, hx, hz, hmask, hs⟩ := adjoinProbeSample hf ha hraw'.1 W hparts.1
          (residueResidualLimit W
            (fun j n => by simp [movingParts, ShiftLimits.Phase.circleExtend, W]) hparts)
        obtain ⟨C, hC⟩ := ht.2
        exact rootedProbeExtraction hf hmarked'.1 hJ' ⟨C, hC.mono fun _ h => h.2⟩
          ha.1 hd hfact hx hz hmask hs hc
      · simp [modelMagnitude, rootedMagnitude, hd] at hc
        exact ((not_lt_of_ge (le_of_not_ge hc₀)) hc).elim

end
end ComplexShiftLimits

theorem _root_.«ComplexShiftLimits».«probeLower» : _root_.«ComplexShiftLimits».«ProbeLowerSpec».«probeLowerStatement» :=
  @_root_.«ComplexShiftLimits».«probeLower_conditional» (@_root_.«ComplexShiftLimits».«complexNecessity») (@_root_.«ComplexShiftLimits».«normalizeComplexPhase»)
