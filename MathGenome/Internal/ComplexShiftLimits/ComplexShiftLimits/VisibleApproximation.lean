import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.VisibleApproximation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FixedPhase
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TowerFamily
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResetCutoff
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalStrength
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseRepresentation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Zoom
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Shift
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FixedPhase
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TowerFamily
open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.VisibleApproximation

open ShiftSpec ResidueSpec ApproximationSpec PhaseModelSpec ReadPhaseSpec
open ConditionalStrengthSpec VisibleApproximationSpec ComplexModelSpec ComplexAsMaskSpec
open NoiseSpec RadialSpec PowerCutsSpec TowerFamilySpec ZoomSpec DecisionDataSpec

noncomputable section

open private bounded_delta_of_admissible delta_mul_right from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximationAlgebra
open private twist_approximation_tendsto_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResetCutoff
open private measurable_rootedBackground from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskPrediction

private theorem exact_generator (g : Phase) :
    ApproximationSpec.exactPowers g = {0} ∨ ∃ e : Positive,
      ApproximationSpec.exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) ∧
      ∃ χ w t, IsExactPretence (g ^ (e : ℕ)) χ w t := by
  obtain ⟨H, hH⟩ := ApproximationAlgebra.exactPowersSubgroup g
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top H).mp H.isAddCyclic
  by_cases h0 : a = 0
  · left
    rw [← hH, ← ha, h0]
    ext x
    simp
  · right
    let e : Positive := ⟨a.natAbs, Int.natAbs_pos.mpr h0⟩
    have he : ApproximationSpec.exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) := by
      rw [← hH, show ((e : ℕ) : ℤ) = (a.natAbs : ℤ) from rfl, Int.zmultiples_natAbs, ha]
    have hm : ((e : ℕ) : ℤ) ∈ ApproximationSpec.exactPowers g := by
      rw [he]
      exact AddSubgroup.mem_zmultiples _
    refine ⟨e, he, ?_⟩
    simpa only [ApproximationSpec.exactPowers, Set.mem_ofPred_eq, zpow_natCast] using hm

private theorem constant_approximation {v : Phase} {χ : ModelCharacter} {w : Phase} {t : ℝ}
    (h : IsExactPretence v χ w t) {N : ℕ → Positive}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    IsFixedCharacterApproximation v N χ (fun _ => t) := by
  obtain ⟨C, _, hC⟩ := bounded_delta_of_admissible w h.1
  refine ⟨hN, max C 1, ?_⟩
  have hlarge := (tendsto_natCast_atTop_atTop.comp hN : Tendsto
    (fun j => ((N j : ℕ) : ℝ)) atTop atTop).eventually_ge_atTop |t|
  filter_upwards [hlarge] with j hj
  constructor
  · rw [h.2, mul_comm (ResidueSpec.characterStar χ) w, mul_assoc]
    have hdelta : ShiftSpec.delta (N j) (w * (ResidueSpec.characterStar χ * ShiftSpec.twist t))
        (ResidueSpec.characterStar χ * ShiftSpec.twist t) = ShiftSpec.delta (N j) w 1 := by
      simpa only [one_mul] using delta_mul_right (N j) w 1 (ResidueSpec.characterStar χ * ShiftSpec.twist t)
    rw [hdelta]
    exact (hC (N j)).trans (le_max_left _ _)
  · have hNj : (1 : ℝ) ≤ ((N j : ℕ) : ℝ) := by
      simpa only [Nat.cast_one] using
        (Nat.cast_le (α := ℝ)).mpr (show 1 ≤ (N j : ℕ) from (N j).property)
    calc
      |t| ≤ ((N j : ℕ) : ℝ) := hj
      _ = ((N j : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNj (le_max_right C 1)

private theorem no_exact_generator_of_unbounded {g : Phase} {b : Positive}
    {N : ℕ → Positive} {χ : ModelCharacter} {s : ℕ → ℝ}
    (h : IsFixedCharacterApproximation (g ^ (b : ℕ)) N χ s)
    (hs : Tendsto (fun j => |s j|) atTop atTop) : ApproximationSpec.exactPowers g = {0} := by
  rcases exact_generator g with hzero | ⟨e, _, ψ, w, t, hex⟩
  · exact hzero
  let v : Fin 2 → Phase := ![g ^ (b : ℕ), g ^ (e : ℕ)]
  let chars : Fin 2 → ModelCharacter := ![χ, ψ]
  let freqs : Fin 2 → ℕ → ℝ := ![s, fun _ => t]
  let coeffs : Fin 2 → ℤ := ![(e : ℕ), -((b : ℕ) : ℤ)]
  have happ (i : Fin 2) : IsFixedCharacterApproximation (v i) N (chars i) (freqs i) := by
    fin_cases i
    · exact h
    · exact constant_approximation hex h.1
  obtain ⟨η, hη⟩ := ApproximationAlgebra.fixedCharacterCombinations N v chars freqs coeffs h.1 happ
  have hv : ∏ i, v i ^ coeffs i = 1 := by
    simp only [Fin.prod_univ_two, v, coeffs, Matrix.cons_val_zero, Matrix.cons_val_one,
      zpow_neg, zpow_natCast, ← pow_mul, Nat.mul_comm (b : ℕ) (e : ℕ), mul_inv_cancel]
  have hu (j : ℕ) : (∑ i, (coeffs i : ℝ) * freqs i j) =
      ((e : ℕ) : ℝ) * s j - ((b : ℕ) : ℝ) * t := by
    simp [Fin.sum_univ_two, coeffs, freqs, sub_eq_add_neg]
  rw [hv] at hη
  simp_rw [hu] at hη
  have hlim := twist_approximation_tendsto_zero hη
  have he : (0 : ℝ) < (e : ℕ) := by exact_mod_cast e.property
  have hbounded : Tendsto s atTop (𝓝 ((((b : ℕ) : ℝ) * t) / (e : ℕ))) := by
    have hz := (hlim.add_const (((b : ℕ) : ℝ) * t)).div_const ((e : ℕ) : ℝ)
    simpa [he.ne'] using hz
  exact False.elim (not_tendsto_atTop_of_tendsto_nhds hbounded.abs hs)

private theorem empty_radial : AdmissibleRadial ∅ (fun _ => 0) := by
  constructor
  · let : IsEmpty (↑(∅ : Set Nat.Primes)) := ⟨fun p => p.property⟩
    convert (summable_zero : Summable (fun _ : ↑(∅ : Set Nat.Primes) => (0 : ℝ))) using 1
  · simp

private theorem empty_centre (N : ℕ) : RadialSpec.radialCentre ∅ (fun _ => 0) N = 0 := by
  simp [RadialSpec.radialCentre, RadialSpec.smallRadialWeight]

private theorem empty_density : RadialSpec.radialDensity ∅ = 1 := by
  let : IsEmpty (↑(∅ : Set Nat.Primes)) := ⟨fun p => p.property⟩
  exact tprod_empty

private theorem observed_rooted_law {r : Positive} {χ : ModelCharacter} {w : Phase}
    {ρ : ProbabilityMeasure Circle} {m : TopLawSpec.PhaseModel}
    {μ : ProcessLaw ((ProfiniteInt × Circle) × ℂ)}
    (hμ : (μ : Measure _) =
      (radialLiftJoint ∅ (fun _ => 0) 0 χ w r ρ m).map
        (MaskPredictionSpec.rootedPath ∘ Prod.snd)) :
    (μ.map observe : Measure (Path ℂ)) =
      (radialLiftJoint ∅ (fun _ => 0) 0 χ w r ρ m).map (fun x => x.2.2) := by
  have ho : Measurable (observe (A := ProfiniteInt × Circle)) :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  have hr : Measurable MaskPredictionSpec.rootedPath := by
    apply Measurable.of_eval
    intro i
    exact (((measurable_pi_apply i).comp measurable_rootedBackground).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  rw [ProbabilityMeasure.toMeasure_map, hμ,
    Measure.map_map ho (hr.comp measurable_snd)]
  rfl

private theorem visible_from_strength {r b : Positive} {χ : ModelCharacter} {w : Phase}
    {ρ : ProbabilityMeasure Circle} {m : TopLawSpec.PhaseModel} {p : PhaseModelData}
    (h : RootedStrength ∅ (fun _ => 0) 0 r χ w ρ m)
    (hobs : (radialLiftJoint ∅ (fun _ => 0) 0 χ w r ρ m).map (fun x => x.2.2) =
      (complexModelLaw (.nonzero ∅ (fun _ => 0) 0 p) : Measure _))
    (hdiv : (r : ℕ) ∣ (b : ℕ))
    (hf : NoiseSpec.fourierMoment ρ (((b : ℕ) : ℤ) / ((r : ℕ) : ℤ)) ≠ 0) :
    HasVisibleHarmonic (PhaseModelSpec.phaseModelLaw p) ((b : ℕ) : ℤ) := by
  obtain ⟨μ, hμ, hnorm⟩ := h
  refine ⟨μ, ProbabilityMeasure.toMeasure_injective ?_, ?_⟩
  · rw [observed_rooted_law hμ, hobs]
    exact congrArg ProbabilityMeasure.toMeasure (phaseModelEmptyMask p)
  · have hb : ((b : ℕ) : ℤ) ≠ 0 := by exact_mod_cast b.ne_zero
    have hr : (r : ℤ) ∣ ((b : ℕ) : ℤ) := by exact_mod_cast hdiv
    rw [((hnorm otherSites (by simp)).1 _ hb).2, rootedMagnitude, ite_eq_left hr, empty_density, one_mul]
    exact norm_pos_iff.mpr hf

private theorem fixed_visible (fixed : FixedPhaseSpec.positiveGeneratorStatement)
    {g : Phase} {e b : Positive} {χ : ModelCharacter} {w : Phase} {t : ℝ}
    (he : ApproximationSpec.exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ))
    (hex : IsExactPretence (g ^ (e : ℕ)) χ w t) (hb : ((b : ℕ) : ℤ) ∈ ApproximationSpec.exactPowers g)
    {N : ℕ → Positive} (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∃ X ∈ ShiftSpec.shiftLimitSet g.circleExtend, HasVisibleHarmonic X ((b : ℕ) : ℤ) := by
  have hd : (e : ℕ) ∣ (b : ℕ) := by
    rw [he] at hb
    exact Int.natCast_dvd_natCast.mp (Int.mem_zmultiples_iff.mp hb)
  obtain ⟨η, σ, hσ, hη⟩ := CompactSpace.tendsto_subseq (fun j => fixedPhaseCentre w t (N j))
  have hNσ := hN.comp hσ.tendsto_atTop
  have hcl : η ∈ cutoffClusterSet (fixedPhaseCentre w t) := ⟨N ∘ σ, hNσ, hη⟩
  have hadm : IsAdmissibleComplexModel (.nonzero ∅ (fun _ => 0) 0 (.fixed e χ w t η)) := by
    refine ⟨empty_radial, hex.1, ⟨N ∘ σ, hNσ, ?_⟩, by simp⟩
    simpa [ComplexModelSpec.complexCentrePair, empty_centre, Function.comp_def] using
      tendsto_const_nhds.prodMk_nhds hη
  refine ⟨PhaseModelSpec.phaseModelLaw (.fixed e χ w t η), ?_, ?_⟩
  · rw [(fixed.1 g e χ w t he hex).1]
    exact ⟨η, hcl, rfl⟩
  · apply visible_from_strength (ConditionalStrength.fixedStrength ∅ (fun _ => 0) 0 e χ w t η hadm)
      ((complexMaskObservation ∅ (fun _ => 0) 0 χ w e).1 t η) hd
    simp [NoiseSpec.fourierMoment, ShiftLimits.MomentsSpec.fourierMoment, ComplexAsMaskSpec.fixedNoise]

private theorem cutoff_tendsto {R M : ℕ → Positive} {a : PartSize} (h : IsPowerCut R M a) :
    Tendsto (fun j => (M j : ℕ)) atTop atTop := by
  have hR : Tendsto (fun j => Real.log ((R j : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.1)
  have hlog : Tendsto (fun j => Real.log ((M j : ℕ) : ℝ)) atTop atTop := by
    apply (Filter.Tendsto.pos_mul_atTop a.property.1 h.2.2 hR).congr'
    filter_upwards [hR.eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ hj.ne'
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [hlog.eventually_ge_atTop (Real.log (n : ℝ))] with j hj
  by_cases hn : n = 0
  · simp [hn]
  · exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast Nat.pos_of_ne_zero hn)
      (by positivity : 0 < ((M j : ℕ) : ℝ))).mp hj

private theorem moving_visible (tower : towerFamilyStatement)
    {g : Phase} {b : Positive} {N : ℕ → Positive} {χ : ModelCharacter} {s : ℕ → ℝ}
    (h : IsFixedCharacterApproximation (g ^ (b : ℕ)) N χ s)
    (hs : Tendsto (fun j => |s j|) atTop atTop) :
    ∃ X ∈ ShiftSpec.shiftLimitSet g.circleExtend, HasVisibleHarmonic X ((b : ℕ) : ℤ) := by
  have hz := no_exact_generator_of_unbounded h hs
  obtain ⟨σ, ξ, R, r, ψ, t, w, centre, marks, _, hξ, _, _, _, hR, hgen, hdiv, ht, hdata⟩ :=
    resetCutoff g b N χ s hz h hs
  obtain ⟨J, noise, hJ, hnoise, hfamily, hfourier⟩ :=
    tower g R r b ξ ψ t w centre marks hz hξ hR hgen hdiv ht hdata
  obtain ⟨d, ⟨hst, hfamily⟩, hf⟩ :=
    (hfamily.and (hfourier (((b : ℕ) : ℤ) / ((r : ℕ) : ℤ)))).exists
  obtain ⟨M, _, hcut, _, hlim⟩ := hfamily 0 (Or.inr rfl)
  let ρ := noise (towerScale d)
  have hw : AdmissiblePhase w := hdata.2.2.2.1
  have hm : NoiseDataSpec.IsNoiseIntensity marks.intensity := hdata.2.2.2.2.2.2.1
  have hρ : ρ ∈ circleNoise := by
    obtain ⟨κ, hκ, Q, hdis, hQ, hrot⟩ := hnoise (towerScale d)
    exact noiseRepresentationMemCircleNoise ρ
      ⟨ZoomSpec.zoomIntensity (towerScale d) marks.intensity, marks.jump, 1, κ, hκ, Q, J,
        zoomAdmissible _ _ hm, hdis, hQ, hJ, hrot⟩
  have hM := cutoff_tendsto hcut
  have hadm : IsAdmissibleComplexModel (.nonzero ∅ (fun _ => 0) 0 (.moving r ψ w d 0 ρ)) := by
    exact ⟨empty_radial, ⟨hw, hρ, hst⟩, ⟨M, hM, by simp [empty_centre]⟩, by simp⟩
  refine ⟨PhaseModelSpec.phaseModelLaw (.moving r ψ w d 0 ρ), ⟨M, hM, ?_⟩,
    visible_from_strength (ConditionalStrength.movingStrength ∅ (fun _ => 0) 0 r ψ w d 0 ρ hadm)
      ((complexMaskObservation ∅ (fun _ => 0) 0 ψ w r).2 d 0 ρ) hdiv hf⟩
  let ν := phaseModelMarkedLaw (.moving r ψ w d 0 ρ)
  change Tendsto (fun j => residuePhaseEmpirical g (M j)) atTop (𝓝 (residuePhaseMarginal ν)) at hlim
  have hp (μ : MarkedLaw Circle) :
      (residuePhaseMarginal μ).map Prod.snd = μ.map (fun x => x.2.2) := by
    unfold residuePhaseMarginal
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map measurable_snd (by fun_prop)
  have hmap := (ProbabilityMeasure.continuous_map (f := Prod.snd)
    (continuous_snd : Continuous (Prod.snd : ProfiniteInt × Path Circle → Path Circle))).continuousAt.tendsto.comp hlim
  change Tendsto (fun j => (residuePhaseEmpirical g (M j)).map Prod.snd) atTop
    (𝓝 ((residuePhaseMarginal ν).map Prod.snd)) at hmap
  have hmarked (j : ℕ) : (markedEmpiricalLaw g.circleExtend (M j)).map (fun x => x.2.2) =
      empiricalLaw g.circleExtend (M j) := markedMarginal _ _
  simp only [residuePhaseEmpirical, hp, hmarked] at hmap
  exact hmap

theorem visibleApproximation_conditional :
    FixedPhaseSpec.positiveGeneratorStatement → towerFamilyStatement → visibleApproximationStatement := by
  intro fixed tower g b N χ s h _
  obtain ⟨σ, _, hσ, hfixed | hmoving⟩ := extractPrimeData (g ^ (b : ℕ)) N χ s h
  · obtain ⟨t, w, _, _, hex, _⟩ := hfixed
    have hb : ((b : ℕ) : ℤ) ∈ ApproximationSpec.exactPowers g :=
      ⟨χ, w, t, by rwa [zpow_natCast]⟩
    rcases exact_generator g with hz | ⟨e, he, ψ, v, u, hv⟩
    · rw [hz] at hb
      have hb0 : ((b : ℕ) : ℤ) = 0 := hb
      exact (b.ne_zero (by exact_mod_cast hb0)).elim
    · exact fixed_visible fixed he hv hb h.1
  · obtain ⟨d, β, _, _, hscale, _⟩ := hmoving
    apply moving_visible tower hσ
    apply tendsto_atTop_mono' atTop _ hscale.1
    filter_upwards with j
    exact div_le_self (abs_nonneg _)
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ (N (σ j) : ℕ) from (N (σ j)).property)))

end
end ComplexShiftLimits.VisibleApproximation

theorem _root_.«ComplexShiftLimits».«VisibleApproximation».«visibleApproximation» : _root_.«ComplexShiftLimits».«VisibleApproximationSpec».«visibleApproximationStatement» :=
  @_root_.«ComplexShiftLimits».«VisibleApproximation».«visibleApproximation_conditional» (@_root_.«ComplexShiftLimits».«FixedPhase».«positiveGenerator») (@_root_.«ComplexShiftLimits».«TowerFamily».«towerFamily»)
