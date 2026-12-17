import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FullLattice
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactVectors
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StrongExclusion
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MixedInverse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ObservablePowers
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

open Filter MeasureTheory Finset
open scoped BigOperators Topology

namespace ComplexShiftLimits

open ShiftLimits.ProcessSpec (shiftedRow Stationary iid)
open ShiftLimits (measurable_shiftedRow)
open ShiftLimits.StructureSpec (IsNoiseRepresentation multiplyPaths)
open ShiftLimits.MomentsSpec (fourierMoment processMoment)
open Companion.ArrayDataSpec (PeriodicWeight weightAt)
open LatticeSpec (ExponentVector characterLattice mixedTorusMoment survivingExponents)
open NoiseSpec (Torus torusCharacter)
open ExactVectorSpec (wordCharacter)

open private wordCharacter_phaseWord continuous_wordCharacter measurableExactResidueWord
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactVectors
open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private stronglyAperiodic_iff_uniform from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StrongExclusion
open private stationary_pushforward residueTranslationPreserving measurable_profiniteResiduePath
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ZeroBackground
open private trivialCharacter from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerSubgroup
open private integral_uniformPrefix
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

noncomputable section

private abbrev phaseTuple {s : ℕ} (g : Fin s → Phase) (n : Positive) : Torus s :=
  fun i => g i (n : ℕ)

private theorem shifted_phaseTuple {s : ℕ} (g : Fin s → Phase) (n : ℕ) :
    shiftedRow (extend (phaseTuple g)) n = fun h i => phaseWord (g i) n h := by
  funext h i
  by_cases hh : 0 < (n : ℤ) + h <;>
    simp [shiftedRow, extend, ShiftSpec.extend, ExactVectorSpec.phaseWord, hh, phaseTuple]

private theorem strongCondition (F : Phase) (h : StronglyAperiodicPhase F) :
    StronglyAperiodic F := by
  refine (stronglyAperiodic_iff_uniform F).mpr fun χ b => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h χ b)
  refine eventually_atTop.mpr ⟨M.val, fun n hn => ?_⟩
  have hp : 0 < n := M.pos.trans_le hn
  exact hM (⟨n, hp⟩ : Positive) hn

private def unitWeight : PeriodicWeight 1 := fun _ => ⟨1, show ‖(1 : ℂ)‖ ≤ 1 by simp⟩

private theorem tendsto_mixedCorrelation {s : ℕ} (g : Fin s → Phase)
    (N : ℕ → Positive) (μ : ProcessLaw (Torus s))
    (hlim : IsOrdinaryShiftLimitAlong (phaseTuple g) N μ)
    (H : Finset ℤ) (v : ℤ → ExponentVector s) :
    Tendsto (fun j => MixedInverseSpec.mixedCorrelation (N j) unitWeight
      (fun i : Fin H.card => ((H.equivFin.symm i : H) : ℤ))
      (fun i => phaseCharacter g (v (H.equivFin.symm i : H)))) atTop
      (𝓝 (mixedTorusMoment μ H v)) := by
  let P (x : Path (Torus s)) := ∏ h ∈ H, (torusCharacter (v h) (x h) : ℂ)
  have hP : Continuous P := by
    apply continuous_finsetProd
    intro h _
    have hc : Continuous (fun x : Path (Torus s) => torusCharacter (v h) (x h)) :=
      continuous_finsetProd univ fun i _ =>
        ((continuous_apply i).comp (continuous_apply h)).zpow (v h i)
    exact continuous_subtype_val.comp hc
  let test : BoundedContinuousFunction (Path (Torus s)) ℂ :=
    BoundedContinuousFunction.mkOfCompact ⟨P, hP⟩
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim.2 test
  refine ht.congr fun j => ?_
  change (∫ x, P x ∂((uniformPrefix (N j) : Measure ℕ).map
    (shiftedRow (extend (phaseTuple g))))) = _
  rw [integral_map (measurable_shiftedRow _).aemeasurable hP.aestronglyMeasurable,
    integral_uniformPrefix]
  simp only [MixedInverseSpec.mixedCorrelation, weightAt, unitWeight, one_mul,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  change P (shiftedRow (extend (phaseTuple g)) n) =
    ∏ i : Fin H.card, ((phaseCharacter g (v (H.equivFin.symm i : H))).circleExtend
      ((n : ℤ) + (H.equivFin.symm i : H)) : ℂ)
  rw [shifted_phaseTuple]
  unfold P
  rw [← Finset.prod_coe_sort]
  apply Fintype.prod_equiv H.equivFin
  intro h
  simp only [Equiv.symm_apply_apply]
  change ((wordCharacter (v h) (fun k i => phaseWord (g i) n k) h : Circle) : ℂ) = _
  exact congrArg (fun z : Circle => (z : ℂ))
    ((congrFun (wordCharacter_phaseWord g (v h) n) h).trans
      (congrFun (phaseExtension (phaseCharacter g (v h))) ((n : ℤ) + h)))

private theorem exact_of_surviving {s : ℕ} (g : Fin s → Phase)
    (hg : ∀ v, HasExactCharacterCentre (phaseCharacter g v) ∨
      StronglyAperiodicPhase (phaseCharacter g v))
    (N : ℕ → Positive) (μ : ProcessLaw (Torus s))
    (hlim : IsOrdinaryShiftLimitAlong (phaseTuple g) N μ)
    {v : ExponentVector s} (hv : v ∈ survivingExponents μ) :
    HasExactCharacterCentre (phaseCharacter g v) := by
  obtain ⟨H, a, h, hh, hm, rfl⟩ := hv
  rcases hg (a h) with he | hs
  · exact he
  let shifts (i : Fin H.card) : ℤ := (H.equivFin.symm i : H)
  let f (i : Fin H.card) : Phase := phaseCharacter g (a (shifts i))
  let i := H.equivFin ⟨h, hh⟩
  have hi : f i = phaseCharacter g (a h) := by simp [f, i, shifts]
  let δ := ‖mixedTorusMoment μ H a‖ / 2
  have hmpos := norm_pos_iff.mpr hm
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht := (tendsto_mixedCorrelation g N μ hlim H a).norm
  have hev : ∀ᶠ j in atTop, δ ≤ ‖MixedInverseSpec.mixedCorrelation (N j) unitWeight shifts f‖ :=
    (ht.eventually (eventually_ge_nhds (by dsimp [δ]; linarith))).mono fun _ hj => hj
  obtain ⟨C, hC, hInv⟩ := mixedInverse H.card shifts 1 δ
    (card_pos.mpr ⟨h, hh⟩) (Subtype.val_injective.comp H.equivFin.symm.injective) hδ
  have he : ∀ j, ∃ (χ : ResidueSpec.ModelCharacter) (t : ℝ),
      δ ≤ ‖MixedInverseSpec.mixedCorrelation (N j) unitWeight shifts f‖ →
      (χ.character.conductor : ℝ) ≤ C ∧
      |t| ≤ C * ((N j : ℕ) : ℝ) ^ (max 2 H.card) ∧
      delta (N j : ℕ) (f i) (ResidueSpec.characterStar χ * twist t) ≤ C := by
    intro j
    by_cases hj : δ ≤ ‖MixedInverseSpec.mixedCorrelation (N j) unitWeight shifts f‖
    · obtain ⟨χ, t, hχ⟩ := hInv (N j) unitWeight f hj i
      exact ⟨χ, t, fun _ => hχ⟩
    · exact ⟨trivialCharacter, 0, fun h => (hj h).elim⟩
  choose χ t htBound using he
  -- Absorb the leading height constant in an increased exponent on large cutoffs.
  let k := max 2 H.card
  let B : ℝ := max C (k + 1 : ℕ)
  apply (strongExclusionBoundedConductor (phaseCharacter g (a h)) N χ t B
    (strongCondition _ hs) hlim.1).elim
  have hlarge : ∀ᶠ j in atTop, C ≤ ((N j : ℕ) : ℝ) :=
    (tendsto_atTop.mp hlim.1 ⌈C⌉₊).mono fun j hj =>
      (Nat.le_ceil C).trans (by exact_mod_cast hj)
  filter_upwards [hev, hlarge] with j hj hNj
  obtain ⟨hc, ht, hd⟩ := htBound j hj
  rw [hi] at hd
  have hN1 : 1 ≤ ((N j : ℕ) : ℝ) := by exact_mod_cast (N j).pos
  refine ⟨hc.trans (le_max_left ..), hd.trans (le_max_left ..), ht.trans ?_⟩
  calc
    C * ((N j : ℕ) : ℝ) ^ k ≤ ((N j : ℕ) : ℝ) ^ (k + 1) := by
      rw [pow_succ, mul_comm C]
      exact mul_le_mul_of_nonneg_left hNj (by positivity)
    _ ≤ ((N j : ℕ) : ℝ) ^ B := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (le_max_right ..)

private theorem exactResidueWord_factor (χ : ResidueSpec.ModelCharacter)
    (w : Phase) (η : Circle) :
    Stationary (ProbabilityMeasure.map (⟨ResidueSpec.residueHaar, inferInstance⟩ :
      ProbabilityMeasure ResidueSpec.ProfiniteInt) (exactResidueWord χ w η)) ∧
    EntropySpec.processEntropy (ProbabilityMeasure.map (⟨ResidueSpec.residueHaar, inferInstance⟩ :
      ProbabilityMeasure ResidueSpec.ProfiniteInt) (exactResidueWord χ w η)) = 0 := by
  let ρ : ProbabilityMeasure ResidueSpec.ProfiniteInt := ⟨ResidueSpec.residueHaar, inferInstance⟩
  let r := exactResidueWord χ w η
  let f (x : Path ResidueSpec.ProfiniteInt) (h : ℤ) := ResidueSpec.localFactor χ w (x h) * η
  have hr : Measurable r := measurableExactResidueWord χ w η
  have hlocal : Measurable (ResidueSpec.localFactor χ w) := by
    have h0 := (measurable_pi_apply (0 : ℤ)).comp (measurableLocalFactorPath χ w)
    change Measurable (ResidueSpec.localFactor χ w ∘ ResidueSpec.translate 0) at h0
    have htranslate : ResidueSpec.translate 0 = id := by
      funext z
      simp [ResidueSpec.translate, ResidueSpec.diagonal]
    rwa [htranslate, Function.comp_id] at h0
  have hf : Measurable f := measurable_pi_iff.mpr fun h =>
    (hlocal.comp (measurable_pi_apply h)).mul measurable_const
  have hmap : profiniteResidueLaw.map f = ρ.map r := by
    exact probability_map_comp ρ measurable_profiniteResiduePath hf
  refine ⟨stationary_pushforward ρ residueTranslationPreserving hr ?_, ?_⟩
  · intro z
    funext h
    change ResidueSpec.localFactor χ w (ResidueSpec.translate h (ResidueSpec.translate 1 z)) * η =
      ResidueSpec.localFactor χ w (ResidueSpec.translate (h + 1) z) * η
    simp [ResidueSpec.translate, ResidueSpec.diagonal, add_assoc, add_comm (1 : ResidueSpec.ProfiniteInt)]
  · rw [← hmap]
    apply le_antisymm _ bot_le
    exact (processEntropyFactorLe profiniteResidueLaw profiniteResidueStationary f hf
      (ae_of_all _ fun _ => rfl)).trans_eq profiniteResidueEntropyZero

private theorem unitNoiseRepresentation (W : ProcessLaw Circle) (hW : Stationary W)
    (hzero : EntropySpec.processEntropy W = 0) :
    IsNoiseRepresentation W W (diracProba (1 : Circle)) := by
  refine ⟨hW, hzero, ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  have hiid : (iid (diracProba (1 : Circle)) : Measure (Path Circle)) =
      Measure.dirac (fun _ : ℤ => (1 : Circle)) :=
    Measure.infinitePi_dirac _
  change W.toMeasure = (W.toMeasure.prod ((iid (diracProba (1 : Circle))).toMeasure)).map multiplyPaths
  rw [hiid, Measure.prod_dirac]
  let tag (x : Path Circle) := (x, fun _ : ℤ => (1 : Circle))
  have htag : Measurable tag := measurable_id.prodMk measurable_const
  rw [Measure.map_map (show Measurable multiplyPaths from ShiftLimits.measurable_multiplyPaths) htag]
  have he : multiplyPaths ∘ tag = id := by
    funext x h
    simp [multiplyPaths, tag]
  rw [he, Measure.map_id]

private theorem projectedExactWord {s : ℕ} (g : Fin s → Phase) (v : ExponentVector s)
    (N : ℕ → Positive) (μ : ProcessLaw (Torus s))
    (hlim : IsOrdinaryShiftLimitAlong (phaseTuple g) N μ)
    (χ : ResidueSpec.ModelCharacter) (w : Phase) (η : Circle)
    (he : phaseCharacter g v = ResidueSpec.characterStar χ * w)
    (hw : ResidueSpec.AdmissiblePhase w)
    (hη : Tendsto (fun n : Positive => ResidueSpec.centreRotation w n.val) atTop (𝓝 η)) :
    μ.map (wordCharacter v) =
      ProbabilityMeasure.map (⟨ResidueSpec.residueHaar, inferInstance⟩ :
        ProbabilityMeasure ResidueSpec.ProfiniteInt) (exactResidueWord χ w η) := by
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    exact (tendsto_atTop.mp hlim.1 M.val).mono fun _ hj => hj
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim.2
    (continuous_wordCharacter v)
  have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    ((fullExactWord _ χ w η he hw hη).comp hN) continuous_snd
  change Tendsto (fun j => ((uniformPrefix (N j)).map
    (shiftedRow (extend (phaseTuple g)))).map (wordCharacter v)) atTop _ at h1
  simp_rw [probability_map_comp _ (measurable_of_countable _) (continuous_wordCharacter v).measurable,
    Function.comp_def, shifted_phaseTuple, wordCharacter_phaseWord] at h1
  have hprefix (j : ℕ) :
      ((uniformPrefix (N j)).map (fun n : ℕ => ((n : ResidueSpec.ProfiniteInt),
        phaseWord (phaseCharacter g v) n))).map Prod.snd =
      (uniformPrefix (N j)).map (phaseWord (phaseCharacter g v)) :=
    probability_map_comp _ (measurable_of_countable _) measurable_snd
  have h2' := h2.congr hprefix
  exact tendsto_nhds_unique h1 (by
    convert h2' using 2
    exact (probability_map_comp _ (measurable_id.prodMk (measurableExactResidueWord χ w η))
      measurable_snd).symm)

private theorem exact_mem_characterLattice {s : ℕ} (g : Fin s → Phase)
    (N : ℕ → Positive) (μ : ProcessLaw (Torus s))
    (hlim : IsOrdinaryShiftLimitAlong (phaseTuple g) N μ)
    (v : ExponentVector s) (hv : HasExactCharacterCentre (phaseCharacter g v)) :
    v ∈ characterLattice μ := by
  by_cases hvzero : v = 0
  · simp [hvzero]
  obtain ⟨χ, w, η, he, hw, hη⟩ := hv
  let W := μ.map (wordCharacter v)
  have hW := projectedExactWord g v N μ hlim χ w η he hw hη
  have hf := exactResidueWord_factor χ w η
  rw [← hW] at hf
  -- Constant unit noise lets the observable-exponent theorem apply to the residue word.
  have hnoise := unitNoiseRepresentation W hf.1 hf.2
  have hfourier : fourierMoment (diracProba (1 : Circle)) 1 ≠ 0 := by
    change (∫ z : Circle, (z : ℂ) ^ (1 : ℤ) ∂Measure.dirac (1 : Circle)) ≠ 0
    simp
  obtain ⟨_, H, a, j, hj, haj, hm⟩ :=
    (observableExponents hnoise 1 one_ne_zero).mpr hfourier
  apply Submodule.subset_span
  have hvj : a j • v = v := by rw [haj, one_smul]
  refine ⟨H, fun h => a h • v, j, hj, ?_, hvj⟩
  let P := ShiftLimits.MomentsSpec.circleMonomial H a
  have hP : Continuous P := by
    change Continuous (fun x : Path Circle => ∏ h ∈ H, (x h : ℂ) ^ a h)
    simp_rw [← Circle.coe_zpow]
    apply continuous_finsetProd
    intro h _
    have hc : Continuous (fun x : Path Circle => x h ^ a h) :=
      (continuous_apply h).zpow (a h)
    exact continuous_subtype_val.comp hc
  have hEq : mixedTorusMoment μ H (fun h => a h • v) = processMoment W H a := by
    change _ = ∫ x, P x ∂((μ.map (wordCharacter v) : ProcessLaw Circle) : Measure _)
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (continuous_wordCharacter v).measurable.aemeasurable hP.aestronglyMeasurable]
    unfold mixedTorusMoment
    congr 1
    funext x
    apply Finset.prod_congr rfl
    intro h _
    change (torusCharacter (a h • v) (x h) : ℂ) = ((wordCharacter v x h : Circle) : ℂ) ^ a h
    rw [← Circle.coe_zpow]
    apply congrArg (fun z : Circle => (z : ℂ))
    change (∏ i, x h i ^ ((a h • v : ExponentVector s) i)) =
      (∏ i, x h i ^ v i) ^ a h
    rw [← Finset.prod_zpow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_mul]
    exact congrArg (fun k : ℤ => x h i ^ k) (mul_comm (a h) (v i))
  exact fun hz => hm (hEq.symm.trans hz)

theorem fullCharacterLattice : FullLatticeSpec.fullCharacterLatticeStatement := by
  intro s g hg N μ hlim v
  obtain ⟨L, hL⟩ := exactVectorsSubgroup g
  refine ⟨fun hv => (hL v).mp ?_, exact_mem_characterLattice g N μ hlim v⟩
  have hsub : characterLattice μ ≤ L.toIntSubmodule := by
    apply Submodule.span_le.mpr
    intro u hu
    exact (hL u).mpr (exact_of_surviving g hg N μ hlim hu)
  exact hsub hv

end
end ComplexShiftLimits
