import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExactCharacterTest
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CommonCorrection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralFull
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskComparison
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.ExactCharacterTest

open ShiftSpec CommonCorrectionSpec JointTestSpec PowerCorrectionSpec
  ApproximationSpec ResidueSpec PhaseModelSpec AbstractMaskSpec MaskNecessitySpec
open ShiftLimits.ProcessSpec (shiftedRow)
open private probability_map_comp residue_marginal from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private unionBad table_conditions residueMultiplier_eq_ae from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CommonCorrection
open private fixedMask fixedMaskNoise fixedCorrection observedCorrection from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralFull
open private positiveSequence centreZero convergesOfFiniteCluster finitePowerFiber
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExactLimits
open private translatePreserving from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalSeries

noncomputable section

private theorem zeroWeightMultiplier (J : PrimePowerTable) :
    correctionMultiplier (fun _ => 0) J 0 =ᵐ[residueHaar] residueCorrection J := by
  let a := allPrimeLogWeights (fun _ => 0)
  have hs : RadialSpec.smallRadialWeight ∅ a = fun _ => 0 := by
    funext p
    simp [RadialSpec.smallRadialWeight, a, allPrimeLogWeights, PowerCorrectionSpec.allPrimeLogWeights]
  have hl : RadialSpec.largeRadialWeight ∅ a = fun _ => 0 := by
    funext p
    simp [RadialSpec.largeRadialWeight, a, allPrimeLogWeights, PowerCorrectionSpec.allPrimeLogWeights]
  have hsum : ∀ N, centredPrimeSum (fun _ => 0) N = fun _ => 0 := by
    intro N
    funext z
    simp [ResidueSpec.centredPrimeSum, centredPrimeSum]
  have ht : TendstoInMeasure residueHaar (centredPrimeSum (fun _ => 0)) atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro N
      rw [hsum]
      exact aestronglyMeasurable_const
    · exact ae_of_all _ fun z => by simpa only [hsum] using tendsto_const_nhds (x := (0 : ℝ))
  have hz := tendstoInMeasure_ae_unique
    (centredSeriesLimit (fun _ => 0) ⟨fun _ => 0, measurable_const, ht⟩) ht
  filter_upwards [hz] with z hz
  change residueCorrection J z * (Real.exp 0 : ℂ) *
    (RadialSpec.unmaskedRadius ∅ a z : ℂ) = _
  simp [RadialSpec.unmaskedRadius, RadialSpec.largeRadialSeries, hs, hl, hz]

set_option maxHeartbeats 1000000 in
private theorem maskedCorrectionLimit {ι : Type} [Fintype ι] (f : ι → Positive → ℂ)
    (hm : ∀ i, IsMultiplicative (f i)) (hf : RetainedModulusWords f)
    (v : ι → ℤ) (N : ℕ → Positive) (χ : ModelCharacter) (w : Phase) (t : ℝ) (η : Circle)
    (h : IsMarkedShiftLimitAlong
      (fun _ => (phaseCharacter (fun i => canonicalPhase (f i)) v).circleExtend) N
      (phaseModelMarkedLaw (.fixed 1 χ w t η))) :
    Tendsto (fun j => empiricalLaw (extend (maskedCharacter f v)) (N j)) atTop
      (𝓝 (powerCorrectionLaw ⟨unionBad f, fun _ => 0, multiplierTable f v, 0, .fixed 1 χ w t η⟩)) := by
  let d : PowerCorrectionModelData :=
    ⟨unionBad f, fun _ => 0, multiplierTable f v, 0, .fixed 1 χ w t η⟩
  let ν := phaseModelMarkedLaw d.phase
  let swap (x : MarkedPhaseSample) : (ℝ × Path Circle) × ProfiniteInt := (x.2, x.1)
  have hswap : Continuous swap := continuous_snd.prodMk continuous_fst
  let F := phaseCharacter (fun i => canonicalPhase (f i)) v
  let u (j n : ℕ) : ℝ := (n : ℝ) / ((N j : ℕ) : ℝ)
  let obs (j n : ℕ) := (u j n, shiftedRow F.circleExtend n)
  have hν : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => (obs j n, (n : ProfiniteInt)))) atTop (𝓝 (ν.map swap)) := by
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 hswap
    simpa only [ShiftSpec.markedEmpiricalLaw, probability_map_comp _ (measurable_of_countable _) hswap.measurable,
      Function.comp_def] using hh
  let : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  have hres := residue_marginal N obs (ν.map swap) h.1 hν
  let mask (x : (ℝ × Path Circle) × ProfiniteInt) : Path ℂ :=
    fun k => residueMultiplier f v (translate k x.2) * (x.1.2 k : ℂ)
  let restore (x : (ℝ × Path Circle) × ProfiniteInt) : Path ℂ :=
    powerCorrectionWord d x.2 x.1.2
  have hrestore : Measurable restore := by
    let unswap (x : (ℝ × Path Circle) × ProfiniteInt) : MarkedPhaseSample := (x.2, x.1)
    have hu : Measurable unswap := measurable_snd.prodMk measurable_fst
    have hw : Measurable (fun x : MarkedPhaseSample => powerCorrectionWord d x.1 x.2.2) :=
      measurable_snd.snd.comp (measurablePowerCorrectionSample d)
    simpa only [Function.comp_def, unswap, restore] using hw.comp hu
  have hpoint : ∀ᵐ z ∂ResidueSpec.residueHaar, ∀ k : ℤ, residueMultiplier f v (translate k z) =
      correctionMultiplier (fun _ => 0) (multiplierTable f v) 0 (translate k z) := by
    have hz := ae_all_iff.mpr fun k : ℤ => (translatePreserving k).quasiMeasurePreserving.ae_eq_comp
      (zeroWeightMultiplier (multiplierTable f v))
    filter_upwards [hz, residueMultiplier_eq_ae f hm hf v] with z hz hc k
    exact (hc k).trans (hz k).symm
  have hae : mask =ᵐ[((ν.map swap : ProbabilityMeasure _) : Measure _)] restore := by
    rw [← hres] at hpoint
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hpoint] with x hx
    exact funext fun k => congrArg (· * (x.1.2 k : ℂ)) (hx k)
  let g (x : (ℝ × Path Circle) × ProfiniteInt) : (ℝ × ProfiniteInt) × Path ℂ :=
    ((x.1.1, x.2), mask x)
  have hg : AEMeasurable g (ν.map swap : Measure _) :=
    (((measurable_fst.fst.prodMk measurable_snd).prodMk hrestore).aemeasurable).congr
      (hae.mono fun x hx => congrArg (fun m => ((x.1.1, x.2), m)) hx.symm)
  have hid : ((ν.map swap).map g).map Prod.snd = powerCorrectionLaw d := by
    apply Subtype.ext
    change (ProbabilityMeasure.toMeasure (((ν.map swap).map g).map Prod.snd)) =
      (powerCorrectionLaw d : Measure (Path ℂ))
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, observedCorrection]
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hg]
    change ((ν.map swap : ProbabilityMeasure _) : Measure _).map mask = _
    rw [Measure.map_congr hae, ProbabilityMeasure.toMeasure_map,
      Measure.map_map hrestore hswap.measurable]
    rfl
  have hmasked := CommonCorrection.maskedLimit f hm hf v N u (ν.map swap) h.1 hν
  have hobs := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hmasked continuous_snd
  change Tendsto (fun j => ((uniformPrefix (N j)).map (fun n : ℕ =>
    ((u j n, (n : ProfiniteInt)), shiftedRow (extend (maskedCharacter f v)) n))).map Prod.snd)
    atTop (𝓝 (((ν.map swap).map g).map Prod.snd)) at hobs
  rw [hid] at hobs
  simpa only [probability_map_comp _ (measurable_of_countable _) measurable_snd,
    Function.comp_def, empiricalLaw, ShiftLimits.ProcessSpec.empiricalLaw] using hobs

theorem necessity : ExactCharacterTestSpec.necessityStatement := by
  intro ι _ f hm hf v μ χ w t hfull hp
  let F := phaseCharacter (fun i => canonicalPhase (f i)) v
  have hgroup : exactPowers F = (AddSubgroup.zmultiples ((1 : ℕ) : ℤ) : Set ℤ) := by
    obtain ⟨H, hH⟩ := ApproximationAlgebra.exactPowersSubgroup F
    have hOne : (1 : ℤ) ∈ ApproximationSpec.exactPowers F := ⟨χ, w, t, by simpa only [zpow_one] using hp⟩
    rw [← hH] at hOne
    have hh : AddSubgroup.zmultiples (1 : ℤ) ≤ H := AddSubgroup.zmultiples_le.mpr hOne
    rw [Int.zmultiples_one] at hh
    simpa only [top_unique hh, Nat.cast_one, Int.zmultiples_one] using hH.symm
  let J := multiplierTable f v
  obtain ⟨hJ, hB⟩ := table_conditions f v hm hf
  let M := fixedMask (unionBad f) J (fun _ => 0) 0 1 χ w hJ hB
  let C := cutoffClusterSet (fixedPhaseCentre w t)
  have hmodel (η : Circle) (hη : η ∈ C) :
      μ = maskLaw M 1 fixedMaskNoise 0 (classifiedTop (.fixed t η)) := by
    obtain ⟨N, hN, hηN⟩ := hη
    have hmarked := ExactLimits.markedLimit F 1 χ w t hgroup (by simpa using hp) N η hN hηN
    have hlim := maskedCorrectionLimit f hm hf v N χ w t η hmarked
    have hNp : Tendsto N atTop atTop :=
      tendsto_atTop.mpr fun b => hN.eventually_ge_atTop (b : ℕ)
    have he := tendsto_nhds_unique (hfull.comp hNp) hlim
    exact he.trans (fixedCorrection (unionBad f) J (fun _ => 0) 0 1 χ w hJ hB t η)
  obtain ⟨η₀, σ, hσ, hη₀⟩ := CompactSpace.tendsto_subseq
    (fun n => fixedPhaseCentre w t (Nat.succPNat n))
  have hη₀C : η₀ ∈ C := ⟨Nat.succPNat ∘ σ,
    tendsto_PNat_val_atTop_atTop.comp (positiveSequence.comp hσ.tendsto_atTop), hη₀⟩
  have herg := GeneralFull.fullErgodic _ μ (CommonCorrection.factorization f hm hf v).1 hfull
  have ht : t = 0 := by
    rw [hmodel η₀ hη₀C] at herg
    obtain ⟨z, hz⟩ := (MaskComparison.dichotomy.2.1 M 1 fixedMaskNoise (.fixed t η₀) rfl).mp herg
    exact (TopLawSpec.PhaseModel.fixed.inj hz).1
  subst t
  refine ⟨rfl, ?_⟩
  obtain ⟨H, hH, hfin⟩ := MaskCoset.finiteSelfLeadingSet 0 M
  let m := (MaskAdmissibilitySpec.maskLeadingSet 0 M M).ncard
  have hm₁ : (1 : Circle) ∈ MaskAdmissibilitySpec.maskLeadingSet 0 M M := hH ▸ H.one_mem
  have hmpos : 0 < m := (Set.ncard_pos (hH ▸ hfin)).mpr ⟨1, hm₁⟩
  have hC : C.Finite := (finitePowerFiber m hmpos η₀).subset fun η hη => by
    have he := (MaskComparison.rootedEquality M M 1 1 fixedMaskNoise fixedMaskNoise
      (.fixed 0 η₀) (.fixed 0 η) rfl rfl).mp ((hmodel η₀ hη₀C).symm.trans (hmodel η hη))
    have hpow := he.2.2.2.2 1 hm₁
    change (TopMomentsSpec.fixedTopLaw η 0).map (fun z => z ^ m) =
      (TopMomentsSpec.fixedTopLaw η₀ 0).map (fun z => (1 : Circle) ^ m * z ^ m) at hpow
    have hpow' : TopMomentsSpec.fixedTopPowerLaw η 0 m = TopMomentsSpec.fixedTopPowerLaw η₀ 0 m := by
      simpa only [TopMomentsSpec.fixedTopPowerLaw, one_pow, one_mul] using hpow
    have hηpow := ((fixedTopPowerEqIff η η₀ 0 0 m hmpos).mp hpow').2
    simpa only [Set.mem_ofPred_eq, Circle.coe_pow] using
      congrArg (fun z : Circle => (z : ℂ)) hηpow
  let x (n : ℕ) := centreRotation w (n + 1)
  have hstep : Tendsto (fun n => dist (x (n + 1)) (x n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hh := (tendsto_add_atTop_nat 1).eventually (centreRotationUniform w hp.1 2 (by norm_num) ε hε)
    filter_upwards [hh] with n hn
    have hb : ((n + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have hs := hn (n + 1 + 1) (Nat.le_succ _) hb
    have hd (u v : Circle) : dist (u / v) 1 = dist u v := by
      change dist ((u / v : Circle) : ℂ) ((1 : Circle) : ℂ) = dist (u : ℂ) (v : ℂ)
      rw [Circle.coe_div, Circle.coe_one, dist_eq_norm, dist_eq_norm,
        div_sub_one (Circle.coe_ne_zero v), norm_div, Circle.norm_coe, div_one]
    rw [hd] at hs
    simpa [x, Real.dist_eq, abs_of_nonneg dist_nonneg] using hs
  obtain ⟨η, hη⟩ := convergesOfFiniteCluster x C hC (fun y hy => by
    obtain ⟨ns, hns, hy⟩ := hy
    refine ⟨Nat.succPNat ∘ ns,
      tendsto_PNat_val_atTop_atTop.comp (positiveSequence.comp hns), ?_⟩
    simp only [centreZero, Function.comp_apply]
    exact hy) hstep
  refine ⟨η, (hη.comp (tendsto_sub_atTop_nat 1)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change centreRotation w (n - 1 + 1) = centreRotation w n
  rw [Nat.sub_add_cancel hn]

end

end ComplexShiftLimits.ExactCharacterTest
