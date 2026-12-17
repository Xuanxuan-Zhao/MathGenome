import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ReadPhase
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.DecidePowers
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MixedInverse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import Mathlib.MeasureTheory.Measure.Prokhorov
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RestoreRoots
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators BoundedContinuousFunction

namespace ComplexShiftLimits
open ReadPhaseSpec DecisionDataSpec PhaseModelSpec ApproximationSpec
open Companion.ArrayDataSpec MixedInverseSpec
noncomputable section

open private integral_uniformPrefix from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

private theorem prescribedMarks {N : ℕ → Positive} {g : ℕ → Phase}
    {m : DecisionDataSpec.ResidualMarkData} (hm : IsResidualMarkData N g m) :
    MarkedLimitSpec.PrescribedMarkLimits (fun j => NoiseDataSpec.primeMarkMeasure (N j) (g j))
      m.intensity m.jump m.rotation := by
  obtain ⟨hi, hs, he, hr, _⟩ := hm
  refine ⟨hi, ?_, he, hr⟩
  intro ε hε φ
  let emb : C(NoiseDataSpec.MarkedPart, ℝ × NoiseDataSpec.Angle) :=
    ⟨fun z => ((z.1 : ℝ), z.2),
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩
  have eq (μ : Measure NoiseDataSpec.MarkedPart) :
      (∫ x, φ x ∂MarkExtractionSpec.ambientStrip μ ε) =
        ∫ x, (φ.compContinuous emb) x ∂(μ.restrict (NoiseDataSpec.markStrip ε)) := by
    exact integral_map emb.continuous.measurable.aemeasurable
      φ.continuous.measurable.aestronglyMeasurable
  simpa only [eq] using hs ε hε (φ.compContinuous emb)

theorem poweredDecisionLimit : poweredDecisionLimitStatement := by
  intro v N a ha
  cases a with
  | fixed χ freq w t η =>
      obtain ⟨happrox, _, hex, hη⟩ := ha
      refine ⟨⟨⟨Measure.dirac 1, inferInstance⟩, rfl⟩, ?_⟩
      rintro ⟨ρ, hρ⟩
      change ρ = ⟨Measure.dirac 1, inferInstance⟩ at hρ
      subst ρ
      simpa only [phaseExtension v, DecisionDataSpec.predictedPoweredMarkedLaw] using fixedPoweredWordLimit v N χ w t η happrox.1 hex hη
  | moving χ freq w d β centre m =>
      obtain ⟨happrox, hscale, _, hw, hrow, _, hm⟩ := ha
      have hmarks := prescribedMarks hm
      refine ⟨?_, ?_⟩
      · obtain ⟨κ, hκ, Q, J, hk, hQ, hJ, _⟩ :=
          movingPoweredWordExists v N χ w freq d β happrox hscale hw hrow
            m.intensity m.jump m.rotation hmarks
        exact ⟨_, κ, hκ, Q, J, hk, hQ, hJ, rfl⟩
      · rintro ⟨ρ, κ, hκ, Q, J, hk, hQ, hJ, rfl⟩
        letI := hκ
        simpa only [phaseExtension v, DecisionDataSpec.predictedPoweredMarkedLaw] using movingPoweredWordLimit v N χ w freq d β
          happrox hscale hw hrow m.intensity m.jump m.rotation hmarks κ Q J hk hQ hJ

private def residueIndicator (q : Positive) (r : ZMod (q : ℕ)) :
    C(ResidueSpec.ProfiniteInt, ℂ) := by
  letI : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  exact ⟨fun z => if ResidueSpec.residue (q : ℕ) z = r then 1 else 0,
    (continuous_of_discreteTopology (f := fun u : ZMod (q : ℕ) => if u = r then (1 : ℂ) else 0)).comp
      (OrdinaryV89.ProfiniteInt.continuous_residue _)⟩

private def residueTest (q : Positive) (r : ZMod (q : ℕ)) (H : Finset ℤ) (a : ℤ → ℤ) :
    C(ResidueSpec.ProfiniteInt × Path Circle, ℂ) :=
  (residueIndicator q r).comp ⟨Prod.fst, continuous_fst⟩ *
    (FourierTestsSpec.cylinderMonomial H a).comp ⟨Prod.snd, continuous_snd⟩

private theorem residuePhaseMoment_eq_integral (μ : ResiduePhaseLaw) (q : Positive)
    (r : ZMod (q : ℕ)) (H : Finset ℤ) (a : ℤ → ℤ) :
    residuePhaseMoment μ q r H a = ∫ x, residueTest q r H a x ∂(μ : Measure _) := by
  letI : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (if ResidueSpec.residue (q : ℕ) x.1 = r then _ else 0) =
    (if ResidueSpec.residue (q : ℕ) x.1 = r then (1 : ℂ) else 0) * _
  split <;> simp


private def fiberWeight (q : Positive) (r : ZMod (q : ℕ)) : PeriodicWeight q :=
  fun n => ⟨if (n.val : ZMod (q : ℕ)) = r then 1 else 0, by
    change ‖(if (n.val : ZMod (q : ℕ)) = r then (1 : ℂ) else 0)‖ ≤ 1
    split <;> simp⟩

private theorem weightAt_fiber (q : Positive) (r : ZMod (q : ℕ)) (n : ℤ) :
    weightAt (fiberWeight q r) n = if (n : ZMod (q : ℕ)) = r then 1 else 0 := by
  letI : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  have h (u : ZMod (q : ℕ)) :
      (OrdinaryV89.AffineRecords.positiveRepresentative q u : ZMod (q : ℕ)) = u := by
    unfold OrdinaryV89.AffineRecords.positiveRepresentative
    split
    next hz => rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val u, hz, Nat.cast_zero]
    next => exact ZMod.natCast_zmod_val _
  simp only [weightAt, fiberWeight, h]

private theorem residueMoment_empirical (f : Phase) (N q : Positive)
    (r : ZMod (q : ℕ)) (H : Finset ℤ) (a : ℤ → ℤ) :
    residuePhaseMoment (residuePhaseEmpirical f N) q r H a =
      mixedCorrelation N (fiberWeight q r)
        (fun i : Fin H.card => (H.equivFin.symm i : ℤ))
        (fun i => f ^ a (H.equivFin.symm i)) := by
  letI : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  rw [residuePhaseMoment_eq_integral]
  change (∫ x, residueTest q r H a x ∂(((uniformPrefix N : Measure ℕ).map _).map _)) = _
  rw [Measure.map_map (by fun_prop) (measurable_of_countable _),
    integral_map (measurable_of_countable _).aemeasurable
      (residueTest q r H a).continuous.measurable.aestronglyMeasurable,
    integral_uniformPrefix]
  simp only [mixedCorrelation, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Function.comp_apply, residueTest, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, residueIndicator, map_natCast, weightAt_fiber, Int.cast_natCast]
  congr 1
  change (∏ h ∈ H, (f.circleExtend ((n : ℤ) + h) : ℂ) ^ a h) = _
  simp_rw [ShiftLimits.ShiftEndpoints.circleExtend_zpow, Circle.coe_zpow]
  rw [← Finset.prod_coe_sort]
  exact Fintype.prod_equiv H.equivFin _ _ (fun i => by simp)

private theorem negativeMixed {f : Phase} {N : ℕ → Positive} (hN : IsSimultaneousPowerDecision f N)
    {k : ℕ} (hk : 1 ≤ k) (h : Fin k → ℤ) (hh : Function.Injective h)
    (a : Fin k → ℤ) (i : Fin k) (hi : a i ∉ signedDecidedPowers f N)
    {q : Positive} (ψ : PeriodicWeight q) :
    Tendsto (fun j => mixedCorrelation (N j) ψ h (fun i => f ^ a i)) atTop (𝓝 0) := by
  classical
  by_contra hbad
  rw [Metric.tendsto_nhds] at hbad
  push Not at hbad
  obtain ⟨δ, hδ, hfreq⟩ := hbad
  have hf : ∃ᶠ j in atTop, δ ≤ ‖mixedCorrelation (N j) ψ h (fun i => f ^ a i)‖ := by
    simpa [Filter.Frequently, Filter.eventually_atTop, dist_zero_right, not_le] using hfreq
  obtain ⟨s, hs, hsδ⟩ := extraction_of_frequently_atTop hf
  obtain ⟨C, hC, inv⟩ := mixedInverse k h q δ hk hh hδ
  choose χ t hb ht hd using fun j l => inv (N (s j)) ψ (fun i => f ^ a i) (hsδ j) l
  let D : ℝ := max C ((max 2 k : ℕ) + 1)
  have hNs : Tendsto (fun j => (N (s j) : ℕ)) atTop atTop := hN.1.comp hs.tendsto_atTop
  obtain ⟨B, hB⟩ := exists_nat_ge (max C 1)
  have hex : ∀ᶠ j in atTop, ∀ l, ((χ j l).character.conductor : ℝ) ≤ D ∧
      delta (N (s j) : ℕ) (f ^ a l) (characterStar (χ j l) * twist (t j l)) ≤ D ∧
      |t j l| ≤ ((N (s j) : ℕ) : ℝ) ^ D := by
    filter_upwards [hNs.eventually (eventually_ge_atTop B)] with j hj l
    have hbase : max C 1 ≤ ((N (s j) : ℕ) : ℝ) := hB.trans (Nat.cast_le.mpr hj)
    refine ⟨(hb j l).trans (le_max_left _ _), (hd j l).trans (le_max_left _ _), ?_⟩
    calc
      _ ≤ C * ((N (s j) : ℕ) : ℝ) ^ max 2 k := ht j l
      _ ≤ ((N (s j) : ℕ) : ℝ) * ((N (s j) : ℕ) : ℝ) ^ max 2 k :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hbase) (by positivity)
      _ = ((N (s j) : ℕ) : ℝ) ^ ((max 2 k : ℕ) + 1 : ℝ) := by
        rw [Real.rpow_add (by positivity), Real.rpow_natCast, Real.rpow_one, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ((le_max_right _ _).trans hbase) (le_max_right _ _)
  obtain ⟨u, ξ, hu, _, hξ⟩ := ApproximationAlgebra.simultaneousFixedCharacters
    (N ∘ s) (fun l => f ^ a l) (fun l j => χ j l) (fun l j => t j l) D hNs hex
  have hne : a i ≠ 0 := fun he => hi (Or.inl he)
  let b : Positive := ⟨(a i).natAbs, Int.natAbs_pos.mpr hne⟩
  let M := N ∘ (s ∘ u)
  obtain ⟨G, hG⟩ := ApproximationAlgebra.fixedCharacterPowersSubgroup f M
    (hNs.comp hu.tendsto_atTop)
  have hm : a i ∈ G := (hG _).mpr ⟨ξ i, _, hξ i⟩
  have hbG : ((b : ℕ) : ℤ) ∈ G := by
    rcases Int.natAbs_eq (a i) with hpos | hneg
    · exact hpos ▸ hm
    · have he : -a i = ((b : ℕ) : ℤ) := (congrArg Neg.neg hneg).trans (neg_neg _)
      exact he ▸ G.neg_mem hm
  have hfpos : HasFixedCharacterApproximation (f ^ (b : ℕ)) M := by
    simpa only [zpow_natCast] using (hG _).mp hbG
  apply hi
  refine Or.inr ⟨b, ?_, Int.natAbs_eq _⟩
  rcases hN.2 b with hb | hb
  · exact hb
  · exact (hb (s ∘ u) (hs.comp hu) hfpos).elim

theorem offSubgroup : offSubgroupStatement := by
  intro f N hd q r H a hout
  obtain ⟨h, hh, ha⟩ := hout
  let i := H.equivFin ⟨h, hh⟩
  have hk : 1 ≤ H.card := Finset.card_pos.mpr ⟨h, hh⟩
  simp_rw [residueMoment_empirical]
  exact negativeMixed hd hk _ (Subtype.val_injective.comp H.equivFin.symm.injective)
    (fun i => a (H.equivFin.symm i)) i (by simpa [i] using ha) (fiberWeight q r)


private abbrev ResidueWord := ResidueSpec.ProfiniteInt × Path Circle
private abbrev ResidueIndex := Positive × ℕ
private abbrev WordIndex := ResidueIndex ⊕ ℤ

/-- Encode each residue fiber by a two-valued circle coordinate. -/
private def encodeResidue (i : ResidueIndex) (z : ResidueSpec.ProfiniteInt) : Circle :=
  letI : NeZero (i.1 : ℕ) := ⟨i.1.ne_zero⟩
  if (ResidueSpec.residue (i.1 : ℕ) z).val = i.2 then Circle.exp Real.pi else 1

private def encodeWord (x : ResidueWord) : WordIndex → Circle :=
  Sum.elim (fun i => encodeResidue i x.1) x.2

private theorem continuous_encodeWord : Continuous encodeWord := by
  apply continuous_pi
  intro i
  cases i with
  | inr i => exact (continuous_apply i).comp continuous_snd
  | inl i =>
      letI : NeZero (i.1 : ℕ) := ⟨i.1.ne_zero⟩
      exact (continuous_of_discreteTopology (f := fun r : ZMod (i.1 : ℕ) =>
        if r.val = i.2 then (Circle.exp Real.pi) else 1)).comp
        ((OrdinaryV89.ProfiniteInt.continuous_residue _).comp continuous_fst)

private theorem encodeWord_injective : Function.Injective encodeWord := by
  intro x y h
  apply Prod.ext
  · apply OrdinaryV89.ProfiniteInt.ext_of_residue
    intro q hq
    let d : Positive := ⟨q, Nat.pos_of_ne_zero (NeZero.ne q)⟩
    let r := (ResidueSpec.residue q x.1).val
    have he := congrFun h (Sum.inl (d, r))
    change (if (ResidueSpec.residue q x.1).val = r then (Circle.exp Real.pi) else 1) =
      (if (ResidueSpec.residue q y.1).val = r then Circle.exp Real.pi else 1) at he
    rw [ite_eq_left (show (ResidueSpec.residue q x.1).val = r from rfl)] at he
    by_cases hy : (ResidueSpec.residue q y.1).val = r
    · exact ZMod.val_injective q hy.symm
    · rw [ite_eq_right hy] at he
      exact (Circle.exp_pi_ne_one he).elim
  · funext i
    exact congrFun h (Sum.inr i)

private theorem integrableContinuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (p : C(X, ℂ)) : Integrable p μ :=
  p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

set_option maxHeartbeats 800000 in
private theorem residuePhaseConvergence (μj : ℕ → ResiduePhaseLaw) (μ : ResiduePhaseLaw)
    (htest : ∀ q r H a, Tendsto (fun j => residuePhaseMoment (μj j) q r H a)
      atTop (𝓝 (residuePhaseMoment μ q r H a))) :
    Tendsto μj atTop (𝓝 μ) := by
  classical
  let E : ResiduePhaseLaw → ProbabilityMeasure (WordIndex → Circle) :=
    fun p => p.map encodeWord
  have hEc : Continuous E := ProbabilityMeasure.continuous_map continuous_encodeWord
  have hEi : Function.Injective E := by
    intro p p' h
    apply ProbabilityMeasure.toMeasure_injective
    apply (continuous_encodeWord.isClosedEmbedding encodeWord_injective).measurableEmbedding.map_injective
    exact congrArg (fun p : ProbabilityMeasure (WordIndex → Circle) => (p : Measure (WordIndex → Circle))) h
  apply (hEc.isClosedEmbedding hEi).tendsto_nhds_iff.mpr
  apply (FourierTests.torusLaw_weakConverges_iff_moments _ _).mpr
  intro H a
  let Q : ℕ := ∏ i ∈ H.toLeft, (i.1 : ℕ)
  have hQ : 0 < Q := Finset.prod_pos (fun i _ => i.1.pos)
  let q : Positive := ⟨Q, hQ⟩
  letI : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  let c (r : ZMod (q : ℕ)) : ℂ := ∏ i ∈ H.toLeft, if hi : i ∈ H.toLeft then
    letI : NeZero (i.1 : ℕ) := ⟨i.1.ne_zero⟩
    ((if (ZMod.castHom (Finset.dvd_prod_of_mem (fun i : ResidueIndex => (i.1 : ℕ)) hi)
      (ZMod (i.1 : ℕ)) r).val = i.2 then (Circle.exp Real.pi) else 1 : Circle) : ℂ) ^ a (Sum.inl i)
    else 1
  have hfactor (z : ResidueSpec.ProfiniteInt) :
      (∏ i ∈ H.toLeft, (encodeResidue i z : ℂ) ^ a (Sum.inl i)) =
        c (ResidueSpec.residue (q : ℕ) z) := by
    apply Finset.prod_congr rfl
    intro i hi
    letI : NeZero (i.1 : ℕ) := ⟨i.1.ne_zero⟩
    simp only [dite_eq_left hi, encodeResidue]
    have hc := OrdinaryV89.ProfiniteInt.residue_compatible (i.1 : ℕ) (q : ℕ)
      (Finset.dvd_prod_of_mem (fun i : ResidueIndex => (i.1 : ℕ)) hi) z
    exact congrArg (fun r : ZMod (i.1 : ℕ) =>
      ((if r.val = i.2 then Circle.exp Real.pi else 1 : Circle) : ℂ) ^ a (Sum.inl i)) hc.symm
  have hsplit (x : ResidueWord) :
      ShiftLimits.MomentsSpec.circleMonomial H a (encodeWord x) =
        ∑ r : ZMod (q : ℕ), c r * residueTest q r H.toRight (fun i => a (Sum.inr i)) x := by
    rw [ShiftLimits.MomentsSpec.circleMonomial, Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
    change (∏ i ∈ H.toLeft, (encodeResidue i x.1 : ℂ) ^ a (Sum.inl i)) * _ = _
    rw [hfactor]
    simp only [residueTest, residueIndicator, ContinuousMap.mul_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, FourierTestsSpec.cylinderMonomial, ShiftLimits.MomentsSpec.circleMonomial]
    rw [Finset.sum_eq_single (ResidueSpec.residue (q : ℕ) x.1)]
    · rw [ite_eq_left (show ResidueSpec.residue (q : ℕ) x.1 = ResidueSpec.residue (q : ℕ) x.1 from rfl), one_mul]
      rfl
    · intro b _ hb
      rw [ite_eq_right (show ResidueSpec.residue (q : ℕ) x.1 ≠ b from Ne.symm hb), zero_mul, mul_zero]
    · intro hf
      exact (hf (Finset.mem_univ _)).elim
  have heq (p : ResiduePhaseLaw) :
      ShiftLimits.TorusTestsSpec.moment (E p) H a =
        ∑ r : ZMod (q : ℕ), c r * residuePhaseMoment p q r H.toRight (fun i => a (Sum.inr i)) := by
    have hc : Continuous (ShiftLimits.MomentsSpec.circleMonomial H a) :=
      (FourierTestsSpec.cylinderMonomial H a).continuous
    unfold ShiftLimits.TorusTestsSpec.moment
    rw [show (E p : Measure _) = (p : Measure _).map encodeWord from rfl,
      integral_map continuous_encodeWord.measurable.aemeasurable
        hc.measurable.aestronglyMeasurable]
    simp_rw [hsplit, residuePhaseMoment_eq_integral]
    rw [integral_finset_sum]
    · simp_rw [integral_const_mul]
    · intro r _
      exact (integrableContinuous (residueTest q r H.toRight (fun i => a (Sum.inr i)))).const_mul _
  simp_rw [Function.comp_apply, heq]
  exact tendsto_finsetSum _ fun r _ => tendsto_const_nhds.mul (htest q r _ _)




open private probabilityMapComp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord
open private markedRootProduct measurableMarkReassoc from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel
open private fourierMoment_haar_of_ne_zero signed_power_of_divides from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RestoreRoots

private theorem rootMoment (b : Positive) (w : Circle) (a : ℤ) :
    (∫ z : Circle, (z : ℂ) ^ a ∂NoiseSpec.rootKernel b w) =
      if (b : ℤ) ∣ a then (w : ℂ) ^ (a / (b : ℤ)) else 0 := by
  let δ : ProbabilityMeasure Circle := ⟨Measure.dirac w, inferInstance⟩
  have he : (ShiftLimits.liftLaw b δ : Measure Circle) = NoiseSpec.rootKernel b w := by
    change NoiseSpec.rootKernel b ∘ₘ Measure.dirac w = _
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_dirac' _ (Kernel.measurable_coe _ hs)]
  rw [← he]
  change ShiftLimits.fourierMoment (ShiftLimits.liftLaw b δ) a = _
  rw [ShiftLimits.fourierMoment_liftLaw]
  simp [ShiftLimits.fourierMoment, ShiftLimits.MomentsSpec.fourierMoment, δ]

private theorem rootWordMoment (b : Positive) (w : Path Circle) (H : Finset ℤ) (a : ℤ → ℤ) :
    (∫ z, FourierTestsSpec.cylinderMonomial H a z ∂NoiseSpec.rootProcessKernel b w) =
      if ∀ i ∈ H, (b : ℤ) ∣ a i then
        FourierTestsSpec.cylinderMonomial H (fun i => a i / (b : ℤ)) w else 0 := by
  let ν (i : ℤ) : ProbabilityMeasure Circle := ⟨NoiseSpec.rootKernel b (w i), inferInstance⟩
  let P : ProcessLaw Circle := ⟨NoiseSpec.rootProcessKernel b w, inferInstance⟩
  change ShiftLimits.torusMoment P H a = _
  rw [(ShiftLimits.torusLaw_eq_product_iff_moments P ν).mp
    (ShiftLimits.rootProcessKernel_eq_infinitePi b w) H a]
  change (∏ i ∈ H, ∫ z : Circle, (z : ℂ) ^ a i ∂NoiseSpec.rootKernel b (w i)) = _
  simp_rw [rootMoment]
  split_ifs with h
  · exact Finset.prod_congr rfl fun i hi => ite_eq_left (h i hi)
  · push Not at h
    obtain ⟨i, hi, hd⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right hd)

private theorem liftedResidueMoment (b : Positive) (μ : MarkedLaw Circle) (q : Positive)
    (r : ZMod (q : ℕ)) (H : Finset ℤ) (a : ℤ → ℤ) :
    residuePhaseMoment (residuePhaseMarginal (liftMarkedPhase b μ)) q r H a =
      if ∀ i ∈ H, (b : ℤ) ∣ a i then
        residuePhaseMoment (residuePhaseMarginal μ) q r H (fun i => a i / (b : ℤ)) else 0 := by
  let F := residueTest q r H a
  let π : MarkedPhaseSample → ResidueWord := fun x => (x.1, x.2.2)
  let j : (ResidueSpec.ProfiniteInt × ℝ) × PhasePath → MarkedPhaseSample :=
    fun x => (x.1.1, x.1.2, x.2)
  let K := (markedRootProduct b).map j
  have hπ : Measurable π := by fun_prop
  have hj : Measurable j := measurableMarkReassoc
  have hF : AEStronglyMeasurable F (residuePhaseMarginal (liftMarkedPhase b μ) : Measure _) :=
    F.continuous.measurable.aestronglyMeasurable
  have hFi : Integrable (fun x => F (π x)) (K ∘ₘ (μ : Measure _)) := by
    change Integrable (fun x => F (π x)) (liftMarkedPhase b μ : Measure _)
    exact (integrable_map_measure hF hπ.aemeasurable).mp (integrableContinuous F)
  have hFi' : Integrable (fun x => F (π x)) ((K ∘ₖ Kernel.const Unit (μ : Measure _)) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply]
  rw [residuePhaseMoment_eq_integral]
  change (∫ x, F x ∂((K ∘ₘ (μ : Measure _)).map π)) = _
  rw [integral_map hπ.aemeasurable F.continuous.measurable.aestronglyMeasurable,
    Measure.comp_eq_comp_const_apply, Kernel.integral_comp hFi', Kernel.const_apply]
  have hinner (x : MarkedPhaseSample) :
      (∫ y, F (π y) ∂K x) =
        residueIndicator q r x.1 *
          (∫ w, FourierTestsSpec.cylinderMonomial H a w ∂NoiseSpec.rootProcessKernel b x.2.2) := by
    have hfun : Measurable (fun y => F (π y)) := F.continuous.measurable.comp hπ
    have hfun' : Measurable (fun y => F (π (j y))) := hfun.comp hj
    rw [Kernel.map_apply _ hj, integral_map hj.aemeasurable hfun.aestronglyMeasurable,
      markedRootProduct, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply,
      Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable hfun'.aestronglyMeasurable]
    change (∫ w : Path Circle, residueIndicator q r x.1 * FourierTestsSpec.cylinderMonomial H a w
      ∂NoiseSpec.rootProcessKernel b x.2.2) = _
    rw [integral_const_mul]
  simp_rw [hinner, rootWordMoment]
  split_ifs with ha
  · rw [residuePhaseMoment_eq_integral]
    exact (integral_map hπ.aemeasurable
      (residueTest q r H (fun i => a i / (b : ℤ))).continuous.measurable.aestronglyMeasurable).symm
  · simp

private theorem signedDecisions_dvd {f : Phase} {N : ℕ → Positive}
    (hd : IsSimultaneousPowerDecision f N) (hne : (decidedPowers f N).Nonempty) (a : ℤ) :
    a ∈ signedDecidedPowers f N ↔ (firstDecidedPower f N hne : ℤ) ∣ a := by
  classical
  obtain ⟨G, hG⟩ := signedDecidedPowers_subgroup f N hd
  let b := firstDecidedPower f N hne
  have hp (k : Positive) : (k : ℤ) ∈ G ↔ k ∈ decidedPowers f N := by
    rw [show (k : ℤ) ∈ G ↔ (k : ℤ) ∈ signedDecidedPowers f N from Set.ext_iff.mp hG _]
    change (((k : ℕ) : ℤ) = 0 ∨ ∃ l ∈ decidedPowers f N,
      ((k : ℕ) : ℤ) = (l : ℕ) ∨ ((k : ℕ) : ℤ) = -((l : ℕ) : ℤ)) ↔ _
    constructor
    · rintro (hz | ⟨l, hl, he | he⟩)
      · exact (k.ne_zero (by exact_mod_cast hz)).elim
      · rwa [show k = l from PNat.coe_injective (show (k : ℕ) = (l : ℕ) from Int.ofNat.inj he)]
      · have hk := k.pos
        have hlpos := l.pos
        omega
    · intro hk
      exact Or.inr ⟨k, hk, Or.inl rfl⟩
  have hb : (b : ℤ) ∈ G := (hp b).mpr (PNat.find_spec hne)
  rw [← show a ∈ G ↔ a ∈ signedDecidedPowers f N from Set.ext_iff.mp hG a]
  refine ⟨?_, fun ⟨m, hm⟩ => hm ▸ by simpa [zsmul_eq_mul, mul_comm] using G.zsmul_mem hb m⟩
  intro ha
  rw [Int.dvd_iff_emod_eq_zero]
  by_contra hrem
  have hbpos : 0 < (b : ℤ) := by exact_mod_cast b.pos
  have hc : 0 < a % (b : ℤ) := lt_of_le_of_ne (Int.emod_nonneg _ hbpos.ne') (Ne.symm hrem)
  let k : Positive := ⟨(a % (b : ℤ)).toNat, by omega⟩
  have hk : (k : ℤ) = a % (b : ℤ) := Int.toNat_of_nonneg hc.le
  have hkm : (k : ℤ) ∈ G := by
    rw [hk, Int.emod_def]
    exact G.sub_mem ha (by simpa [zsmul_eq_mul, mul_comm] using G.zsmul_mem hb (a / (b : ℤ)))
  have hlt : k < b := by
    have := Int.emod_lt_of_pos a hbpos
    change (k : ℕ) < (b : ℕ)
    omega
  exact PNat.find_min hne hlt ((hp k).mp hkm)


private theorem residuePhaseEmpirical_eq (f : Phase) (N : Positive) :
    residuePhaseEmpirical f N = (uniformPrefix N).map (fun n : ℕ =>
      ((n : ResidueSpec.ProfiniteInt), ShiftLimits.ProcessSpec.shiftedRow f.circleExtend n)) := by
  unfold residuePhaseEmpirical residuePhaseMarginal ShiftSpec.markedEmpiricalLaw
  exact probabilityMapComp _ (measurable_of_countable _) (by fun_prop)

private theorem residuePhaseEmpirical_power (f : Phase) (N b : Positive) :
    (residuePhaseEmpirical f N).map (fun x : ResidueWord => (x.1, fun h => x.2 h ^ (b : ℕ))) =
      residuePhaseEmpirical (f ^ (b : ℕ)) N := by
  rw [residuePhaseEmpirical_eq, residuePhaseEmpirical_eq,
    probabilityMapComp _ (measurable_of_countable _) (by fun_prop)]
  rfl

private theorem residueMoment_power (f : Phase) (N b q : Positive)
    (r : ZMod (q : ℕ)) (H : Finset ℤ) (a : ℤ → ℤ) (ha : ∀ i ∈ H, (b : ℤ) ∣ a i) :
    residuePhaseMoment (residuePhaseEmpirical f N) q r H a =
      residuePhaseMoment (residuePhaseEmpirical (f ^ (b : ℕ)) N) q r H
        (fun i => a i / (b : ℤ)) := by
  rw [← residuePhaseEmpirical_power f N b, residuePhaseMoment_eq_integral,
    residuePhaseMoment_eq_integral, ProbabilityMeasure.toMeasure_map,
    integral_map (by fun_prop) (residueTest q r H _).continuous.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change residueIndicator q r x.1 * _ = residueIndicator q r x.1 * _
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  exact signed_power_of_divides b (ha i hi) (x.2 i)


private theorem haarResidueLaw :
    (residuePhaseMarginal (phaseModelMarkedLaw .haar) : Measure ResidueWord) =
      ResidueSpec.residueHaar.prod
        (ShiftLimits.ProcessSpec.iid ShiftLimits.ProcessSpec.circleHaar : Measure (Path Circle)) := by
  change (ResidueSpec.residueHaar.prod
    ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
      (ShiftLimits.ProcessSpec.iid ShiftLimits.ProcessSpec.circleHaar : Measure (Path Circle)))).map
        (Prod.map id Prod.snd) = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, Measure.map_snd_prod,
    measure_univ, one_smul]

private theorem haarResidueMoment (q : Positive) (r : ZMod (q : ℕ))
    (H : Finset ℤ) (a : ℤ → ℤ) :
    residuePhaseMoment (residuePhaseMarginal (phaseModelMarkedLaw .haar)) q r H a =
      (∫ z, residueIndicator q r z ∂ResidueSpec.residueHaar) *
        ∏ i ∈ H, ShiftLimits.fourierMoment ShiftLimits.ProcessSpec.circleHaar (a i) := by
  rw [residuePhaseMoment_eq_integral, haarResidueLaw]
  change (∫ x : ResidueWord, residueIndicator q r x.1 * FourierTestsSpec.cylinderMonomial H a x.2
    ∂_) = _
  rw [integral_prod_mul]
  congr 1
  exact ShiftLimits.processMoment_iid _ _ _

private theorem residueMoment_tendsto {μj : ℕ → ResiduePhaseLaw} {μ : ResiduePhaseLaw}
    (h : Tendsto μj atTop (𝓝 μ)) (q : Positive) (r : ZMod (q : ℕ))
    (H : Finset ℤ) (a : ℤ → ℤ) :
    Tendsto (fun j => residuePhaseMoment (μj j) q r H a) atTop
      (𝓝 (residuePhaseMoment μ q r H a)) := by
  simp_rw [residuePhaseMoment_eq_integral]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
    (BoundedContinuousFunction.mkOfCompact (residueTest q r H a))

private theorem noDecidedPowersLimit (f : Phase) (N : ℕ → Positive)
    (hd : IsSimultaneousPowerDecision f N) (hn : decidedPowers f N = ∅) :
    Tendsto (fun j => residuePhaseEmpirical f (N j)) atTop
      (𝓝 (residuePhaseMarginal (phaseModelMarkedLaw .haar))) := by
  apply residuePhaseConvergence
  intro q r H a
  by_cases ha : ∀ i ∈ H, a i = 0
  · have htest (x : Path Circle) : FourierTestsSpec.cylinderMonomial H a x = 1 :=
      Finset.prod_eq_one (fun i hi => by rw [ha i hi, zpow_zero])
    have he (μ : ResiduePhaseLaw) :
        residuePhaseMoment μ q r H a =
          ∫ z, residueIndicator q r z ∂(μ.map Prod.fst : Measure _) := by
      rw [residuePhaseMoment_eq_integral, ProbabilityMeasure.toMeasure_map,
        integral_map measurable_fst.aemeasurable
          (residueIndicator q r).continuous.measurable.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x => by
        change residueIndicator q r x.1 * FourierTestsSpec.cylinderMonomial H a x.2 = _
        rw [htest, mul_one])
    have hp (T : Positive) :
        (residuePhaseEmpirical f T).map Prod.fst =
          (ResidueSamplingSpec.residuePositionEmpirical T).map Prod.fst := by
      rw [residuePhaseEmpirical_eq, ResidueSamplingSpec.residuePositionEmpirical,
        probabilityMapComp _ (measurable_of_countable _) measurable_fst,
        probabilityMapComp _ (measurable_of_countable _) measurable_fst]
      rfl
    have hhaar :
        (residuePhaseMarginal (phaseModelMarkedLaw .haar)).map Prod.fst =
          ResidueSamplingSpec.residuePositionLaw.map Prod.fst := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, haarResidueLaw]
      change _ = Measure.map Prod.fst
        (ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure)
      letI : IsProbabilityMeasure ResidueSamplingSpec.positionMeasure := ⟨by
        simp [ResidueSamplingSpec.positionMeasure]⟩
      simp
    simp_rw [he, hp, hhaar]
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      ((ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp
        (ResidueSampling.residuePosition N hd.1))
      (BoundedContinuousFunction.mkOfCompact (residueIndicator q r))
  · push Not at ha
    obtain ⟨i, hi, hai⟩ := ha
    rw [haarResidueMoment,
      Finset.prod_eq_zero (f := fun j => ShiftLimits.fourierMoment _ (a j)) hi
        (fourierMoment_haar_of_ne_zero hai), mul_zero]
    apply offSubgroup f N hd q r H a
    refine ⟨i, hi, ?_⟩
    change ¬(a i = 0 ∨ ∃ b ∈ decidedPowers f N, a i = (b : ℕ) ∨ a i = -((b : ℕ) : ℤ))
    simp [hn, hai]

theorem decidedPhaseLimit : decidedPhaseLimitStatement := by
  classical
  intro f N hd
  constructor
  · by_cases hn : (decidedPowers f N).Nonempty
    · obtain ⟨a, ha⟩ := PNat.find_spec hn
      obtain ⟨hρ, _⟩ := poweredDecisionLimit _ _ a ha
      obtain ⟨ρ, hρ⟩ := hρ
      exact ⟨_, Or.inr ⟨hn, a, ⟨ρ, hρ⟩, ha, rfl⟩⟩
    · exact ⟨_, Or.inl ⟨Set.not_nonempty_iff_eq_empty.mp hn, rfl⟩⟩
  · rintro μ (⟨hn, rfl⟩ | ⟨hne, a, ρ, ha, rfl⟩)
    · exact noDecidedPowersLimit f N hd hn
    · let b := firstDecidedPower f N hne
      have hpowered := ((poweredDecisionLimit _ _ a ha).2 ρ).2
      have hm : Tendsto (fun j => residuePhaseEmpirical (f ^ (b : ℕ)) (N j)) atTop
          (𝓝 (residuePhaseMarginal (predictedPoweredMarkedLaw a ρ))) :=
        (ProbabilityMeasure.continuous_map (continuous_fst.prodMk
          (continuous_snd.comp continuous_snd))).continuousAt.tendsto.comp hpowered
      apply residuePhaseConvergence
      intro q r H e
      rw [liftedResidueMoment]
      split_ifs with he
      · simp_rw [residueMoment_power f _ b q r H e he]
        exact residueMoment_tendsto hm q r H _
      · push Not at he
        obtain ⟨i, hi, hnd⟩ := he
        exact offSubgroup f N hd q r H e
          ⟨i, hi, fun hh => hnd ((signedDecisions_dvd hd hne _).mp hh)⟩

private theorem residuePhaseObserved (f : Phase) (N : Positive) :
    (residuePhaseEmpirical f N).map Prod.snd = empiricalLaw f.circleExtend N := by
  unfold residuePhaseEmpirical residuePhaseMarginal
  rw [probabilityMapComp _ (by fun_prop) measurable_snd]
  exact markedMarginal f.circleExtend N

theorem prescribedPhaseLimits : prescribedPhaseLimitsStatement := by
  intro f N hN
  constructor
  · intro μ
    constructor
    · rintro ⟨s, hs, hsμ⟩
      obtain ⟨t, ht, hd⟩ := extractSimultaneousPowerDecisions f (N ∘ s) (hN.comp hs.tendsto_atTop)
      obtain ⟨⟨μ', hμ'⟩, hconv⟩ := decidedPhaseLimit f (N ∘ (s ∘ t)) hd
      have he : μ = μ' := tendsto_nhds_unique (hsμ.comp ht.tendsto_atTop) (hconv _ hμ')
      exact ⟨s ∘ t, hs.comp ht, hd, he.symm ▸ hμ'⟩
    · rintro ⟨s, hs, hd, hμ⟩
      exact ⟨s, hs, (decidedPhaseLimit f (N ∘ s) hd).2 μ hμ⟩
  · intro ν
    constructor
    · rintro ⟨s, hs, hsν⟩
      obtain ⟨t, ht, hd⟩ := extractSimultaneousPowerDecisions f (N ∘ s) (hN.comp hs.tendsto_atTop)
      obtain ⟨⟨μ, hμ⟩, hconv⟩ := decidedPhaseLimit f (N ∘ (s ∘ t)) hd
      have hlim := (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp
        (hconv μ hμ)
      change Tendsto (fun j => (residuePhaseEmpirical f (N (s (t j)))).map Prod.snd)
        atTop (𝓝 (μ.map Prod.snd)) at hlim
      simp only [residuePhaseObserved] at hlim
      have hsν' : Tendsto (fun j => empiricalLaw f.circleExtend (N (s (t j)))) atTop (𝓝 ν) := by
        have htend := hsν.2.comp ht.tendsto_atTop
        change Tendsto (fun j => empiricalLaw (extend (fun n : Positive => f (n : ℕ)))
          (N (s (t j)))) atTop (𝓝 ν) at htend
        simpa only [phaseExtension f] using htend
      exact ⟨s ∘ t, μ, hs.comp ht, hd, hμ, tendsto_nhds_unique hsν' hlim⟩
    · rintro ⟨s, μ, hs, hd, hμ, rfl⟩
      refine ⟨s, hs, hN.comp hs.tendsto_atTop, ?_⟩
      have hlim := (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp
        ((decidedPhaseLimit f (N ∘ s) hd).2 μ hμ)
      change Tendsto (fun j => (residuePhaseEmpirical f (N (s j))).map Prod.snd)
        atTop (𝓝 (μ.map Prod.snd)) at hlim
      change Tendsto (fun j => empiricalLaw (extend (fun n : Positive => f (n : ℕ)))
        (N (s j))) atTop (𝓝 (μ.map Prod.snd))
      simpa only [residuePhaseObserved, phaseExtension f] using hlim

end
end ComplexShiftLimits
