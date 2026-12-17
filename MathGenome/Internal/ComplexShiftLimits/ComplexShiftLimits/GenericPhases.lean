import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GenericPhases
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MovingRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.HaarPrescribed
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FixedPhase
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Baire.LocallyCompactRegular
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace ComplexShiftLimits.GenericPhases

open GenericPhasesSpec ShiftSpec PhaseModelSpec
open ShiftLimits.ProcessSpec (shiftedRow)
open private integral_uniformPrefix_eq_sum from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits

noncomputable section

private theorem assignedPhase_apply_prime (v : PrimeAssignment) (p : Nat.Primes) :
    assignedPhase v p.val = v p := by
  rw [assignedPhase, ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ p.property]
  rw [dite_eq_left p.property]
  rfl

private theorem assignedPhase_restrict (f : Phase) :
    assignedPhase (fun p => f p.val) = f := by
  apply ShiftLimits.Phase.ext_on_primes
  intro p hp
  exact assignedPhase_apply_prime _ ⟨p, hp⟩

private def sample (N : Positive) (a : PhasePath) (n : ℕ) : MarkedPhaseSample :=
  ((n : OrdinaryV89.ProfiniteInt), (n : ℝ) / ((N : ℕ) : ℝ), shiftedRow a n)

private theorem continuous_sample (N : Positive) (n : ℕ) :
    Continuous fun v : PrimeAssignment => sample N (assignedPhase v).circleExtend n := by
  refine continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun h => ?_))
  change Continuous (fun v : PrimeAssignment =>
    ((n : ℤ) + h).toNat.factorization.prod (fun p k =>
      (if hp : p.Prime then v ⟨p, hp⟩ else 1) ^ k))
  unfold Finsupp.prod
  apply continuous_finsetProd
  intro p _
  by_cases hp : p.Prime
  · simp only [dite_eq_left hp]
    exact (continuous_apply (⟨p, hp⟩ : Nat.Primes)).pow _
  · simp only [dite_eq_right hp]
    exact continuous_const

theorem empiricalContinuity : empiricalContinuityStatement := by
  intro N
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro g
  have hint (v : PrimeAssignment) :
      (∫ x, g x ∂(markedEmpiricalLaw (assignedPhase v).circleExtend N : Measure _)) =
      (∑ n ∈ Finset.range (N : ℕ), g (sample N (assignedPhase v).circleExtend (n + 1))) /
        (N : ℕ) := by
    change (∫ x, g x ∂(Measure.map (sample N (assignedPhase v).circleExtend)
      (uniformPrefix N : Measure ℕ))) = _
    rw [integral_map (measurable_of_countable _).aemeasurable
      g.continuous.aestronglyMeasurable, integral_uniformPrefix_eq_sum]
  simp only [hint]
  exact (continuous_finsetSum _ fun n _ =>
    g.continuous.comp (continuous_sample N (n + 1))).div_const _

/-- All empirical laws lie in the compact image of the laws with unit-interval
positions. The marked alphabet in the public statement uses real positions. -/
private abbrev CompactSample := OrdinaryV89.ProfiniteInt × Set.Icc (0 : ℝ) 1 × PhasePath

private def includeSample (x : CompactSample) : MarkedPhaseSample := (x.1, x.2.1.val, x.2.2)

private theorem continuous_includeSample : Continuous includeSample :=
  continuous_fst.prodMk ((continuous_subtype_val.comp
    (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))

private def compactLaws : Set (MarkedLaw Circle) :=
  Set.range (fun μ : ProbabilityMeasure CompactSample => μ.map includeSample)

private theorem compact_compactLaws : IsCompact compactLaws :=
  isCompact_range (ProbabilityMeasure.continuous_map continuous_includeSample)

private theorem empirical_mem_compactLaws (a : PhasePath) (N : Positive) :
    markedEmpiricalLaw a N ∈ compactLaws := by
  let x (n : ℕ) : CompactSample :=
    if hn : n ∈ Set.Icc 1 (N : ℕ) then
      ((n : OrdinaryV89.ProfiniteInt),
        ⟨(n : ℝ) / ((N : ℕ) : ℝ), div_nonneg (by positivity) (by positivity),
          (div_le_one (by positivity)).2 (by exact_mod_cast hn.2)⟩, shiftedRow a n)
    else (0, ⟨0, by simp⟩, fun _ => 1)
  refine ⟨(uniformPrefix N).map x, ?_⟩
  apply Subtype.ext
  change Measure.map includeSample (Measure.map x (uniformPrefix N : Measure ℕ)) =
    Measure.map (sample N a) (uniformPrefix N : Measure ℕ)
  rw [Measure.map_map continuous_includeSample.measurable (measurable_of_countable x)]
  apply Measure.map_congr
  have hn : ∀ᵐ n ∂(uniformPrefix N : Measure ℕ), n ∈ Set.Icc 1 (N : ℕ) :=
    ProbabilityTheory.ae_cond_mem measurableSet_Icc
  filter_upwards [hn] with n hn
  simp only [Function.comp_apply, x, dite_eq_left hn, includeSample, sample]

private theorem cutoff_tendsto {N : ℕ → Positive} (hN : StrictMono N) :
    Tendsto (fun j => (N j : ℕ)) atTop atTop :=
  (show StrictMono (fun j => (N j : ℕ)) from fun _ _ hij => hN hij).tendsto_atTop

private theorem increasing_cutoffs (S : Set Positive)
    (hS : ∀ B : Positive, ∃ N ∈ S, B < N) :
    ∃ N : ℕ → Positive, StrictMono N ∧ ∀ j, N j ∈ S := by
  choose next hmem hlt using hS
  let N : ℕ → Positive := Nat.rec (next 1) (fun _ b => next b)
  exact ⟨N, strictMono_nat_of_lt_succ fun j => hlt (N j),
    fun j => by cases j with
      | zero => exact hmem 1
      | succ j => exact hmem (N j)⟩

private theorem realize_with_prescriptions (S : Set Positive)
    (hS : ∀ B : Positive, ∃ N ∈ S, B < N) (P : Finset Nat.Primes) (v : P → Circle)
    (a : PhaseModelData) (ha : IsMovingOrHaar a) :
    ∃ (u : PrimeAssignment) (N : ℕ → Positive), (∀ p : P, u p.val = v p) ∧
      StrictMono N ∧ (∀ j, N j ∈ S) ∧
      IsMarkedShiftLimitAlong (fun _ => (assignedPhase u).circleExtend) N
        (phaseModelMarkedLaw a) := by
  have hreal : ∃ (f : Phase) (N : ℕ → Positive), (∀ p : P, f p.val.val = v p) ∧
      StrictMono N ∧ (∀ j, N j ∈ S) ∧
      IsMarkedShiftLimitAlong (fun _ => f.circleExtend) N (phaseModelMarkedLaw a) := by
    cases a with
    | haar =>
      obtain ⟨f, hf, hlim⟩ := HaarPrescribed.prescribedPrimeHaar P v
      obtain ⟨N, hN, hNS⟩ := increasing_cutoffs S hS
      refine ⟨f, N, hf, hN, hNS, cutoff_tendsto hN, hlim.comp ?_⟩
      exact tendsto_atTop.2 fun b => (cutoff_tendsto hN).eventually_ge_atTop (b : ℕ)
    | fixed => exact False.elim ha
    | moving r χ w d β ρ => exact MovingRealization.realization r χ w d β ρ ha S hS P v
  obtain ⟨f, N, hf, hN, hNS, hlim⟩ := hreal
  exact ⟨fun p => f p.val, N, hf, hN, hNS, by simpa only [assignedPhase_restrict] using hlim⟩


private def empirical (v : PrimeAssignment) (N : Positive) : compactLaws :=
  ⟨markedEmpiricalLaw (assignedPhase v).circleExtend N, empirical_mem_compactLaws _ _⟩

private theorem continuous_empirical (N : Positive) : Continuous fun v => empirical v N :=
  (empiricalContinuity N).subtype_mk _

private theorem model_mem_compactLaws (S : Set Positive)
    (hS : ∀ B : Positive, ∃ N ∈ S, B < N)
    (a : PhaseModelData) (ha : IsMovingOrHaar a) : phaseModelMarkedLaw a ∈ compactLaws := by
  obtain ⟨v, N, _, _, _, h⟩ := realize_with_prescriptions S hS ∅ (fun _ => 1) a ha
  exact compact_compactLaws.isClosed.mem_of_tendsto h.2
    (Eventually.of_forall fun j => (empirical v (N j)).property)

private def hit (S : Set Positive) (U : Set compactLaws) (D : Positive) :
    Set PrimeAssignment :=
  ⋃ N : {N : Positive // N ∈ S ∧ D < N}, (fun v => empirical v N.val) ⁻¹' U

private theorem hit_open (S : Set Positive) {U : Set compactLaws} (hU : IsOpen U)
    (D : Positive) : IsOpen (hit S U D) :=
  isOpen_iUnion fun N => hU.preimage (continuous_empirical N.val)

private theorem hit_dense (S : Set Positive)
    (hS : ∀ B : Positive, ∃ N ∈ S, B < N) {U : Set compactLaws} (hU : IsOpen U)
    (a : PhaseModelData) (ha : IsMovingOrHaar a)
    (hm : (⟨phaseModelMarkedLaw a, model_mem_compactLaws S hS a ha⟩ : compactLaws) ∈ U)
    (D : Positive) : Dense (hit S U D) := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨v, hv⟩
  obtain ⟨P, boxes, hvboxes, hboxes⟩ := isOpen_pi_iff.mp hO v hv
  obtain ⟨u, N, hu, hN, hNS, hlim⟩ :=
    realize_with_prescriptions S hS P (fun p => v p.val) a ha
  have hlim' : Tendsto (fun j => empirical u (N j)) atTop
      (𝓝 (⟨phaseModelMarkedLaw a, model_mem_compactLaws S hS a ha⟩ : compactLaws)) :=
    tendsto_subtype_rng.2 hlim.2
  have hD : ∀ᶠ j in atTop, D < N j :=
    hlim.1.eventually_gt_atTop (D : ℕ)
  obtain ⟨j, hj, hjD⟩ := ((hlim'.eventually_mem (hU.mem_nhds hm)).and hD).exists
  refine ⟨u, hboxes (fun p hp => ?_), mem_iUnion.2 ⟨⟨N j, hNS j, hjD⟩, hj⟩⟩
  rw [hu ⟨p, hp⟩]
  exact (hvboxes p hp).2

private theorem marked_to_observed {v : PrimeAssignment} {N : ℕ → Positive}
    {a : PhaseModelData}
    (h : IsMarkedShiftLimitAlong (fun _ => (assignedPhase v).circleExtend) N
      (phaseModelMarkedLaw a)) :
    phaseModelLaw a ∈ shiftLimitSet (assignedPhase v).circleExtend := by
  refine ⟨N, h.1, ?_⟩
  have hc := ProbabilityMeasure.continuous_map
    (continuous_snd.comp continuous_snd :
      Continuous (fun x : MarkedPhaseSample => x.2.2))
  have hm (j : ℕ) :
      (markedEmpiricalLaw (assignedPhase v).circleExtend (N j)).map
        (fun x => x.2.2) = empiricalLaw (assignedPhase v).circleExtend (N j) :=
    ComplexShiftLimits.markedMarginal _ _
  change Tendsto (fun j => empiricalLaw (assignedPhase v).circleExtend (N j)) atTop
    (𝓝 ((phaseModelMarkedLaw a).map (fun x => x.2.2)))
  simpa only [Function.comp_def, hm] using
    (hc.tendsto (phaseModelMarkedLaw a)).comp h.2

private theorem exactPowers_eq_zero_of_haar (f : Phase)
    (hh : phaseModelLaw .haar ∈ shiftLimitSet f.circleExtend) :
    ApproximationSpec.exactPowers f = {0} := by
  obtain ⟨H, hH⟩ := ExactPowers.subgroup f
  obtain ⟨z, hz⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top H).mp H.isAddCyclic
  have heq : ApproximationSpec.exactPowers f =
      (AddSubgroup.zmultiples (z.natAbs : ℤ) : Set ℤ) := by
    rw [Int.zmultiples_natAbs, hz, hH]
  by_cases hzero : z.natAbs = 0
  · simpa [hzero] using heq
  let e : Positive := ⟨z.natAbs, Nat.pos_of_ne_zero hzero⟩
  have hmem : ((e : ℕ) : ℤ) ∈ ApproximationSpec.exactPowers f := by
    rw [heq]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨χ, w, t, hpret⟩ := hmem
  have hpret' : ApproximationSpec.IsExactPretence (f ^ (e : ℕ)) χ w t := by
    simpa only [zpow_natCast] using hpret
  have hidx := ((FixedPhase.positiveGenerator.1 f e χ w t heq hpret').2 _ hh)
  have hhaar := phaseModelPowerIndex PhaseModelData.haar trivial
  rw [hhaar] at hidx
  exact (e.ne_zero hidx.symm).elim

theorem genericRealization : genericRealizationStatement := by
  classical
  intro S hS
  let : CompactSpace compactLaws := isCompact_iff_compactSpace.mp compact_compactLaws
  let : SecondCountableTopology compactLaws := inferInstance
  let L (a : PhaseModelData) (ha : IsMovingOrHaar a) : compactLaws :=
    ⟨phaseModelMarkedLaw a, model_mem_compactLaws S hS a ha⟩
  let I : Set (Set compactLaws) :=
    {U ∈ countableBasis compactLaws | ∃ (a : PhaseModelData) (ha : IsMovingOrHaar a), L a ha ∈ U}
  have hI : I.Countable := (countable_countableBasis _).mono (fun _ hu => hu.1)
  let : Countable I := hI.to_subtype
  have hres : (⋂ k : I × Positive, hit S k.1.val k.2) ∈ residual PrimeAssignment := by
    apply countable_iInter_mem.2
    intro k
    have hopen : IsOpen (k.1.val : Set compactLaws) := isOpen_of_mem_countableBasis k.1.property.1
    obtain ⟨a, ha, hm⟩ := k.1.property.2
    exact residual_of_dense_open (hit_open S hopen k.2) (hit_dense S hS hopen a ha hm k.2)
  have hsub : (⋂ k : I × Positive, hit S k.1.val k.2) ⊆ universalAssignments S := by
    intro v hv
    have hall (a : PhaseModelData) (ha : IsMovingOrHaar a) :
        ∃ N : ℕ → Positive, StrictMono N ∧ (∀ j, N j ∈ S) ∧
          IsMarkedShiftLimitAlong (fun _ => (assignedPhase v).circleExtend) N
            (phaseModelMarkedLaw a) := by
      obtain ⟨W, hanti, hW⟩ := (𝓝 (L a ha)).exists_antitone_seq
      have hnext (j : ℕ) (D : Positive) :
          ∃ N ∈ S, D < N ∧ empirical v N ∈ W j := by
        obtain ⟨U, hU, hsub⟩ := ((isBasis_countableBasis compactLaws).nhds_hasBasis
          (a := L a ha)).mem_iff.1 (hW.2 ⟨j, Subset.rfl⟩)
        obtain ⟨N, hN⟩ := mem_iUnion.1
          (mem_iInter.1 hv (⟨U, hU.1, a, ha, hU.2⟩, D))
        exact ⟨N.val, N.property.1, N.property.2, hsub hN⟩
      choose next hNS hlt hw using hnext
      let N : ℕ → Positive := Nat.rec (next 0 1) (fun j b => next (j + 1) b)
      have hN : StrictMono N := strictMono_nat_of_lt_succ fun j => hlt (j + 1) (N j)
      have hmem (j : ℕ) : N j ∈ S ∧ empirical v (N j) ∈ W j := by
        cases j with
        | zero => exact ⟨hNS 0 1, hw 0 1⟩
        | succ j => exact ⟨hNS (j + 1) (N j), hw (j + 1) (N j)⟩
      have ht : Tendsto (fun j => empirical v (N j)) atTop (𝓝 (L a ha)) := by
        apply tendsto_def.2
        intro V hV
        obtain ⟨j, hj⟩ := hW.1 hV
        filter_upwards [eventually_ge_atTop j] with k hk
        exact hj (hanti hk (hmem k).2)
      exact ⟨N, hN, fun j => (hmem j).1, cutoff_tendsto hN, tendsto_subtype_rng.1 ht⟩
    refine ⟨hall, Subset.antisymm ?_ ?_⟩
    · obtain ⟨N, _, _, hhaar⟩ := hall .haar trivial
      have hz := exactPowers_eq_zero_of_haar _ (marked_to_observed hhaar)
      intro X hX
      rcases ((FixedPhase.zeroGenerator _ hz).1 X hX).2.2 with h | ⟨r, χ, w, d, β, ρ, ha, h⟩
      · exact ⟨.haar, trivial, h.symm⟩
      · exact ⟨.moving r χ w d β ρ, ha, h.symm⟩
    · rintro X ⟨a, ha, rfl⟩
      obtain ⟨N, _, _, h⟩ := hall a ha
      exact marked_to_observed h
  exact ⟨dense_of_mem_residual (mem_of_superset hres hsub), mem_of_superset hres hsub⟩

end
end ComplexShiftLimits.GenericPhases
