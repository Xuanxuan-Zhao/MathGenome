import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Universal
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GenericPhases
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
import Mathlib.Probability.Independence.InfinitePi
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace ComplexShiftLimits.Universal

open ShiftSpec GenericPhasesSpec PhaseModelSpec RadialSpec ComplexModelSpec UniversalSpec
open RadialLimitSpec (HasRadialData normalizedObservation radialObservation)
open ResidueSpec (ProfiniteInt residueHaar)
open ShiftLimits.ProcessSpec (shiftedRow circleHaar)

noncomputable section

set_option backward.isDefEq.respectTransparency false

open private cutoff_tendsto assignedPhase_apply_prime
  exactPowers_eq_zero_of_haar marked_to_observed from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GenericPhases
open private map_map_proba map_id_proba marked_boundary radius_mass haarResidues from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
open private tendsto_map_parameter continuous_normalizedModulus continuous_modulusPath
  map_normalized_cancel tight_of_tendsto scaleRadius modulusPath continuous_scaleRadius from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift
open private observation_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit

abbrev radialAssignment := UniversalSpec.radialAssignment

theorem circleGenericRealization : circleGenericRealizationStatement :=
  GenericPhases.genericRealization

private abbrev magnitude (B : Set Nat.Primes) (a : RadialLogWeights B) (n : Positive) : ℝ :=
  (n : ℕ).factorization.prod (fun p k => primeModulus B a p ^ k)

private theorem magnitude_mul (B : Set Nat.Primes) (a : RadialLogWeights B) :
    IsCompletelyMultiplicative (magnitude B a) := by
  intro m n
  change ((m : ℕ) * (n : ℕ)).factorization.prod _ = _
  rw [Nat.factorization_mul m.ne_zero n.ne_zero, Finsupp.prod_add_index']
  · intro p
    exact pow_zero _
  · intro p i j
    exact pow_add _ _ _

private theorem magnitude_data (B : Set Nat.Primes) (a : RadialLogWeights B) :
    HasRadialData (magnitude B a) B a := by
  classical
  intro p
  simp [magnitude, Finsupp.prod_single_index, primeModulus, p.property]

private theorem magnitude_nonneg (B : Set Nat.Primes) (a : RadialLogWeights B) (n : Positive) :
    0 ≤ magnitude B a n := by
  classical
  apply Finset.prod_nonneg
  intro p _
  apply pow_nonneg
  unfold primeModulus
  split
  · split
    · exact le_rfl
    · exact (Real.exp_pos _).le
  · exact zero_le_one

private theorem assignment_norm (B : Set Nat.Primes) (a : RadialLogWeights B)
    (v : PrimeAssignment) (n : Positive) :
    ‖radialAssignment B a v n‖ = magnitude B a n := by
  simp [UniversalSpec.radialAssignment, Complex.norm_real,
    Real.norm_of_nonneg (magnitude_nonneg B a n)]

private theorem assignment_mul (B : Set Nat.Primes) (a : RadialLogWeights B)
    (v : PrimeAssignment) : IsCompletelyMultiplicative (radialAssignment B a v) := by
  intro m n
  unfold radialAssignment UniversalSpec.radialAssignment
  change ((magnitude B a (m * n) : ℝ) : ℂ) * (assignedPhase v ((m : ℕ) * (n : ℕ)) : ℂ) =
    ((magnitude B a m : ℝ) : ℂ) * (assignedPhase v (m : ℕ) : ℂ) *
      (((magnitude B a n : ℝ) : ℂ) * (assignedPhase v (n : ℕ) : ℂ))
  rw [magnitude_mul B a m n, (assignedPhase v).map_mul m.pos n.pos,
    Complex.ofReal_mul, Circle.coe_mul]
  ac_rfl

theorem radialAssignmentData : radialAssignmentDataStatement := by
  classical
  intro B a v
  refine ⟨assignment_mul B a v, ?_⟩
  intro p
  rw [assignment_norm]
  exact magnitude_data B a p

private theorem cutoff_filter {N : ℕ → Positive} (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto N atTop atTop :=
  tendsto_atTop.2 fun b => hN.eventually_ge_atTop (b : ℕ)

private theorem cluster_of_sequence {E : Type*} [TopologicalSpace E] {S : Set Positive}
    {x : Positive → E} {y : E} {N : ℕ → Positive}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (hS : ∀ j, N j ∈ S)
    (hy : Tendsto (x ∘ N) atTop (𝓝 y)) :
    y ∈ restrictedCluster S x := by
  have h : Tendsto N atTop (atTop ⊓ 𝓟 S) :=
    tendsto_inf.2 ⟨cutoff_filter hN, tendsto_principal.2 (.of_forall hS)⟩
  exact MapClusterPt.of_comp h hy.mapClusterPt

private theorem sequence_of_cluster {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {S : Set Positive} {x : Positive → E} {y : E} (hy : y ∈ restrictedCluster S x) :
    ∃ N : ℕ → Positive, StrictMono N ∧ (∀ j, N j ∈ S) ∧
      Tendsto (x ∘ N) atTop (𝓝 y) := by
  obtain ⟨N, hy, hN⟩ := MapClusterPt.exists_seq_tendsto hy
  obtain ⟨D, hD⟩ := eventually_atTop.1 (tendsto_principal.1 (tendsto_inf.1 hN).2)
  have hnat : Tendsto (fun j => (N j : ℕ)) atTop atTop :=
    tendsto_atTop.2 fun b =>
      ((tendsto_inf.1 hN).1.eventually_ge_atTop (Nat.succPNat b)).mono
        (fun _ hj => (Nat.le_succ b).trans hj)
  obtain ⟨σ, hσ, hstrict⟩ := strictMono_subseq_of_tendsto_atTop hnat
  have hshift : StrictMono (fun j : ℕ => j + D) := fun _ _ h => Nat.add_lt_add_right h _
  let τ := σ ∘ (fun j => j + D)
  refine ⟨N ∘ τ, hstrict.comp hshift, fun j => hD _ ?_,
    hy.comp (hσ.comp hshift).tendsto_atTop⟩
  exact (Nat.le_add_left D j).trans (hσ.id_le _)

private theorem closed_cluster {E : Type*} [TopologicalSpace E]
    (S : Set Positive) (x : Positive → E) : IsClosed (restrictedCluster S x) :=
  isClosed_setOfPred_clusterPt


private theorem mark_projection {E : Type} [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] [PolishSpace E] {row : Path E} {N : ℕ → Positive} {μ : MarkedLaw E}
    (h : IsMarkedShiftLimitAlong (fun _ => row) N μ) :
    IsShiftLimitAlong (fun _ => row) N (μ.map (fun x => x.2.2)) := by
  refine ⟨h.1, ?_⟩
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2
    (continuous_snd.snd : Continuous (fun x : ProfiniteInt × ℝ × Path E => x.2.2))
  exact ht.congr' (.of_forall fun j => ComplexShiftLimits.markedMarginal _ _)

private theorem adjoin_assignment (B : Set Nat.Primes) (a : RadialLogWeights B)
    (v : PrimeAssignment) (N : ℕ → Positive) (μ : MarkedLaw Circle)
    (ha : AdmissibleRadial B a)
    (hφ : IsMarkedShiftLimitAlong (fun _ => (assignedPhase v).circleExtend) N μ)
    (ℓ : ℝ) (hc : Tendsto (fun j => radialCentre B a (N j)) atTop (𝓝 ℓ)) :
    IsMarkedShiftLimitAlong (fun _ => extend (radialAssignment B a v)) N
      (radialPhaseMarkedLaw B a ℓ μ) := by
  let g := (assignedPhase v).circleExtend
  let A := ℝ × Path Circle
  let R := (A × ProfiniteInt) × Path (ℝ × ℝ)
  let swap : MarkedPhaseSample → A × ProfiniteInt := fun x => (x.2, x.1)
  let x (j n : ℕ) : A := ((n : ℝ) / ((N j : ℕ) : ℝ), shiftedRow g n)
  have hs : Continuous swap := continuous_snd.prodMk continuous_fst
  have hx : Tendsto (fun j => (uniformPrefix (N j)).map (fun n => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 (μ.map swap)) := by
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hφ.2 hs
    change Tendsto (fun j => ((uniformPrefix (N j)).map (fun n : ℕ =>
      ((n : ProfiniteInt), x j n))).map swap) atTop _ at ht
    simp_rw [map_map_proba _ (measurable_of_countable _) hs.measurable] at ht
    exact ht
  have hj := RadialLimit.adjoinRadial N x (μ.map swap) (magnitude B a) B a
    (magnitude_mul B a) (magnitude_data B a) ha hφ.1 hx
  let F : ℝ × R → ProfiniteInt × ℝ × Path ℂ := fun p =>
    (p.2.1.2, p.2.1.1.1, fun h =>
      ((Real.exp p.1 * (p.2.2 h).2 : ℝ) : ℂ) * (p.2.1.1.2 h : ℂ))
  have hF : Continuous F :=
    continuous_snd.fst.snd.prodMk (continuous_snd.fst.fst.fst.prodMk
      (continuous_pi fun h => (Complex.continuous_ofReal.comp
        ((Real.continuous_exp.comp continuous_fst).mul
          ((continuous_apply h).comp continuous_snd.snd).snd)).mul
        (continuous_subtype_val.comp ((continuous_apply h).comp continuous_snd.fst.fst.snd))))
  have hmap := tendsto_map_parameter hj hc hF
  let row (j : ℕ) (i : ℤ) : ℂ :=
    ((Real.exp (radialCentre B a (N j)) *
      (normalizedObservation (magnitude B a) B a (N j) i).2 : ℝ) : ℂ) * (g i : ℂ)
  have hrow : IsMarkedShiftLimitAlong row N (radialPhaseMarkedLaw B a ℓ μ) := by
    refine ⟨hφ.1, ?_⟩
    have hFm (r : ℝ) : Measurable (fun x : R => F (r, x)) :=
      (hF.comp (continuous_const.prodMk continuous_id)).measurable
    have hobs : Measurable (fun y : A × ProfiniteInt => (y, radialObservation B a y.2)) :=
      measurable_id.prodMk ((observation_measurable B a).comp measurable_snd)
    rw [map_map_proba _ hobs (hFm ℓ), map_map_proba _ hs.measurable ((hFm ℓ).comp hobs)] at hmap
    refine hmap.congr' (.of_forall fun j => ?_)
    exact map_map_proba _ (measurable_of_countable _) (hFm _)
  refine marked_boundary N row _ _ hrow (fun j i hi => ?_)
  have hg : g i = assignedPhase v i.toNat := rfl
  dsimp only [row]
  rw [hg]
  simp only [normalizedObservation, ShiftSpec.extend, dite_eq_left hi]
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rfl

private abbrev radiusLaw (B : Set Nat.Primes) (a : RadialLogWeights B) : ProcessLaw ℝ :=
  haarResidues.map (radialRadiusPath B a)

private theorem normalized_radius_limit (B : Set Nat.Primes) (a : RadialLogWeights B)
    (v : PrimeAssignment) (N : ℕ → Positive) (ha : AdmissibleRadial B a)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => (empiricalLaw (extend (radialAssignment B a v)) (N j)).map
      (DriftSpec.normalizedModulus (radialCentre B a (N j)))) atTop (𝓝 (radiusLaw B a)) := by
  let ψ : ProfiniteInt × Path (ℝ × ℝ) → Path ℝ := fun x h => (x.2 h).2
  have hψ : Continuous ψ := continuous_pi fun h => ((continuous_apply h).comp continuous_snd).snd
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    ((RadialLimit.radialLimit (magnitude B a) B a
      (magnitude_mul B a) (magnitude_data B a) ha).comp (cutoff_filter hN)) hψ
  let u (j : ℕ) (k : ℤ) := (normalizedObservation (magnitude B a) B a (N j) k).2
  have hu : IsShiftLimitAlong u N (radiusLaw B a) := by
    refine ⟨hN, ?_⟩
    change Tendsto (fun j => ((uniformPrefix (N j)).map (fun n : ℕ =>
      ((n : ProfiniteInt), fun h : ℤ =>
        normalizedObservation (magnitude B a) B a (N j) ((n : ℤ) + h)))).map ψ)
      atTop (𝓝 ((haarResidues.map fun z => (z, radialObservation B a z)).map ψ)) at ht
    rw [map_map_proba _ (show Measurable (fun z => (z, radialObservation B a z)) from
      measurable_id.prodMk (observation_measurable B a)) hψ.measurable] at ht
    simp_rw [map_map_proba _ (measurable_of_countable _) hψ.measurable] at ht
    exact ht
  let row (j : ℕ) := DriftSpec.normalizedModulus (radialCentre B a (N j))
    (extend (radialAssignment B a v))
  have hv := (ShiftLaws.nonpositiveConvention u row N _ (fun j k hk => by
    simp [u, row, normalizedObservation, ShiftSpec.extend, DriftSpec.normalizedModulus, hk,
      assignment_norm])).mp hu
  refine hv.2.congr' (.of_forall fun j => ?_)
  exact (map_map_proba _ (measurable_of_countable _)
    ((continuous_normalizedModulus.comp (continuous_const.prodMk continuous_id)).measurable)).symm

private theorem live_radius_mass (B : Set Nat.Primes) (a : RadialLogWeights B)
    (ha : AdmissibleRadial B a) (c : ℝ) :
    ((radiusLaw B a).map (scaleRadius c) : Measure (Path ℝ)) {x | 0 < x 0} ≠ 0 := by
  change ((haarResidues.map
    (radialRadiusPath B a)).map (scaleRadius c) : Measure (Path ℝ)) _ ≠ 0
  rw [map_map_proba _ (measurableRadialRadiusPath B a)
    (continuous_scaleRadius c).measurable]
  change ((haarResidues.map
      (fun z h => Real.exp c * radialRadiusPath B a z h)) : Measure (Path ℝ)) _ ≠ 0
  rw [radius_mass]
  obtain ⟨he, hp⟩ := RadialSeries.liveDensity B ha.1
  exact fun hz => (ne_of_gt hp) (by simpa [measureReal_def, hz] using he.symm)

private theorem radius_mass_pos (B : Set Nat.Primes) (a : RadialLogWeights B)
    (ha : AdmissibleRadial B a) :
    (radiusLaw B a : Measure (Path ℝ)) {x | 0 < x 0} ≠ 0 := by
  have he : scaleRadius 0 = (id : Path ℝ → Path ℝ) := by ext x h; simp [scaleRadius]
  simpa [he, map_id_proba] using live_radius_mass B a ha 0

private theorem negative_drift_of_zero (B : Set Nat.Primes) (a : RadialLogWeights B)
    (v : PrimeAssignment) (N : ℕ → Positive) (ha : AdmissibleRadial B a)
    (h : IsOrdinaryShiftLimitAlong (radialAssignment B a v) N zeroComplexLaw) :
    Tendsto (fun j => radialCentre B a (N j)) atTop atBot := by
  let c (j : ℕ) := radialCentre B a (N j)
  let laws (j : ℕ) := empiricalLaw (extend (radialAssignment B a v)) (N j)
  let e (j : ℕ) : EReal := c j
  have hnorm := normalized_radius_limit B a v N ha h.1
  apply EReal.tendsto_coe_nhds_bot_iff.mp
  apply tendsto_nhds_of_unique_mapClusterPt
  intro z hz
  obtain ⟨σ, hσ, hzσ⟩ := MapClusterPt.tendsto_subseq hz
  have hr := hnorm.comp hσ.tendsto_atTop
  have ho := h.2.comp hσ.tendsto_atTop
  induction z using EReal.rec with
  | bot => rfl
  | top =>
    exact False.elim (ComplexShiftLimits.infiniteCentreNotTight (laws ∘ σ) (c ∘ σ) (radiusLaw B a) hr
      (radius_mass_pos B a ha) (EReal.tendsto_coe_nhds_top_iff.mp hzσ) (tight_of_tendsto ho))
  | coe d =>
    have hd : Tendsto (c ∘ σ) atTop (𝓝 d) := EReal.tendsto_coe.mp hzσ
    have hscaled := tendsto_map_parameter hr (Real.continuous_exp.continuousAt.tendsto.comp hd)
      (F := fun p : ℝ × Path ℝ => fun h => p.1 * p.2 h)
      (continuous_pi fun i => continuous_fst.mul ((continuous_apply i).comp continuous_snd))
    simp only [Function.comp_apply, c, map_normalized_cancel] at hscaled
    have hzero := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ho continuous_modulusPath
    have he : (radiusLaw B a).map (scaleRadius d) = zeroComplexLaw.map modulusPath :=
      tendsto_nhds_unique hscaled hzero
    exfalso
    apply live_radius_mass B a ha d
    rw [he]
    change Measure.map modulusPath (Measure.dirac (0 : Path ℂ)) {x | 0 < x 0} = 0
    rw [Measure.map_dirac' continuous_modulusPath.measurable]
    simp [Measure.dirac_apply, modulusPath]

theorem zeroLimitIffNegativeDrift : zeroLimitIffNegativeDriftStatement := by
  intro B a v N ha hN
  refine ⟨negative_drift_of_zero B a v N ha, fun h => ⟨hN, ?_⟩⟩
  exact ComplexShiftLimits.zeroCentreLimit _ _ _ (normalized_radius_limit B a v N ha hN) h

private theorem nonzero_classification (S : Set Positive) (B : Set Nat.Primes)
    (a : RadialLogWeights B) (v : PrimeAssignment) (ha : AdmissibleRadial B a)
    (hv : v ∈ universalAssignments S) {X : ProcessLaw ℂ}
    (hX : X ∈ restrictedCluster S (empiricalLaw (extend (radialAssignment B a v))))
    (hnz : X ≠ zeroComplexLaw) :
    ∃ ℓ ∈ radialCentres S B a, ∃ p, IsRadialMovingOrHaar B p ∧
      X = complexModelLaw (.nonzero B a ℓ p) := by
  obtain ⟨N, hN, hNS, hlim⟩ := sequence_of_cluster hX
  have hN' := cutoff_tendsto hN
  obtain ⟨ℓ, hℓ, _⟩ := ComplexShiftLimits.finiteCentreLimit _ _ _ X
    (normalized_radius_limit B a v N ha hN') (radius_mass_pos B a ha) hlim hnz
  have hℓS : ℓ ∈ radialCentres S B a := cluster_of_sequence hN' hNS hℓ
  let g := assignedPhase v
  obtain ⟨Nh, _, _, hh⟩ := hv.1 .haar trivial
  have hz := exactPowers_eq_zero_of_haar g (marked_to_observed hh)
  obtain ⟨σ, Y, hσ, hY, _⟩ := ShiftLimits.exists_shiftLimit_subsequence
    (fun _ => g.circleExtend) N hN'
  obtain ⟨τ, p, hτ, _, hp, _, hmark, harith⟩ := phaseNecessity g (N ∘ σ) Y hY
  have hmove : IsMovingOrHaar p := by
    cases p with
    | haar => trivial
    | moving => exact hp
    | fixed r χ w t η =>
      have hm : ((r : ℕ) : ℤ) ∈ ApproximationSpec.exactPowers g := by
        exact ⟨χ, w, t, by simpa only [zpow_natCast] using harith.1⟩
      have he := Set.mem_singleton_iff.1 (hz ▸ hm)
      exact (r.ne_zero (by exact_mod_cast he)).elim
  let K := N ∘ (σ ∘ τ)
  have hc : Tendsto (fun j => radialCentre B a (K j)) atTop (𝓝 ℓ) :=
    hℓ.comp (hσ.comp hτ).tendsto_atTop
  obtain ⟨p', hp', heq, hform⟩ := normalizeComplexPhase B a ℓ K p ha hp hmark.1 hc
    (by cases p <;> simp_all [IsMovingOrHaar])
  have hgood : IsRadialMovingOrHaar B p' := by
    cases p <;> subst p'
    · exact ⟨trivial, trivial⟩
    · exact False.elim hmove
    · exact ⟨ComplexShiftLimits.complexPhaseParametersAdmissible _ _ _ _ hp', hp'.2.2⟩
  have hm := adjoin_assignment B a v K _ ha hmark ℓ hc
  change IsMarkedShiftLimitAlong (fun _ => extend (radialAssignment B a v)) K
    (ComplexModelSpec.radialPhaseMarkedLaw B a ℓ (PhaseModelSpec.phaseModelMarkedLaw p)) at hm
  rw [heq] at hm
  exact ⟨ℓ, hℓS, p', hgood,
    tendsto_nhds_unique (hlim.comp (hσ.comp hτ).tendsto_atTop) (mark_projection hm).2⟩

private theorem classified_on (S : Set Positive) (B : Set Nat.Primes)
    (a : RadialLogWeights B) (v : PrimeAssignment) (ha : AdmissibleRadial B a)
    (hv : v ∈ universalAssignments S)
    (hreal : RealizesRadialModels S B a v) :
    RadiallyUniversal S B a v := by
  refine ⟨hreal, Subset.antisymm ?_ ?_⟩
  · intro X hX
    by_cases hnz : X = zeroComplexLaw
    · subst X
      obtain ⟨N, hN, hNS, hlim⟩ := sequence_of_cluster hX
      exact Or.inr ⟨⟨N, hN, hNS, negative_drift_of_zero B a v N ha
        ⟨cutoff_tendsto hN, hlim⟩⟩, rfl⟩
    · exact Or.inl (nonzero_classification S B a v ha hv hX hnz)
  · rintro X (⟨ℓ, hℓ, p, hp, rfl⟩ | ⟨⟨N, hN, hNS, hd⟩, rfl⟩)
    · obtain ⟨N, _, hNS, _, hm⟩ := hreal ℓ hℓ p hp
      exact cluster_of_sequence hm.1 hNS (mark_projection hm).2
    · have hN' := cutoff_tendsto hN
      exact cluster_of_sequence hN' hNS (ComplexShiftLimits.zeroCentreLimit _ _ _
        (normalized_radius_limit B a v N ha hN') hd)

set_option maxHeartbeats 1000000 in
private theorem radial_residual (S : Set Positive) (hS : ∀ D : Positive, ∃ N ∈ S, D < N)
    (B : Set Nat.Primes) (a : RadialLogWeights B) (ha : AdmissibleRadial B a) :
    {v | RadiallyUniversal S B a v} ∈ residual PrimeAssignment := by
  classical
  let C := radialCentres S B a
  obtain ⟨D, hD, hdense⟩ := exists_countable_dense C
  let : Countable D := hD.to_subtype
  have hex (ℓ : D) := sequence_of_cluster (show (ℓ.val : ℝ) ∈ C from ℓ.val.property)
  choose M hM hMS hMc using hex
  have hunbounded (ℓ : D) (b : Positive) : ∃ n ∈ range (M ℓ), b < n := by
    obtain ⟨j, hj⟩ := ((cutoff_filter (cutoff_tendsto (hM ℓ))).eventually_ge_atTop (Nat.succPNat (b : ℕ))).exists
    exact ⟨M ℓ j, mem_range_self j, (show b < Nat.succPNat (b : ℕ) from Nat.lt_succ_self _).trans_le hj⟩
  apply mem_of_superset
    (inter_mem (GenericPhases.genericRealization S hS).2
      (countable_iInter_mem.2 fun ℓ : D =>
        (GenericPhases.genericRealization (range (M ℓ)) (hunbounded ℓ)).2))
  intro v hv
  refine classified_on S B a v ha hv.1 ?_
  intro ℓ hℓ p hp
  let joint (N : Positive) : ℝ × MarkedLaw Circle :=
    (radialCentre B a N, markedEmpiricalLaw (assignedPhase v).circleExtend N)
  let μ := phaseModelMarkedLaw p
  have hclosed : IsClosed {c : C | ((c : ℝ), μ) ∈ restrictedCluster S joint} :=
    (closed_cluster S joint).preimage (continuous_subtype_val.prodMk continuous_const)
  have hsub : D ⊆ {c : C | ((c : ℝ), μ) ∈ restrictedCluster S joint} := by
    intro c hc
    let c' : D := ⟨c, hc⟩
    obtain ⟨N, hN, hNS, hmark⟩ := (mem_iInter.1 hv.2 c').1 p hp.1
    choose k hk using hNS
    have hk' : Tendsto k atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [(cutoff_filter hmark.1).eventually_ge_atTop (M c' b)] with j hj
      exact (hM c').le_iff_le.mp (hj.trans_eq (hk j).symm)
    have hc' : Tendsto (fun j => radialCentre B a (N j)) atTop (𝓝 (c : ℝ)) :=
      ((hMc c').comp hk').congr fun j => congrArg (fun n : Positive => radialCentre B a n) (hk j)
    exact cluster_of_sequence hmark.1 (fun j => hk j ▸ hMS c' (k j)) (hc'.prodMk_nhds hmark.2)
  have hjoint : (ℓ, μ) ∈ restrictedCluster S joint :=
    closure_minimal hsub hclosed (hdense ⟨ℓ, hℓ⟩)
  obtain ⟨N, hN, hNS, h⟩ := sequence_of_cluster hjoint
  change Tendsto (fun j => (radialCentre B a (N j),
    markedEmpiricalLaw (assignedPhase v).circleExtend (N j))) atTop (𝓝 (ℓ, μ)) at h
  have hc : Tendsto (fun j => radialCentre B a (N j)) atTop (𝓝 ℓ) :=
    ((Prod.tendsto_iff _ _).mp h).1
  have hm : IsMarkedShiftLimitAlong (fun _ => (assignedPhase v).circleExtend) N μ :=
    ⟨cutoff_tendsto hN, ((Prod.tendsto_iff _ _).mp h).2⟩
  exact ⟨N, hN, hNS, hc, adjoin_assignment B a v N μ ha hm ℓ hc⟩

theorem radialGenericRealization : radialGenericRealizationStatement := by
  intro S hS B a ha
  have hU := inter_mem (radial_residual S hS B a ha)
    (radial_residual univ (fun b => ⟨Nat.succPNat (b : ℕ), mem_univ _, Nat.lt_succ_self _⟩)
      B a ha)
  exact ⟨dense_of_mem_residual hU, hU⟩

open private iidMarked_from_cancellation monomial_of_nonexceptional_haar
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftRealization
open private haarMoment from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RandomRoots

theorem almostSureHaar : almostSureHaarStatement := by
  classical
  let restrict (x : ℕ → Circle) : PrimeAssignment := fun p => x p.val
  have hmap : (RandomRootsSpec.law none).map restrict = productHaar := by
    rw [RandomRootsSpec.law, Measure.map_infinitePi_infinitePi_of_inj
      (f := fun p : Nat.Primes => p.val) Subtype.val_injective]
    congr 1
    funext p
    simp [RandomRootsSpec.primeLaw, p.property]
  unfold almostSureHaarStatement
  rw [← hmap]
  have hr : Measurable restrict := Measurable.of_eval fun p => measurable_pi_apply p.val
  have hm : MeasurableSet {v : PrimeAssignment |
      Tendsto (markedEmpiricalLaw (assignedPhase v).circleExtend) atTop
        (𝓝 (phaseModelMarkedLaw .haar))} := by
    let : MeasurableSpace (MarkedLaw Circle) := borel _
    let : BorelSpace (MarkedLaw Circle) := ⟨rfl⟩
    exact measurableSet_tendsto _ (fun N => (GenericPhases.empiricalContinuity N).measurable)
  apply (ae_map_iff hr.aemeasurable hm).2
  filter_upwards [RandomRoots.intervalCancellation none] with x hx
  have he : assignedPhase (restrict x) = ofPrimeValues x := by
    apply ShiftLimits.Phase.ext_on_primes
    intro p hp
    rw [assignedPhase_apply_prime (restrict x) ⟨p, hp⟩,
      ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ hp]
  rw [he]
  apply iidMarked_from_cancellation none x circleHaar hx
  · intro k
    by_cases hk : k = 0
    · simp [hk, RandomRootsSpec.Exceptional]
    · simpa [RandomRootsSpec.Exceptional, hk] using haarMoment hk
  · exact monomial_of_nonexceptional_haar (ofPrimeValues x)

private theorem exists_moving : ∃ r χ w d β ρ, IsAdmissiblePhaseModel (.moving r χ w d β ρ) ∧
    phaseModelLaw (.moving r χ w d β ρ) ≠ phaseModelLaw .haar := by
  let ρ : ProbabilityMeasure Circle := ⟨Measure.dirac 1, inferInstance⟩
  let χ : ResidueSpec.ModelCharacter := ⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩
  let p := PhaseModelData.moving 1 χ 1 1 0 ρ
  have ha : IsAdmissiblePhaseModel p := by
    refine ⟨?_, ?_, ?_⟩
    · simp [ResidueSpec.AdmissiblePhase, ResidueSpec.SquareSummablePrimeWeights,
        ResidueSpec.principalAngle]
    · apply subset_closure
      refine ⟨fun _ => 1, ⟨⟨∅, fun _ _ _ => rfl⟩, 1, by norm_num, fun _ _ => rfl⟩, ?_⟩
      apply Subtype.ext
      change Measure.map (NoiseSpec.stepProduct (fun _ => 1))
        (NoiseSpec.poissonDirichletOne : Measure _) = Measure.dirac 1
      have he : NoiseSpec.stepProduct (fun _ => (1 : Circle)) = fun _ => 1 := by
        funext x
        simp [NoiseSpec.stepProduct, NoiseSpec.extendMark]
      rw [he, Measure.map_const]
      simp
    · ext z
      change NoiseSpec.rotateLaw z ρ = ρ ↔ z ∈ ({1} : Set Circle)
      refine ⟨fun e => ?_, fun h => ?_⟩
      · have he := congrArg (fun μ : ProbabilityMeasure Circle => (μ : Measure Circle) {z}) e
        change Measure.map (fun y : Circle => z * y) (Measure.dirac 1) {z} =
          Measure.dirac (1 : Circle) {z} at he
        rw [Measure.map_dirac' (show Measurable (fun y : Circle => z * y) by fun_prop), mul_one] at he
        by_contra hz
        have hz' : (1 : Circle) ∉ ({z} : Set Circle) :=
          fun h => hz (Set.mem_singleton_iff.mpr (Set.mem_singleton_iff.mp h).symm)
        rw [Measure.dirac_apply_of_mem (mem_singleton z),
          Measure.dirac_apply, Set.indicator_of_notMem hz'] at he
        exact one_ne_zero he
      · subst z
        apply Subtype.ext
        change Measure.map (fun y : Circle => 1 * y) (Measure.dirac 1) = Measure.dirac 1
        simp only [one_mul, Measure.map_id']
  refine ⟨1, χ, 1, 1, 0, ρ, ha, fun he => ?_⟩
  change PhaseModelSpec.phaseModelLaw p = PhaseModelSpec.phaseModelLaw .haar at he
  have hp := phaseModelPowerIndex p ha
  have hh := phaseModelPowerIndex PhaseModelData.haar trivial
  rw [he, hh] at hp
  exact (by decide : ¬ phaseModelRootOrder p = phaseModelRootOrder .haar) hp.symm

theorem movingRealizationNull : movingRealizationNullStatement := by
  obtain ⟨r, χ, w, d, β, ρ, hp, hne⟩ := exists_moving
  let U : Set PrimeAssignment := {v | ∀ r χ w d β ρ,
    IsAdmissiblePhaseModel (.moving r χ w d β ρ) →
    phaseModelLaw (.moving r χ w d β ρ) ∈ shiftLimitSet (assignedPhase v).circleExtend}
  change productHaar U = 0
  suffices h : ∀ᵐ v ∂productHaar, v ∉ U by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp h
  filter_upwards [almostSureHaar] with v hv
  intro hall
  obtain ⟨N, hN, hlim⟩ := hall r χ w d β ρ hp
  have hm := mark_projection (E := Circle) (N := N)
    (μ := phaseModelMarkedLaw .haar) ⟨hN, hv.comp (cutoff_filter hN)⟩
  exact hne (tendsto_nhds_unique hlim hm.2)

end
end ComplexShiftLimits.Universal
