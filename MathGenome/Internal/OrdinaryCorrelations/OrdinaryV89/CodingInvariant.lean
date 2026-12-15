import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingInvariant
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingModel
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

open Filter MeasureTheory Set ProbabilityTheory
open scoped Function
open scoped ENNReal MeasureTheory
open MeasurableSpace

namespace OrdinaryV89.CodingInvariant

open CodingModelSpec CodingInvariantSpec ApResidueLawsSpec

noncomputable section

universe v w

abbrev stepPhase : stepPhaseType.{v} := CodingInvariantSpec.stepPhase

theorem invariantTime : invariantTimeStatement := by
  intro Ω mΩ P A hA
  refine ⟨(P.measurable_u hA).nullMeasurableSet, ?_⟩
  exact Filter.Eventually.of_forall fun x => by simp only [Set.mem_preimage, P.shift_u]

theorem lowPrimeMonotone : lowPrimeMonotoneStatement := by
  intro Ω mΩ P R T hRT
  apply sup_le_sup le_rfl
  refine iSup_le fun p => ?_
  exact le_iSup (fun q : {q : Nat.Primes // (q.val : ℝ) ≤ T} =>
    MeasurableSpace.comap (fun x => P.z x q.val) inferInstance) ⟨p.val, p.property.trans hRT⟩

private theorem nullMeasurable_of_absolutelyContinuous
    {Ω : Type v} [MeasurableSpace Ω] {μ ν : Measure Ω} {A : Set Ω}
    (h : μ ≪ ν) (hA : NullMeasurableSet A ν) : NullMeasurableSet A μ := by
  obtain ⟨B, hB, heq⟩ := hA
  exact ⟨B, hB, h.ae_le heq⟩

private theorem restrictedResidueMass {Ω : Type v} [MeasurableSpace Ω]
    (P : PrefixData Ω) (t : Cutoff) (A : Set Ω) (hA : MeasurableSet[P.invariant] A)
    (q : ℕ) [NeZero q] (r : ZMod q) :
    ((P.M t).restrict A).map P.z {z | ProfiniteInt.residue q z = r} =
      P.M t A * (q : ℝ≥0∞)⁻¹ := by
  classical
  let μ := P.M t
  let : IsProbabilityMeasure μ := P.probability t
  let B (a : ZMod q) : Set Ω := {x | ProfiniteInt.residue q (P.z x) = a}
  have hB (a) : MeasurableSet (B a) :=
    ((ProfiniteInt.continuous_residue q).measurable.comp P.measurable_z)
      (measurableSet_singleton a)
  have hNull := nullMeasurable_of_absolutelyContinuous
    (CodingModel.prefix_absolutelyContinuous P t) hA.1
  have hInv := (CodingModel.prefix_absolutelyContinuous P t).ae_le hA.2
  have hShift (a : ZMod q) : μ (B (a + 1) ∩ A) = μ (B a ∩ A) := by
    have hpre : (P.S : Ω → Ω) ⁻¹' B (a + 1) = B a := by
      ext x
      change ProfiniteInt.residue q (P.z (P.S x)) = a + 1 ↔
        ProfiniteInt.residue q (P.z x) = a
      simp only [P.shift_z, map_add, map_one, add_left_inj]
    rw [← (P.shift_preserves t).measure_preimage ((hB _).nullMeasurableSet.inter hNull),
      preimage_inter, hpre]
    exact measure_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEq.rfl hInv)
  have hEqual (a : ZMod q) : μ (B a ∩ A) = μ (B 0 ∩ A) := by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
    induction n with
    | zero => simp
    | succ n ih => simpa only [Nat.cast_succ, hShift] using ih
  have hUnion : (⋃ a, B a ∩ A) = A := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, B, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨_, rfl, hx⟩⟩
  have hDisj : Pairwise (AEDisjoint μ on fun a => B a ∩ A) := by
    intro a b hab
    apply Disjoint.aedisjoint
    refine Set.disjoint_left.mpr fun x ha hb => hab ?_
    exact ha.1.symm.trans hb.1
  have hSum : μ A = (q : ℝ≥0∞) * μ (B 0 ∩ A) := by
    conv_lhs => rw [← hUnion]
    rw [measure_iUnion₀ hDisj (fun a => (hB a).nullMeasurableSet.inter hNull)]
    simp [hEqual, tsum_fintype, ZMod.card, nsmul_eq_mul]
  have hr : MeasurableSet {z | ProfiniteInt.residue q z = r} :=
    (ProfiniteInt.continuous_residue q).measurable (measurableSet_singleton r)
  rw [Measure.map_apply P.measurable_z hr]
  change μ.restrict A (B r) = _
  rw [Measure.restrict_apply (hB r)]
  change μ (B r ∩ A) = μ A * (q : ℝ≥0∞)⁻¹
  rw [hEqual, hSum, mul_comm (q : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne q) (ENNReal.natCast_ne_top q), mul_one]

theorem invariantHaar : invariantHaarStatement := by
  intro Ω mΩ P t A hA
  let μ := P.M t
  let c := μ A
  let ν := (μ.restrict A).map P.z
  let : IsProbabilityMeasure μ := P.probability t
  have hc : c ≠ ∞ := measure_ne_top μ A
  change ν = c • ProfiniteInt.haar
  by_cases h0 : c = 0
  · have hrest : μ.restrict A = 0 := Measure.restrict_eq_zero.mpr h0
    simp [ν, hrest, h0]
  have hinv : c * c⁻¹ = 1 := ENNReal.mul_inv_cancel h0 hc
  have hν : c⁻¹ • ν = ProfiniteInt.haar := by
    apply (ApResidueLaws.haarCharacterization.2.2 _).2
    intro q _ r
    rw [Measure.smul_apply, smul_eq_mul]
    change c⁻¹ * (((P.M t).restrict A).map P.z) _ = _
    rw [restrictedResidueMass P t A hA, ← mul_assoc, mul_comm c⁻¹ c, hinv, one_mul]
  rw [← hν, smul_smul, hinv, one_smul]

section CommonVersions

open CodingRawSpec

variable {Ω : Type v} [mΩ : MeasurableSpace Ω] (P : PrefixData Ω)

private abbrev prefixMeasure (t : Cutoff) : @Measure Ω P.completedSpace :=
  completedPrefix P t (CodingModel.prefix_absolutelyContinuous P t)

private theorem prefix_apply (t : Cutoff) {A : Set Ω}
    (hA : MeasurableSet[P.completedSpace] A) : prefixMeasure P t A = P.M t A :=
  trim_measurableSet_eq _ hA

private theorem prefix_ae (t : Cutoff) {Q : Ω → Prop}
    (hQ : ∀ᵐ x ∂prefixMeasure P t, Q x) : ∀ᵐ x ∂P.M t, Q x :=
  ae_of_ae_trim (μ := (P.M t).completion) _ hQ

private theorem prefix_density (s t : Cutoff) (hst : s.val ≤ t.val) :
    prefixMeasure P s = ENNReal.ofReal (t.val / s.val) • (prefixMeasure P t).restrict (P.cutoffEvent s) := by
  have hU : MeasurableSet[P.completedSpace] (P.cutoffEvent s) :=
    (P.measurable_u measurableSet_Iic).nullMeasurableSet
  refine @Measure.ext Ω P.completedSpace _ _ fun A hA => ?_
  rw [prefix_apply P s hA, Measure.smul_apply, Measure.restrict_apply hA,
    prefix_apply P t (hA.inter hU), CodingRaw.prefixDensity P s t hst,
    Measure.smul_apply]
  have hs : MeasurableSet (P.cutoffEvent s) := P.measurable_u measurableSet_Iic
  rw [Measure.restrict_apply' hs]

private theorem cutoff_invariant (t : Cutoff) : MeasurableSet[P.invariant] (P.cutoffEvent t) := by
  change MeasurableSet[P.invariant] (P.u ⁻¹' Iic t.val)
  exact (@invariantTime Ω mΩ P) measurableSet_Iic

private theorem prefix_probability (t : Cutoff) :
    @IsProbabilityMeasure Ω P.completedSpace (prefixMeasure P t) :=
  ⟨(prefix_apply P t MeasurableSet.univ).trans (P.probability t).measure_univ⟩

private theorem condExp_smul_compare {Ω : Type v} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) (μ : @Measure Ω m₀) [IsFiniteMeasure μ]
    (c : ℝ≥0∞) (hc : c ≠ ∞) {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[f | m] =ᵐ[c • μ] (c • μ)[f | m] := by
  let : IsFiniteMeasure (c • μ) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top μ _)⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hf.smul_measure hc)
    (fun _ _ _ => (integrable_condExp.smul_measure hc).integrableOn) (fun A hA _ => ?_)
    (stronglyMeasurable_condExp.aestronglyMeasurable)
  simp only [Measure.restrict_smul, integral_smul_measure]
  rw [setIntegral_condExp hm hf hA]

set_option maxHeartbeats 700000 in
private theorem prefix_condExp_compare (m : MeasurableSpace Ω)
    (hm : m ≤ @PrefixData.completedSpace Ω mΩ P) (hIm : @PrefixData.invariant Ω mΩ P ≤ m)
    (s t : Cutoff) (hst : s.val ≤ t.val) (f : Ω → ℝ)
    (hf : Integrable f (@prefixMeasure Ω mΩ P t)) :
    (@prefixMeasure Ω mΩ P t)[f | m] =ᵐ[@PrefixData.M Ω mΩ P s]
      (@prefixMeasure Ω mΩ P s)[f | m] := by
  let : MeasurableSpace Ω := mΩ
  let ν := @prefixMeasure Ω mΩ P t
  have hU : MeasurableSet[m] (P.cutoffEvent s) := hIm _ (cutoff_invariant P s)
  let := prefix_probability P t
  apply prefix_ae P s
  have heq := prefix_density P s t hst
  rw [heq]
  refine Filter.EventuallyEq.trans
    (Measure.ae_smul_measure (condExp_restrict_ae_eq_restrict hm hU hf).symm
      (ENNReal.ofReal (t.val / s.val))) ?_
  exact condExp_smul_compare hm (ν.restrict (P.cutoffEvent s)) _ ENNReal.ofReal_ne_top hf.restrict

set_option maxHeartbeats 1000000 in
theorem commonVersions : commonVersionsStatement.{v,w} := by
  intro Ω mΩ P m hIm hm ι hι f hf hb
  classical
  let : MeasurableSpace Ω := mΩ
  let U (n : ℕ) := P.cutoffEvent (integerCutoff n)
  let L := disjointed U
  have hU n : MeasurableSet[m] (U n) := hIm _ (cutoff_invariant P _)
  have hL n : MeasurableSet[m] (L n) := MeasurableSet.disjointed hU n
  have hwhole : ∀ x : Ω, ∃ n, x ∈ L n := by
    intro x
    rw [← mem_iUnion, show (⋃ n, L n) = ⋃ n, U n from iUnion_disjointed, mem_iUnion]
    obtain ⟨n, hn⟩ := exists_nat_gt (P.u x)
    exact ⟨n, hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))⟩
  let g (i : ι) (t : Cutoff) := (prefixMeasure P t)[f i | m]
  have hg i t : Measurable[m] (g i t) := stronglyMeasurable_condExp.measurable
  have hfi i t : Integrable (f i) (prefixMeasure P t) := by
    let : MeasurableSpace Ω := @PrefixData.completedSpace Ω mΩ P
    let := @prefix_probability Ω mΩ P t
    obtain ⟨C, hC⟩ := hb i
    have hf' : Measurable (f i) := hf i
    exact Integrable.of_bound hf'.aestronglyMeasurable C (Eventually.of_forall hC)
  refine ⟨CodingModel.prefix_absolutelyContinuous P,
    fun i x => ∑' n, (L n).indicator (g i (integerCutoff n)) x,
    ?_, ?_⟩
  · intro i
    let : MeasurableSpace Ω := m
    exact Measurable.tsum (fun n => (hg i (integerCutoff n)).indicator (hL n))
  · intro t
    rw [ae_all_iff]
    intro i
    have hh n : ∀ᵐ x ∂P.M t, x ∈ L n → g i (integerCutoff n) x = g i t x := by
      rcases le_total t.val (integerCutoff n).val with h | h
      · exact (prefix_condExp_compare P m hm hIm t _ h (f i) (hfi i _)).mono fun x hx _ => hx
      · have heq := prefix_condExp_compare P m hm hIm (integerCutoff n) t h (f i) (hfi i t)
        rw [CodingRaw.prefixDensity P _ t h] at heq
        have hp : ENNReal.ofReal (t.val / (integerCutoff n).val) ≠ 0 :=
          ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos t.property (integerCutoff n).property))
        have heq' := (Measure.ae_ennreal_smul_measure_iff hp).mp heq
        exact (ae_restrict_iff' (show MeasurableSet (U n) from P.measurable_u measurableSet_Iic)).mp heq'
          |>.mono (fun x hx hxn => (hx (disjointed_subset U n hxn)).symm)
    filter_upwards [ae_all_iff.mpr hh] with x hx
    obtain ⟨n, hn⟩ := hwhole x
    rw [tsum_eq_single n, indicator_of_mem hn]
    · exact hx n hn
    · intro j hj
      exact indicator_of_notMem (fun hjx => Set.disjoint_left.mp (disjoint_disjointed U hj) hjx hn) _

end CommonVersions

section CoordinateLaws

variable {Ω : Type v} [mΩ : MeasurableSpace Ω] (P : PrefixData Ω)

private abbrev coordinates (T : Set Nat.Primes) (z : ProfiniteInt) : RetainedIntegers T :=
  fun p => z p.val

private theorem measurable_coordinates (T : Set Nat.Primes) : Measurable (coordinates T) :=
  Measurable.of_eval fun p => measurable_pi_apply p.val

private theorem invariantHaar_apply (t : Cutoff) {A : Set Ω}
    (hA : MeasurableSet[P.invariant] A) {C : Set ProfiniteInt} (hC : MeasurableSet C) :
    P.M t (P.z ⁻¹' C ∩ A) = P.M t A * ProfiniteInt.haar C := by
  have h := congrArg (fun ν : Measure ProfiniteInt => ν C) (invariantHaar P t A hA)
  rwa [Measure.map_apply P.measurable_z hC, Measure.restrict_apply (P.measurable_z hC),
    Measure.smul_apply, smul_eq_mul] at h

private theorem disjointCoordinates (t : Cutoff) (S T : Set Nat.Primes) (hST : Disjoint S T) :
    ConstantConditionalLaw (P.M t)
      (P.invariant ⊔ MeasurableSpace.comap (coordinates T ∘ P.z) inferInstance)
      (coordinates S ∘ P.z) (retainedHaar S) := by
  let μ := P.M t
  let mc : MeasurableSpace Ω := NullMeasurableSpace.instMeasurableSpace (μ := μ)
  let : MeasurableSpace Ω := mΩ
  let μc : @Measure Ω mc := μ.completion
  let : @IsProbabilityMeasure Ω mc μc := ⟨(P.probability t).measure_univ⟩
  let X := coordinates S
  let Y := coordinates T
  have hX := measurable_coordinates S
  have hY := measurable_coordinates T
  have hInd : IndepFun X Y ProfiniteInt.haar :=
    ApResidueLaws.coordinateLaws.1.indepFun_set S T hST measurable_pi_apply
  have hXlaw : ProfiniteInt.haar.map X = retainedHaar S :=
    (ApResidueLaws.retainedInvariance S 0 1).1.map_eq
  let W : Ω → Ω × RetainedIntegers T := fun x => (x, Y (P.z x))
  let D : Set (Set (Ω × RetainedIntegers T)) :=
    image2 (· ×ˢ ·) {A | MeasurableSet[P.invariant] A} {B | MeasurableSet B}
  let E : Set (Set Ω) := (preimage W) '' D
  let H := P.invariant ⊔ MeasurableSpace.comap (Y ∘ P.z) inferInstance
  let K := MeasurableSpace.comap (X ∘ @PrefixData.z Ω mΩ P) inferInstance
  let : MeasurableSpace Ω := mΩ
  have hGen : H = MeasurableSpace.generateFrom E := by
    have hR := @generateFrom_prod Ω (RetainedIntegers T) P.invariant inferInstance
    have hW := @MeasurableSpace.comap_prodMk Ω Ω (RetainedIntegers T)
      P.invariant inferInstance id (Y ∘ P.z)
    rw [MeasurableSpace.comap_id] at hW
    change generateFrom D = P.invariant.prod (inferInstance : MeasurableSpace (RetainedIntegers T)) at hR
    calc
      H = (P.invariant.prod inferInstance).comap W := hW.symm
      _ = (generateFrom D).comap W := congrArg (MeasurableSpace.comap W) hR.symm
      _ = generateFrom E := MeasurableSpace.comap_generateFrom
  have hpE : IsPiSystem E := IsPiSystem.comap
    (@isPiSystem_prod Ω (RetainedIntegers T) P.invariant inferInstance) W
  have hH : H ≤ mc := sup_le
    (fun _ hA => nullMeasurable_of_absolutelyContinuous
      (CodingModel.prefix_absolutelyContinuous P t) hA.1)
    (fun A ⟨B, hB, hAB⟩ => hAB ▸ ((hY.comp P.measurable_z) hB).nullMeasurableSet)
  have hK : K ≤ mc :=
    fun A ⟨B, hB, hAB⟩ => hAB ▸ ((hX.comp P.measurable_z) hB).nullMeasurableSet
  have hmass (C : Set (RetainedIntegers S)) (hC : MeasurableSet C) :
      μ ((X ∘ P.z) ⁻¹' C) = ProfiniteInt.haar (X ⁻¹' C) := by
    change P.M t (P.z ⁻¹' (X ⁻¹' C)) = _
    simpa only [inter_univ, (P.probability t).measure_univ, one_mul] using
      invariantHaar_apply P t (A := univ) MeasurableSet.univ (hX hC)
  have hInd' : @Indep Ω H K mc μc := by
    refine IndepSets.indep hH hK hpE (@isPiSystem_measurableSet Ω K) hGen
      (@MeasurableSpace.generateFrom_measurableSet Ω K).symm ?_
    rw [IndepSets_iff]
    rintro A' C' ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩ ⟨C, hC, rfl⟩
    change μ ((A ∩ P.z ⁻¹' (Y ⁻¹' B)) ∩ P.z ⁻¹' (X ⁻¹' C)) =
      μ (A ∩ P.z ⁻¹' (Y ⁻¹' B)) * μ ((X ∘ P.z) ⁻¹' C)
    rw [show (A ∩ P.z ⁻¹' (Y ⁻¹' B)) ∩ P.z ⁻¹' (X ⁻¹' C) =
      P.z ⁻¹' (X ⁻¹' C ∩ Y ⁻¹' B) ∩ A by ext x; simp [and_left_comm, and_comm]]
    rw [inter_comm A, invariantHaar_apply P t hA ((hX hC).inter (hY hB)),
      invariantHaar_apply P t hA (hY hB), hmass C hC,
      hInd.measure_inter_preimage_eq_mul C B hC hB]
    ac_rfl
  intro A hA
  ext C hC
  rw [Measure.map_apply (hX.comp P.measurable_z) hC,
    Measure.restrict_apply ((hX.comp P.measurable_z) hC), Measure.smul_apply, smul_eq_mul,
    ← hXlaw, Measure.map_apply hX hC, inter_comm, ← hmass C hC]
  exact (Indep_iff H K μc).mp hInd' A ((X ∘ P.z) ⁻¹' C) hA ⟨C, hC, rfl⟩

theorem remainingCoordinates : remainingCoordinatesStatement := by
  intro Ω mΩ P t R
  have hd : Disjoint {p : Nat.Primes | R < (p.val : ℝ)} {p : Nat.Primes | (p.val : ℝ) ≤ R} :=
    Set.disjoint_left.mpr fun p hp hq => (not_lt_of_ge (show (p.val : ℝ) ≤ R from hq)) hp
  have heq : P.lowPrimeInformation R =
      P.invariant ⊔ MeasurableSpace.comap
        (coordinates {p : Nat.Primes | (p.val : ℝ) ≤ R} ∘ P.z) inferInstance := by
    unfold PrefixData.lowPrimeInformation
    rw [show (coordinates {p : Nat.Primes | (p.val : ℝ) ≤ R} ∘ P.z) =
      (fun x (p : {p : Nat.Primes // (p.val : ℝ) ≤ R}) => P.z x p.val) from rfl,
      MeasurableSpace.comap_process_pi]
  rw [heq]
  exact disjointCoordinates P t _ _ hd

private def phaseOfCoordinates (T : Set Nat.Primes) (s : ℕ) [NeZero s]
    (hs : ∀ p : s.primeFactors, ProfiniteInt.primeIndex p ∈ T)
    (z : RetainedIntegers T) : ZMod s :=
  -((ProfiniteInt.crt s).symm fun p =>
    @LocalUniformity.Compatible.residue p.val ⟨Nat.prime_of_mem_primeFactors p.property⟩
      (s.factorization p.val) (z ⟨ProfiniteInt.primeIndex p, hs p⟩))

private theorem measurable_phaseOfCoordinates (T : Set Nat.Primes) (s : ℕ) [NeZero s]
    (hs : ∀ p : s.primeFactors, ProfiniteInt.primeIndex p ∈ T) :
    Measurable (phaseOfCoordinates T s hs) := by
  let (p : s.primeFactors) : NeZero (ProfiniteInt.primePower s p) :=
    ⟨ProfiniteInt.primePower_ne_zero s p⟩
  refine (measurable_of_countable (fun y => -((ProfiniteInt.crt s).symm y))).comp
    (Measurable.of_eval fun p => ?_)
  exact (@LocalUniformity.Compatible.Results.residue_continuous p.val
    ⟨Nat.prime_of_mem_primeFactors p.property⟩ (s.factorization p.val)).measurable.comp
      (measurable_pi_apply _)

private theorem phaseOfCoordinates_eval (T : Set Nat.Primes) (s : ℕ) [NeZero s]
    (hs : ∀ p : s.primeFactors, ProfiniteInt.primeIndex p ∈ T) (z : ProfiniteInt) :
    phaseOfCoordinates T s hs (coordinates T z) = -ProfiniteInt.residue s z := rfl

theorem coprimeCoordinates : coprimeCoordinatesStatement := by
  intro Ω mΩ P t R s hs F hF
  let T : Set Nat.Primes := {p | (p.val : ℝ) ≤ R ∨ p.val ∈ s.primeFactors}
  have hd : Disjoint (↑F : Set Nat.Primes) T := by
    refine Set.disjoint_left.mpr fun p hp hT => ?_
    rcases hT with hlow | hdiv
    · exact (not_lt_of_ge hlow) (hF p hp).1
    · exact (p.property.coprime_iff_not_dvd.mp (hF p hp).2) (Nat.dvd_of_mem_primeFactors hdiv)
  have h := disjointCoordinates P t (↑F : Set Nat.Primes) T hd
  have hInfo : P.lowPrimeInformation R ⊔ MeasurableSpace.comap (stepPhase P s) inferInstance ≤
      P.invariant ⊔ MeasurableSpace.comap (coordinates T ∘ P.z) inferInstance := by
    refine sup_le (sup_le le_sup_left (iSup_le fun p => ?_)) ?_
    · exact le_sup_of_le_right
        (MeasurableSpace.comap_le_comap_pi (g := fun (q : T) x => P.z x q.val)
          ⟨p.val, Or.inl p.property⟩)
    · apply le_sup_of_le_right
      have hdiv (p : s.primeFactors) : ProfiniteInt.primeIndex p ∈ T := Or.inr p.property
      apply measurable_iff_comap_le.mp
      change Measurable[MeasurableSpace.comap (coordinates T ∘ P.z) inferInstance]
        (phaseOfCoordinates T s hdiv ∘ (coordinates T ∘ P.z))
      exact (measurable_phaseOfCoordinates T s hdiv).comp (Measurable.of_comap_le le_rfl)
  intro A hA
  exact h A (hInfo A hA)

theorem coprimePhases : coprimePhasesStatement := by
  classical
  intro Ω mΩ P t R s hs F hF A hA
  let T : Set Nat.Primes := ↑F
  let : Fintype T := inferInstanceAs (Fintype (↑F : Set Nat.Primes))
  let q (p : T) : ℕ := p.val.val
  let (p : T) : NeZero (q p) := ⟨p.val.property.ne_zero⟩
  have hdiv (p : T) (d : (q p).primeFactors) : ProfiniteInt.primeIndex d ∈ T := by
    have hp : (ProfiniteInt.primeIndex d : Nat.Primes) = p.val := by
      apply Nat.Primes.coe_nat_injective
      exact ((Nat.dvd_prime p.val.property).mp (Nat.dvd_of_mem_primeFactors d.property))
        |>.resolve_left (Nat.prime_of_mem_primeFactors d.property).ne_one
    exact hp ▸ p.property
  let φ (z : RetainedIntegers T) (p : T) : ZMod (q p) :=
    phaseOfCoordinates T (q p) (hdiv p) z
  let W (z : ProfiniteInt) (p : T) : ZMod (q p) := -ProfiniteInt.residue (q p) z
  have hφ : Measurable φ := Measurable.of_eval fun p =>
    measurable_phaseOfCoordinates T (q p) (hdiv p)
  have hcomp : φ ∘ coordinates T = W := funext fun z => funext fun p =>
    phaseOfCoordinates_eval T (q p) (hdiv p) z
  have hcoord := coprimeCoordinates P t R s F hF A hA
  change ((P.M t).restrict A).map (coordinates T ∘ P.z) = P.M t A • retainedHaar T at hcoord
  have hproject : ProfiniteInt.haar.map (coordinates T) = retainedHaar T :=
    (ApResidueLaws.retainedInvariance T 0 1).1.map_eq
  have hind : Pairwise fun p p' : T => (q p).Coprime (q p') := by
    intro p p' hp
    exact (Nat.coprime_primes p.val.property p'.val.property).2 fun he =>
      hp (Subtype.ext (Nat.Primes.coe_nat_injective he))
  obtain ⟨hInd, hmass⟩ := ApResidueLaws.coprimeResidues q hind
  have hneg (p : T) : Measurable (fun x : ZMod (q p) => -x) := measurable_of_countable _
  have hW (p : T) : Measurable (fun z => W z p) :=
    (hneg p).comp (ProfiniteInt.continuous_residue (q p)).measurable
  have hunif (p : T) : ProfiniteInt.haar.map (fun z => W z p) = uniformOn univ := by
    apply Measure.ext_of_singleton
    intro r
    have he : (fun z => W z p) ⁻¹' ({r} : Set (ZMod (q p))) =
      ProfiniteInt.residue (q p) ⁻¹' {-r} := by
      ext z
      simp [W, neg_eq_iff_eq_neg]
    rw [Measure.map_apply (hW p) (measurableSet_singleton r), he,
      ← Measure.map_apply (ProfiniteInt.continuous_residue (q p)).measurable
        (measurableSet_singleton (-r)), hmass, uniformOn_univ, Measure.count_singleton,
      ZMod.card, one_div]
  have hprod : ProfiniteInt.haar.map W = Measure.pi
      (fun p : T => uniformOn (univ : Set (ZMod (q p)))) := by
    rw [(hInd.comp (fun p (x : ZMod (q p)) => -x) hneg).map_fun_eq_pi_map
      (fun p => (hW p).aemeasurable)]
    congr 1
    exact funext hunif
  change ((P.M t).restrict A).map (φ ∘ (coordinates T ∘ P.z)) =
    P.M t A • Measure.pi (fun p : T => uniformOn (univ : Set (ZMod (q p))))
  rw [← Measure.map_map hφ ((measurable_coordinates T).comp P.measurable_z),
    hcoord, Measure.map_smul _ hφ.aemeasurable, ← hproject,
    Measure.map_map hφ (measurable_coordinates T), hcomp, hprod]

end CoordinateLaws

end
end OrdinaryV89.CodingInvariant
