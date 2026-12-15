import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTransport
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivision
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

namespace OrdinaryV89.CodingTransport

open CodingModelSpec CodingRawSpec CodingInvariantSpec CodingTransportSpec

noncomputable section

universe v w
variable {Ω : Type v} [mΩ : MeasurableSpace Ω]

open private coordinates phaseOfCoordinates measurable_phaseOfCoordinates phaseOfCoordinates_eval
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant
open private inverse_preserving from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

private theorem le_aeClosure (μ : Measure Ω) (m : MeasurableSpace Ω) :
    m ≤ (@aeClosure Ω mΩ) μ m :=
  fun A hA => ⟨A, hA, Filter.EventuallyEq.rfl⟩

private theorem closure_le {μ : Measure Ω} {m n : MeasurableSpace Ω}
    (h : m ≤ (@aeClosure Ω mΩ) μ n) : (@aeClosure Ω mΩ) μ m ≤ (@aeClosure Ω mΩ) μ n := by
  rintro A ⟨B, hB, hAB⟩
  obtain ⟨C, hC, hBC⟩ := h B hB
  exact ⟨C, hC, hAB.trans hBC⟩

private theorem closure_sup {μ : Measure Ω} {m n m' n' : MeasurableSpace Ω}
    (hm : m ≤ (@aeClosure Ω mΩ) μ m') (hn : n ≤ (@aeClosure Ω mΩ) μ n') :
    (@aeClosure Ω mΩ) μ (m ⊔ n) ≤ (@aeClosure Ω mΩ) μ (m' ⊔ n') := by
  let _ : MeasurableSpace Ω := mΩ
  apply @closure_le Ω mΩ μ
  exact sup_le (hm.trans (closure_le (le_sup_left.trans (le_aeClosure _ _))))
    (hn.trans (closure_le (le_sup_right.trans (le_aeClosure _ _))))

theorem smoothPhase : smoothPhaseStatement := by
  intro Ω mΩ P a R ha
  let : NeZero a.val := ⟨a.property.ne'⟩
  let T : Set Nat.Primes := {p | (p.val : ℝ) ≤ R}
  have hdiv (p : a.val.primeFactors) : ProfiniteInt.primeIndex p ∈ T :=
    ha _ (Nat.dvd_of_mem_primeFactors p.property)
  have hC : Measurable[P.lowPrimeInformation R]
      (coordinates T ∘ P.z) := by
    refine @Measurable.of_eval _ _ _ (P.lowPrimeInformation R) _ _ (fun p => ?_)
    change Measurable[P.lowPrimeInformation R] (fun x => P.z x p.val)
    exact Measurable.of_comap_le (le_sup_of_le_right (le_iSup
      (fun q : {q : Nat.Primes // (q.val : ℝ) ≤ R} =>
        MeasurableSpace.comap (fun x => P.z x q.val) inferInstance) p))
  have h := (measurable_phaseOfCoordinates T a.val hdiv).comp hC
  have heq : phaseOfCoordinates T a.val hdiv ∘ (coordinates T ∘ P.z) =
      stepPhase P a.val := funext (fun x => phaseOfCoordinates_eval T a.val hdiv (P.z x))
  rw [heq] at h
  have hh := h (measurableSet_singleton (0 : ZMod a.val))
  convert hh using 1
  ext x
  change ProfiniteInt.residue a.val (P.z x) = 0 ↔ -ProfiniteInt.residue a.val (P.z x) = 0
  exact neg_eq_zero.symm

private theorem restrict_scale_law {K : Type w} [mK : MeasurableSpace K]
    {μ : Measure Ω} {m : MeasurableSpace Ω} {W : Ω → K} {κ : Ω → Measure K}
    {C : Set Ω} (hC : @MeasurableSet Ω mΩ C) (hmC : MeasurableSet[m] C) (c : ℝ≥0∞)
    (hκ : @IsConditionalLaw Ω mΩ K mK μ m W κ) :
    @IsConditionalLaw Ω mΩ K mK (c • μ.restrict C) m W κ := by
  let _ : MeasurableSpace Ω := mΩ
  refine ⟨hκ.1, fun B hB => ⟨(hκ.2 B hB).1, fun A hA => ?_⟩⟩
  have h := (hκ.2 B hB).2 (A ∩ C) (hA.inter hmC)
  rw [Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_restrict' hC,
    h, Measure.smul_apply, Measure.restrict_apply' hC, inter_right_comm]

theorem cutoffLaw : cutoffLawStatement := by
  intro Ω mΩ K mK P s t m W κ hst hm hκ
  let _ : MeasurableSpace Ω := mΩ
  let C := @PrefixData.cutoffEvent Ω mΩ P s
  have hC : @MeasurableSet Ω mΩ C := P.measurable_u (measurableSet_Iic (a := s.val))
  have hIC : MeasurableSet[@PrefixData.invariant Ω mΩ P] C := by
    change MeasurableSet[@PrefixData.invariant Ω mΩ P] (P.u ⁻¹' Iic s.val)
    exact (@CodingInvariant.invariantTime Ω mΩ P) measurableSet_Iic
  have hmC : MeasurableSet[m] C := hm C hIC
  have hD : P.M s = ENNReal.ofReal (t.val / s.val) • (P.M t).restrict C :=
    @CodingRaw.prefixDensity Ω mΩ P s t hst
  change @IsConditionalLaw Ω mΩ K mK (P.M s) m W κ
  rw [hD]
  exact @restrict_scale_law Ω mΩ K mK (P.M t) m W κ C hC hmC _ hκ

theorem simultaneousTests : simultaneousTestsStatement := by
  intro Ω mΩ ι K hι mK J hJ μ f κ κ' g V sign hκ hs
  filter_upwards [hκ] with x hx i
  change κ' x = κ (f x) at hx
  rw [hx]
  refine ⟨rfl, ?_⟩
  rcases hs i with h | h
  · simp [h]
  · classical
    rw [h]
    unfold squaredRisk
    apply Finset.sum_congr rfl
    intro j _
    simp only [neg_one_mul, integral_neg, neg_div]
    congr 1
    funext k
    ring

/-- Convert the joint-law disintegration used upstream to event tests on the
conditioning field. This also applies with a completed ambient measure. -/
theorem conditionalLaw_of_disintegration {K : Type w} [mK : MeasurableSpace K]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {W : Ω → K} (hW : @AEMeasurable Ω K mK mΩ W μ)
    (κ : @Kernel Ω K m mK) [IsMarkovKernel κ]
    (hκ : @ApDisintegration.Specs.Disintegrates Ω Ω K mΩ m mK μ id W κ) :
    @IsConditionalLaw Ω mΩ K mK μ m W κ := by
  let _ : MeasurableSpace Ω := mΩ
  have hId : @Measurable Ω Ω mΩ m id :=
    Measurable.of_comap_le (MeasurableSpace.comap_id.trans_le hm)
  let μm := @Measure.map Ω Ω mΩ m id μ
  have : IsFiniteMeasure μm := @Measure.isFiniteMeasure_map Ω Ω m mΩ μ _ id
  refine ⟨fun _ => inferInstance, fun B hB => ⟨κ.measurable_coe hB, fun A hA => ?_⟩⟩
  have h := congrArg (fun ρ : @Measure (Ω × K) (m.prod mK) => ρ (A ×ˢ B)) hκ
  change (μm ⊗ₘ κ) (A ×ˢ B) =
    (@Measure.map Ω (Ω × K) mΩ (m.prod mK) (fun x => (id x, W x)) μ) (A ×ˢ B) at h
  rw [Measure.compProd_apply_prod hA hB] at h
  have hInt : (∫⁻ x in A, κ x B ∂μm) = ∫⁻ x in A, κ x B ∂μ := by
    unfold μm
    rw [@Measure.restrict_map Ω Ω mΩ m μ id hId A hA]
    exact @lintegral_map Ω Ω mΩ m (μ.restrict A) (fun x => κ x B) id (κ.measurable_coe hB) hId
  have hJoint : @AEMeasurable Ω (Ω × K) (m.prod mK) mΩ (fun x => (id x, W x)) μ :=
    @AEMeasurable.prodMk Ω Ω K mΩ m mK μ id W (@Measurable.aemeasurable Ω Ω mΩ m id μ hId) hW
  rw [hInt, Measure.map_apply_of_aemeasurable hJoint (hA.prod hB)] at h
  exact h

private theorem map_restrict_null {μ ν : Measure Ω} {f : Ω → Ω}
    (hf : MeasurePreserving f μ ν) {A : Set Ω} (hA : NullMeasurableSet A ν) :
    (μ.restrict (f ⁻¹' A)).map f = ν.restrict A := by
  obtain ⟨B, hB, hAB⟩ := hA
  rw [Measure.restrict_congr_set (hf.quasiMeasurePreserving.preimage_ae_eq hAB),
    Measure.restrict_congr_set hAB, ← Measure.restrict_map hf.measurable hB, hf.map_eq]

theorem transportLaw : transportLawStatement := by
  intro Ω mΩ K J mK mJ μ ν m n f V W κ hf hn heq hκ hV hW
  let nV := withObservation n V
  let mV := withObservation m (V ∘ f)
  let _ : MeasurableSpace Ω := mΩ
  have hnv : nV ≤ (@aeClosure Ω mΩ) ν mΩ := sup_le hn (by
    rintro A ⟨C, hC, rfl⟩
    exact hV hC)
  have heqV : (@aeClosure Ω mΩ) μ mV = (@aeClosure Ω mΩ) μ (nV.comap f) := by
    simp only [nV, mV, withObservation, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    exact le_antisymm
      (closure_sup (heq ▸ le_aeClosure μ m) (le_aeClosure _ _))
      (closure_sup (heq.symm ▸ le_aeClosure μ (n.comap f)) (le_aeClosure _ _))
  refine ⟨fun x => hκ.1 (f x), fun B hB => ?_⟩
  obtain ⟨hκB, htest⟩ := hκ.2 B hB
  have hread : Measurable[nV.comap f] (fun x => κ (f x) B) :=
    hκB.comp (Measurable.of_comap_le le_rfl)
  refine ⟨heqV ▸ hread.mono (le_aeClosure _ _) le_rfl, fun A hA => ?_⟩
  rw [heqV] at hA
  obtain ⟨_, ⟨C, hC, rfl⟩, hAC⟩ := hA
  have hCn := hnv C hC
  have hAEm : AEMeasurable (fun x => κ x B) ν :=
    (show NullMeasurable (fun x => κ x B) ν from fun _ hD => hnv _ (hκB hD)).aemeasurable
  change (∫⁻ x in A, κ (f x) B ∂μ) = μ (A ∩ f ⁻¹' (W ⁻¹' B))
  have hmap := map_restrict_null hf hCn
  have hfun : AEMeasurable (fun x => κ x B) ((μ.restrict (f ⁻¹' C)).map f) := by
    rw [hmap]
    exact hAEm.mono_measure Measure.restrict_le_self
  calc
    _ = ∫⁻ x in f ⁻¹' C, κ (f x) B ∂μ := setLIntegral_congr hAC
    _ = ∫⁻ x in C, κ x B ∂ν := by
      rw [← hmap]
      exact (lintegral_map' hfun hf.measurable.aemeasurable).symm
    _ = ν (C ∩ W ⁻¹' B) := htest C hC
    _ = μ (f ⁻¹' (C ∩ W ⁻¹' B)) := (hf.measure_preimage (hCn.inter (hW hB))).symm
    _ = _ := measure_congr (hAC.inter Filter.EventuallyEq.rfl).symm

private theorem shiftQMP (P : PrefixData Ω) : QuasiMeasurePreserving P.S P.reference P.reference :=
  (CodingRaw.shiftRaw P).quasiMeasurePreserving.mono (CodingRaw.nullEquivalence P).2
    (CodingRaw.nullEquivalence P).1

private theorem shiftSymmQMP (P : PrefixData Ω) :
    QuasiMeasurePreserving P.S.symm P.reference P.reference :=
  (MeasurePreserving.symm P.S (CodingRaw.shiftRaw P)).quasiMeasurePreserving.mono
    (CodingRaw.nullEquivalence P).2 (CodingRaw.nullEquivalence P).1

private theorem invariant_saturated (P : PrefixData Ω) {A B : Set Ω}
    (hB : MeasurableSet[P.invariant] B) (h : A =ᵐ[P.reference] B) :
    MeasurableSet[P.invariant] A :=
  ⟨hB.1.congr h.symm, ((shiftQMP P).preimage_ae_eq h).trans (hB.2.trans h.symm)⟩

private theorem shift_invariant_comap (P : PrefixData Ω) :
    P.invariant.comap (P.S : Ω → Ω) = P.invariant := by
  apply le_antisymm
  · rintro _ ⟨B, hB, rfl⟩
    exact invariant_saturated P hB hB.2
  · intro A hA
    have hpre := (shiftSymmQMP P).preimage_ae_eq hA.2
    have h : A =ᵐ[P.reference] (P.S.symm : Ω → Ω) ⁻¹' A := by
      simpa [← preimage_comp, Function.comp_def] using hpre
    refine ⟨(P.S.symm : Ω → Ω) ⁻¹' A, invariant_saturated P hA h.symm, ?_⟩
    simp [← preimage_comp, Function.comp_def]

private theorem coordinate_comap (P : PrefixData Ω) (p : Nat.Primes) (f : Ω → Ω)
    (g : PrimeIntegers p → PrimeIntegers p) (hg : MeasurableEmbedding g)
    (heq : ∀ x, P.z (f x) p = g (P.z x p)) :
    (MeasurableSpace.comap (fun x => P.z x p) inferInstance).comap f =
      MeasurableSpace.comap (fun x => P.z x p) inferInstance := by
  rw [MeasurableSpace.comap_comp, show (fun x => P.z x p) ∘ f = g ∘ (fun x => P.z x p)
    from funext heq, ← MeasurableSpace.comap_comp, hg.comap_eq]

private theorem shift_low_comap (P : PrefixData Ω) (R : ℝ) :
    (P.lowPrimeInformation R).comap (P.S : Ω → Ω) = P.lowPrimeInformation R := by
  conv_lhs =>
    unfold PrefixData.lowPrimeInformation
    rw [MeasurableSpace.comap_sup, shift_invariant_comap, MeasurableSpace.comap_iSup]
  congr 1
  apply iSup_congr
  intro p
  exact coordinate_comap P p.val P.S (fun x => x + 1)
    ((continuous_id.add continuous_const).isClosedEmbedding
      (fun _ _ h => add_right_cancel h)).measurableEmbedding
    (fun x => congrFun (P.shift_z x) p.val)

omit mΩ in
private theorem perm_comap_zpow {m : MeasurableSpace Ω} (e : Equiv.Perm Ω)
    (h : m.comap e = m) (i : ℤ) : m.comap (e ^ i : Equiv.Perm Ω) = m := by
  have hnat (k : ℕ) : m.comap (e ^ k : Equiv.Perm Ω) = m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Equiv.Perm.coe_mul, ← MeasurableSpace.comap_comp, ih, h]
  obtain ⟨k, rfl | rfl⟩ := i.eq_nat_or_neg
  · simpa using hnat k
  · rw [zpow_neg, zpow_natCast]
    calc
      m.comap (↑(e ^ k)⁻¹ : Ω → Ω) = (m.comap (e ^ k : Equiv.Perm Ω)).comap
          (↑(e ^ k)⁻¹ : Ω → Ω) := congrArg _ (hnat k).symm
      _ = m := by
        rw [MeasurableSpace.comap_comp, show (↑(e ^ k) : Ω → Ω) ∘ (↑(e ^ k)⁻¹ : Ω → Ω) = id
          from funext (Equiv.apply_symm_apply (e ^ k)), MeasurableSpace.comap_id]

theorem shiftInformation : shiftInformationStatement := by
  intro Ω mΩ P i R
  exact ⟨perm_comap_zpow P.S.toEquiv (shift_invariant_comap P) i,
    perm_comap_zpow P.S.toEquiv (shift_low_comap P R) i⟩

private theorem iterate_z (P : PrefixData Ω) (j : ℕ) (x : Ω) :
    P.z ((P.S : Ω → Ω)^[j] x) = P.z x + j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', P.shift_z, ih, Nat.cast_succ, add_assoc]

private theorem iterate_phase (P : PrefixData Ω) (a : ℕ+) (j : ℕ) (x : Ω) :
    ((P.S : Ω → Ω)^[j] x) ∈ P.phase a ↔
      let : NeZero a.val := ⟨a.property.ne'⟩
      stepPhase P a.val x = (j : ZMod a.val) := by
  let : NeZero a.val := ⟨a.property.ne'⟩
  change ProfiniteInt.residue a.val (P.z ((P.S : Ω → Ω)^[j] x)) = 0 ↔
    -ProfiniteInt.residue a.val (P.z x) = (j : ZMod a.val)
  rw [iterate_z, map_add, map_natCast]
  exact eq_neg_iff_add_eq_zero.symm.trans neg_eq_iff_eq_neg.symm

private theorem inverse_after_dilation (P : PrefixModel Ω) (a : ℕ+) :
    inverse P.toPrefixData a (P.dilationInverse a) ∘ P.D a =ᵐ[P.toPrefixData.reference] id := by
  filter_upwards [(P.dilationInverse a).left_inverse] with x hx
  obtain ⟨hx, he⟩ := hx
  simpa only [Function.comp_apply, id_eq, inverse, dite_eq_left hx] using he

private theorem dilation_after_inverse (P : PrefixModel Ω) (a : ℕ+) :
    P.D a ∘ inverse P.toPrefixData a (P.dilationInverse a)
        =ᵐ[P.toPrefixData.reference.restrict (P.toPrefixData.phase a)] id := by
  filter_upwards [(P.dilationInverse a).right_inverse,
    ae_restrict_mem (CodingModel.measurable_phase P.toPrefixData a)] with y hy hE
  simpa only [Function.comp_apply, id_eq, inverse, dite_eq_left hE] using hy hE

theorem phaseDescent : phaseDescentStatement := by
  intro Ω mΩ P a t j hj
  dsimp only
  let Q := P.toPrefixData
  let T := scaleCutoff a t
  let recenter := (Q.S : Ω → Ω)^[j]
  let E := Q.phase a
  have hE : MeasurableSet E := CodingModel.measurable_phase Q a
  have hp := (Q.shift_preserves T).iterate j
  have hpre : recenter ⁻¹' E = {x | stepPhase Q a.val x = (j : ZMod a.val)} :=
    Set.ext (iterate_phase Q a j)
  have hshift : MeasurePreserving recenter (cond (Q.M T) (recenter ⁻¹' E))
      (cond (Q.M T) E) := by
    refine ⟨hp.measurable, ?_⟩
    have hm : Q.M T (recenter ⁻¹' E) = Q.M T E := hp.measure_preimage hE.nullMeasurableSet
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, hm, Measure.map_smul, ← Measure.restrict_map hp.measurable hE, hp.map_eq]
    exact hp.measurable.aemeasurable
  have hInv := inverse_preserving Q a (P.dilation_law a) (P.dilationInverse a)
  have hi : MeasurePreserving (inverse Q a (P.dilationInverse a))
      (cond (Q.M T) E) (Q.M t) := by
    refine ⟨hInv.measurable, ?_⟩
    have hh := (CodingModel.prefix_absolutelyContinuous Q t).ae_le (inverse_after_dilation P a)
    rw [← P.dilation_law a t, Measure.map_map hInv.measurable (Q.measurable_D a),
      Measure.map_congr hh, Measure.map_id]
  change MeasurePreserving recenter (ProbabilityTheory.cond (Q.M T) _) _ ∧
    MeasurePreserving _ (ProbabilityTheory.cond (Q.M T) _) _
  rw [← hpre]
  exact ⟨hshift, hi.comp hshift⟩

private theorem phase_period (P : PrefixData Ω) (a : ℕ+) :
    (P.S : Ω → Ω)^[a.val] ⁻¹' P.phase a = P.phase a := by
  let : NeZero a.val := ⟨a.property.ne'⟩
  ext x
  exact (iterate_phase P a a.val x).trans
    (by simp [stepPhase, PrefixData.phase, ProfiniteInt.Divides])

set_option maxHeartbeats 750000 in
theorem phaseInvariant : phaseInvariantStatement := by
  intro Ω mΩ P a A
  classical
  let E := P.phase a
  let μ := P.reference
  let S : Ω → Ω := P.S
  have hE : MeasurableSet E := CodingModel.measurable_phase P a
  have hperiod : S^[a.val] ⁻¹' E = E := phase_period P a
  have hp := ((shiftQMP P).iterate a.val).restrict
    (show MapsTo (S^[a.val]) E E from fun x hx => (show x ∈ S^[a.val] ⁻¹' E by rwa [hperiod]))
  constructor
  · rintro ⟨hA, hSA⟩
    obtain ⟨B, hB, hBA, hpB⟩ := hp.exists_preimage_eq_of_preimage_ae hA hSA
    let C := B ∩ E
    let U := ⋃ i : Fin a.val, S^[i.val] ⁻¹' C
    have hC : MeasurableSet C := hB.inter hE
    have hpC : S^[a.val] ⁻¹' C = C := by
      rw [show C = B ∩ E from rfl, preimage_inter, hpB, hperiod]
    have hSU : S ⁻¹' U = U := by
      ext x
      simp only [U, mem_preimage, mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        have hh : S^[i.val + 1] x ∈ C := by rwa [Function.iterate_succ_apply]
        by_cases h : i.val + 1 < a.val
        · exact ⟨⟨i.val + 1, h⟩, hh⟩
        · have he : i.val + 1 = a.val := by omega
          rw [he] at hh
          exact ⟨⟨0, a.property⟩, by simpa using (show x ∈ C from hpC ▸ hh)⟩
      · rintro ⟨i, hi⟩
        by_cases h : i.val = 0
        · have hx : x ∈ C := by simpa [h] using hi
          have hh : S^[a.val] x ∈ C := show x ∈ S^[a.val] ⁻¹' C by rwa [hpC]
          refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
          rw [← Function.iterate_succ_apply]
          change S^[a.val - 1 + 1] x ∈ C
          rw [show a.val - 1 + 1 = a.val by omega]
          exact hh
        · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
          rw [← Function.iterate_succ_apply]
          change S^[i.val - 1 + 1] x ∈ C
          rw [show i.val - 1 + 1 = i.val by omega]
          exact hi
    have hU : MeasurableSet U := MeasurableSet.iUnion (fun i : Fin a.val =>
      ((shiftQMP P).iterate i.val).measurable hC)
    have hUI : MeasurableSet[P.invariant] U :=
      ⟨hU.nullMeasurableSet, Filter.EventuallyEq.of_eq hSU⟩
    refine ⟨U, hUI, ?_⟩
    filter_upwards [hBA, ae_restrict_mem hE] with x hx hxE
    apply propext
    constructor
    · intro h
      have hc : x ∈ C := ⟨by rwa [hx], hxE⟩
      exact mem_iUnion.mpr ⟨⟨0, a.property⟩, by simpa using hc⟩
    · intro hxU
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      let : NeZero a.val := ⟨a.property.ne'⟩
      have hd : (i.val : ZMod a.val) = 0 := by
        have ht := (iterate_phase P a i.val x).mp hi.2
        have hz := (iterate_phase P a 0 x).mp (by simpa using hxE)
        exact ht.symm.trans (hz.trans Nat.cast_zero)
      have hi0 : i.val = 0 :=
        Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hd) i.isLt
      have hb : x ∈ B := by simpa [hi0] using hi.1
      rwa [hx] at hb
  · rintro ⟨B, hB, hAB⟩
    have hBB := (shiftQMP P).preimage_iterate_ae_eq a.val hB.2
    have hAC : NullMeasurableSet A (μ.restrict E) :=
      (hB.1.mono Measure.restrict_le_self).congr hAB.symm
    have hBC : S^[a.val] ⁻¹' B =ᵐ[μ.restrict E] B := ae_restrict_of_ae hBB
    exact ⟨hAC, (hp.preimage_ae_eq hAB).trans (hBC.trans hAB.symm)⟩

private theorem inverse_intertwines (P : PrefixModel Ω) (a : ℕ+) :
    let Q := P.toPrefixData
    let g := inverse Q a (P.dilationInverse a)
    g ∘ (Q.S : Ω → Ω)^[a.val] =ᵐ[Q.reference.restrict (Q.phase a)] (Q.S : Ω → Ω) ∘ g := by
  dsimp only
  let Q := P.toPrefixData
  let g := inverse Q a (P.dilationInverse a)
  have hg := (CodingRaw.inverseNonsingular Q a (P.dilation_law a) (P.dilationInverse a)).2
  have hh := (shiftQMP Q).comp hg
  have hl := hh.ae_eq_comp (inverse_after_dilation P a)
  filter_upwards [hl, dilation_after_inverse P a] with y hy hr
  change g (P.D a (Q.S (g y))) = Q.S (g y) at hy
  change P.D a (g y) = y at hr
  rw [show P.D a (Q.S (g y)) = (Q.S : Ω → Ω)^[a.val] (P.D a (g y))
    from congrFun (P.dilate_shift a) (g y), hr] at hy
  exact hy

private theorem ae_preimage_congr {μ : Measure Ω} {f g : Ω → Ω}
    (h : f =ᵐ[μ] g) (A : Set Ω) : f ⁻¹' A =ᵐ[μ] g ⁻¹' A :=
  h.mono fun _ hx => by simp only [mem_preimage, hx]

private theorem closure_invariant_sup (P : PrefixData Ω) (m : MeasurableSpace Ω)
    (hm : @PrefixData.invariant Ω mΩ P ≤ m) :
    (@aeClosure Ω mΩ) (@PrefixData.reference Ω mΩ P) m = m := by
  let _ : MeasurableSpace Ω := mΩ
  refine le_antisymm ?_ (le_aeClosure _ _)
  rintro A ⟨B, hB, hAB⟩
  have hAB' : A \ B =ᵐ[P.reference] (∅ : Set Ω) := by
    filter_upwards [hAB] with x hx
    simp [hx]
  have hBA' : B \ A =ᵐ[P.reference] (∅ : Set Ω) := by
    filter_upwards [hAB] with x hx
    simp [hx]
  have h1 : MeasurableSet[m] (A \ B) :=
    hm _ (invariant_saturated P (@MeasurableSet.empty Ω P.invariant) hAB')
  have h2 : MeasurableSet[m] (B \ A) :=
    hm _ (invariant_saturated P (@MeasurableSet.empty Ω P.invariant) hBA')
  have he : A = (A \ B) ∪ (B \ (B \ A)) := by ext x; simp; tauto
  rw [he]
  exact h1.union (hB.diff h2)

private theorem transfer_closure {μ ν : Measure Ω} {m n : MeasurableSpace Ω}
    {f g : Ω → Ω} (hg : @QuasiMeasurePreserving Ω Ω mΩ mΩ g ν μ)
    (hr : f ∘ g =ᵐ[ν] id)
    (h : (@aeClosure Ω mΩ) μ (n.comap f) = (@aeClosure Ω mΩ) μ m) :
    (@aeClosure Ω mΩ) ν (m.comap g) = (@aeClosure Ω mΩ) ν n := by
  let _ : MeasurableSpace Ω := mΩ
  refine le_antisymm (closure_le ?_) (closure_le ?_)
  · rintro _ ⟨A, hA, rfl⟩
    have hA' : MeasurableSet[(@aeClosure Ω mΩ) μ (n.comap f)] A :=
      h.symm ▸ (@le_aeClosure Ω mΩ μ m A hA)
    obtain ⟨_, ⟨B, hB, rfl⟩, hAB⟩ := hA'
    refine ⟨B, hB, (hg.preimage_ae_eq hAB).trans ?_⟩
    exact ae_preimage_congr hr B
  · intro B hB
    have hB' : MeasurableSet[(@aeClosure Ω mΩ) μ m] (f ⁻¹' B) :=
      h ▸ (@le_aeClosure Ω mΩ μ (n.comap f) _ ⟨B, hB, rfl⟩)
    obtain ⟨A, hA, hBA⟩ := hB'
    exact ⟨g ⁻¹' A, ⟨A, hA, rfl⟩,
      (ae_preimage_congr hr B).symm.trans (hg.preimage_ae_eq hBA)⟩

set_option maxHeartbeats 700000 in
theorem dilationInformation : dilationInformationStatement := by
  intro Ω mΩ P a R
  dsimp only
  let Q := P.toPrefixData
  let μ := Q.reference
  let ν := μ.restrict (Q.phase a)
  let f := P.D a
  let g := inverse Q a (P.dilationInverse a)
  let I := @PrefixData.invariant Ω mΩ Q
  let L := @PrefixData.lowPrimeInformation Ω mΩ Q R
  let _ : MeasurableSpace Ω := mΩ
  have hraw : MeasurePreserving f (raw Q) ((raw Q).restrict (Q.phase a)) :=
    ⟨Q.measurable_D a, (CodingRaw.dilationLaw Q a).mpr (P.dilation_law a)⟩
  have hf : QuasiMeasurePreserving f μ ν := hraw.quasiMeasurePreserving.mono
    (CodingRaw.nullEquivalence Q).2 ((CodingRaw.nullEquivalence Q).1.restrict _)
  have hg : QuasiMeasurePreserving g ν μ :=
    (CodingRaw.inverseNonsingular Q a (P.dilation_law a) (P.dilationInverse a)).2
  have hI : (@aeClosure Ω mΩ) μ (I.comap f) = I := by
    refine le_antisymm ?_ ?_
    · refine (@closure_le Ω mΩ μ _ I ?_).trans (le_of_eq (closure_invariant_sup Q I le_rfl))
      rintro _ ⟨B, hB, rfl⟩
      refine ⟨f ⁻¹' B, ?_, Filter.EventuallyEq.rfl⟩
      have hBphase := (phaseInvariant P.toPrefixData a B).mpr
        ⟨B, hB, Filter.EventuallyEq.rfl⟩
      refine ⟨hBphase.1.preimage hf, ?_⟩
      have hh := hf.preimage_ae_eq hBphase.2
      change (Q.S : Ω → Ω) ⁻¹' (f ⁻¹' B) =ᵐ[μ] f ⁻¹' B
      have hDS : f ∘ (Q.S : Ω → Ω) = (Q.S : Ω → Ω)^[a.val] ∘ f := Q.dilate_shift a
      simpa only [← preimage_comp, hDS] using hh
    · intro A hA
      have hAg : CodingTransportSpec.phaseInvariant Q a (g ⁻¹' A) := by
        refine ⟨hA.1.preimage hg, ?_⟩
        exact (ae_preimage_congr (inverse_intertwines P a) A).trans (hg.preimage_ae_eq hA.2)
      obtain ⟨B, hB, hAB⟩ := (phaseInvariant Q a _).mp hAg
      have hh : f ⁻¹' (g ⁻¹' A) =ᵐ[μ] f ⁻¹' B := hf.preimage_ae_eq hAB
      have hAA : f ⁻¹' (g ⁻¹' A) =ᵐ[μ] A := ae_preimage_congr (inverse_after_dilation P a) A
      exact ⟨f ⁻¹' B, ⟨B, hB, rfl⟩, hAA.symm.trans hh⟩
  let N := ⨆ p : {p : Nat.Primes // (p.val : ℝ) ≤ R},
    MeasurableSpace.comap (fun x => Q.z x p.val) inferInstance
  let _ : MeasurableSpace Ω := mΩ
  have hN : N.comap f = N := by
    unfold N
    rw [MeasurableSpace.comap_iSup]
    apply iSup_congr
    intro p
    exact @coordinate_comap Ω mΩ Q p.val f (fun x => (a.val : PrimeIntegers p.val) * x)
      ((continuous_const.mul continuous_id).isClosedEmbedding
        (fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr a.property.ne') h)).measurableEmbedding
      (fun x => congrFun (Q.dilate_z a x) p.val)
  have hLcl : (@aeClosure Ω mΩ) μ L = L :=
    @closure_invariant_sup Ω mΩ Q L (show I ≤ I ⊔ N from le_sup_left)
  have hLaux : (@aeClosure Ω mΩ) μ (L.comap f) = (@aeClosure Ω mΩ) μ L := by
    change (@aeClosure Ω mΩ) μ ((I ⊔ N).comap f) = (@aeClosure Ω mΩ) μ (I ⊔ N)
    rw [MeasurableSpace.comap_sup, hN]
    have hleft : I.comap f ≤ (@aeClosure Ω mΩ) μ I :=
      (@le_aeClosure Ω mΩ μ _).trans
        (le_of_eq (hI.trans (@closure_invariant_sup Ω mΩ Q I le_rfl).symm))
    have hright : I ≤ (@aeClosure Ω mΩ) μ (I.comap f) := le_of_eq hI.symm
    exact le_antisymm (@closure_sup Ω mΩ μ _ _ _ _ hleft (@le_aeClosure Ω mΩ μ N))
      (@closure_sup Ω mΩ μ _ _ _ _ hright (@le_aeClosure Ω mΩ μ N))
  refine ⟨hI, hLaux.trans hLcl, ?_, ?_⟩
  · exact @transfer_closure Ω mΩ μ ν I I f g hg (@dilation_after_inverse Ω mΩ P a)
      (hI.trans (@closure_invariant_sup Ω mΩ Q I le_rfl).symm)
  · exact @transfer_closure Ω mΩ μ ν L L f g hg (@dilation_after_inverse Ω mΩ P a) hLaux

private theorem closure_comap {μ ν : Measure Ω} {f : Ω → Ω}
    (hf : QuasiMeasurePreserving f μ ν) (m : MeasurableSpace Ω) :
    (@aeClosure Ω mΩ) μ (((@aeClosure Ω mΩ) ν m).comap f) =
      (@aeClosure Ω mΩ) μ (m.comap f) := by
  let _ : MeasurableSpace Ω := mΩ
  refine le_antisymm (closure_le ?_) (closure_le ?_)
  · rintro _ ⟨A, ⟨B, hB, hAB⟩, rfl⟩
    exact ⟨f ⁻¹' B, ⟨B, hB, rfl⟩, hf.preimage_ae_eq hAB⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact ⟨f ⁻¹' A, ⟨A, le_aeClosure ν m A hA, rfl⟩, Filter.EventuallyEq.rfl⟩

private theorem closure_const_observation {J : Type w} [MeasurableSpace J] {V : Ω → J}
    {μ : Measure Ω} {j : J} (hV : V =ᵐ[μ] (fun _ => j)) (m : MeasurableSpace Ω) :
    (@aeClosure Ω mΩ) μ (m ⊔ MeasurableSpace.comap V inferInstance) =
      (@aeClosure Ω mΩ) μ m := by
  let _ : MeasurableSpace Ω := mΩ
  refine le_antisymm (closure_le (sup_le (le_aeClosure _ _) ?_))
    (closure_le (le_sup_left.trans (le_aeClosure _ _)))
  rintro _ ⟨B, hB, rfl⟩
  classical
  by_cases h : j ∈ B
  · refine ⟨univ, @MeasurableSet.univ Ω m, ?_⟩
    filter_upwards [hV] with x hx using by simp [hx, h]
  · refine ⟨∅, @MeasurableSet.empty Ω m, ?_⟩
    filter_upwards [hV] with x hx using by simp [hx, h]

set_option maxHeartbeats 700000 in
theorem phaseInformation : phaseInformationStatement := by
  intro Ω mΩ P a t j hj R
  dsimp only
  let Q := P.toPrefixData
  let : NeZero a.val := ⟨a.property.ne'⟩
  let phaseValue := stepPhase Q a.val
  let E := {x | phaseValue x = (j : ZMod a.val)}
  let μ := ProbabilityTheory.cond (Q.M (scaleCutoff a t)) E
  let ν := Q.reference.restrict (Q.phase a)
  let S := (Q.S : Ω → Ω)^[j]
  let g := inverse Q a (P.dilationInverse a)
  let L := @PrefixData.lowPrimeInformation Ω mΩ Q R
  let _ : MeasurableSpace Ω := mΩ
  have hE : S ⁻¹' Q.phase a = E := Set.ext (iterate_phase Q a j)
  have hμE : μ ≪ (Q.M (scaleCutoff a t)).restrict E := Measure.smul_absolutelyContinuous
  have hS : QuasiMeasurePreserving S μ ν :=
    (((shiftQMP Q).iterate j).restrict
      (show MapsTo S E (Q.phase a) from fun x hx => show x ∈ S ⁻¹' Q.phase a by rwa [hE])).mono_left
      (hμE.trans ((CodingModel.prefix_absolutelyContinuous Q _).restrict E))
  have hV : phaseValue =ᵐ[μ] fun _ => (j : ZMod a.val) := by
    apply hμE.ae_le
    have hphase : Measurable phaseValue := ((ProfiniteInt.continuous_residue a.val).measurable.comp
      Q.measurable_z).neg
    have hEm : MeasurableSet E := hphase (measurableSet_singleton (j : ZMod a.val))
    exact ae_restrict_mem hEm
  have hL : L.comap S = L := by
    have h := (@shiftInformation Ω mΩ Q (j : ℤ) R).2
    change (Q.lowPrimeInformation R).comap ((Q.S.toEquiv : Ω → Ω)^[j]) = Q.lowPrimeInformation R
    simpa only [zpow_natCast, ← Equiv.Perm.iterate_eq_pow] using h
  have hLg : (@aeClosure Ω mΩ) ν (L.comap g) = (@aeClosure Ω mΩ) ν L :=
    (@dilationInformation Ω mΩ P a R).2.2.2
  calc
    _ = (@aeClosure Ω mΩ) μ L := closure_const_observation hV L
    _ = (@aeClosure Ω mΩ) μ (L.comap S) := congrArg _ hL.symm
    _ = (@aeClosure Ω mΩ) μ (((@aeClosure Ω mΩ) ν L).comap S) := (closure_comap hS L).symm
    _ = (@aeClosure Ω mΩ) μ (((@aeClosure Ω mΩ) ν (L.comap g)).comap S) :=
      congrArg (fun m => (@aeClosure Ω mΩ) μ (m.comap S)) hLg.symm
    _ = (@aeClosure Ω mΩ) μ (L.comap (g ∘ S)) := by
      rw [closure_comap hS, MeasurableSpace.comap_comp]

end
end OrdinaryV89.CodingTransport
