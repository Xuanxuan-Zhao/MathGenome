import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDescent
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingCode
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

set_option linter.style.haveILetI false

namespace OrdinaryV89.CodingDescent

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingTransportSpec CodingDescentSpec

noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}

abbrev descend := @CodingDescentSpec.descend
abbrev rowMessage := @CodingDescentSpec.rowMessage
abbrev rowWord := @CodingDescentSpec.rowWord

open private closure_le le_aeClosure closure_const_observation
  iterate_z dilation_after_inverse from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport
open private divides_mul_iff from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds

private theorem scale_downstairs (D : Block P N) (p s : ℕ+) :
    scaleCutoff s (downstairsCutoff D p s) = scaleCutoff p D.T := by
  apply Subtype.ext
  have hs : (s.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.property.ne'
  change (s.val : ℝ) * ((p.val : ℝ) * D.T.val / s.val) = (p.val : ℝ) * D.T.val
  field_simp

private theorem phaseEvent_eq (P : PrefixModel Ω) (s : ℕ+) (j : Fin s.val) :
    letI : NeZero s.val := ⟨s.property.ne'⟩
    phaseEvent P s j = {x | CodingInvariantSpec.stepPhase P.toPrefixData s.val x =
      (j.val : ZMod s.val)} := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  ext x
  change CodingRowsSpec.phase s.val (P.z x) = j ↔
    -ProfiniteInt.residue s.val (P.z x) = (j.val : ZMod s.val)
  rw [← (ZMod.val_injective s.val).eq_iff, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
  exact Fin.ext_iff

private theorem measurable_phaseValue (P : PrefixModel Ω) (s : ℕ+) :
    letI : NeZero s.val := ⟨s.property.ne'⟩
    Measurable (fun x => CodingRowsSpec.phase s.val (P.z x)) := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  exact (measurable_of_countable (fun z : ZMod s.val => (⟨z.val, ZMod.val_lt z⟩ : Fin s.val))).comp
    (((ProfiniteInt.continuous_residue s.val).measurable.comp P.measurable_z).neg)

private theorem measurable_phaseEvent (P : PrefixModel Ω) (s : ℕ+) (j : Fin s.val) :
    MeasurableSet (phaseEvent P s j) :=
  measurable_phaseValue P s (measurableSet_singleton j)

private theorem phaseEvent_background (P : PrefixModel Ω) (N s : ℕ+) (j : Fin s.val) :
    MeasurableSet[background P N s] (phaseEvent P s j) := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  exact show MeasurableSet[background P N s] _ from
    (le_sup_right : MeasurableSpace.comap (fun x => CodingRowsSpec.phase s.val (P.z x))
      inferInstance ≤ background P N s) _ ⟨{j}, measurableSet_singleton j, rfl⟩

private theorem ae_phase (P : PrefixModel Ω) (s : ℕ+) (j : Fin s.val) (μ : Measure Ω) :
    ∀ᵐ x ∂cond μ (phaseEvent P s j), x ∈ phaseEvent P s j :=
  Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (measurable_phaseEvent P s j))

private theorem descend_eqOn (P : PrefixModel Ω) (s : ℕ+) (j : Fin s.val) :
    EqOn (descend P s) (descendAt P s j) (phaseEvent P s j) := by
  intro x hx
  exact congrArg (fun k => descendAt P s k x) hx

private theorem fixedLaw (D : Block P N) (p s : ℕ+) (j : Fin s.val) :
    MeasurePreserving (descendAt P s j)
      (cond (P.M (scaleCutoff p D.T)) (phaseEvent P s j))
      (P.M (downstairsCutoff D p s)) := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  rw [phaseEvent_eq, ← scale_downstairs D p s]
  exact (CodingTransport.phaseDescent P s (downstairsCutoff D p s) j.val j.isLt).2

private theorem measurable_descend (D : Block P N) (p s : ℕ+) : Measurable (descend P s) := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  have h : Measurable (fun v : Fin s.val × Ω => descendAt P s v.1 v.2) :=
    measurable_from_prod_countable_right fun j => (fixedLaw D p s j).measurable
  change Measurable (fun x => descendAt P s (CodingRowsSpec.phase s.val (P.z x)) x)
  exact h.comp ((measurable_phaseValue P s).prodMk measurable_id)

theorem law (D : Block P N) (p s : ℕ+) : lawFor D p s := by
  intro j
  refine ⟨measurable_descend D p s, ?_⟩
  rw [Measure.map_congr ((ae_phase P s j _).mono fun x hx => descend_eqOn P s j hx)]
  exact (fixedLaw D p s j).map_eq

theorem density (D : Block P N) (p s : ℕ+) : densityFor D p s := by
  intro c hps hc
  have hs : (0 : ℝ) < s.val := Nat.cast_pos.mpr s.property
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property
  have hst : (downstairsCutoff D p s).val ≤ D.T.val := by
    apply (div_le_iff₀ hs).2
    exact mul_comm (p.val : ℝ) D.T.val ▸
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hps) D.T.property.le
  have hfrac : D.T.val / (downstairsCutoff D p s).val = (s.val : ℝ) / p.val := by
    change D.T.val / ((p.val : ℝ) * D.T.val / s.val) = (s.val : ℝ) / p.val
    field_simp [hp.ne', hs.ne', D.T.property.ne']
  have h := CodingRaw.prefixDensity P.toPrefixData (downstairsCutoff D p s) D.T hst
  rw [hfrac] at h
  refine ⟨h, ?_⟩
  rw [h]
  refine Measure.le_iff.mpr fun A _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).2 hc))
    (Measure.restrict_le_self A)

private theorem phase_mass_ne_zero (D : Block P N) (p s : ℕ+) (j : Fin s.val) :
    P.M (scaleCutoff p D.T) (phaseEvent P s j) ≠ 0 := by
  intro h
  have hm := (law D p s j).map_eq
  rw [cond_eq_zero_of_meas_eq_zero h, Measure.map_zero] at hm
  letI := P.probability (downstairsCutoff D p s)
  exact IsProbabilityMeasure.ne_zero _ hm.symm

private theorem ae_cond_phase (D : Block P N) (p s : ℕ+) (j : Fin s.val) :
    ae (cond (P.M (scaleCutoff p D.T)) (phaseEvent P s j)) =
      ae ((P.M (scaleCutoff p D.T)).restrict (phaseEvent P s j)) := by
  letI : IsProbabilityMeasure (P.M (scaleCutoff p D.T)) := P.probability _
  unfold ProbabilityTheory.cond
  exact Measure.ae_ennreal_smul_measure_eq (by simp [measure_ne_top]) _

private theorem ae_of_all_phases (P : PrefixModel Ω) (s : ℕ+) {μ : Measure Ω}
    {A : Ω → Prop} (hA : ∀ j : Fin s.val, ∀ᵐ x ∂μ.restrict (phaseEvent P s j), A x) :
    ∀ᵐ x ∂μ, A x := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  have h := ae_all_iff.mpr (fun j => (ae_restrict_iff' (measurable_phaseEvent P s j)).mp (hA j))
  filter_upwards [h] with x hx
  exact hx (CodingRowsSpec.phase s.val (P.z x)) rfl

private theorem phase_information (D : Block P N) (p s : ℕ+) (j : Fin s.val) :
    let μ := cond (P.M (scaleCutoff p D.T)) (phaseEvent P s j)
    aeClosure μ (background P N s) =
      aeClosure μ ((P.toPrefixData.lowPrimeInformation (N.val : ℝ)).comap (descend P s)) := by
  dsimp only
  let μ := cond (P.M (scaleCutoff p D.T)) (phaseEvent P s j)
  let L := @PrefixData.lowPrimeInformation Ω mΩ P.toPrefixData (N.val : ℝ)
  let _ : MeasurableSpace Ω := mΩ
  letI : NeZero s.val := ⟨s.property.ne'⟩
  have h := CodingTransport.phaseInformation P s (downstairsCutoff D p s)
    j.val j.isLt (N.val : ℝ)
  dsimp only at h
  rw [scale_downstairs D p s, ← phaseEvent_eq P s j] at h
  have hBg : aeClosure μ (background P N s) = aeClosure μ L :=
    closure_const_observation (show (fun x => CodingRowsSpec.phase s.val (P.z x)) =ᵐ[μ]
      (fun _ => j) from ae_phase P s j _) L
  have hStep : CodingInvariantSpec.stepPhase P.toPrefixData s.val =ᵐ[μ]
      (fun _ => (j.val : ZMod s.val)) := by
    filter_upwards [ae_phase P s j (P.M (scaleCutoff p D.T))] with x hx
    simpa only [phaseEvent_eq, mem_ofPred_eq] using hx
  rw [hBg, ← closure_const_observation hStep L, h]
  have heq : descend P s =ᵐ[μ] descendAt P s j :=
    (ae_phase P s j _).mono (fun x hx => descend_eqOn P s j hx)
  apply le_antisymm <;> apply closure_le
  · rintro _ ⟨A, hA, rfl⟩
    exact ⟨_, ⟨A, hA, rfl⟩, heq.symm.mono fun x hx => congrArg (fun y => y ∈ A) hx⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact ⟨_, ⟨A, hA, rfl⟩, heq.mono fun x hx => congrArg (fun y => y ∈ A) hx⟩

theorem information (D : Block P N) (p s : ℕ+) : informationFor D p s := by
  classical
  apply closure_le
  intro A hA
  have h (j : Fin s.val) :
      ∃ B, MeasurableSet[background P N s] B ∧
        A =ᵐ[(P.M (scaleCutoff p D.T)).restrict (phaseEvent P s j)] B := by
    obtain ⟨B, hB, hEq⟩ := (phase_information D p s j).symm.le _ (le_aeClosure _ _ A hA)
    exact ⟨B, hB, ae_cond_phase D p s j ▸ hEq⟩
  choose B hB hEq using h
  refine ⟨⋃ j, phaseEvent P s j ∩ B j, ?_, ?_⟩
  · exact @MeasurableSet.iUnion _ _ (background P N s) _ _
      (fun j => (phaseEvent_background P N s j).inter (hB j))
  · apply ae_of_all_phases P s
    intro j
    filter_upwards [hEq j, ae_restrict_mem (measurable_phaseEvent P s j)] with x hx hj
    have hx' : x ∈ A ↔ x ∈ B j := Iff.of_eq hx
    apply propext
    change (x ∈ A ↔ x ∈ ⋃ k, phaseEvent P s k ∩ B k)
    rw [hx']
    constructor
    · exact fun hb => Set.mem_iUnion.mpr ⟨j, hj, hb⟩
    · intro hb
      obtain ⟨k, hk, hbk⟩ := Set.mem_iUnion.mp hb
      have hkj : k = j := hk.symm.trans hj
      simpa only [hkj] using hbk

private theorem downstairs_le (D : Block P N) (p s : ℕ+) (hps : p.val ≤ s.val) :
    P.M (downstairsCutoff D p s) ≪ P.M D.T := by
  have h := (density D p s ((s.val : ℝ) / p.val) hps
    (by rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr p.property.ne')])).1
  rw [h]
  exact Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)


private theorem phase_partition (P : PrefixModel Ω) (s : ℕ+) (μ : Measure Ω) :
    (Measure.sum fun j : Fin s.val => μ.restrict (phaseEvent P s j)) = μ := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  rw [← Measure.restrict_iUnion (fun j k hjk => ?_) (measurable_phaseEvent P s)]
  · rw [show (⋃ j : Fin s.val, phaseEvent P s j) = univ by
      ext x
      exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨_, rfl⟩⟩,
      Measure.restrict_univ]
  · exact Set.disjoint_left.mpr (fun x hj hk => hjk (hj.symm.trans hk))

private theorem phase_restriction (D : Block P N) (p s : ℕ+) (j : Fin s.val) :
    let μ := P.M (scaleCutoff p D.T)
    μ.restrict (phaseEvent P s j) = μ (phaseEvent P s j) • cond μ (phaseEvent P s j) := by
  dsimp only
  letI : IsProbabilityMeasure (P.M (scaleCutoff p D.T)) := P.probability _
  rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel
    (phase_mass_ne_zero D p s j) (measure_ne_top _ _), one_smul]

private theorem descend_preserving (D : Block P N) (p s : ℕ+) :
    MeasurePreserving (descend P s) (P.M (scaleCutoff p D.T)) (P.M (downstairsCutoff D p s)) := by
  let μ := P.M (scaleCutoff p D.T)
  let ν := P.M (downstairsCutoff D p s)
  letI : IsProbabilityMeasure μ := P.probability _
  letI : IsProbabilityMeasure ν := P.probability _
  have hf := measurable_descend D p s
  have hpart := phase_partition P s μ
  have hsum : (∑' j : Fin s.val, μ (phaseEvent P s j)) = 1 := by
    have h := congrArg (fun a : Measure Ω => a univ) hpart
    simpa [Measure.sum_apply, Measure.restrict_apply_univ] using h
  refine ⟨hf, Measure.ext fun A hA => ?_⟩
  change Measure.map (descend P s) μ A = ν A
  rw [← hpart, Measure.map_sum hf.aemeasurable, Measure.sum_apply _ hA]
  have h (j : Fin s.val) :
      Measure.map (descend P s) (μ.restrict (phaseEvent P s j)) A =
        μ (phaseEvent P s j) * ν A := by
    rw [phase_restriction D p s j, Measure.map_smul, (law D p s j).map_eq, Measure.smul_apply]
    · rfl
    · exact hf.aemeasurable
  simp only [h, ENNReal.tsum_mul_right, hsum, one_mul]

private theorem ae_dilation_descend (D : Block P N) (p s : ℕ+) :
    letI : NeZero s.val := ⟨s.property.ne'⟩
    ∀ᵐ x ∂P.M (scaleCutoff p D.T), P.D s (descend P s x) =
      (P.S : Ω → Ω)^[(CodingRowsSpec.phase s.val (P.z x)).val] x := by
  letI : NeZero s.val := ⟨s.property.ne'⟩
  apply ae_of_all_phases P s
  intro j
  let μ := P.M (scaleCutoff p D.T)
  have hh := (CodingTransport.phaseDescent P s (downstairsCutoff D p s) j.val j.isLt).1
  rw [scale_downstairs D p s, ← phaseEvent_eq P s j] at hh
  have hc : cond μ (P.toPrefixData.phase s) ≪ P.toPrefixData.reference.restrict
      (P.toPrefixData.phase s) :=
    Measure.smul_absolutelyContinuous.trans ((CodingModel.prefix_absolutelyContinuous
      P.toPrefixData _).restrict _)
  have h := hh.quasiMeasurePreserving.ae (hc.ae_le (dilation_after_inverse P s))
  rw [ae_cond_phase D p s j] at h
  filter_upwards [h, ae_restrict_mem (measurable_phaseEvent P s j)] with x hx hj
  rw [descend_eqOn P s j hj]
  change CodingRowsSpec.phase s.val (P.z x) = j at hj
  rw [hj]
  exact hx

private theorem word_at_nat (O : Observable P) {L : ℕ} (i : Fin L) (x : Ω) :
    word O L x i = O.V ((P.S : Ω → Ω)^[i.val] x) := by
  simp only [word, letter, shift, comp_apply, zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
  rfl

theorem coordinates (D : Block P N) (p s : ℕ+) (O : Observable P) :
    coordinatesFor D p s O := by
  intro hps hd
  letI : NeZero s.val := ⟨s.property.ne'⟩
  have hShift (l : ℕ) : Semiconj (P.D s) ((P.S : Ω → Ω)^[l])
      ((P.S : Ω → Ω)^[s.val * l]) := by
    rw [iterate_mul]
    exact (show Semiconj (P.D s) (P.S : Ω → Ω) ((P.S : Ω → Ω)^[s.val]) from
      fun x => congrFun (P.dilate_shift s) x).iterate_right l
  have hO (l : ℕ) : ∀ᵐ x ∂P.M (scaleCutoff p D.T),
      O.V (P.D s ((P.S : Ω → Ω)^[l] (descend P s x))) =
        O.χ s * O.V ((P.S : Ω → Ω)^[l] (descend P s x)) :=
    (((P.shift_preserves (downstairsCutoff D p s)).iterate l).comp
      (descend_preserving D p s)).quasiMeasurePreserving.ae
        ((CodingModel.prefix_absolutelyContinuous P.toPrefixData _).ae_le (O.dilate s))
  filter_upwards [ae_dilation_descend D p s, ae_all_iff.mpr hO] with x hx ho
  intro i hi
  change i ∈ CodingRows.rowIndices (N.val * p.val) s.val (P.z x) at hi
  rw [CodingRows.rowIndicesAtPhase] at hi
  have hmod : i.val % s.val = (CodingRowsSpec.phase s.val (P.z x)).val := by
    simpa [CodingRowsSpec.phaseIndices] using hi
  have hlt : i.val / s.val < N.val := (Nat.div_lt_iff_lt_mul s.property).2
    (i.isLt.trans_le (Nat.mul_le_mul_left _ hps))
  let l : Fin N.val := ⟨i.val / s.val, hlt⟩
  have hi' : i.val = (CodingRowsSpec.phase s.val (P.z x)).val + s.val * l.val := by
    rw [← hmod]
    exact (Nat.mod_add_div _ _).symm
  have hz : P.z x + (i.val : ProfiniteInt) =
      (s.val : ProfiniteInt) * (P.z (descend P s x) + (l.val : ProfiniteInt)) := by
    have hz := congrArg P.z hx
    rw [P.dilate_z, iterate_z] at hz
    rw [hi', Nat.cast_add, Nat.cast_mul, ← add_assoc, ← hz, mul_add]
  refine ⟨l, hi', ?_, ?_, ?_, ?_⟩
  · rw [word_at_nat, word_at_nat, hi', Nat.add_comm, iterate_add_apply, ← hx, ← hShift l.val]
    exact ho l.val
  · simp [CodingDescentSpec.rowWord, hmod, hlt, l]
  · rw [hz]
    exact (CodingBounds.dilation D.law D.w₀ D.uses_primes s hd).1 _
  · intro q hq
    let q' : ℕ+ := ⟨q.val, q.property.pos⟩
    rw [hz]
    exact divides_mul_iff q' s ((q.property.coprime_iff_not_dvd.mpr hq).symm) _


theorem readable (D : Block P N) (p s : ℕ+) (O : Observable P) :
    readableFor D p s O := by
  intro hps
  let μ := P.M (scaleCutoff p D.T)
  let L := @PrefixData.lowPrimeInformation Ω mΩ P.toPrefixData (N.val : ℝ)
  let _ : MeasurableSpace Ω := mΩ
  let m := withObservation (background P N s) (rowMessage D s)
  let _ : MeasurableSpace Ω := mΩ
  letI : NeZero s.val := ⟨s.property.ne'⟩
  have hB : Measurable[aeClosure μ m] (D.B ∘ descend P s) := by
    have hle : (withObservation L D.C).comap (descend P s) ≤ aeClosure μ m := by
      rw [withObservation, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
      exact sup_le
        ((le_aeClosure μ _).trans ((information D p s).trans
          (closure_le (le_sup_left.trans (le_aeClosure μ _)))))
        ((show MeasurableSpace.comap (D.C ∘ descend P s) inferInstance ≤ m from
          le_sup_right).trans (le_aeClosure μ m))
    intro A hA
    obtain ⟨B, hB, hEq⟩ := D.readable_B hA
    obtain ⟨C, hC, hEq'⟩ := hle _ ⟨B, hB, rfl⟩
    exact ⟨C, hC, (((descend_preserving D p s).quasiMeasurePreserving.mono_right
      (downstairs_le D p s hps)).preimage_ae_eq hEq).trans hEq'⟩
  have hα : Measurable[aeClosure μ m] (fun x => CodingRowsSpec.phase s.val (P.z x)) :=
    Measurable.of_comap_le ((show MeasurableSpace.comap
      (fun x => CodingRowsSpec.phase s.val (P.z x)) inferInstance ≤ background P N s from
      le_sup_right).trans
      ((show background P N s ≤ m from le_sup_left).trans (le_aeClosure μ m)))
  let decode (a : Fin s.val) (b : Fin N.val → ℝ) (i : Fin (N.val * p.val)) :=
    if h : i.val % s.val = a.val ∧ i.val / s.val < N.val
    then O.χ s * b ⟨i.val / s.val, h.2⟩ else 0
  have hDecode : Measurable (fun w : Fin s.val × (Fin N.val → ℝ) => decode w.1 w.2) := by
    apply measurable_from_prod_countable_right
    intro a
    apply measurable_pi_iff.mpr
    intro i
    by_cases h : i.val % s.val = a.val ∧ i.val / s.val < N.val
    · simpa [decode, h] using measurable_const.fun_mul (measurable_pi_apply
        (⟨i.val / s.val, h.2⟩ : Fin N.val))
    · simp [decode, h]
  exact hDecode.comp (hα.prodMk hB)


theorem error (D : Block P N) (p s : ℕ+) (O : Observable P) :
    errorFor D p s O := by
  classical
  intro c hps hc hd
  letI : NeZero s.val := ⟨s.property.ne'⟩
  letI : NeZero (N.val * p.val) := ⟨Nat.mul_ne_zero N.property.ne' p.property.ne'⟩
  let μ := P.M (scaleCutoff p D.T)
  let ν := P.M (downstairsCutoff D p s)
  let row (x : Ω) (i : Fin (N.val * p.val)) :=
    blockWeight D (P.z x + (i.val : ProfiniteInt)) *
      |word O (N.val * p.val) x i - rowWord D O p s x i|
  let letterError (x : Ω) (l : Fin N.val) :=
    blockWeight D (P.z x + (l.val : ProfiniteInt)) * |word O N.val x l - D.B x l|
  let avg (x : Ω) := (∑ l : Fin N.val, letterError x l) / (N.val : ℝ)
  let r : ℝ := (s.val : ℝ) / p.val
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.property
  have hn : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.property
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hp.le
  have hrc : r ≤ c := (div_le_iff₀ hp).2 hc
  have hrow : ∀ᵐ x ∂μ, CodingRowsSpec.rowAverage ℝ (N.val * p.val) s.val (P.z x) (row x) ≤
      r * avg (descend P s x) := by
    filter_upwards [coordinates D p s O hps hd] with x hx
    let α := (CodingRowsSpec.phase s.val (P.z x)).val
    let I := CodingRowsSpec.rowIndices (N.val * p.val) s.val (P.z x)
    let e (i : Fin (N.val * p.val)) : Fin N.val :=
      if h : i.val / s.val < N.val then ⟨i.val / s.val, h⟩ else ⟨0, N.property⟩
    have he (i : Fin (N.val * p.val)) (hi : i ∈ I) :
        i.val = α + s.val * (e i).val ∧ row x i = letterError (descend P s x) (e i) := by
      obtain ⟨l, hl, hv, hb, hw, _⟩ := hx i hi
      have hdiv : i.val / s.val = l.val := by
        rw [hl]
        exact (Nat.add_mul_div_left α l.val s.property).trans (by
          have hα : α < s.val := (CodingRowsSpec.phase s.val (P.z x)).isLt
          exact (congrArg (fun k : ℕ => k + l.val) (Nat.div_eq_of_lt hα)).trans (Nat.zero_add _))
      have heq : e i = l := by
        unfold e
        rw [dite_eq_left (show i.val / s.val < N.val by rw [hdiv]; exact l.isLt)]
        exact Fin.ext hdiv
      rw [heq]
      refine ⟨hl, ?_⟩
      change blockWeight D (P.z x + (i.val : ProfiniteInt)) *
          |word O _ x i - CodingDescentSpec.rowWord D O p s x i| = _
      unfold letterError
      rw [hv, hb, hw, ← mul_sub, abs_mul]
      rcases O.sign s with h | h <;> simp [h]
    have hsum : ∑ i ∈ I, row x i ≤ ∑ l : Fin N.val, letterError (descend P s x) l := by
      apply Finset.sum_le_sum_of_injOn e
      · intro i hi j hj hij
        exact Fin.ext (by rw [(he i hi).1, (he j hj).1, hij])
      · exact Finset.subset_univ _
      · exact fun i hi => (he i hi).2.le
      · exact fun l _ _ => mul_nonneg (CodingCode.weight_nonneg D _) (abs_nonneg _)
    change ((s.val : ℝ) / ((N.val * p.val : ℕ) : ℝ)) * (∑ i ∈ I, row x i) ≤
      r * ((∑ l : Fin N.val, letterError (descend P s x) l) / (N.val : ℝ))
    rw [Nat.cast_mul, show r * ((∑ l : Fin N.val, letterError (descend P s x) l) /
      (N.val : ℝ)) = ((s.val : ℝ) / ((N.val : ℝ) * p.val)) *
        (∑ l : Fin N.val, letterError (descend P s x) l) by
      dsimp [r]; field_simp]
    exact mul_le_mul_of_nonneg_left hsum (div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hAvg : Integrable avg (P.M D.T) := by
    simpa [avg, letterError] using CodingCode.integrable_error D O 1
  have hAvg0 : 0 ≤ avg := fun x => div_nonneg
    (Finset.sum_nonneg fun l _ => mul_nonneg (CodingCode.weight_nonneg D _) (abs_nonneg _)) hn.le
  have hDen := density D p s c hps hc
  have hInt : Integrable avg ν :=
    (hAvg.smul_measure ENNReal.ofReal_ne_top).mono_measure hDen.2
  have hf : MeasurePreserving (descend P s) μ ν := descend_preserving D p s
  have hMap : (∫ x, avg (descend P s x) ∂μ) = ∫ y, avg y ∂ν := by
    rw [← hf.map_eq]
    exact (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hInt.aestronglyMeasurable)).symm
  have hComp := (hf.integrable_comp hInt.aestronglyMeasurable).2 hInt
  have hBound : (∫ x, avg x ∂ν) ≤ c * ∫ x, avg x ∂P.M D.T := by
    calc
      _ ≤ ∫ x, avg x ∂ENNReal.ofReal c • P.M D.T :=
        integral_mono_measure hDen.2 (ae_of_all _ hAvg0) (hAvg.smul_measure ENNReal.ofReal_ne_top)
      _ = _ := by rw [integral_smul_measure, ENNReal.toReal_ofReal (hr.trans hrc), smul_eq_mul]
  have hError : absoluteError D O = ∫ x, avg x ∂P.M D.T := by
    simp [absoluteError, CodingCodeSpec.error, PrefixData.expectation, avg, letterError]
  change (∫ x, CodingRowsSpec.rowAverage ℝ _ _ (P.z x) (row x) ∂μ) ≤ _
  calc
    _ ≤ ∫ x, r * avg (descend P s x) ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ => mul_nonneg (CodingCode.weight_nonneg D _) (abs_nonneg _)))
        (hComp.const_mul r) hrow
    _ = r * ∫ y, avg y ∂ν := by rw [integral_const_mul, hMap]
    _ ≤ c ^ 2 * absoluteError D O := by
      rw [hError, sq, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hBound hr).trans
        (mul_le_mul_of_nonneg_right hrc (mul_nonneg (hr.trans hrc) (integral_nonneg hAvg0)))


private abbrev completedSpace (μ : Measure Ω) : MeasurableSpace Ω :=
  inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))

private def completedMeasure (μ : Measure Ω) : @Measure Ω (completedSpace μ) :=
  μ.completion

private theorem lintegral_completion (μ : Measure Ω) {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    (@lintegral Ω (completedSpace μ) (completedMeasure μ) f) = ∫⁻ x, f x ∂μ := by
  have hm : mΩ ≤ completedSpace μ := fun _ h => h.nullMeasurableSet
  have htrim : (completedMeasure μ).trim hm = μ :=
    @Measure.ext Ω mΩ _ _ fun A hA => trim_measurableSet_eq hm hA
  exact (lintegral_trim_ae hm (htrim.symm ▸ hf)).symm.trans
    (congrArg (fun ρ : Measure Ω => ∫⁻ x, f x ∂ρ) htrim)

private theorem setLIntegral_completion (μ : Measure Ω) {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) {A : Set Ω} (_hA : NullMeasurableSet A μ) :
    (@lintegral Ω (completedSpace μ) ((completedMeasure μ).restrict A) f) = ∫⁻ x in A, f x ∂μ := by
  have hm : mΩ ≤ completedSpace μ := fun _ h => h.nullMeasurableSet
  have htrim : ((completedMeasure μ).restrict A).trim hm = μ.restrict A := by
    apply @Measure.ext Ω mΩ
    intro B hB
    rw [trim_measurableSet_eq hm hB, Measure.restrict_apply (hm B hB), Measure.restrict_apply hB]
    rfl
  exact (lintegral_trim_ae hm (htrim.symm ▸ hf.restrict)).symm.trans
    (congrArg (fun ρ : Measure Ω => ∫⁻ x, f x ∂ρ) htrim)

private noncomputable def letterMass {k : ℕ} (μ : Measure Ω) (G : MeasurableSpace Ω)
    (A : Ω → Fin k) (a : Fin k) (x : Ω) : ℝ :=
  @ApEntropyDefsSpec.conditionalLaw (Fin k) Ω (@completedSpace Ω mΩ μ) (@completedMeasure Ω mΩ μ) G A x a

private theorem letterMass_measurable {k : ℕ} (μ : Measure Ω) (G : MeasurableSpace Ω)
    (A : Ω → Fin k) (a : Fin k) : Measurable[G] (@letterMass Ω mΩ k μ G A a) :=
  @conditionalLaw_measurable (Fin k) Ω (@completedSpace Ω mΩ μ) (@completedMeasure Ω mΩ μ) G A a

private theorem letterMass_test {k : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → Fin k}
    (hG : G ≤ @completedSpace Ω mΩ μ) (hA : @NullMeasurable Ω (Fin k) mΩ _ A μ) (a : Fin k)
    {B : Set Ω} (hB : MeasurableSet[G] B) :
    (∫⁻ x in B, ENNReal.ofReal (@letterMass Ω mΩ k μ G A a x) ∂μ) = μ (B ∩ A ⁻¹' {a}) := by
  let _ : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure (completedMeasure μ) := ⟨measure_univ (μ := μ)⟩
  have h := (letterMass_measurable μ G A a).ennreal_ofReal
  have hfun : NullMeasurable (fun x => ENNReal.ofReal (letterMass μ G A a x)) μ :=
    fun _ hE => hG _ (h hE)
  rw [← setLIntegral_completion μ hfun.aemeasurable (hG B hB)]
  exact @conditionalLaw_setLIntegral (Fin k) Ω (completedSpace μ)
    _ _ (completedMeasure μ) _ G A hG hA a B hB

private theorem letterMass_scale_test {k : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → Fin k}
    (hG : G ≤ @completedSpace Ω mΩ μ) (hA : @NullMeasurable Ω (Fin k) mΩ _ A μ) (a : Fin k)
    {B E : Set Ω} (hB : MeasurableSet[G] B) (hE : MeasurableSet[G] E) (t : ℝ≥0∞) :
    (∫⁻ x in B, ENNReal.ofReal (@letterMass Ω mΩ k μ G A a x) ∂t • μ.restrict E) =
      (t • μ.restrict E) (B ∩ A ⁻¹' {a}) := by
  let _ : MeasurableSpace Ω := mΩ
  rw [Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_restrict₀' (hG E hE),
    letterMass_test μ hG hA a (hB.inter hE), Measure.smul_apply,
    Measure.restrict_apply₀' (hG E hE), smul_eq_mul, inter_right_comm]
  rfl

private theorem background_le_completion (P : PrefixModel Ω) (N s : ℕ+) (t : Cutoff) :
    background P N s ≤ completedSpace (P.M t) :=
  sup_le (CodingCode.information_le_prefixCompletion (P := P) t (N.val : ℝ))
    ((measurable_iff_comap_le.mp (measurable_phaseValue P s)).trans
      (fun _ h => h.nullMeasurableSet))

open private map_restrict_null from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport

private theorem eq_of_background_tests {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : MeasurableSpace Ω} (hG : G ≤ @completedSpace Ω mΩ μ) {f g : Ω → ℝ≥0∞}
    (hf : Measurable[G] f) (hg : Measurable[G] g)
    (ht : ∀ A, MeasurableSet[G] A → (∫⁻ x in A, f x ∂μ) = ∫⁻ x in A, g x ∂μ) :
    f =ᵐ[μ] g := by
  let _ : MeasurableSpace Ω := mΩ
  letI : IsFiniteMeasure (completedMeasure μ) := ⟨measure_lt_top μ univ⟩
  have htrim := @ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite Ω G
    ((completedMeasure μ).trim hG) _ f g hf hg (fun A hA _ => by
      rw [restrict_trim hG _ hA, lintegral_trim hG hf, lintegral_trim hG hg,
        setLIntegral_completion μ (show NullMeasurable f μ from fun _ h => hG _ (hf h)).aemeasurable (hG _ hA),
        setLIntegral_completion μ (show NullMeasurable g μ from fun _ h => hG _ (hg h)).aemeasurable (hG _ hA)]
      exact ht A hA)
  exact @ae_eq_of_ae_eq_trim Ω G (completedSpace μ) (completedMeasure μ) ℝ≥0∞ hG f g htrim

set_option maxHeartbeats 600000 in
private theorem rowMass (D : Block P N) (p s : ℕ+) (hps : p.val ≤ s.val)
    (a : Fin D.alphabetSize) :
    letterMass (P.M (scaleCutoff p D.T)) (background P N s) (rowMessage D s) a =ᵐ[P.M (scaleCutoff p D.T)]
      letterMass (P.M D.T) (P.toPrefixData.lowPrimeInformation (N.val : ℝ)) D.C a ∘ descend P s := by
  let μ := P.M (scaleCutoff p D.T)
  let ν := P.M (downstairsCutoff D p s)
  let ξ := P.M D.T
  let L := @PrefixData.lowPrimeInformation Ω mΩ P.toPrefixData (N.val : ℝ)
  let G := @background Ω mΩ P N s
  let _ : MeasurableSpace Ω := mΩ
  let f := descend P s
  let W := rowMessage D s
  let up := letterMass μ G W a
  let down := letterMass ξ L D.C a
  letI : IsProbabilityMeasure μ := P.probability _
  letI : IsProbabilityMeasure ξ := P.probability _
  have hL : L ≤ completedSpace ξ :=
    CodingCode.information_le_prefixCompletion (P := P) D.T (N.val : ℝ)
  have hG := background_le_completion P N s (scaleCutoff p D.T)
  have hC : NullMeasurable D.C ξ := fun _ h => (D.measurable_C h).mono_ac
    (CodingModel.prefix_absolutelyContinuous P.toPrefixData _)
  have hW : NullMeasurable W μ := hC.comp_quasiMeasurePreserving
    ((descend_preserving D p s).quasiMeasurePreserving.mono_right (downstairs_le D p s hps))
  have hDown : Measurable[L] (fun x => ENNReal.ofReal (down x)) :=
    (letterMass_measurable ξ L D.C a).ennreal_ofReal
  have hDownNull : NullMeasurable (fun x => ENNReal.ofReal (down x)) ν :=
    fun _ h => (show NullMeasurableSet _ ξ from hL _ (hDown h)).mono_ac (downstairs_le D p s hps)
  have ht (A : Set Ω) (hA : MeasurableSet[L] A) :
      (∫⁻ x in A, ENNReal.ofReal (down x) ∂ν) = ν (A ∩ D.C ⁻¹' {a}) := by
    have hd := (density D p s ((s.val : ℝ) / p.val) hps
      (by rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr p.property.ne')])).1
    change P.M (downstairsCutoff D p s) = _ at hd
    rw [show ν = _ from hd]
    apply letterMass_scale_test ξ hL hC a hA
    apply (le_sup_left : P.toPrefixData.invariant ≤ L)
    change MeasurableSet[P.toPrefixData.invariant] (P.u ⁻¹' Iic (downstairsCutoff D p s).val)
    exact CodingInvariant.invariantTime P.toPrefixData measurableSet_Iic
  have hUp : Measurable[G] (fun x => ENNReal.ofReal (up x)) :=
    (letterMass_measurable μ G W a).ennreal_ofReal
  have hDownComp : Measurable[aeClosure μ G] (fun x => ENNReal.ofReal (down (f x))) :=
    (hDown.comp (@Measurable.of_comap_le Ω Ω (L.comap f) L f le_rfl)).mono
      ((le_aeClosure _ _).trans (information D p s)) le_rfl
  have hG' : aeClosure μ G ≤ completedSpace μ := by
    rintro A ⟨B, hB, hEq⟩
    exact (show NullMeasurableSet B μ from hG B hB).congr hEq.symm
  have hEq : (fun x => ENNReal.ofReal (up x)) =ᵐ[μ] (fun x => ENNReal.ofReal (down (f x))) := by
    apply eq_of_background_tests hG' (hUp.mono (le_aeClosure _ _) le_rfl) hDownComp
    rintro A ⟨B, hB, hAB⟩
    rw [setLIntegral_congr hAB, setLIntegral_congr hAB]
    rw [← phase_partition P s μ]
    simp only [Measure.restrict_sum_of_countable, lintegral_sum_measure]
    apply tsum_congr
    intro j
    rw [phase_restriction D p s j, Measure.restrict_smul, lintegral_smul_measure, lintegral_smul_measure]
    congr 1
    let μj := cond μ (phaseEvent P s j)
    have hBj : MeasurableSet[aeClosure μj (L.comap f)] B :=
      (phase_information D p s j).le _ (le_aeClosure μj G B hB)
    obtain ⟨_, ⟨A', hA', rfl⟩, hBA'⟩ := hBj
    have hm : MeasurePreserving f μj ν := law D p s j
    have htestUp : (∫⁻ x in B, ENNReal.ofReal (up x) ∂μj) = μj (B ∩ W ⁻¹' {a}) :=
      letterMass_scale_test μ hG hW a hB (phaseEvent_background P N s j) _
    have htestDown : (∫⁻ x in f ⁻¹' A', ENNReal.ofReal (down (f x)) ∂μj) =
        μj (f ⁻¹' A' ∩ W ⁻¹' {a}) := by
      have hAn := (show NullMeasurableSet A' ξ from hL A' hA').mono_ac (downstairs_le D p s hps)
      have hmap := map_restrict_null hm hAn
      calc
        _ = ∫⁻ x in A', ENNReal.ofReal (down x) ∂ν := by
          rw [← hmap]
          have hMeas : AEMeasurable (fun x => ENNReal.ofReal (down x))
              (Measure.map f (μj.restrict (f ⁻¹' A'))) := by
            rw [hmap]
            exact hDownNull.aemeasurable.restrict
          exact (lintegral_map' hMeas hm.measurable.aemeasurable).symm
        _ = ν (A' ∩ D.C ⁻¹' {a}) := ht A' hA'
        _ = _ := (hm.measure_preimage (hAn.inter
          ((hC (measurableSet_singleton a)).mono_ac (downstairs_le D p s hps)))).symm
    rw [htestUp, setLIntegral_congr hBA', htestDown,
      measure_congr (hBA'.inter Filter.EventuallyEq.rfl)]
  filter_upwards [hEq] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hx

theorem entropy (D : Block P N) (p s : ℕ+) : entropyFor D p s := by
  intro c hps hc
  let μ := P.M (scaleCutoff p D.T)
  let ν := P.M (downstairsCutoff D p s)
  let ξ := P.M D.T
  let L := @PrefixData.lowPrimeInformation Ω mΩ P.toPrefixData (N.val : ℝ)
  let G := @background Ω mΩ P N s
  let _ : MeasurableSpace Ω := mΩ
  let H (x : Ω) := ApEntropyDefsSpec.entropy (fun a => letterMass ξ L D.C a x)
  let J (x : Ω) := ApEntropyDefsSpec.entropy (fun a => letterMass μ G (rowMessage D s) a x)
  have hmeas {k : ℕ} (ρ : Measure Ω) (m : MeasurableSpace Ω) (A : Ω → Fin k) :
      Measurable[m] (fun x => ApEntropyDefsSpec.entropy (fun a => @letterMass Ω mΩ k ρ m A a x)) :=
    Measurable.tsum (fun a =>
      (Real.continuous_negMulLog.measurable.comp (@letterMass_measurable Ω mΩ k ρ m A a)).ennreal_ofReal)
  have hH : NullMeasurable H ξ := fun _ h =>
    CodingCode.information_le_prefixCompletion (P := P) D.T (N.val : ℝ) _ (hmeas ξ L D.C h)
  have hJ : NullMeasurable J μ := fun _ h =>
    background_le_completion P N s (scaleCutoff p D.T) _ (hmeas μ G (rowMessage D s) h)
  have hj : J =ᵐ[μ] H ∘ descend P s := by
    filter_upwards [ae_all_iff.mpr (rowMass D p s hps)] with x hx
    exact congrArg ApEntropyDefsSpec.entropy (funext hx)
  change (@lintegral Ω (completedSpace μ) (completedMeasure μ) J).toReal ≤ c * (@lintegral Ω (completedSpace ξ) (completedMeasure ξ) H).toReal
  rw [lintegral_completion μ hJ.aemeasurable, lintegral_completion ξ hH.aemeasurable]
  rw [lintegral_congr_ae hj]
  have hf : MeasurePreserving (descend P s) μ ν := descend_preserving D p s
  have hchange : (∫⁻ x, H (descend P s x) ∂μ) = ∫⁻ x, H x ∂ν := by
    rw [← hf.map_eq]
    apply (lintegral_map' _ hf.measurable.aemeasurable).symm
    rw [hf.map_eq]
    exact (hH.aemeasurable.mono_ac (downstairs_le D p s hps))
  change (∫⁻ x, H (descend P s x) ∂μ).toReal ≤ _
  rw [hchange]
  have hle : (∫⁻ x, H x ∂ν) ≤ ENNReal.ofReal c * ∫⁻ x, H x ∂ξ := by
    change (∫⁻ x, H x ∂ν) ≤ ENNReal.ofReal c • ∫⁻ x, H x ∂ξ
    rw [← lintegral_smul_measure]
    exact lintegral_mono' (density D p s c hps hc).2 le_rfl
  have htop : (∫⁻ x, H x ∂ξ) ≠ ∞ := by
    rw [← lintegral_completion ξ hH.aemeasurable]
    exact CodingCode.message_entropy_finite D
  have hc0 : 0 ≤ c := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
    ((div_le_iff₀ (Nat.cast_pos.mpr p.property)).2 hc)
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hle).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0])

end
end OrdinaryV89.CodingDescent
