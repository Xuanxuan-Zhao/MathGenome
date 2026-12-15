import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBackground
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingObservable
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTable

namespace OrdinaryV89.CodingBackground

open MeasureTheory CodingModelSpec CodingObservableSpec
open scoped BigOperators
open CodingBackgroundSpec (initialInformationLeCompletedStatement informationLeCompletedStatement
  messageFiniteStatement slotsCoverRowStatement)

noncomputable section

abbrev internalPrimes := @CodingBackgroundSpec.internalPrimes
abbrev samplePhase := @CodingBackgroundSpec.samplePhase
abbrev initialInformation := @CodingBackgroundSpec.initialInformation
abbrev longCutoff := @CodingBackgroundSpec.longCutoff
abbrev firstLevel := @CodingBackgroundSpec.firstLevel
abbrev firstSteps := @CodingBackgroundSpec.firstSteps
abbrev slotPosition := @CodingBackgroundSpec.slotPosition
abbrev message := @CodingBackgroundSpec.message
abbrev information := @CodingBackgroundSpec.information

private theorem samplePhase_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M : PrefixData Ω) (s : ℕ+) : Measurable (samplePhase M s) := by
  let : NeZero s.val := ⟨s.property.ne'⟩
  let toPhase (r : ZMod s.val) : Fin s.val := ⟨(-r).val, ZMod.val_lt _⟩
  exact (measurable_of_countable toPhase).comp
    ((ProfiniteInt.continuous_residue s.val).measurable.comp M.measurable_z)

theorem initialInformationLeCompleted : initialInformationLeCompletedStatement := by
  intro Ω mΩ M κ N a
  refine sup_le (CodingModel.information_le_completed M N) (iSup_le fun p => ?_)
  exact Measurable.comap_le
    (samplePhase_measurable M ⟨p.val.val, p.val.property.pos⟩).nullMeasurable.measurable'

private theorem message_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {M : PrefixModel Ω}
    (V : Observable M) {κ : ℝ} {N : ℕ} (a : CodingTableSpec.Table κ N) (hκ : 0 < κ) :
    Measurable[M.toPrefixData.completedSpace] (message V a hκ) := by
  let longWord := @word Ω mΩ M V (N * CodingTableSpec.scale a)
  let phase := @samplePhase Ω mΩ M.toPrefixData
  have hword : Measurable[M.toPrefixData.completedSpace] longWord :=
    (CodingObservable.word_properties V (N * CodingTableSpec.scale a)).1.measurable'
  have hphase (s : ℕ+) : Measurable[M.toPrefixData.completedSpace] (phase s) :=
    (samplePhase_measurable M.toPrefixData s).nullMeasurable.measurable'
  let : MeasurableSpace Ω := M.toPrefixData.completedSpace
  refine Measurable.of_eval fun s => Measurable.of_eval fun l => ?_
  let report (α : Fin s.val.val) (y : Ω) : ℝ :=
    match slotPosition a α l with
    | some i => longWord y i
    | none => 0
  have hreport (α : Fin s.val.val) : Measurable (report α) := by
    unfold report
    cases slotPosition a α l with
    | none => exact measurable_const
    | some i => exact (measurable_pi_apply i).comp hword
  intro t ht
  change MeasurableSet ((fun y => report (phase s.val y) y) ⁻¹' t)
  have heq : (fun y => report (phase s.val y) y) ⁻¹' t =
      ⋃ α : Fin s.val.val,
        (phase s.val ⁻¹' {α}) ∩ (report α ⁻¹' t) := by
    ext y
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun α =>
    ((hphase s.val) (measurableSet_singleton α)).inter (hreport α ht)

theorem informationLeCompleted : CodingBackgroundSpec.informationLeCompletedStatement := by
  intro Ω mΩ M V κ N a hκ
  exact sup_le (initialInformationLeCompleted M.toPrefixData a)
    (message_measurable V a hκ).comap_le

theorem messageFinite : messageFiniteStatement := by
  intro Ω mΩ M V κ N a hκ
  have halphabet : (insert 0 (Set.range V.V)).Finite := V.finite_range.insert 0
  exact (Set.Finite.pi' (fun _ : ↥(firstSteps a hκ) =>
    Set.Finite.pi' (fun _ : Fin N => halphabet))).subset (by
      rintro _ ⟨y, rfl⟩ s l
      change message V a hκ y s l ∈ insert 0 (Set.range V.V)
      unfold message CodingBackgroundSpec.message
      cases CodingBackgroundSpec.slotPosition a
        (CodingBackgroundSpec.samplePhase M.toPrefixData s.val y) l with
      | none => exact Set.mem_insert (0 : ℝ) _
      | some i => exact Set.mem_insert_of_mem 0 ⟨shift M (i.val : ℤ) y, rfl⟩)

private theorem scale_le_firstStep {κ : ℝ} {N : ℕ} (a : CodingTableSpec.Table κ N)
    (hκ : 0 < κ) (s : ↥(firstSteps a hκ)) : CodingTableSpec.scale a ≤ s.val.val := by
  classical
  let j := firstLevel hκ
  have hj : j.val = 0 := rfl
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp s.property
  have hstep : CodingTableSpec.levelStep d = s.val.val := congrArg PNat.val hd
  rw [← hstep]
  have hprime (i : Fin (CodingTableSpec.height κ)) (p : ↥(CodingTableSpec.A a i)) :
      2 ^ (a.1 i).val ≤ p.val.val := by
    have hmem := (CodingTable.subsetSpecification κ N a i).1 p.property
    change p.val ∈ (Finset.Ioc (2 ^ (a.1 i).val) (2 * 2 ^ (a.1 i).val)).subtype Nat.Prime at hmem
    exact ((Finset.mem_Ioc.mp (Finset.mem_subtype.mp hmem)).1).le
  have hd₀ : d.1.val ∈ CodingTableSpec.A a j := d.1.property
  change 2 ^ (∑ i : Fin (CodingTableSpec.height κ), (a.1 i).val) ≤
    d.1.val.val * ∏ i : CodingTableSpec.Later j, (d.2 i).val.val
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hsplit : ∀ i : Fin (CodingTableSpec.height κ), i ∈ Finset.univ.erase j ↔ j < i := by
    intro i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    have hmin : j ≤ i := by change j.val ≤ i.val; omega
    exact ⟨fun h => lt_of_le_of_ne hmin h.symm, ne_of_gt⟩
  rw [Finset.prod_subtype _ hsplit]
  exact Nat.mul_le_mul (hprime j ⟨d.1.val, hd₀⟩)
    (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      fun i _ => hprime i.val (d.2 i))

theorem slotsCoverRow : slotsCoverRowStatement := by
  intro κ N a hκ s α i
  simp only [CodingRowsSpec.phaseIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, hl⟩
    unfold CodingBackgroundSpec.slotPosition at hl
    dsimp only at hl
    split at hl
    · rename_i hi
      have heq := congrArg Fin.val (Option.some.inj hl)
      change α.val + s.val.val * l.val = i.val at heq
      rw [← heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt α.isLt]
    · contradiction
  · intro hi
    have hlt : i.val < N * s.val.val :=
      i.isLt.trans_le (Nat.mul_le_mul_left N (scale_le_firstStep a hκ s))
    let l : Fin N := ⟨i.val / s.val.val, (Nat.div_lt_iff_lt_mul s.val.property).mpr hlt⟩
    have heq : α.val + s.val.val * l.val = i.val := by
      change α.val + s.val.val * (i.val / s.val.val) = i.val
      rw [← hi, Nat.mod_add_div]
    refine ⟨l, ?_⟩
    unfold CodingBackgroundSpec.slotPosition
    rw [dite_eq_left (by simpa only [heq] using i.isLt)]
    exact congrArg some (Fin.ext heq)

end

end OrdinaryV89.CodingBackground
