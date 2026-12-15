import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingObservable
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingModel

open MeasureTheory
open scoped ENNReal Function

namespace OrdinaryV89.CodingObservable

open CodingObservableSpec

noncomputable section

abbrev Observable : observableType := observableValue
abbrev shift : shiftType := CodingObservableSpec.shift
abbrev letter : letterType := CodingObservableSpec.letter
abbrev word : wordType := CodingObservableSpec.word

theorem shift_preserves : shiftPreservesStatement := by
  intro Ω _ P i
  have hprefix : ∀ t, MeasurePreserving (shift P i) (P.M t) (P.M t) := by
    intro t
    cases i with
    | ofNat n =>
      change MeasurePreserving (⇑(P.S.toEquiv ^ (n : ℤ))) (P.M t) (P.M t)
      simpa only [zpow_natCast, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv] using
        (P.shift_preserves t).iterate n
    | negSucc n =>
      simpa only [shift, CodingObservableSpec.shift, zpow_negSucc, ← inv_pow,
        Equiv.Perm.coe_pow, Equiv.Perm.coe_inv, MeasurableEquiv.coe_toEquiv_symm] using
        ((P.shift_preserves t).symm P.S).iterate (n + 1)
  refine ⟨hprefix, ⟨(hprefix ⟨1, zero_lt_one⟩).measurable, ?_⟩⟩
  unfold CodingModelSpec.PrefixData.reference
  rw [Measure.map_sum (hprefix ⟨1, zero_lt_one⟩).measurable.aemeasurable]
  congr 1
  funext j
  exact ((hprefix _).smul_measure (((2 : ℝ≥0∞)⁻¹) ^ (j + 1))).map_eq

theorem letter_properties : letterPropertiesStatement := by
  intro Ω _ P O i
  refine ⟨O.measurable_V.comp_quasiMeasurePreserving
    ((shift_preserves P i).2.quasiMeasurePreserving), ?_, fun x => O.abs_le_one _⟩
  exact O.finite_range.subset (by
    rintro _ ⟨x, rfl⟩
    exact ⟨shift P i x, rfl⟩)

theorem word_properties : wordPropertiesStatement := by
  intro Ω _ P O n
  refine ⟨?_, ?_, fun x i => (letter_properties O (i.val : ℤ)).2.2 x⟩
  · have hletter (i : Fin n) :
        @Measurable Ω ℝ P.toPrefixData.completedSpace _ (letter O (i.val : ℤ)) :=
      (letter_properties O (i.val : ℤ)).1.measurable'
    let : MeasurableSpace Ω := P.toPrefixData.completedSpace
    exact measurable_pi_iff.mpr hletter
  · exact (Set.Finite.pi' (fun _ : Fin n => O.finite_range)).subset (by
      rintro _ ⟨x, rfl⟩ i
      exact ⟨shift P (i.val : ℤ) x, rfl⟩)

theorem dilation_nonsingular : dilationNonsingularStatement := by
  intro Ω _ P a
  refine ⟨P.measurable_D a, ?_⟩
  unfold CodingModelSpec.PrefixData.reference
  rw [Measure.map_sum (P.measurable_D a).aemeasurable]
  apply Measure.absolutelyContinuous_sum_left
  intro j
  rw [Measure.map_smul _ (P.measurable_D a).aemeasurable]
  refine Measure.smul_absolutelyContinuous.trans ?_
  rw [P.dilation_law, ProbabilityTheory.cond]
  exact Measure.smul_absolutelyContinuous.trans
    (Measure.restrict_le_self.absolutelyContinuous.trans
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData _))

theorem dilation_identities : dilationIdentitiesStatement := by
  intro Ω _ P O
  have h : ∀ᵐ x ∂P.toPrefixData.reference, ∀ a, O.V (P.D a x) = O.χ a * O.V x :=
    ae_all_iff.mpr O.dilate
  exact ⟨h, fun t => (CodingModel.prefix_absolutelyContinuous P.toPrefixData t).ae_le h⟩

theorem borel_observable_version : borelObservableVersionStatement := by
  classical
  intro Ω _ P O
  obtain ⟨g, hg, hVg⟩ := O.measurable_V.aemeasurable
  -- Replace values outside the finite alphabet by zero.
  let s := g ⁻¹' Set.range O.V
  let f : Ω → ℝ := s.piecewise g (fun _ => 0)
  have hs : MeasurableSet s := hg O.finite_range.measurableSet
  have hf : Measurable f := hg.piecewise hs measurable_const
  have heq : O.V =ᵐ[P.toPrefixData.reference] f := by
    filter_upwards [hVg] with x hx
    have hxs : x ∈ s := ⟨x, hx⟩
    change O.V x = f x
    simpa only [f, Set.piecewise_eq_of_mem s g (fun _ => 0) hxs] using hx
  have hRange : Set.range f ⊆ insert 0 (Set.range O.V) := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ s
    · rw [show f x = g x from Set.piecewise_eq_of_mem s g _ hx]
      exact Set.mem_insert_of_mem _ hx
    · simp [f, Set.piecewise_eq_of_notMem s g _ hx]
  have hAbs (x : Ω) : |f x| ≤ 1 := by
    rcases Set.mem_insert_iff.mp (hRange (Set.mem_range_self x)) with hzero | ⟨y, hy⟩
    · simp [hzero]
    · rw [← hy]
      exact O.abs_le_one y
  have hDilate (a : ℕ+) :
      ∀ᵐ x ∂P.toPrefixData.reference, f (P.D a x) = O.χ a * f x := by
    filter_upwards [(dilation_nonsingular P a).ae_eq_comp heq, O.dilate a, heq]
      with x hDx hVx hx
    change O.V (P.D a x) = f (P.D a x) at hDx
    change O.V x = f x at hx
    rw [← hDx, ← hx, hVx]
  let B : Observable P :=
    ⟨f, hf.nullMeasurable, (O.finite_range.insert 0).subset hRange, hAbs, O.χ, O.sign, hDilate⟩
  have hLetter : ∀ᵐ x ∂P.toPrefixData.reference, ∀ i, letter O i x = letter B i x :=
    ae_all_iff.mpr fun i => ((shift_preserves P i).2.quasiMeasurePreserving).ae_eq_comp heq
  have hCommon : ∀ᵐ x ∂P.toPrefixData.reference,
      O.V x = B.V x ∧ (∀ i, letter O i x = letter B i x) ∧
        (∀ n, word O n x = word B n x) := by
    filter_upwards [heq, hLetter] with x hx hxi
    exact ⟨hx, hxi, fun n => funext fun i => hxi (i.val : ℤ)⟩
  exact ⟨B, hf, rfl, hCommon,
    fun t => (CodingModel.prefix_absolutelyContinuous P.toPrefixData t).ae_le hCommon⟩

theorem simultaneous_versions : simultaneousVersionsStatement := by
  classical
  intro Ω _ P ι _ β _ _ m f hm hf
  choose g hg heq using fun j => CodingModel.borel_version P (hm j) (hf j)
  have hcommon : ∀ᵐ x ∂P.reference, ∀ j, f j x = g j x := ae_all_iff.mpr heq
  exact ⟨g, hg, hcommon, fun t => (CodingModel.prefix_absolutelyContinuous P t).ae_le hcommon⟩

end
end OrdinaryV89.CodingObservable
