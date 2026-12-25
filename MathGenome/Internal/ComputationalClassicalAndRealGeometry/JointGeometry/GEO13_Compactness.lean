import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Compactness

open FirstOrder
open scoped FirstOrder

set_option linter.style.haveILetI false

namespace JointGeometry.GEO13_Compactness

open Specs.GEO13_Compactness
open JointGeometry.OrderedRing

universe u v w a

abbrev termTranslation : TermTranslationType.{u} := @Specs.GEO13_Compactness.termTranslation
abbrev formulaTranslation : FormulaTranslationType.{u} := @Specs.GEO13_Compactness.formulaTranslation
abbrev orderedFieldTheory := Specs.GEO13_Compactness.orderedFieldTheory
noncomputable abbrev realClosedTheory := Specs.GEO13_Compactness.realClosedTheory

-- The interpretations in the expansion are those of the two summands.
private theorem realize_translation {A : Type u} {R : Type v} {n : ℕ} [Ring R] [LE R]
    (c : A → R) (x : Fin n → R) (p : Term A n) :
    letI := namedStructure c
    (termTranslation p).realize (Sum.elim Empty.elim x) = p.eval c x := by
  letI := namedStructure c
  induction p with
  | const a => rfl
  | var i => rfl
  | add p q hp hq =>
    change (termTranslation p).realize (Sum.elim Empty.elim x) + (termTranslation q).realize (Sum.elim Empty.elim x) = _
    rw [hp, hq]
    rfl
  | mul p q hp hq =>
    change (termTranslation p).realize (Sum.elim Empty.elim x) * (termTranslation q).realize (Sum.elim Empty.elim x) = _
    rw [hp, hq]
    rfl
  | neg p hp =>
    change -(termTranslation p).realize (Sum.elim Empty.elim x) = _
    rw [hp]
    rfl

theorem realizeTerm : RealizeTerm.{u,v} := @realize_translation

private instance orderedStructure_compatible {R : Type v} [Ring R] [LE R] :
    letI := orderedStructure R
    orderedRing.OrderedStructure R := by
  letI := orderedStructure R
  exact ⟨fun _ => Iff.rfl⟩

private instance namedStructure_compatible {A : Type u} {R : Type v} [Ring R] [LE R] (c : A → R) :
    letI := namedStructure c
    (namedOrderedRing A).OrderedStructure R := by
  letI := namedStructure c
  exact ⟨fun _ => Iff.rfl⟩

private theorem realize_formula_translation {A : Type u} {R : Type v} [Ring R] [LinearOrder R]
    (c : A → R) {n : ℕ} (φ : Formula A n) (x : Fin n → R) :
    letI := namedStructure c
    (formulaTranslation φ).Realize Empty.elim x ↔ φ.interpret c x := by
  letI := namedStructure c
  have hz {m : ℕ} (y : Fin m → R) :
      ((namedRingIn A).onTerm (0 : Language.ring.Term (Empty ⊕ Fin m))).realize
        (Sum.elim Empty.elim y) = 0 := rfl
  induction φ with
  | atom s p =>
    cases s <;>
      simp only [Specs.GEO13_Compactness.formulaTranslation, Formula.interpret, Sign.holds,
        Language.Term.realize_lt, Language.BoundedFormula.realize_bdEqual, hz, realize_translation]
  | falsum => simp [Specs.GEO13_Compactness.formulaTranslation, Formula.interpret]
  | verum => simp [Specs.GEO13_Compactness.formulaTranslation, Formula.interpret]
  | neg _ ih => simp [Specs.GEO13_Compactness.formulaTranslation, Formula.interpret, ih]
  | conj _ _ ih₁ ih₂ => simp [Specs.GEO13_Compactness.formulaTranslation, Formula.interpret, ih₁, ih₂]
  | disj _ _ ih₁ ih₂ => simp [Specs.GEO13_Compactness.formulaTranslation, Formula.interpret, ih₁, ih₂]
  | ex _ ih => simp [Specs.GEO13_Compactness.formulaTranslation, Formula.interpret, ih]
  | all _ ih => simp [Specs.GEO13_Compactness.formulaTranslation, Formula.interpret, ih]

theorem realizeFormula : RealizeFormula.{u,v} :=
  fun c x φ => realize_formula_translation c φ x

open Language in
private theorem realize_addOrder {R : Type v} [Ring R] [LinearOrder R] :
    letI := orderedStructure R
    (R ⊨ addOrder) ↔ ∀ a b c : R, a ≤ b → a + c ≤ b + c := by
  letI := FirstOrder.Ring.compatibleRingOfRing R
  letI := Language.orderStructure R
  letI := orderedStructure R
  simp [addOrder, Sentence.Realize, Formula.Realize, Fin.snoc]
  rfl

open Language in
private theorem realize_mulOrder {R : Type v} [Ring R] [LinearOrder R] :
    letI := orderedStructure R
    (R ⊨ mulOrder) ↔ ∀ a b : R, 0 < a → 0 < b → 0 < a * b := by
  letI := FirstOrder.Ring.compatibleRingOfRing R
  letI := Language.orderStructure R
  letI := orderedStructure R
  simp [mulOrder, Sentence.Realize, Formula.Realize, Fin.snoc, and_imp]
  rfl

open Language in
private theorem realize_positiveSquare {R : Type v} [Ring R] [LinearOrder R] :
    letI := orderedStructure R
    (R ⊨ positiveSquare) ↔ ∀ a : R, 0 < a → IsSquare a := by
  letI := FirstOrder.Ring.compatibleRingOfRing R
  letI := Language.orderStructure R
  letI := orderedStructure R
  simp [positiveSquare, Sentence.Realize, Formula.Realize, Fin.snoc, IsSquare]
  rfl

open Language in
theorem modelOrderedField : ModelOrderedField.{v} := by
  intro R f o
  letI := FirstOrder.Ring.compatibleRingOfRing R
  letI := orderStructure R
  letI := orderedStructure R
  haveI : ringIn.IsExpansionOn R := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  change (R ⊨ orderedFieldTheory) ↔ _
  rw [show orderedFieldTheory = (ringIn.onTheory Theory.field ∪ orderedRing.linearOrderTheory ∪
      insert addOrder {mulOrder}) from rfl]
  simp only [Theory.model_union_iff, Theory.model_insert_iff, Theory.model_singleton_iff,
    realize_addOrder, realize_mulOrder]
  constructor
  · rintro ⟨_, hadd, hmul⟩
    letI : IsOrderedAddMonoid R :=
      { add_le_add_left := fun a b hab c => hadd a b c hab }
    letI : ZeroLEOneClass R := ⟨by
      by_contra! h
      have hneg : 0 < (-1 : R) := by simpa using add_lt_add_right h (-1 : R)
      exact (not_lt_of_gt h) (by simpa using hmul (-1) (-1) hneg hneg)⟩
    exact IsStrictOrderedRing.of_mul_pos hmul
  · intro h
    exact ⟨⟨(ringIn.onTheory_model Theory.field).2 inferInstance, inferInstance⟩,
      fun _ _ _ => fun hab => add_le_add_left hab _, fun _ _ => mul_pos⟩

open Language Polynomial in
theorem modelRealClosed : ModelRealClosed.{v} := by
  intro R f o
  letI := FirstOrder.Ring.compatibleRingOfRing R
  letI := orderStructure R
  letI := orderedStructure R
  haveI : ringIn.IsExpansionOn R := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  change (R ⊨ realClosedTheory) ↔ _
  have hordered : (R ⊨ Specs.GEO13_Compactness.orderedFieldTheory) ↔ IsStrictOrderedRing R :=
    modelOrderedField
  simp only [realClosedTheory, Specs.GEO13_Compactness.realClosedTheory, Theory.model_union_iff,
    Theory.model_singleton_iff, hordered, realize_positiveSquare]
  have oddRoot :
      (R ⊨ (ringIn.onSentence ∘ FirstOrder.Field.genericMonicPolyHasRoot) '' {n | Odd n}) ↔
        ∀ {p : R[X]}, Odd p.natDegree → ∃ x, p.IsRoot x := by
    simp only [Theory.model_iff, Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Language.LHom.realize_onSentence, FirstOrder.Field.realize_genericMonicPolyHasRoot]
    constructor
    · intro h p hp
      have hp₀ : p ≠ 0 := by
        rintro rfl
        simp at hp
      have ha : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hp₀)
      obtain ⟨x, hx⟩ := h p.natDegree hp
        ⟨p * C p.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hp₀,
          by rw [mul_comm, natDegree_C_mul ha]⟩
      exact ⟨x, (mul_eq_zero.mp (by simpa only [eval_mul, eval_C] using hx)).resolve_right ha⟩
    · intro h n hn p
      exact h (by simpa only [p.property.2] using hn)
  rw [oddRoot]
  constructor
  · rintro ⟨⟨hs, hsq⟩, hr⟩
    haveI := hs
    refine ⟨hs, IsRealClosed.of_linearOrderedField (fun {a} ha => ?_) hr⟩
    rcases ha.eq_or_lt with he | ht
    · rw [← he]
      exact ⟨0, by simp⟩
    · exact hsq a ht
  · rintro ⟨hs, hr⟩
    haveI := hs
    haveI := hr
    exact ⟨⟨hs, fun _ ha => IsSquare.of_nonneg ha.le⟩, IsRealClosed.exists_isRoot_of_odd_natDegree⟩

open Language in
theorem recoverOrderedField : RecoverOrderedField.{v} := by
  classical
  intro R s hs
  letI := s
  have hring : R ⊨ ringIn.onTheory Theory.field :=
    hs.mono (Set.subset_union_left.trans Set.subset_union_left)
  have horder : R ⊨ orderedRing.linearOrderTheory :=
    hs.mono (Set.subset_union_right.trans Set.subset_union_left)
  letI := ringIn.reduct R
  letI : R ⊨ Theory.field := (ringIn.onTheory_model Theory.field).1 hring
  letI := FirstOrder.Field.fieldOfModelField R
  letI := FirstOrder.Field.compatibleRingOfModelField R
  letI : LinearOrder R := orderedRing.linearOrderOfModels R
  have heq : s = orderedStructure R := by
    apply Structure.ext
    · funext n fn
      cases fn with
      | inl fn =>
        funext xs
        cases fn
        · exact FirstOrder.Ring.CompatibleRing.funMap_add xs
        · exact FirstOrder.Ring.CompatibleRing.funMap_mul xs
        · exact FirstOrder.Ring.CompatibleRing.funMap_neg xs
        · exact FirstOrder.Ring.CompatibleRing.funMap_zero xs
        · exact FirstOrder.Ring.CompatibleRing.funMap_one xs
      | inr fn => exact fn.elim
    · funext n rel
      cases rel with
      | inl rel => exact rel.elim
      | inr rel =>
        cases rel
        funext xs
        exact propext (Language.relMap_leSymb xs)
  refine ⟨inferInstance, inferInstance, ?_, heq⟩
  exact modelOrderedField.1 (heq ▸ hs)

open Language in
theorem recoverRealClosed : RecoverRealClosed.{v} := by
  intro R s hs
  obtain ⟨f, o, _, heq⟩ := recoverOrderedField s
    (hs.mono (Set.subset_union_left.trans Set.subset_union_left))
  letI := f
  letI := o
  obtain ⟨ho, hr⟩ := modelRealClosed.1 (heq ▸ hs)
  exact ⟨f, o, ho, hr, heq⟩

theorem firstOrderCompactness : FirstOrderCompactness.{u,v} :=
  fun _ => Language.Theory.isSatisfiable_iff_isFinitelySatisfiable


open Language in
private theorem satisfiable_union_of_finite {L : Language.{u,v}} {B T : L.Theory}
    (h : ∀ F : Finset L.Sentence, (F : L.Theory) ⊆ T →
      (B ∪ (F : L.Theory)).IsSatisfiable) :
    (B ∪ T).IsSatisfiable := by
  classical
  apply Theory.isSatisfiable_iff_isFinitelySatisfiable.2
  intro F hF
  let G := F.filter (· ∈ T)
  have hG : (G : L.Theory) ⊆ T := fun _ hg => (Finset.mem_filter.mp hg).2
  apply (h G hG).mono
  intro φ hφ
  rcases hF hφ with hb | ht
  · exact Or.inl hb
  · exact Or.inr (Finset.mem_filter.mpr ⟨hφ, ht⟩)

open Language in
private theorem named_satisfiable_of_model {A : Type u} {R : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (c : A → R) {T : (namedOrderedRing A).Theory} (hT : @Theory.Model _ R (namedStructure c) T) :
    ((orderedRing.lhomWithConstants A).onTheory realClosedTheory ∪ T).IsSatisfiable := by
  let i := orderedRing.lhomWithConstants A
  letI := orderedStructure R
  letI := namedStructure c
  haveI : i.IsExpansionOn R := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h : R ⊨ i.onTheory realClosedTheory :=
    (i.onTheory_model realClosedTheory).2 (modelRealClosed.2 ⟨inferInstance, inferInstance⟩)
  haveI := Theory.model_union_iff.2 ⟨h, hT⟩
  exact Theory.Model.isSatisfiable R

open Language in
private theorem named_model_iff {A : Type u} (T : (namedOrderedRing A).Theory) :
    HasRealClosedModel T ↔
      ((orderedRing.lhomWithConstants A).onTheory realClosedTheory ∪ T).IsSatisfiable := by
  let i := orderedRing.lhomWithConstants A
  constructor
  · rintro ⟨R, f, o, ho, hr, c, hc⟩
    letI := f
    letI := o
    haveI := ho
    haveI := hr
    exact named_satisfiable_of_model c hc
  · rintro ⟨M⟩
    let R := M.Carrier
    letI : (namedOrderedRing A).Structure R := M.struc
    letI : orderedRing.Structure R := i.reduct R
    have h : R ⊨ i.onTheory realClosedTheory := M.is_model.mono Set.subset_union_left
    obtain ⟨f, o, ho, hr, hs⟩ :=
      recoverRealClosed (i.reduct R) ((i.onTheory_model realClosedTheory).1 h)
    letI := f
    letI := o
    let c : A → R := fun a => orderedRing.con a
    have hnamed : M.struc = namedStructure c := by
      apply Structure.ext
      · funext n fn xs
        cases fn with
        | inl fn =>
          exact congrArg (fun s : orderedRing.Structure R => s.funMap fn xs) hs
        | inr fn =>
          cases n with
          | zero =>
            have hx : xs = default := Subsingleton.elim _ _
            subst xs
            rfl
          | succ n => exact isEmptyElim fn
      · funext n rel xs
        cases rel with
        | inl rel =>
          exact congrArg (fun s : orderedRing.Structure R => s.RelMap rel xs) hs
        | inr rel => exact isEmptyElim rel
    exact ⟨R, f, o, ho, hr, c, hnamed ▸ M.is_model.mono Set.subset_union_right⟩

open Language in
/-- A witness for a named theory may live in any universe. -/
theorem hasRealClosedModel_of_model {A : Type u} {R : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (c : A → R) {T : (namedOrderedRing A).Theory} (hT : @Theory.Model _ R (namedStructure c) T) :
    HasRealClosedModel T :=
  (named_model_iff T).2 (named_satisfiable_of_model c hT)

open Language in
theorem namedCompactness : NamedCompactness.{u} := by
  intro A T
  constructor
  · intro h F hF
    exact (named_model_iff _).2 ((named_model_iff _).1 h |>.mono
      (Set.union_subset_union_right _ hF))
  · intro h
    exact (named_model_iff T).2 (satisfiable_union_of_finite fun F hF =>
      (named_model_iff _).1 (h F hF))

open Language in
private theorem interpret_sentence {A : Type u} {R : Type v} [Ring R] [LinearOrder R]
    (c : A → R) (φ : Formula A 0) :
    @Sentence.Realize _ R (namedStructure c) (formulaTranslation φ) ↔
      φ.interpret c Fin.elim0 := by
  letI := namedStructure c
  have h := realize_formula_translation c φ Fin.elim0
  have h₁ : (default : Empty → R) = Empty.elim := Subsingleton.elim _ _
  have h₂ : (default : Fin 0 → R) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [Sentence.Realize, Language.Formula.Realize, h₁, h₂] using h

open Language in
private theorem model_translated_theory {A : Type u} {R : Type v} [Ring R] [LinearOrder R]
    (c : A → R) {T : Set (Formula A 0)} (h : ∀ φ ∈ T, φ.interpret c Fin.elim0) :
    @Theory.Model _ R (namedStructure c) (formulaTranslation '' T) := by
  letI := namedStructure c
  refine (Theory.model_iff _).2 ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact (interpret_sentence c φ).2 (h φ hφ)

open Language in
private theorem formula_model_iff {A : Type u} (T : Set (Formula A 0)) :
    HasFormulaModel T ↔ HasRealClosedModel (formulaTranslation '' T) := by
  constructor
  · rintro ⟨R, f, o, ho, hr, c, hc⟩
    letI := f
    letI := o
    exact ⟨R, f, o, ho, hr, c, model_translated_theory c hc⟩
  · rintro ⟨R, f, o, ho, hr, c, hc⟩
    letI := f
    letI := o
    letI := namedStructure c
    exact ⟨R, f, o, ho, hr, c, fun φ hφ =>
      (interpret_sentence c φ).1 (hc.realize_of_mem _ (Set.mem_image_of_mem _ hφ))⟩

/-- A witness for a set of shared-syntax sentences may live in any universe. -/
theorem hasFormulaModel_of_interpret {A : Type u} {R : Type v}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (c : A → R) {T : Set (Formula A 0)} (h : ∀ φ ∈ T, φ.interpret c Fin.elim0) :
    HasFormulaModel T :=
  (formula_model_iff T).2 (hasRealClosedModel_of_model c (model_translated_theory c h))

open Language in
theorem formulaCompactness : FormulaCompactness.{u} := by
  classical
  intro A T
  constructor
  · rintro ⟨R, f, o, ho, hr, c, hc⟩ F hF
    exact ⟨R, f, o, ho, hr, c, fun φ hφ => hc φ (hF hφ)⟩
  · intro h
    apply (formula_model_iff T).2
    apply (namedCompactness _).2
    intro F hF
    obtain ⟨S, hS, hfin, heq⟩ := F.finite_toSet.exists_subset_finite_image_eq hF
    rw [← heq]
    exact (formula_model_iff S).1 (by simpa using h hfin.toFinset (by simpa using hS))

open Language in
theorem diagramCompactness : DiagramCompactness.{u,v,w} := by
  intro L M _ T h
  obtain ⟨N⟩ := satisfiable_union_of_finite h
  letI := (L.lhomWithConstants M).reduct N
  haveI : N ⊨ L.elementaryDiagram M := N.is_model.mono Set.subset_union_left
  exact ⟨N, ⟨ElementaryEmbedding.ofModelsElementaryDiagram _ _ _⟩⟩

open Language in
theorem diagramCompactnessWithNames : DiagramCompactnessWithNames.{u,v,w,a} := by
  intro L M _ A T
  let i := (L[[M]]).lhomWithConstants A
  let D := i.onTheory (L.elementaryDiagram M)
  change (∀ F : Finset L[[M]][[A]].Sentence, (F : L[[M]][[A]].Theory) ⊆ T →
    (D ∪ (F : L[[M]][[A]].Theory)).IsSatisfiable) → _
  intro h
  obtain ⟨N⟩ := satisfiable_union_of_finite h
  letI := i.reduct N
  letI := (L.lhomWithConstants M).reduct N
  haveI : N ⊨ L.elementaryDiagram M :=
    (i.onTheory_model _).1 (N.is_model.mono Set.subset_union_left)
  exact ⟨N, ⟨ElementaryEmbedding.ofModelsElementaryDiagram _ _ _⟩⟩

end JointGeometry.GEO13_Compactness
