import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuedSyntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Valuation

noncomputable section
namespace JointFoundations.FND03.Valued
universe u

abbrev divLanguage : ValuedSyntax.divLanguageType := ValuedSyntax.divLanguage
abbrev divStructure : ValuedSyntax.divStructureType.{u} := @ValuedSyntax.divStructure
abbrev signature : ValuedSyntax.signatureType := ValuedSyntax.signature
abbrev threeSorted : ValuedSyntax.threeSortedType.{u} := @ValuedSyntax.threeSorted
abbrev denefPas : ValuedSyntax.denefPasType.{u} := @ValuedSyntax.denefPas

variable {K : Type u} [Field K] (A : ValuationSubring K)

theorem zeroDivides (b : K) : Divides A 0 b ↔ b = 0 := by
  simp [Divides]

theorem idealTest (x : K) :
    (∃ a : A, (a : K) = x ∧ a ∈ maximalIdeal A) ↔ Divides A 1 x ∧ ¬ Divides A x 1 := by
  rw [divides_iff_value_le, divides_iff_value_le, value_one, not_le]
  constructor
  · rintro ⟨a,rfl,h⟩
    exact ⟨(mem_iff_value_nonneg A _).mp a.property,
      (mem_maximalIdeal_iff_value_pos A a).mp h⟩
  · rintro ⟨h,h'⟩
    exact ⟨⟨x,(mem_iff_value_nonneg A x).mpr h⟩,rfl,
      (mem_maximalIdeal_iff_value_pos A _).mpr h'⟩

theorem unitTest (x : A) : IsUnit x ↔ value A x = 0 := by
  rw [A.valuation_eq_one_iff, le_antisymm_iff, le_antisymm_iff (a := value A x),
    ← value_one A, ← divides_iff_value_le, ← divides_iff_value_le]
  simp [Divides, and_comm]

open scoped Classical in
theorem residueAngular (ac : ValuedSyntax.Angular A) (x : K) :
    residue A x = if value A x = 0 then ac.val x else 0 := by
  by_cases h : x ∈ A
  · rw [residue, dite_eq_left h]
    let a : A := ⟨x,h⟩
    split
    · next he =>
        obtain ⟨u,hu⟩ := (unitTest A a).mpr he
        change IsLocalRing.residue A a = ac.val (a : K)
        rw [← hu]
        exact (ac.property.2.1 u).symm
    · next he =>
        exact (IsLocalRing.residue_eq_zero_iff a).mpr
          ((mem_maximalIdeal_iff_value_pos A a).mpr
            (lt_of_le_of_ne ((mem_iff_value_nonneg A x).mp h) (Ne.symm he)))
  · have hn : value A x ≠ 0 := fun e => h ((mem_iff_value_nonneg A x).mpr e.ge)
    rw [residue, dite_eq_right h, ite_eq_right hn]

theorem splitValue (P : WithTop (Gamma A) → Prop) :
    ((∃ x, P x) ↔ P ⊤ ∨ ∃ g : Gamma A, P ↑g) ∧
    ((∀ x, P x) ↔ P ⊤ ∧ ∀ g : Gamma A, P ↑g) := by
  refine ⟨⟨?_, ?_⟩, ⟨fun h => ⟨h _, fun g => h ↑g⟩, ?_⟩⟩
  · rintro ⟨x,h⟩
    cases x with
    | top => exact Or.inl h
    | coe g => exact Or.inr ⟨g,h⟩
  · rintro (h | ⟨g,h⟩)
    · exact ⟨⊤,h⟩
    · exact ⟨↑g,h⟩
  · intro h x
    cases x with
    | top => exact h.1
    | coe g => exact h.2 g

end JointFoundations.FND03.Valued
