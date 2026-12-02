import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.AbsorptionExcludesLinearLoss
import Mathlib.Order.Preorder.Finite

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TransportFromPin
/-! V213, conditional on the two V212 transport statements. -/

namespace TopicsUA.CSP.AbsorptionExcludesLinearLoss

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Strong.StepsSpec
open FailingStrongCapsSpec (Meets)
open CrucialInstanceSpec (crucialTable)
open PinAndCrucialTableWitnessSpec (lower)

universe u v

private theorem strong_of_step {X : Type u} [Finite X] {n : ℕ}
    {M : Algebra (signature n) X} {B C : Set X} {T : StepType M}
    (hB : isStrong M () B) (ht : isChainType T) (hC : nonemptySubalgebra M C)
    (hs : isStep () T C B) : isStrong M () C := by
  obtain ⟨c⟩ := hB
  refine ⟨{
    ambient := c.ambient
    length := c.length + 1
    domain := Fin.snoc c.domain C
    first := (Fin.snoc_castSucc _ _ 0).trans c.first
    last := Fin.snoc_last _ _
    subalgebra := fun i => Fin.lastCases ?_ (fun j => ?_) i
    label := Fin.snoc c.label T
    chainType := fun i => Fin.lastCases ?_ (fun j => ?_) i
    step := fun i => Fin.lastCases ?_ (fun j => ?_) i }⟩
  · simpa only [Fin.snoc_last] using hC
  · simpa only [Fin.snoc_castSucc] using c.subalgebra j
  · simpa only [Fin.snoc_last] using ht
  · simpa only [Fin.snoc_castSucc] using c.chainType j
  · simpa only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, c.last] using hs
  · simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using c.step j

variable {V : Type v} {D : V → Type u}

private theorem mem_solutions_iff (I : TableInstance D) (a : I.Assignment) :
    a ∈ I.solutionsSpec ↔ ∀ T ∈ I.constraints, T.holdsSpec a := by
  constructor
  · intro h T hT
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hT
    exact h i
  · intro h i
    exact h _ (List.get_mem _ _)

private theorem cap_solvable_iff (I : TableInstance D) (U : ∀ i, Set (D i)) :
    (I.capSpec U).SolvableSpec ↔ Meets I.solutionsSpec U := by
  have cap_iff (a : (I.capSpec U).Assignment) :
      a ∈ (I.capSpec U).solutionsSpec ↔ (fun i => (a i).val) ∈ I.solutionsSpec := by
    rw [mem_solutions_iff, mem_solutions_iff]
    change (∀ T ∈ I.constraints.map (fun T => T.capSpec U), T.holdsSpec a) ↔ _
    simp only [List.mem_map]
    exact ⟨fun h T hT => h _ ⟨T, hT, rfl⟩,
      fun h _ ⟨T, hT, e⟩ => e ▸ (show (T.capSpec U).holdsSpec a from h T hT)⟩
  exact ⟨fun ⟨a, ha⟩ => ⟨_, (cap_iff a).mp ha, fun i => (a i).property⟩,
    fun ⟨a, ha, hU⟩ => ⟨fun i => ⟨a i, hU i⟩, (cap_iff _).mpr ha⟩⟩

private theorem crucial_rows_ne_univ [∀ i, Finite (D i)] {n : ℕ}
    {I : TableInstance D} {A : ∀ i, Algebra (signature n) (D i)}
    {C : ∀ i, Set (D i)} {k : I.Index} (h : crucialTable I A C k) :
    (I.table k).rows ≠ Set.univ := by
  intro hfull
  obtain ⟨a, ha, hC⟩ := (cap_solvable_iff _ _).mp h.2.1
  apply h.1 ((cap_solvable_iff I C).mpr ⟨a, ?_, hC⟩)
  intro j
  by_cases hj : j = k
  · subst j
    simp [Table.holdsSpec, hfull]
  · apply (mem_solutions_iff _ _).mp ha
    apply List.mem_append_left
    apply List.mem_eraseIdx_iff_getElem.mpr
    exact ⟨j.val, j.isLt, fun he => hj (Fin.ext he), rfl⟩

private theorem meets_mono {R : Set (∀ i, D i)} {B C : ∀ i, Set (D i)}
    (h : B ≤ C) (hm : Meets R B) : Meets R C := by
  obtain ⟨a, ha, hB⟩ := hm
  exact ⟨a, ha, fun i => h i (hB i)⟩

/-- V213 derived from V212. Only the absorption branch is needed in the proof. -/
theorem noCrucialLinearTable_conditional
    (excludeAbsorbingPin : TransportFromPinSpec.excludeAbsorbingPin.{u, v})
    (_transportDividingPin : TransportFromPinSpec.transportDividingPin.{u, v}) :
    AbsorptionExcludesLinearLossSpec.noCrucialLinearTable.{u, v} := by
  classical
  intro V _ D _ _ n I A U C hcompat hsub hstrong hU hweak k hlinear hcrucial
  have hstep (i : V) (h : C i ≠ U i) :
      baStep (A i) () (C i) (U i) ∨ centerStep (A i) () (C i) (U i) := by
    rcases hweak with hBA | hCenter
    · exact Or.inl ((hBA i).resolve_left h)
    · exact Or.inr ((hCenter i).resolve_left h)
  have hCU : C ≤ U := by
    intro i
    by_cases h : C i = U i
    · exact h.le
    · rcases hstep i h with hs | hs <;> exact hs.2.1.2.le
  have hstrongC (i : V) : isStrong (A i) () (C i) := by
    by_cases h : C i = U i
    · exact h ▸ hstrong i
    · rcases hstep i h with hs | hs
      · exact strong_of_step (T := .BA) (hstrong i) trivial hs.2.1.1 hs
      · exact strong_of_step (T := .C) (hstrong i) trivial hs.2.1.1 hs
  let mixed : Set (∀ i, Set (D i)) :=
    {W | (∀ i, W i = U i ∨ W i = C i) ∧ Meets I.solutionsSpec W}
  have hMixed : mixed.Nonempty := ⟨U, fun i => Or.inl rfl, hU⟩
  obtain ⟨W, ⟨hW, hsolW⟩, hmin⟩ := (Set.toFinite mixed).exists_minimal hMixed
  have hCW (i : V) : C i ⊆ W i := by
    rcases hW i with hw | hw
    · rw [hw]
      exact hCU i
    · rw [hw]
  have hWne : W ≠ C := by
    rintro rfl
    exact hcrucial.1 ((cap_solvable_iff I W).mpr hsolW)
  obtain ⟨z, hz⟩ : ∃ z, W z ≠ C z := by
    by_contra! h
    exact hWne (funext h)
  have hzU : W z = U z := (hW z).resolve_right hz
  let P := lower W z (C z)
  have hPz : P z = C z := by simp [P, lower]
  have hPi {i : V} (hi : i ≠ z) : P i = W i := by simp [P, lower, hi]
  have hPW : P ≤ W := by
    intro i
    by_cases hi : i = z
    · subst i
      rw [hPz]
      exact hCW z
    · rw [hPi hi]
  have hCP : C ≤ P := by
    intro i
    by_cases hi : i = z
    · subst i
      rw [hPz]
    · rw [hPi hi]
      exact hCW i
  have hfail : ¬ (I.capSpec P).SolvableSpec := by
    intro hp
    have hpMixed : P ∈ mixed := by
      refine ⟨fun i => ?_, (cap_solvable_iff I P).mp hp⟩
      by_cases hi : i = z
      · subst i
        exact Or.inr hPz
      · rw [hPi hi]
        exact hW i
    have hWP : W ≤ P := hmin hpMixed hPW
    exact hz (le_antisymm (hPz ▸ hWP z) (hCW z))
  have hcrucialP : crucialTable I A P k :=
    ⟨hfail, (cap_solvable_iff _ _).mpr
      (meets_mono hCP ((cap_solvable_iff _ _).mp hcrucial.2.1)), hcrucial.2.2⟩
  have hstrongW (i : V) : isStrong (A i) () (W i) := by
    rcases hW i with hw | hw
    · exact hw ▸ hstrong i
    · exact hw ▸ hstrongC i
  have hzstep := hstep z (hzU ▸ Ne.symm hz)
  rw [← hzU] at hzstep
  exact excludeAbsorbingPin I A k W z (C z) hcompat hsub hstrongW hsolW hzstep
    hcrucialP (crucial_rows_ne_univ hcrucial) hlinear

end TopicsUA.CSP.AbsorptionExcludesLinearLoss

universe v8_closure_b662e450b51b6705_u0 v8_closure_b662e450b51b6705_u1
theorem _root_.«TopicsUA».«CSP».«AbsorptionExcludesLinearLoss».«noCrucialLinearTable» : _root_.«TopicsUA».«CSP».«AbsorptionExcludesLinearLossSpec».«noCrucialLinearTable».{v8_closure_b662e450b51b6705_u0, v8_closure_b662e450b51b6705_u1} :=
  @_root_.«TopicsUA».«CSP».«AbsorptionExcludesLinearLoss».«noCrucialLinearTable_conditional».{v8_closure_b662e450b51b6705_u0, v8_closure_b662e450b51b6705_u1} (@_root_.«TopicsUA».«CSP».«TransportFromPin».«excludeAbsorbingPin».{v8_closure_b662e450b51b6705_u0, v8_closure_b662e450b51b6705_u1}) (@_root_.«TopicsUA».«CSP».«TransportFromPin».«transportDividingPin».{v8_closure_b662e450b51b6705_u0, v8_closure_b662e450b51b6705_u1})
