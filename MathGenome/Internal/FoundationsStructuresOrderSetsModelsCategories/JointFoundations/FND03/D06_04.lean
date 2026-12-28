import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D06_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TameInclusion
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MixedExample
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RingTranslation

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TameEquiv
namespace JointFoundations.FND03.AKE
open FirstOrder FirstOrder.Language ValuedSyntax RingTranslation
open JointFoundations.FND03.Valued (Residue residueMap)
universe u

theorem tameEquivalence_conditional (pos : Valued.Laws.tameEquiv.{u}) :
    tameEquivalenceType.{u} := by
  intro K L _ _ A B p _ _ _ _ ha hb
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · let : Fact p.Prime := ⟨hp⟩
    exact pos A B p ha hb
  · let := CharP.charP_to_charZero (Residue A)
    let := CharP.charP_to_charZero (Residue B)
    exact equivalence A B ha.1 hb.1

theorem tameElementary_conditional : tameElementaryType.{u} := by
  intro K L _ _ A B f i ha hb s
  obtain ⟨p,hp⟩ := CharP.exists (Residue B)
  rcases CharP.char_is_prime_or_zero (Residue B) p with pr | rfl
  · let : Fact p.Prime := ⟨pr⟩
    exact (Valued.tameInclusion i p ha hb s.1 s.2).1
  · let := CharP.charP_to_charZero (Residue B)
    let := (residueMap i).charZero
    exact (inclusion A B ha.1 hb.1 f i).mpr s

private noncomputable def rootTest : Conditions Binary Empty 0 :=
  .imp (.all (.imp (.eq (MvPolynomial.X (Sum.inr 0) ^ 2) 3) .bot)) .bot

private theorem rootTest_iff {K : Type*} [Field K] (A : ValuationSubring K) :
    let := divStructure A
    (K ⊨ (rootTest.formula : divLanguage.Sentence)) ↔ ∃ x : K, x ^ 2 = 3 := by
  let := divStructure A
  refine (formulaTruth (divRel A.valuation) default rootTest default).trans ?_
  simp [rootTest, Conditions.Holds, Fin.snoc]

theorem mixedObstruction_conditional : mixedObstructionType := by
  obtain ⟨h,A,e,_,_,_,_,_,ha,⟨r⟩,ca,sa⟩ := Mixed.mixedExample 3 (.inl rfl)
  obtain ⟨k,B,d,_,_,_,_,_,hb,⟨s⟩,cb,sb⟩ := Mixed.mixedExample 6 (.inr rfl)
  let := h
  let := k
  let := divStructure A
  let := divStructure B
  have yes := sa.mpr rfl
  have no : ¬ ∃ x : Mixed.K 6, x ^ 2 = 3 := fun hx => (by norm_num : (6 : ℚ_[3]) ≠ 3) (sb.mp hx)
  refine ⟨h,k,A,B,ca,cb,ha,hb,⟨e⟩,⟨d⟩,⟨r⟩,⟨s⟩,⟨e.trans d.symm⟩,⟨r.trans s.symm⟩,yes,no,?_⟩
  intro eq
  exact no ((rootTest_iff B).mp ((elementarilyEquivalent_iff.mp eq rootTest.formula).mp
    ((rootTest_iff A).mpr yes)))

end JointFoundations.FND03.AKE

universe v8_closure_7bef37740ec8ecd7_u0
theorem _root_.«JointFoundations».«FND03».«AKE».«mixedObstruction» : _root_.«JointFoundations».«FND03».«AKE».«mixedObstructionType» :=
  @_root_.«JointFoundations».«FND03».«AKE».«mixedObstruction_conditional»
theorem _root_.«JointFoundations».«FND03».«AKE».«tameElementary» : _root_.«JointFoundations».«FND03».«AKE».«tameElementaryType».{v8_closure_7bef37740ec8ecd7_u0} :=
  @_root_.«JointFoundations».«FND03».«AKE».«tameElementary_conditional».{v8_closure_7bef37740ec8ecd7_u0}
theorem _root_.«JointFoundations».«FND03».«AKE».«tameEquivalence» : _root_.«JointFoundations».«FND03».«AKE».«tameEquivalenceType».{v8_closure_7bef37740ec8ecd7_u0} :=
  @_root_.«JointFoundations».«FND03».«AKE».«tameEquivalence_conditional».{v8_closure_7bef37740ec8ecd7_u0} (@_root_.«JointFoundations».«FND03».«Valued».«tameEquiv».{v8_closure_7bef37740ec8ecd7_u0})
