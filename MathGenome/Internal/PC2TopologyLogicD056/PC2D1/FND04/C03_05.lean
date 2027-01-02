import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Undecidable
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ProofRep
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PABase
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.C03_05
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck ProofRep Diagonal Function
open private Sat instSat conjSat exSat evalEmbed reductModels freeEmbed numClosed
  numDep numRed closedInstance from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Diagonal
open private absurdProof from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Undecidable

variable {P : List ℕ}

private theorem termCode (t : Tm []) : term (embedTerm P t) = term t := by
  induction t with
  | var => rfl
  | func f ts ih => simp only [embedTerm,term,ih]

private theorem formulaCode (a : Fm []) : form (embed P a) = form a := by
  induction a with
  | atom r => exact Fin.elim0 r.val
  | _ => simp_all only [embed,form,termCode]

private theorem matrixFree {b : Fm []} (hb : ∀ i ∈ b.fv, 0 < i ∧ i ≤ 2)
    (k : ℕ) : ∀ i ∈ (embed P (b.inst 2 (numeral k))).fv, i = 1 := by
  rw [freeEmbed]
  intro i hi
  unfold Formula.fv Formula.inst at hi
  rw [Hilbert.toSub,FOL.SubProof.free] at hi
  obtain ⟨j,hj,h⟩ := hi
  obtain ⟨hl,hu⟩ := hb j hj
  rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
  · simpa [FOL.single] using h
  · simp [FOL.single,numClosed] at h

section
variable {M : Type} [(lang []).Structure M] [Nonempty M]

private theorem swapEx (ρ : ℕ → M) (b : Fm []) (k : ℕ) :
    Sat ρ ((Formula.ex 1 b).inst 2 (numeral k)) ↔
    Sat ρ (.ex 1 (b.inst 2 (numeral k))) := by
  rw [instSat,exSat,exSat]
  apply exists_congr
  intro y
  rw [instSat,numDep (update ρ 1 y) ρ,update_comm (by decide : (2 : ℕ) ≠ 1)]

private def values (n k : ℕ) (i : ℕ) := if i = 1 then n else k

private theorem numeralTest (ρ : ℕ → M) (b : Fm []) (hb : ∀ i ∈ b.fv, 0 < i ∧ i ≤ 2)
    (n k : ℕ) :
    Sat (update ρ 1 ((numeral (P := []) n).realize ρ)) (b.inst 2 (numeral k)) ↔
    Sat ρ (b.subst (numeral ∘ values n k)) := by
  rw [instSat]
  unfold Sat
  rw [Hilbert.toSub,FOL.SubProof.sat]
  apply FOL.SubProof.dep
  intro i hi
  obtain ⟨hl,hu⟩ := hb i hi
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
  · simp [values]
  · simp [values,numDep (P := []) (update ρ 1 _) ρ]

end

private theorem testExpanded {M : Type} [(lang P).Structure M] [Nonempty M]
    (ρ : ℕ → M) (b : Fm []) (hb : ∀ i ∈ b.fv, 0 < i ∧ i ≤ 2)
    (n k : ℕ) :
    letI := reduct P M
    Sat ρ ((embed P (b.inst 2 (numeral k))).inst 1 (numeral n)) ↔
    Sat ρ (b.subst (numeral ∘ values n k)) := by
  let _ := reduct P M
  rw [instSat,evalEmbed,← numRed (P := P),numeralTest ρ b hb]

set_option maxHeartbeats 1200000 in
theorem first : Expected.first := by
  intro P S T he hc d hd
  obtain ⟨_,_,dec,_,tree,_,free,_,boxCorrect⟩ := hd.2.2.2.2 P S
  let b := proof d P S
  have hb : ∀ i ∈ b.fv, 0 < i ∧ i ≤ 2 := dec.2.1
  have hn : ∀ i ∈ (pr d P S).neg.fv, i = 2 := by
    simpa only [Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv,
      Finset.union_empty] using free
  obtain ⟨G,hG⟩ := fixedPoint [] 2 (pr d P S).neg hn
  let A : Sentence (lang P) := ⟨embed P G.val, (freeEmbed G.val).trans G.property⟩
  have code : form A.val = form G.val := formulaCode G.val
  let k := form G.val
  let B := embed P (b.inst 2 (numeral k))
  have hB : ∀ i ∈ B.fv, i = 1 := matrixFree hb k
  have modelQ {M : Type} [(lang P).Structure M] [Nonempty M] (H : Hilbert.Models T M) :
      Hilbert.Models (Q P) M := fun s hs => Hilbert.sound (he s hs) M H
  have diag {M : Type} [(lang []).Structure M] [Nonempty M]
      (H : Hilbert.Models (Q []) M) (ρ : ℕ → M) :
      Sat ρ G.val ↔ ¬ Sat ρ ((pr d P S).inst 2 (numeral k)) := by
    obtain ⟨u,v⟩ := (conjSat _ _ _).mp (Hilbert.sound hG M H ρ)
    exact ⟨u,v⟩
  have expanded {M : Type} [(lang P).Structure M] [Nonempty M]
      (H : Hilbert.Models T M) (ρ : ℕ → M) :
      Sat ρ A.val ↔ ¬ Sat ρ (.ex 1 B) := by
    let _ := reduct P M
    refine (evalEmbed (P := P) ρ G.val).trans ((diag (reductModels (modelQ H)) ρ).trans ?_)
    apply not_congr
    exact (swapEx ρ b k).trans (evalEmbed (P := P) ρ (.ex 1 (b.inst 2 (numeral k)))).symm
  let R := fun n => (checker d P S).eval (C03_02.args 2 (values n k)) = 1
  have verifies (n : ℕ) : R n ↔ Tree P S.toFlags (tester S.E) n A.val := by
    refine (dec.2.2.1 (values n k)).symm.trans ((tree _).trans ?_)
    change (∃ a, form a = form G.val ∧ Tree P S.toFlags (tester S.E) n a) ↔ _
    rw [← code]
    exact ⟨fun ⟨a,e,h⟩ => form_injective e ▸ h, fun h => ⟨_,rfl,h⟩⟩
  have unprovable : ¬ Proves T A := by
    intro h
    obtain ⟨n,ht⟩ := (decoration P S.toFlags (tester S.E) A.val).mpr h
    have hp := (dec.2.2.2 (values n k)).1 ((verifies n).mpr ht)
    apply absurdProof hc
    intro M _ _ H ρ
    apply (expanded H ρ).mp (Hilbert.sound h M H ρ)
    apply (exSat ρ B 1).mpr
    refine ⟨(numeral (P := P) n).realize ρ, (instSat ρ B 1 (numeral n)).mp ?_⟩
    let _ := reduct P M
    exact (testExpanded (P := P) ρ b hb n k).mpr
      (Hilbert.sound hp M (reductModels (modelQ H)) ρ)
  refine ⟨G,A,code,hG,?_,unprovable,?_⟩
  · intro ρ
    let _ := standard
    have H : Hilbert.Models (Q []) ℕ := fun s hs => PABase.standardPA s (.inl hs)
    apply (diag H ρ).mpr
    intro h
    apply unprovable
    apply ((boxCorrect A).2 ρ).mp
    unfold box codeNumeral
    rw [code]
    exact h
  · intro hw hneg
    apply hw 1 B hB
    · have cl : (Formula.ex 1 B).fv = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        simp only [Formula.ex,Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv,
          Finset.union_empty,Finset.mem_erase] at hi
        exact hi.1 (hB i hi.2)
      apply (Hilbert.complete T ⟨_,cl⟩).mpr
      intro M _ _ H ρ
      exact Classical.byContradiction fun h =>
        Hilbert.sound hneg M H ρ ((expanded H ρ).mpr h)
    · intro n
      have bad : ¬ R n := fun h => unprovable
        ((decoration P S.toFlags (tester S.E) A.val).mp ⟨n,(verifies n).mp h⟩)
      have hp := (dec.2.2.2 (values n k)).2 bad
      have cl : (B.inst 1 (numeral n)).neg.fv = ∅ := by
        simpa only [Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv,
          Finset.union_empty] using closedInstance B 1 hB n
      apply (Hilbert.complete T ⟨_,cl⟩).mpr
      intro M _ _ H ρ h
      let _ := reduct P M
      exact Hilbert.sound hp M (reductModels (modelQ H)) ρ
        ((testExpanded (P := P) ρ b hb n k).mp h)

theorem result : Expected.result :=
  ⟨fun _ _ he hc => Undecidable.noRegisterDecision he hc,
    Undecidable.essential, Undecidable.incomplete, ProofRep.existence, first⟩

end PC2D1.FND04.C03_05
