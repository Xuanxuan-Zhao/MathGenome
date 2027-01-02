import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ProofRep
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ProofCheck
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.ProofRep
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck PABase PACollect Graph C03_02 Function
set_option maxHeartbeats 1500000

namespace Interface
def checker := ProofRep.checker
def proof := ProofRep.proof
def pr := ProofRep.pr
def box := ProofRep.box
end Interface

open private bit bitDecides bitSat liftGraph argsUpdate from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_02
open private N en stdN from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.QFinite

private theorem representBit {G : Family} (c : Graph.Correct G)
    (s : PRScheme 2) (hv : ∀ i ∈ (G s).fv, i ≤ 2)
    {b : F} {ws : List Nat} (hd : Delta0 b) (e : G s = exBlock ws b) :
    Decides 2 (fun x => s.eval x = 1) (bit b ws) ∧
    valid (equivalent (bit b ws) ((G s).inst 0 (numeral 1))) := by
  have r := liftGraph (ws := ws) (fun x y => y = s.eval x) hd (e ▸ hv)
    (by rw [← e]; exact standardCorrect c s) (fun _ _ _ a d => a.trans d.symm)
  refine ⟨bitDecides s hd r, ?_⟩
  have h : valid (equivalent (LeastGraph.F b ws 0) (exBlock ws b)) := by
    apply bridge b ws 0 hd
    intro M st ne H ρ u w hu hw
    let L : Model := ⟨M,st,ne,⟨H⟩⟩
    have output (a : L) (ha : sat (Function.update ρ 0 a) (exBlock ws b)) :
        Rel L s (args 2 ρ) a := by
      rw [← e] at ha
      have ha' := (c s L (Function.update ρ 0 a)).mp ha
      change Rel L s (args 2 (Function.update ρ 0 a)) (Function.update ρ 0 a 0) at ha'
      rwa [argsUpdate,update_self] at ha'
    exact (unique (N := L) s _).unique (output u hu) (output w hw)
  rw [← e] at h
  apply validOf
  intro L ρ
  rw [equivSat,bitSat,instn]
  exact (equivSat _ _ _).mp ((closure _).mp (Hilbert.sound h L L.pa.out) _)

private theorem closedNum (n : Nat) : (numeral n : T).varFinset = ∅ := by
  induction n with
  | zero => simp [numeral,zero]
  | succ n ih => simp [numeral,succ,ih]

theorem existence : Expected.existence := by
  obtain ⟨G,c,h⟩ := familyExists
  choose parts hp using (show ∀ P f, ∃ k, ProofCheck.Correct P f k from components)
  have forms (P : List Nat) (S : Presentation) :
      ∃ w b, Delta0 b ∧ G (V (parts P S.toFlags) S.E) = exBlock w b :=
    (h _).1
  choose ws body hbody using forms
  let d : Data := ⟨G,parts,ws,body⟩
  refine ⟨d,equations c,eliminates c,?_,hp,?_⟩
  · intro n s
    exact ⟨(h s).1,(h s).2,standardCorrect c s,functional c s⟩
  intro P S
  let s := checker d P S
  obtain ⟨hd,e⟩ := hbody P S
  have rep : Decides 2 (fun x => s.eval x = 1) (proof d P S) ∧
      valid (equivalent (proof d P S) ((G s).inst 0 (numeral 1))) :=
    representBit c s (h s).2 hd e
  have tree (ρ : Nat → Nat) : TrueInNat (proof d P S) ρ ↔
      ∃ a, form a = ρ 2 ∧ Tree P S.toFlags (tester S.E) (ρ 1) a := by
    rw [rep.1.2.2.1]
    have ar : args 2 ρ = pairArgs (ρ 1) (ρ 2) := by
      funext i
      fin_cases i <;> rfl
    rw [ar]
    exact ((checking P S _ (hp P S.toFlags)).2 _ _).2
  have free (i : Nat) (hi : i ∈ (pr d P S).fv) : i = 2 := by
    obtain ⟨ne,mem⟩ := (fvEx _ _ _).mp hi
    obtain ⟨lo,up⟩ := rep.1.2.1 i mem
    omega
  let := standard
  have prov (ρ : Nat → Nat) : TrueInNat (pr d P S) ρ ↔
      ∃ a, form a = ρ 2 ∧ Derives (certified P S.toFlags (tester S.E)) a := by
    change sat ρ (.ex 1 (proof d P S)) ↔ _
    rw [exn]
    change (∃ p, TrueInNat (proof d P S) (Function.update ρ 1 p)) ↔ _
    simp only [tree,update_self,update_of_ne (by decide : (2 : Nat) ≠ 1),← decoration P S.toFlags (tester S.E)]
    exact ⟨fun ⟨p,a,ha,hp⟩ => ⟨a,ha,p,hp⟩,fun ⟨a,ha,p,hp⟩ => ⟨p,a,ha,hp⟩⟩
  refine ⟨hd,e,rep.1,rep.2,tree,?_,free,prov,?_⟩
  · obtain ⟨xs,b,hb,eq⟩ := rep.1.1
    unfold pr
    rw [eq]
    exact ⟨1::xs,b,hb,rfl⟩
  intro A
  constructor
  · apply Finset.eq_empty_of_forall_notMem
    intro i hi
    unfold box Formula.inst Formula.fv at hi
    rw [Hilbert.toSub,FOL.SubProof.free] at hi
    obtain ⟨j,hj,hi⟩ := hi
    have hj' := free j hj
    simp [hj',FOL.single,codeNumeral,closedNum] at hi
  · intro ρ
    change sat ρ ((pr d P S).inst 2 (numeral (form A.val))) ↔ _
    rw [instn,en,stdN]
    apply (prov _).trans
    rw [update_self]
    exact ⟨fun ⟨a,ha,h⟩ => (form_injective ha) ▸ h,fun h => ⟨_,rfl,h⟩⟩

noncomputable def fixed : Data := Classical.choose existence
theorem fixed_good : Good fixed := Classical.choose_spec existence

end PC2D1.FND04.ProofRep
