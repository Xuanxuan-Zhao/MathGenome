import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FastCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_03
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.D03_02
open FND05 Lightface SequenceTrees Oracle StringCodes KBOrder C05_01 C05_02
open FND04.PairData FND04.Pair
open private evenBit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section
universe u

private theorem rowCode {α : Type} {E : Env α} {r} (a : α → Numbers r)
    (h : ∀ j, C E (fun p => a p j)) : C E (fun p => code (List.ofFn (a p))) := by
  induction r with
  | zero => simpa [code] using C.const E 0
  | succ r ih =>
    apply ((h 0).bin (ih (fun p => Fin.tail (a p)) (fun j => h j.succ)) cons_pr).eq
    intro p
    rw [List.ofFn_succ]
    rfl

private theorem marked (T : SequenceTrees.Tree ℕ) (s : List ℕ) :
    treeName T (code s) = 1 ↔ s ∈ T.val := by
  simp [treeName,characteristic,bit,Set.mem_image,codeInj.eq_iff]

private theorem nodeTruth (T : SequenceTrees.Tree ℕ) (q : ℕ) :
    truth (decode q ∈ T.val) = treeName T q := by
  have h : q ∈ code '' T.val ↔ decode q ∈ T.val := by
    constructor
    · rintro ⟨s,p,rfl⟩
      simpa using p
    · exact fun p => ⟨_,p,code_decode q⟩
  unfold truth treeName characteristic
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [bit,h]

theorem projection : Expected.projection := by
  refine ⟨?_,C05_01.universality⟩
  intro m r z P hp
  refine ⟨(trees z P).mp hp,?_⟩
  obtain ⟨e,p⟩ := TreeNormalForm.single.2.2 z P hp
  let S := fun (a : Numbers m) (x : Reals r) =>
    sectionTree (oracle z) r e (num a) (fun i => List.ofFn (rows x i))
  refine ⟨S,fun a x => (p a x).trans (branch (oracle z) e (num a) x).symm,?_⟩
  let D := (ctx z m r).more
  have hz : RC D (fun _ => characteristic (oracle z)) := by
    apply ((C.last D).map Primrec.nat_double).query.eq
    intro a
    simp [D,ctx,Env.more,inputOracle,characteristic,evenBit]
  have hx : RC D (fun b i => code (List.ofFn (rows b.1.2 i))) := by
    apply rowCode (E := D.more) (fun b => rows b.1.1.2 b.2)
    intro j
    exact (RC.pull (D := D) (parts z m r j) Prod.fst (fun _ => rfl)
      (C.input (ctx z m r)).lift)
  have h := sectionC (E := D) (Z := fun _ => oracle z)
    (x := fun b i => List.ofFn (rows b.1.2 i)) hz hx (C.const _ r) (C.const _ e)
    (C.input (ctx z m r)).lift (C.last (ctx z m r))
  obtain ⟨d,hd⟩ := h.program
  refine ⟨d,fun a x q => ?_⟩
  rw [← nodeTruth]
  exact hd ((a,x),q)

theorem names : Expected.names.{u} := by
  intro X t z D h A ha k
  exact projection.1 z _ (((FastCodes.classes z D h A).2.2.2 k).1.mp ha)

theorem wfPi (z : Base) : Pi11 z (reals wfCodes) := by
  let D := ctx z 1 2
  have n : C D (fun a => a.1 0) := (C.input D).eq fun a => by
    simp [D,ctx,num,List.ofFn_succ,tupleT]
  have t := C.tab (E := ctx z 1 2) (w := fun b : Numbers 1 × Reals 2 => b.2 0) n (parts z 1 2 0)
  have h : Arithmetic (m := 1) (r := 2) z
      (fun a x => x 1 (code (SequenceTrees.initial (x 0) (a 0))) = 1) := by
    simp only [rangeInit] at t
    exact testArith (eqTest ((parts z 1 2 1).atIndex t) (C.const _ 1))
  refine ⟨_,allArith h,fun a x => ?_⟩
  simp only [reals,wfCodes,Set.mem_setOf_eq,not_not,Fin.cons_zero,
    show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,Fin.cons_succ]

theorem wfName (T : SequenceTrees.Tree ℕ) : treeName T ∈ wfCodes ↔ WellFoundedTree T := by
  simp [wfCodes,marked,WellFoundedTree,body]

theorem completeness : Expected.completeness := by
  intro z
  refine ⟨wfPi z,wfName,?_⟩
  intro A ha
  obtain ⟨e,p⟩ := TreeNormalForm.single.2.2 z _ ha
  refine ⟨witnessTree z e,treeC z e,fun x => ?_⟩
  rw [wfName]
  have h : x ∉ A ↔ ∃ w, w ∈ body (witnessTree z e x) := by
    have t := branch (oracle z) e 0 (one x)
    simpa only [reals,witnessTree,rows,List.ofFn_succ,List.ofFn_zero,one] using
      (p Fin.elim0 (one x)).trans t.symm
  exact (not_not.symm.trans (not_congr h))

theorem indices : Expected.indices := by
  intro z
  obtain ⟨T,_,d,p,h⟩ := C05_02.indices z
  refine ⟨T,d,p,?_⟩
  intro hs
  obtain ⟨A,ha,k⟩ := (separation z).1
  obtain ⟨f,hf,e⟩ := h A ha
  apply k
  apply sigmaEq (mapSigma (m := 1) (r := 0) hs
    (fun a _ => one (f (a 0))) (fun _ _ => Fin.elim0) ?_ ?_)
  · intro a x
    exact (e (a 0)).symm
  · simp only [oneNum]
    apply ((C.input (ctx z 1 0)).map hf).eq
    intro b
    simp [ctx,num,List.ofFn_succ,tupleT]
  · exact C.const _ 0

theorem bound : Expected.bound := by
  intro z A ha hw
  obtain ⟨γ,hγ,h⟩ := C05_03.boundedness z A ha hw
  refine ⟨γ,hγ,?_,h⟩
  rw [(KBOrder.bound z).1] at hγ
  exact hγ

end
end PC2D1.FND06.D03_02
