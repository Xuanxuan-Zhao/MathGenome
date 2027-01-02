import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BasisStep
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_03
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.BasisStep
open Lightface SequenceTrees Oracle KBOrder C05_01 C05_02 FND04.PairData
open private bitJoin bitGraph from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section

private theorem secondInput (r : ℕ) :
    C (ctx none 2 r) (fun a => a.1 1) :=
  (C.input _).right.eq fun a => by simp [ctx,num,List.ofFn_succ,tupleT]

-- Simulate a bounded run using just the graph of the selected real.
private theorem stageCode {r} (j : Fin r) (e : ℕ) :
    C (ctx none 2 r) (fun a =>
      Encodable.encode (phiStage e (graph (a.2 j)) (a.1 1) (a.1 0))) := by
  let E := ctx none 2 r
  let Z := fun a : Numbers 2 × Reals r => graph (a.2 j)
  let D : Env (Numbers 2 × Reals r) :=
    ⟨fun a => Oracle.join (Z a) (Z a), E.d⟩
  have he : ∀ a, D.X a = Oracle.join (Z a) (graph (a.2 j)) := fun _ => rfl
  have i : C D (fun a => a.1 1) :=
    (C.input D).right.eq fun a => by simp [D,E,ctx,num,List.ofFn_succ,tupleT]
  have s : C D (fun a => a.1 0) :=
    (C.input D).left.eq fun a => by simp [D,E,ctx,num,List.ofFn_succ,tupleT]
  have t := (C.last E).bin (C.const _ 2) Primrec.nat_div
  have b := C.pull (D := E.more) (parts none 2 r j)
    (fun a => (a.1,fstT (a.2/2))) (fun _ => rfl)
    ((C.input E).lift.pair t.left)
  have hy : C E.more (fun a => characteristic (D.X a.1) a.2) := by
    apply C.eq (eqTest b t.right)
    intro a
    simp only [D,Z,characteristic,bitJoin,bitGraph,ite_self]
    simp [truth,characteristic,bit,Bool.toNat]
  have h := (boundedRun he (C.const D e) i s).map
    (Primrec.encode.comp (output_pr.comp unpackPR))
  apply (h.subst (E := E) id (C.input E) hy).eq
  intro a
  simp [Z,phiStage,(correspondence _ _ _ _).2]

private theorem analytic {r} {P : Lightface.Relation 0 r} (h : Arithmetic none P) :
    Sigma11 none P := by
  refine ⟨_,arithSub (m := 0) (r := r+1) h Prod.fst (fun a => Fin.tail a.2)
    (C.input _) (combine (fun j => parts none 0 _ j.succ)),?_⟩
  intro a x
  simp

private theorem runs (e : ℕ) (j k : Fin 2) :
    Sigma11 (m := 0) (r := 2) none (fun _ x => computes e (graph (x j)) (x k)) := by
  have h : Arithmetic (m := 2) (r := 2) none (fun a x =>
      phiStage e (graph (x j)) (a 1) (a 0) = some (x k (a 1))) := by
    apply testArith
    apply C.eq (eqTest (stageCode j e)
      (((parts none 2 2 k).atIndex (secondInput 2)).map (Primrec.encode.comp Primrec.option_some)))
    intro a
    apply truthEq
    exact Encodable.encode_injective.eq_iff
  apply sigmaEq (analytic (allArith (Arith.ex h)))
  intro a x
  simp only [show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,Fin.cons_succ,
    Fin.cons_zero,computes,phi,mem_eval_iff,phiStage]

private def partialAt (e : ℕ) (x : Baire) :=
  ∃ i, ∀ s, phiStage e (graph x) i s = none

private theorem partialSigma (e : ℕ) :
    Sigma11 none (reals {x | partialAt e x}) := by
  have h : Arithmetic (m := 2) (r := 1) none (fun a x =>
      phiStage e (graph (x 0)) (a 1) (a 0) = none) := by
    apply testArith
    apply C.eq (eqTest (stageCode 0 e) (C.const _ (Encodable.encode (none : Option ℕ))))
    intro a
    apply truthEq
    exact Encodable.encode_injective.eq_iff
  apply sigmaEq (analytic (Arith.ex (allArith h)))
  intro a x
  simp only [show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,Fin.cons_succ,
    Fin.cons_zero,reals,Set.mem_ofPred_eq,partialAt]

private theorem paired {A : Set Baire} (ha : Sigma11 none (reals A))
    (e : ℕ) (j k : Fin 2) :
    Sigma11 (m := 0) (r := 1) none (fun _ x => ∃ y : Baire, y ∈ A ∧
      computes e (graph ((Fin.cons y x : Reals 2) j)) ((Fin.cons y x : Reals 2) k)) := by
  have h : Sigma11 (m := 0) (r := 2) none (fun _ x => x 0 ∈ A) :=
    mapSigma ha (fun a _ => a) (fun _ x => one (x 0)) (C.input _)
      (combine (fun _ => parts none 0 2 0))
  apply sigmaEq (C05_01.projection none _ (C05_01.finite none _ _ h (runs e j k)).1)
  intro a x
  simp only [Fin.cons_zero]

private theorem uniqueOutput {e X y w} (h : computes e X y) (g : computes e X w) :
    y = w := funext fun i => Part.mem_unique (h i) (g i)

private theorem failure (e : ℕ) (x : Baire) :
    (partialAt e x ∨ ∃ y ∈ wellOrdersᶜ, computes e (graph x) y) ↔
    ¬ ∃ y ∈ wellOrders, computes e (graph x) y := by
  constructor
  · rintro (⟨i,h⟩ | ⟨y,hy,h⟩) ⟨w,hw,g⟩
    · obtain ⟨s,hs⟩ := (mem_eval_iff ..).mp (g i)
      cases (h s).symm.trans hs
    · exact hy ((uniqueOutput h g).symm ▸ hw)
  · intro h
    by_cases p : partialAt e x
    · exact Or.inl p
    have total (i : ℕ) : ∃ n, n ∈ phi e (graph x) i := by
      by_contra bad
      apply p
      refine ⟨i,fun s => ?_⟩
      cases hs : phiStage e (graph x) i s with
      | none => rfl
      | some n => exact (bad ⟨n,(mem_eval_iff ..).mpr ⟨s,hs⟩⟩).elim
    choose y hy using total
    exact Or.inr ⟨y,fun hw => h ⟨y,hw,hy⟩,hy⟩

theorem step : Expected.step := by
  intro P hp ha e
  let Q := {x ∈ P | ¬ ∃ y ∈ wellOrders, computes e (graph x) y}
  by_cases b : Q.Nonempty
  · refine ⟨Q,b,fun _ h => h.1,?_,Or.inl (fun _ h => h.2)⟩
    have neg : Sigma11 none (reals wellOrdersᶜ) := woPi none
    have bad := (C05_01.finite none _ _ (partialSigma e) (paired neg e 1 0)).2
    apply sigmaEq (C05_01.finite none _ _ ha bad).1
    intro a x
    simp only [reals,Set.mem_ofPred_eq,Q,show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
      Fin.cons_succ,Fin.cons_zero,failure]
  have good (x) (hx : x ∈ P) : ∃ y ∈ wellOrders, computes e (graph x) y :=
    not_not.mp (fun h => b ⟨x,hx,h⟩)
  let A := {y | ∃ x ∈ P, computes e (graph x) y}
  have image : Sigma11 none (reals A) := by
    apply sigmaEq (paired ha e 0 1)
    intro a x
    simp only [reals,A,Set.mem_ofPred_eq,show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,
      Fin.cons_succ,Fin.cons_zero]
  have sub : A ⊆ wellOrders := by
    rintro y ⟨x,hx,h⟩
    obtain ⟨w,hw,g⟩ := good x hx
    exact uniqueOutput g h ▸ hw
  obtain ⟨γ,hγ,lt⟩ := C05_03.boundedness none A image sub
  exact ⟨P,hp,Set.Subset.rfl,ha,Or.inr ⟨γ,hγ,fun x hx =>
    ⟨good x hx,fun y h => lt y ⟨x,hx,h⟩⟩⟩⟩

end
end PC2D1.FND05.BasisStep
