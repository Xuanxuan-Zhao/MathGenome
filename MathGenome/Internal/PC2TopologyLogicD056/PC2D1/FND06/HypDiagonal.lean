import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.HypDiagonal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PartialNames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_05
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.HypDiagonal
open FND05 Lightface SequenceTrees Oracle C05_01 FastCodes PartialNames
open private bitJoin from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section
set_option maxHeartbeats 170000

variable {m r : ℕ} {P : Lightface.Relation m r}

/-- Simulate the parameter-free test by suppressing even oracle queries. -/
private theorem extendArith (z : Base) (h : Arithmetic none P) : Arithmetic z P := by
  induction h with
  | @atom m R h =>
    obtain ⟨e,p⟩ := h
    let E := ctx z m r
    have hy : C E.more (fun b => characteristic (inputOracle none b.1.2) b.2) := by
      have i := C.last E
      apply ((i.bin (C.const _ 2) Primrec.nat_mod).pick (C.const _ 0) i.query).eq
      rintro ⟨a,n⟩
      simp only [E,Env.more,ctx,inputOracle,characteristic,bitJoin]
      rcases show n%2 = 0 ∨ n%2 = 1 by omega with hn|hn <;> simp [hn,oracle,bit]
    obtain ⟨d,q⟩ := ((C.const E e).simulate (Y := fun a : Args m r => inputOracle none a.2) (v := fun a => characteristic {_t : ℕ | R a.1 a.2} 0) (C.input E) hy
      (fun a => p a.1 a.2)).program
    exact Arith.atom ⟨d,fun a x => q (a,x)⟩
  | neg _ ih => exact Arith.neg ih
  | conj _ _ ih jh => exact Arith.conj ih jh
  | ex _ ih => exact Arith.ex ih

private theorem extendSigma (z : Base) (h : Sigma11 none P) : Sigma11 z P := by
  obtain ⟨Q,u,v⟩ := h
  exact ⟨Q,extendArith z u,v⟩

private abbrev zeroReal : Baire := fun _ => 0

private theorem covered {y : Baire} (h : y ∈ C05_05.HYP none) :
    ∃ e, value none e zeroReal y := by
  apply ((enumeration none zeroReal).2 y).mp
  have d := (D03_03.graphBridge none y).mp h
  exact ⟨extendSigma _ d.1,extendSigma _ d.2⟩

private abbrev analyticHyp :=
  Sigma11 (m := 0) (r := 1) none (fun _ x => x 0 ∈ C05_05.HYP none)

private theorem liftHyp (h : analyticHyp) (m : ℕ) :
    Sigma11 (m := m) (r := 1) none (fun _ x => x 0 ∈ C05_05.HYP none) :=
  C05_02.mapSigma h (fun _ _ => Fin.elim0) (fun _ x => x) (C.const _ _)
    (combine (x := Prod.snd) (parts none m 1))

private theorem names :
    Pi11 (m := 1) (r := 1) none (fun a x => value none (a 0) zeroReal (x 0)) := by
  have p := (comparison (m := 0) (r := 2) none 0 1 True).1
  let f : Reals 1 → Reals 2 := fun x => ![zeroReal,x 0]
  have u : ∀ j, RC (ctx none 1 1) (fun a => f a.2 j) := by
    intro j
    fin_cases j
    · exact C.const _ 0
    · exact parts none 1 1 0
  apply sigmaEq (C05_02.mapSigma (m := 1) (r := 1) p (fun a _ => a) (fun _ x => f x)
    (C.input _) (combine (x := fun a : Args 1 1 => f a.2) u))
  intro a x
  simp [f]

private abbrev header (n : ℕ) : Numbers 1 := fun _ => n
private abbrev emptyCols (_ : ℕ) : Reals 0 := Fin.elim0

private theorem transposeGraph {R : ℕ → ℕ → Prop}
    (h : D03_05.SigmaOn none header emptyCols R) :
    Sigma11 (m := 2) (r := 0) none (fun a _ => R (a 0) (a 1)) := by
  obtain ⟨S,s,e⟩ := h
  have i := (headTail none 1 0).1
  have j := (headTail none 1 0).2.splitNum (a := fun a : Args 2 0 => Fin.tail a.1)
  have t : C (ctx none 2 0) (fun a => num (header (a.1 0))) := by
    exact i.eq fun a => by simp [num,header,List.ofFn_succ,FND04.PairData.tupleT]
  apply sigmaEq (C05_02.mapSigma (m := 2) (r := 0) s
    (fun a _ => Fin.cons (a 1) (header (a 0))) (fun _ _ => Fin.elim0)
    (j.1.cons (a := fun a : Args 2 0 => header (a.1 0)) t) (C.const _ _))
  exact fun a _ => (e _ _).symm

private def avoid (Q : Baire → ℕ → Prop) (n k : ℕ) :=
  ¬ ∃ y, y ∈ C05_05.HYP none ∧ Q y n ∧ y n = k

private theorem avoidPi (h : analyticHyp) {Q : Baire → ℕ → Prop}
    (q : D03_05.SigmaOn (m := 0) (r := 1) none (fun _ => Fin.elim0) (fun y _ => y) Q) :
    D03_05.PiOn none header emptyCols (avoid Q) := by
  obtain ⟨S,s,e⟩ := q
  have u : Sigma11 (m := 2) (r := 1) none (fun a x => Q (x 0) (a 1)) := by
    apply sigmaEq (C05_02.mapSigma (m := 2) (r := 1) s
      (fun a _ => Fin.tail a) (fun _ x => x) (headTail none 1 1).2
      (combine (x := Prod.snd) (parts none 2 1)))
    intro a x
    have ea : Fin.tail a = Fin.cons (a 1) (Fin.elim0 : Numbers 0) := by
      funext j
      fin_cases j
      rfl
    have ex : x = fun _ => x 0 := by funext j; fin_cases j; rfl
    exact (iff_of_eq (congrArg₂ S ea ex)).trans (e _ _).symm
  have d : Arithmetic (m := 2) (r := 1) none (fun a x => x 0 (a 1) = a 0) :=
    relA Primrec.eq ((parts none 2 1 0).atIndex (up hdHead)) hdHead
  have b := (C05_01.finite none _ _ (liftHyp h 2)
    (C05_01.finite none _ _ u (sigmaArith d)).1).1
  refine ⟨_,C05_01.projection (r := 0) none _ b,?_⟩
  intro n k
  exact not_not

/-- Choose a name on HYP, then choose a diagonal digit avoiding the
unique real assigned to that index, if any. -/
theorem nonanalytic : Expected.nonanalytic := by
  intro h
  let P := fun (y : Baire) n => y ∈ C05_05.HYP none → value none n zeroReal y
  have t (y) : ∃ n, P y n := by
    by_cases hy : y ∈ C05_05.HYP none
    · obtain ⟨n,u⟩ := covered hy
      exact ⟨n,fun _ => u⟩
    exact ⟨0,fun u => (hy u).elim⟩
  have p : D03_05.PiOn (m := 0) (r := 1) none (fun _ => Fin.elim0) (fun y _ => y) P :=
    ⟨_,piImp (liftHyp h 1) names,fun _ _ => Iff.rfl⟩
  obtain ⟨Q,_,sub,sel,s⟩ := D03_05.selection _ _ _ _ p
  have total (n) : ∃ k, avoid Q n k := by
    by_cases u : ∃ y, y ∈ C05_05.HYP none ∧ Q y n
    · obtain ⟨y,hy,q⟩ := u
      have v := sub y n q hy
      refine ⟨y n + 1,?_⟩
      rintro ⟨x,hx,r,e⟩
      have eq := (defined v.1).unique (sub x n r hx) v
      subst x
      exact Nat.ne_of_lt (Nat.lt_succ_self _) e
    exact ⟨0,fun ⟨y,hy,q,_⟩ => u ⟨y,hy,q⟩⟩
  obtain ⟨R,neg,ok,uniq,pos⟩ := D03_05.selection _ _ _ _ (avoidPi h (s t))
  choose f hf using fun n => (uniq n (total n)).exists
  have eq (a : Numbers 2) : R (a 0) (a 1) ↔ f (a 0) = a 1 :=
    ⟨fun v => (uniq _ (total _)).unique (hf _) v,fun e => e ▸ hf (a 0)⟩
  have hf' : f ∈ C05_05.HYP none := by
    apply (D03_03.graphBridge none f).mpr
    exact ⟨sigmaEq (transposeGraph (pos total)) (fun a _ => eq a),
      sigmaEq (transposeGraph neg) (fun a _ => not_congr (eq a))⟩
  obtain ⟨n,q,_⟩ := sel f (t f)
  exact ok n _ (hf n) ⟨f,hf',q,rfl⟩

end
end PC2D1.FND06.HypDiagonal
