import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PartialNames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.OrderTable
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TruthColumns
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ThinSections
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_03
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.D03_06
open FND05 Lightface SequenceTrees Oracle C05_01 C05_02 FND04.PairData FND04.Pair
open TruthColumns
open private closedTable pos deq D.neg D.closed K.both pairEq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TruthColumns
noncomputable section
universe u v
set_option maxHeartbeats 600000

theorem restricted : Expected.restricted := PartialNames.restricted

theorem presented : Expected.presented.{u,v} := by
  rintro X t Y s z D E he Q ⟨P,hP,e⟩
  have h := PartialNames.presented (m := 0) (r := 1) z E he 0 P hP
  refine ⟨_,h,fun x => ?_⟩
  change (¬ ∃ y, Presented.PointHYP z D x E y ∧ Q x y) ↔ _
  simp only [e]
  rfl

private def ans (p : Baire) : Baire := fun i => fstT (p i)
private def aux (p : Baire) : Baire := fun i => sndT (p i)
private def sectionOf (F : Table 1) (n : ℕ) : Set Baire :=
  {p | aux p 0 ≠ 0 ∧ aux p = F (one n) (one (ans p))}

variable {z : Base} {P : Lightface.Relation 1 1} {F : Table 1}

private theorem closed_section (h : Columns z P F) : Closed z (sectionOf F) := by
  let E := ctx z 1 1
  have ha : RC E (fun b => ans (b.2 0)) := C.left (parts z 1 1 0)
  have hw : RC E (fun b => aux (b.2 0)) := C.right (parts z 1 1 0)
  have hx := combine (E := E) (r := 1) (x := fun b => one (ans (b.2 0))) (fun _ => ha)
  have hy := joinRead (Z := fun _ => oracle z) (w := fun b => real b.2) (fun _ => rfl) hx
  have k := closedTable h (E := E) Prod.fst (fun b => one (ans (b.2 0)))
    (fun b => aux (b.2 0)) (C.input _) hy hw
  obtain ⟨r,d,e⟩ := K.both (D.closed (D.neg (deq (hw.atIndex (C.const E 0)) (C.const E 0)))) k
  let f := fun a : Numbers 2 × Reals 1 => ((Fin.tail a.1,a.2),a.1 0)
  obtain ⟨i,t⟩ := headTail z 1 1
  obtain ⟨j,hj⟩ := C.program (C.pull (D := ctx z 2 1) d f (fun _ => rfl) (t.pair i))
  refine ⟨fun a x => r (f (a,x)),⟨j,fun a x => hj (a,x)⟩,?_⟩
  intro n p
  simp only [f,Fin.tail_cons,Fin.cons_zero]
  exact e (one n,one p)

private theorem singleton_hyp {S : ℕ → Set Baire} (h : Closed z S)
    (n : ℕ) (u : ∃! p, p ∈ S n) : (S n ∩ C05_05.HYP z).Nonempty := by
  obtain ⟨p,hp,uniq⟩ := u
  obtain ⟨R,hr,e⟩ := h
  refine ⟨p,hp,ThinSections.singleton z p ?_⟩
  have a := arithSub (m := 0) (r := 1) (allArith (Arith.atom hr))
    (fun _ => one n) Prod.snd (C.const _ _) (combine (parts z 0 1))
  have eq : reals {p} = (fun _ x => ∀ i, R (Fin.cons i (one n)) x) := by
    funext b x
    have ex : one (x 0) = x := funext fun j => by rw [Subsingleton.elim j 0]; rfl
    apply propext
    change x 0 = p ↔ _
    have t := e n (x 0)
    change x 0 ∈ S n ↔ ∀ i, R (Fin.cons i (one n)) (one (x 0)) at t
    rw [ex] at t
    rw [← t]
    exact ⟨fun w => w.symm ▸ hp,uniq _⟩
  rw [eq]
  exact a

private theorem projection {p : Baire} (h : p ∈ C05_05.HYP z) : ans p ∈ C05_05.HYP z := by
  apply (D03_03.graphBridge z _).mpr
  let R : Lightface.Relation 2 1 := fun a x => fstT (x 0 (a 0)) = a 1
  refine D03_03.hyper z p _ (ThinSections.graphDelta h) R (Arith.atom ?_) (fun _ => Iff.rfl)
  obtain ⟨i,t⟩ := headTail z 1 1
  have v := (C.splitNum (a := fun a : Numbers 2 × Reals 1 => Fin.tail a.1) t).1
  obtain ⟨e,he⟩ := C.program (deq ((parts z 2 1 0).atIndex i).left v)
  exact ⟨e,fun a x => he (a,x)⟩

private theorem mem_section (h : Columns z P F) (n : ℕ) (p : Baire) :
    p ∈ sectionOf F n ↔ P (one n) (one (ans p)) ∧ aux p = F (one n) (one (ans p)) := by
  change (_ ∧ _) ↔ _
  rw [← pos h]
  exact and_congr_left fun e => by rw [e]

theorem spectorGandy : Expected.spectorGandy := by
  intro z A hA
  obtain ⟨K,L,_,_,_,_,_,_,_,a,good⟩ := OrderTable.table z A hA
  obtain ⟨F,_,cols,_⟩ := TruthColumns.closing z _ a
  have hc := closed_section cols
  refine ⟨sectionOf F,hc,fun n => ?_⟩
  have unique : n ∈ A → ∃! p, p ∈ sectionOf F n := by
    intro hn
    obtain ⟨x,hx,_,u⟩ := (good n).1 hn
    let w := F (one n) (one x)
    let p : Baire := fun i => pairT (x i) (w i)
    have ep : ans p = x ∧ aux p = w := (pairEq p x w).mp rfl
    refine ⟨p,(mem_section cols n p).mpr ?_,?_⟩
    · rw [ep.1]
      exact ⟨hx,ep.2⟩
    · intro q hq
      obtain ⟨b,c⟩ := (mem_section cols n q).mp hq
      have eq := u (ans q) b
      rw [eq] at c
      exact (pairEq q x w).mpr ⟨eq,c⟩
  have back : (sectionOf F n ∩ C05_05.HYP z).Nonempty → n ∈ A := by
    rintro ⟨p,hp,hh⟩
    by_contra hn
    exact (good n).2 hn (ans p) ((mem_section cols n p).mp hp).1 (projection hh)
  exact ⟨⟨fun hn => singleton_hyp hc n (unique hn),back⟩,
    ⟨unique,fun u => back (singleton_hyp hc n u)⟩⟩
end
end PC2D1.FND06.D03_06
