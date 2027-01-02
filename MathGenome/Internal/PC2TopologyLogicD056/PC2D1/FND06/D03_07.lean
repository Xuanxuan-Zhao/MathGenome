import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ThinSections
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PartialNames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D03_05

namespace PC2D1.FND06.D03_07
open FND05 Lightface SequenceTrees C05_01 PartialNames
open Presented (Data canonical PointHYP)
universe u v
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {z : Base} {D : Data X} {E : Data Y} {P : X → Y → Prop}

private theorem necessary (hE : FastCodes.Available z E) (h : Uniformizable z D E P) :
    HasPoints z D E P := by
  obtain ⟨G, hg, sub, sel⟩ := h
  intro x hx
  obtain ⟨y, hy, hu⟩ := sel x hx
  have hc : {w | G x w}.Countable :=
    (Set.countable_singleton y).mono fun w hw => hu w hw
  exact ⟨y, sub x y hy, ThinSections.sections z D E hE G hg.1 x hc y hy⟩

private theorem swapSigma {S : Lightface.Relation 0 2} (hs : Sigma11 z S) (m : ℕ) :
    Sigma11 (m := m) (r := 2) z
      (fun _ x => S Fin.elim0 (Fin.cons (x 1) (fun _ => x 0))) := by
  apply C05_02.mapSigma hs (fun _ _ => Fin.elim0)
    (fun _ x => Fin.cons (x 1) (fun _ => x 0)) (C.const _ _)
  apply combine
  intro i
  cases i using Fin.cases with
  | zero => exact parts z m 2 1
  | succ j => exact parts z m 2 0

private theorem validSigma (hE : FastCodes.Available z E) (m : ℕ) :
    Sigma11 (m := m) (r := 2) z (fun _ x => ∃ y, canonical E y = x 0) := by
  have h := FastCodes.sigmaArith (FastCodes.arithmetic z E hE .canon .canon).1
  exact C05_02.mapSigma (m := m) (r := 2) h (fun _ _ => Fin.elim0)
    (fun _ x _ => x 0) (C.const _ _) (combine fun _ => parts z m 2 0)

private theorem domainSigma (hE : FastCodes.Available z E) (h : SigmaPair z D E P) :
    Presented.Sigma11 z D {x | ∃ y, P x y} := by
  obtain ⟨S, hs, agree⟩ := h
  refine ⟨_, projection (r := 1) z _ (C05_01.finite z _ _ (validSigma hE 0)
    (swapSigma hs 0)).1, ?_⟩
  intro x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨canonical E y, ⟨y,rfl⟩, (agree x y).mp hy⟩
  · rintro ⟨p, ⟨y, hy⟩, hp⟩
    change canonical E y = p at hy
    subst p
    exact ⟨y, (agree x y).mpr hp⟩

private def Candidate (z : Base) (D : Data X) (E : Data Y) (P : X → Y → Prop)
    (x : X) (n : ℕ) :=
  ∃ y, value z n (canonical D x) (canonical E y) ∧ P x y

private theorem candidatePi (hE : FastCodes.Available z E)
    (h : SigmaPair z D E (fun x y => ¬ P x y)) :
    ∃ R : Lightface.Relation 1 1, Pi11 z R ∧
      ∀ x n, Candidate z D E P x n ↔ R (Fin.cons n Fin.elim0) (fun _ => canonical D x) := by
  obtain ⟨S, hs, agree⟩ := h
  have v : Pi11 (m := 1) (r := 2) z (fun _ x => ∃ y, canonical E y = x 0) := by
    apply piAr
    exact arithSub (m := 1) (r := 2) (FastCodes.arithmetic z E hE .canon .canon).1
      (fun _ => Fin.elim0) (fun a _ => a.2 0) (C.const _ _) (combine fun _ => parts z 1 2 0)
  have u : Pi11 (m := 1) (r := 2) z
      (fun _ x => ¬ S Fin.elim0 (Fin.cons (x 1) (fun _ => x 0))) :=
    FastCodes.sigmaEq (swapSigma hs 1) fun _ _ => not_not.symm
  refine ⟨_, valuePi (m := 0) (r := 1) 0 (piAnd v u), ?_⟩
  intro x n
  constructor
  · rintro ⟨y, d, p⟩
    exact ⟨canonical E y, d, ⟨y,rfl⟩, fun t => (agree x y).mpr t p⟩
  · rintro ⟨p, d, ⟨y, hy⟩, t⟩
    change canonical E y = p at hy
    subst p
    exact ⟨y, d, Classical.byContradiction fun hp => t ((agree x y).mp hp)⟩

private def test (z : Base) (Q : Lightface.Relation 1 1) (b : Prop) :
    Lightface.Relation 0 2 := fun a x =>
  ∃ n, Q (Fin.cons n a) (fun _ => x 0) ∧
    ∃ p, value z n (x 0) p ∧ (p = x 1 ↔ b)

private theorem testPi {Q : Lightface.Relation 1 1} (hq : Pi11 z Q) (b : Prop) :
    Pi11 z (test z Q b) := by
  have q : Pi11 (m := 1) (r := 2) z (fun a x => Q a (fun _ => x 0)) :=
    C05_02.mapSigma (m := 1) (r := 2) (P := fun a x => ¬ Q a x) hq
      (fun a _ => a) (fun _ x _ => x 0) (C.input _) (combine fun _ => parts z 1 2 0)
  exact ((C05_01.numbers (m := 0) z _).2
    (piAnd q (comparison (m := 0) z 0 1 b).1)).1

private theorem testAt {Q : Lightface.Relation 1 1} {x : X} {y : Y} {n : ℕ}
    (hn : Q (Fin.cons n Fin.elim0) (fun _ => canonical D x))
    (hu : ∀ k, Q (Fin.cons k Fin.elim0) (fun _ => canonical D x) → k = n)
    (hv : value z n (canonical D x) (canonical E y)) (w : Y) (b : Prop) :
    test z Q b Fin.elim0 (Fin.cons (canonical D x) (fun _ => canonical E w)) ↔
      (y = w ↔ b) := by
  have inj : Function.Injective (canonical E) :=
    ((FastCodes.topology E).2 _ (by simp)).2.1
  constructor
  · rintro ⟨k,hk,p,hp,he⟩
    have ek := hu k hk
    subst k
    have ep : p = canonical E y := (defined hv.1).unique hp hv
    subst p
    exact inj.eq_iff.symm.trans he
  · intro he
    exact ⟨n,hn,_,hv,inj.eq_iff.trans he⟩

theorem criterion : Expected.criterion.{u,v} := by
  intro X tx Y ty z D E hE P hP
  suffices h : HasPoints z D E P →
      Uniformizable z D E P ∧ Presented.Delta11 z D {x | ∃ y, P x y} from
    ⟨⟨necessary hE, fun hp => (h hp).1⟩, fun hp => (h hp).2⟩
  intro hp
  obtain ⟨R,hr,ar⟩ := candidatePi hE hP.2
  have dom (x : X) : (∃ y, P x y) ↔
      ∃ n, R (Fin.cons n Fin.elim0) (fun _ => canonical D x) := by
    constructor
    · intro hx
      obtain ⟨y,py,hy⟩ := hp x hx
      obtain ⟨n,hn⟩ := ((enumeration z (canonical D x)).2 (canonical E y)).mp hy
      exact ⟨n,(ar x n).mp ⟨y,hn,py⟩⟩
    · rintro ⟨n,hn⟩
      obtain ⟨y,_,py⟩ := (ar x n).mpr hn
      exact ⟨y,py⟩
  have ds := domainSigma hE hP.1
  refine ⟨?_,ds,_,((C05_01.numbers (m := 0) z _).2 hr).1,fun x => not_congr (dom x)⟩
  obtain ⟨Q,hq,sub,sel⟩ := C05_09.selection (m := 0) z R hr
  let T := fun (b : Prop) (x : X) (y : Y) =>
    test z Q b Fin.elim0 (Fin.cons (canonical D x) (fun _ => canonical E y))
  have chosen (x) (hx : ∃ y, P x y) :
      ∃ y, P x y ∧ ∀ w b, T b x w ↔ (y = w ↔ b) := by
    obtain ⟨n,hn,hu⟩ := sel _ _ ((dom x).mp hx)
    obtain ⟨y,hv,py⟩ := (ar x n).mpr (sub _ _ hn)
    exact ⟨y,py,testAt hn hu hv⟩
  have inside (x y) (h : T True x y) : ∃ w, P x w := by
    obtain ⟨n,hn,_⟩ := h
    exact (dom x).mpr ⟨n,sub _ _ hn⟩
  refine ⟨T True, ⟨?_,_,testPi hq True,fun _ _ => Iff.rfl⟩, ?_, ?_⟩
  · obtain ⟨A,ha,agree⟩ := ds
    have lift := C05_02.mapSigma (m := 0) (r := 2) ha (fun a _ => a)
      (fun _ x _ => x 0) (C.input _) (combine fun _ => parts z 0 2 0)
    refine ⟨_,(C05_01.finite z _ _ lift (testPi hq False)).1,?_⟩
    intro x w
    change T True x w ↔ A Fin.elim0 (fun _ => canonical D x) ∧ ¬ T False x w
    rw [← agree x]
    change T True x w ↔ (∃ y, P x y) ∧ ¬ T False x w
    by_cases hx : ∃ y, P x y
    · obtain ⟨y,_,e⟩ := chosen x hx
      simp [e,hx]
    · exact ⟨fun h => False.elim (hx (inside x w h)), fun h => False.elim (hx h.1)⟩
  · intro x w hw
    obtain ⟨y,py,e⟩ := chosen x (inside x w hw)
    exact ((e w True).mp hw |>.mpr trivial) ▸ py
  · intro x hx
    obtain ⟨y,_,e⟩ := chosen x hx
    exact ⟨y,(e y True).mpr (by simp),fun w hw => ((e w True).mp hw |>.mpr trivial).symm⟩

end PC2D1.FND06.D03_07
