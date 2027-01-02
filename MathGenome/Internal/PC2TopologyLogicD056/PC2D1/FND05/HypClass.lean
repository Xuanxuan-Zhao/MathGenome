import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.HypClass
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.HypClass
open Lightface Oracle JumpHierarchy KBOrder SequenceTrees C05_01 C05_02
open FND04.PairData FND04.Pair
open private Form Form.pull Form.congr Form.neg Form.and Form.iff Form.or Form.ex Form.all
  Form.fixed Form.read Access Access.base Access.run Access.jumpAt from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.JumpHierarchy

noncomputable section
open scoped Classical
set_option maxHeartbeats 250000
abbrev Impl.Describes := HypClass.Describes

theorem nonvacuous : Expected.nonvacuous := fun z _ c hw _ => JumpHierarchy.unique z c hw

theorem indexed : Expected.indexed := by
  intro z x
  rw [C05_05.reals]
  constructor
  · rintro ⟨c,hw,⟨e,he⟩,H,hh,d,hd⟩
    refine ⟨e,d,c,hw,he,fun G hg => ?_⟩
    rwa [(nonvacuous z e c hw he).unique hg hh]
  · rintro ⟨e,d,c,hw,he,hd⟩
    obtain ⟨H,hh,_⟩ := nonvacuous z e c hw he
    exact ⟨c,hw,⟨e,he⟩,H,hh,d,hd H hh⟩

private def ones (z : Base) (e : ℕ) := {n | 1 ∈ phi e (oracle z) n}

private theorem readChar (S : Set ℕ) : readSet (characteristic S) = S := by
  ext n
  by_cases h : n ∈ S <;> simp [readSet,characteristic,bit,h]

private theorem recover {z e S} (h : computes e (oracle z) (characteristic S)) :
    ones z e = S := by
  refine Eq.trans ?_ (readChar S)
  ext n
  exact ⟨fun p => Part.mem_unique (h n) p,fun p => by
    change characteristic S n = 1 at p
    change 1 ∈ phi e (oracle z) n
    rw [← p]; exact h n⟩

theorem single : Expected.single := by
  rintro z e d x y ⟨c,hc,he,hx⟩ ⟨b,hb,hf,hy⟩
  have eq := coding.1.injective ((recover he).symm.trans (recover hf))
  subst b
  obtain ⟨H,hH,_⟩ := nonvacuous z e c hc he
  exact funext fun n => Part.mem_unique (hx H hH n) (hy H hH n)

theorem countable : Expected.countable := by
  intro z
  have h (x : C05_05.HYP z) : ∃ p : ℕ × ℕ, Describes z p.1 p.2 x.val := by
    obtain ⟨e,d,h⟩ := (indexed z _).mp x.property
    exact ⟨(e,d),h⟩
  choose f hf using h
  have inj : Function.Injective f := by
    intro x y eq
    have k := hf x
    rw [eq] at k
    exact Subtype.ext (single _ _ _ _ _ k (hf y))
  exact inj.countable

variable {z : Base}

private theorem baseAccess {α : Type} [Primcodable α] (z : Base) :
    Access z (fun _ : α => fun _ => oracle z) :=
  Form.fixed (turingLE.refl _) Primrec.fst

private theorem digit {α : Type} [Primcodable α] {g v : α → ℕ}
    (hg : Primrec g) (hv : Primrec v) :
    Form z (fun a x => x 0 (g a) = v a) := by
  intro m f hf
  apply testArith
  exact eqTest ((parts z m 1 0).atIndex ((C.input _).map (hg.comp hf)))
    ((C.input _).map (hv.comp hf))

private theorem output {A : Reals 1 → Set ℕ} (h : Access z
    (fun _ : ℕ × ℕ × ℕ => A)) {e g : ℕ → ℕ} (he : Primrec e) (hg : Primrec g) :
    Form z (fun p : ℕ => fun x => computes (e p) (A x) (fun i => x 0 (g i))) := by
  have i : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := .comp .fst .snd
  have d := digit (z := z) (hg.comp i) Primrec.fst
  have r := Access.run h (he.comp (Primrec.snd.comp .snd)) i Primrec.fst
  apply Form.congr (Form.all (Form.ex (Form.and d r)))
  intro p x
  simp [computes]

private def total (z : Base) (e : ℕ) :=
  ∀ n, 0 ∈ phi e (oracle z) n ∨ 1 ∈ phi e (oracle z) n

private theorem totalForm (z : Base) :
    Form z (fun p : ℕ => fun _ => total z (sndT p)) := by
  have run (b : ℕ) := Access.run (baseAccess (α := ℕ × ℕ) z)
    (sndT_pr.comp Primrec.snd) Primrec.fst (.const b)
  exact Form.all (Form.or (run 0) (run 1))

private theorem totalChar {e} (h : total z e) :
    computes e (oracle z) (characteristic (ones z e)) := by
  intro n
  by_cases k : n ∈ ones z e
  · simpa [characteristic,bit,k] using (show 1 ∈ phi e (oracle z) n from k)
  · simpa [characteristic,bit,k] using (h n).resolve_right k

private def raw (y : Baire) : Set ℕ := {n | y (n*2) = 1}

private theorem onesForm {α : Type} [Primcodable α] {e n : α → ℕ}
    (he : Primrec e) (hn : Primrec n) :
    Form z (fun p : α => fun _ => n p ∈ ones z (e p)) :=
  Access.run (baseAccess z) he hn (.const 1)

private theorem rawForm {α : Type} [Primcodable α] {n : α → ℕ} (hn : Primrec n) :
    Form z (fun p : α => fun x => n p ∈ raw (x 0)) :=
  Form.read (Primrec.nat_mul.comp hn (.const 2))

private theorem hierarchyOfTests (z : Base) (c : ℕ → Code)
    (dom : Form z (fun p : ℕ × ℕ × ℕ => fun _ => p.2.1 ∈ (c p.2.2).dom))
    (rel : Form z (fun t : ℕ × ℕ × ℕ × ℕ => fun _ =>
      (c t.2.2.2).rel (fstT t.1) t.2.2.1)) :
    Form z (fun p : ℕ => fun x => Hierarchy z (c p) (raw (x 0))) := by
  have i : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := .fst
  have a : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := .comp .fst .snd
  have q : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.1) := .fst
  have acc : Access z (fun p : ℕ × ℕ × ℕ => fun x =>
      earlier z (c p.2.2) (raw (x 0)) p.2.1) :=
    Access.base (A := fun p x => {n | (c p.2.2).rel (fstT n) p.2.1 ∧
      n ∈ raw (x 0)}) (Form.and rel (rawForm q))
  have lhs := rawForm (z := z) (pairT_pr.comp a i)
  exact Form.all (Form.all (Form.iff lhs (Form.and dom (Access.jumpAt acc i))))

private theorem hierarchyForm (z : Base) :
    Form z (fun p : ℕ => fun x => Hierarchy z (ofName (ones z (sndT p))) (raw (x 0))) := by
  have a : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := .comp .fst .snd
  have e : Primrec (fun p : ℕ × ℕ × ℕ => sndT p.2.2) :=
    sndT_pr.comp (Primrec.snd.comp .snd)
  let c := fun p => ofName (ones z (sndT p))
  have dom : Form z (fun p : ℕ × ℕ × ℕ => fun _ => p.2.1 ∈ (c p.2.2).dom) :=
    onesForm (z := z) e (pairT_pr.comp (.const 0) a)
  have q : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.1) := .fst
  have rel : Form z (fun t : ℕ × ℕ × ℕ × ℕ => fun _ =>
      (c t.2.2.2).rel (fstT t.1) t.2.2.1) :=
    onesForm (z := z) (e.comp .snd)
      (pairT_pr.comp (Primrec.succ.comp (fstT_pr.comp q)) (a.comp .snd))
  exact hierarchyOfTests z c dom rel

private theorem asArith {P : ℕ → Baire → Prop}
    (h : Form z (fun p : ℕ => fun x => P p (x 0))) :
    Arithmetic (m := 2) (r := 1) z (fun a x => P (pairT (a 0) (a 1)) (x 0)) := by
  simpa [Arithmetic,List.ofFn_succ,tupleT] using h 2 _ Primrec.id

private theorem sigmaOfArith {m r} {P : Lightface.Relation m r} (h : Arithmetic z P) :
    Sigma11 z P := by
  refine ⟨_,arithSub (m := m) (r := r+1) h Prod.fst (fun b => Fin.tail b.2)
    (C.input _) (combine (fun i => parts z m _ i.succ)),fun a x => ?_⟩
  simp

private def badOrder (z : Base) (e : ℕ) :=
  ∃ y, computes e (oracle z) y ∧ y ∉ wellOrders

private theorem badSigma (z : Base) :
    Sigma11 (m := 2) (r := 1) z (fun a _ => badOrder z (a 1)) := by
  have h : Arithmetic (m := 2) (r := 1) z
      (fun a x => computes (a 1) (oracle z) (x 0)) := by
    simpa using asArith (P := fun p y => computes (sndT p) (oracle z) y)
      (output (A := fun _ => oracle z) (baseAccess z) sndT_pr Primrec.id)
  have k := arithSub (m := 2) (r := 2) h Prod.fst (fun b => one (b.2 0))
    (C.input _) (combine (fun _ => parts z 2 2 0))
  have w := mapSigma (m := 2) (r := 2) (woPi z) (fun _ _ => Fin.elim0)
    (fun _ x => one (x 0)) (C.const _ (num (m := 0) Fin.elim0))
    (combine (fun _ => parts z 2 2 0))
  exact projection z _ (C05_01.finite z _ _ (sigmaOfArith k) w).1

private def fails (z : Base) (e d : ℕ) (x : Baire) :=
  ∃ H, Hierarchy z (ofName (ones z e)) H ∧ ¬ computes d (fullJoin z H) x

private theorem failSigma (z : Base) :
    Sigma11 (m := 2) (r := 1) z (fun a x => fails z (a 1) (a 0) (x 0)) := by
  have acc : Access z (fun _ : ℕ × ℕ × ℕ => fun x => fullJoin z (raw (x 0))) :=
    Access.base (A := fun _ x => raw (x 0)) (rawForm Primrec.fst)
  have out := output (A := fun x => fullJoin z (raw (x 0))) acc fstT_pr
    (show Primrec (fun i : ℕ => i*2+1) from Primrec.succ.comp (Primrec.nat_mul.comp .id (.const 2)))
  let P := fun (p : ℕ) (y : Baire) =>
    Hierarchy z (ofName (ones z (sndT p))) (raw y) ∧
      ¬ computes (fstT p) (fullJoin z (raw y)) (fun i => y (i*2+1))
  have h := asArith (P := P) (Form.and (hierarchyForm z) (Form.neg out))
  have k := arithSub (m := 2) (r := 2) h Prod.fst (fun b => one (real b.2))
    (C.input _) (combine (fun _ => combine (x := Prod.snd) (fun j => parts z 2 2 j)))
  have ev (x : Reals 2) : raw (real x) = readSet (x 0) := by
    ext n
    have v := congrFun (congrFun (unpack (m := 0) Fin.elim0 x).2 0) n
    simpa [columns,address,raw,readSet,real] using congrArg (fun t => t = 1) v |>.to_iff
  have od (x : Reals 2) : (fun i => real x (i*2+1)) = x 1 := by
    funext n
    simpa [columns,address,real] using congrFun (congrFun (unpack (m := 0) Fin.elim0 x).2 1) n
  refine ⟨_,k,fun a x => ?_⟩
  simp only [P,one,ev,od,(projections _ _).1,(projections _ _).2,Fin.cons_zero,
    show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl,Fin.cons_succ]
  constructor
  · rintro ⟨H,hH,hx⟩
    exact ⟨characteristic H,by rw [readChar]; exact ⟨hH,hx⟩⟩
  · rintro ⟨y,hy⟩
    exact ⟨_,hy⟩

private theorem describeIff (z e d x) :
    Describes z e d x ↔ total z e ∧ ¬ badOrder z e ∧ ¬ fails z e d x := by
  constructor
  · rintro ⟨c,hw,he,hd⟩
    refine ⟨fun n => ?_,?_,?_⟩
    · have h := he n
      by_cases k : n ∈ name c
      · exact .inr (by simpa [characteristic,bit,k] using h)
      · exact .inl (by simpa [characteristic,bit,k] using h)
    · rintro ⟨y,hy,hn⟩
      have eq : y = characteristic (name c) := funext fun n => Part.mem_unique (hy n) (he n)
      subst y
      apply hn
      refine ⟨binary _ ,?_⟩
      change readSet (characteristic (name c)) ∈ woNames
      rw [readChar]
      exact (coding.2.2 c).mpr hw
    · rintro ⟨H,hH,hx⟩
      rw [recover he,coding.1 c] at hH
      exact hx (hd H hH)
  · rintro ⟨ht,hn,hf⟩
    have h := totalChar ht
    have w : characteristic (ones z e) ∈ wellOrders :=
      Classical.byContradiction fun k => hn ⟨_,h,k⟩
    have wo : readSet (characteristic (ones z e)) ∈ woNames := w.2
    rw [readChar] at wo
    refine ⟨ofName (ones z e),wo,?_,fun H hh => ?_⟩
    · rw [coding.2.1 _]
      exact h
    · exact Classical.byContradiction fun k => hf ⟨H,hh,k⟩

theorem uniform : Expected.uniform := by
  intro z
  have t : Arithmetic (m := 2) (r := 1) z (fun a _ => total z (a 1)) := by
    simpa using asArith (P := fun p _ => total z (sndT p)) (totalForm z)
  have w := (C05_01.finite z _ _ (badSigma z) (failSigma z)).2
  apply sigmaEq (C05_01.finite z _ _ (sigmaOfArith (Arith.neg t)) w).2
  intro a x
  simp only [describeIff]
  tauto

theorem coanalytic : Expected.coanalytic := by
  intro z
  have h := ((C05_01.numbers z _).2 (uniform z)).1
  have k := ((C05_01.numbers z _).2 h).1
  apply sigmaEq k
  intro a x
  change (¬ ∃ e d, Describes z e d (x 0)) ↔ ¬ x 0 ∈ C05_05.HYP z
  rw [indexed]

end
end PC2D1.FND05.HypClass
