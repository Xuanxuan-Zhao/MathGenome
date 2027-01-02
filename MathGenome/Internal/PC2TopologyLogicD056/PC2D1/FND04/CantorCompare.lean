import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorCompare
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PARecCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CantorCodes
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.CantorCompare
open Arithmetic PABase Graph HilbertSyntax PACollect FiniteRecords PARecCodes Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
attribute [local simp] ez es ev eqn impn alln exn conjn len ltn negn disjn
variable {N : Model}

structure Good (f : BinaryFn) : Prop where
  pr : Primrec₂ (show Nat → Nat → Nat from f std)
  rep : Rep fun M ρ => ρ 0 = f M (ρ 1) (ρ 2)

variable {f g h k : BinaryFn}
theorem Good.terms (hf : Good f) (r y z : T) :
    Rep fun M ρ => z.realize ρ = f M (r.realize ρ) (y.realize ρ) := by
  refine wire (P := fun M ρ w => w = f M (r.realize ρ) (y.realize ρ))
    (r.varFinset ∪ y.varFinset ∪ {0,1,2}) z ?_ ?_
  · intro M ρ i hi w
    simp only [Finset.mem_union,not_or] at hi
    rw [termFresh _ _ hi.1.1,termFresh _ _ hi.1.2]
  intro i hi
  refine wire (P := fun M ρ w => ρ i = f M w (y.realize ρ))
    (y.varFinset ∪ {i,0,1,2}) r ?_ ?_
  · intro M ρ j hj w
    simp only [Finset.mem_union,Finset.mem_insert,not_or] at hj
    rw [termFresh _ _ hj.1,update_of_ne (Ne.symm hj.2.1)]
  intro j hj
  refine wire (P := fun M ρ w => ρ i = f M (ρ j) w)
    {i,j,0,1,2} y ?_ ?_
  · intro M ρ k hk w
    simp only [Finset.mem_insert,not_or] at hk
    rw [update_of_ne (Ne.symm hk.1),update_of_ne (Ne.symm hk.2.1)]
  intro k hk
  obtain ⟨a,ha,e⟩ := hf.rep
  refine ⟨_,.ex 0 (.ex 1 (.ex 2 (.conj (.bounded (.equal (v 0) (v i)))
    (.conj (.bounded (.equal (v 1) (v j))) (.conj (.bounded (.equal (v 2) (v k))) ha))))),?_⟩
  intro M ρ
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or] at hi hj hk
  simp [e M,update,hi.2.1,hi.2.2.1,hi.2.2.2,hj.2.2.1,hj.2.2.2.1,hj.2.2.2.2,
    hk.2.2.1,hk.2.2.2.1,hk.2.2.2.2]

theorem Good.comp (hf : Good f) (hg : Good g) (hh : Good h) :
    Good (fun M x y => f M (g M x y) (h M x y)) := by
  refine ⟨(hf.pr.comp hg.pr hh.pr).to₂,?_⟩
  suffices Rep fun M ρ => ∃ a b, a = g M (ρ 1) (ρ 2) ∧ b = h M (ρ 1) (ρ 2) ∧
      ρ 0 = f M a b from this.iff fun M ρ => by simp
  refine bindEx {0,1,2} ?_ ?_
  · intro M ρ i hi u w
    simp at hi
    simp [update,Ne.symm hi.1,Ne.symm hi.2.1,Ne.symm hi.2.2]
  intro a
  refine bindEx (a.varFinset ∪ {0,1,2}) ?_ ?_
  · intro M ρ i hi u w
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    rw [termFresh _ _ hi.1]
    simp [update,Ne.symm hi.2.1,Ne.symm hi.2.2.1,Ne.symm hi.2.2.2]
  intro b
  exact (hg.terms (v 1) (v 2) a).and ((hh.terms (v 1) (v 2) b).and (hf.terms a b (v 0)))

theorem gx : Good (fun _ x _ => x) := ⟨Primrec.fst.to₂,_,.bounded (.equal (v 0) (v 1)),fun _ _ => Iff.rfl⟩
theorem gy : Good (fun _ _ y => y) := ⟨Primrec.snd.to₂,_,.bounded (.equal (v 0) (v 2)),fun _ _ => Iff.rfl⟩
theorem gz : Good (fun _ _ _ => Z) := ⟨(Primrec.const 0).to₂,_,.bounded (.equal (v 0) zero),fun _ _ => by simp⟩
theorem gs : Good (fun _ x _ => S x) :=
  ⟨(Primrec.succ.comp .fst).to₂,_,.bounded (.equal (v 0) (succ (v 1))),fun _ _ => by simp⟩
theorem go1 : Good (fun _ _ _ => S Z) := gs.comp gz gz

@[simp] theorem evalPair (ρ : Nat → N) (x y : T) :
    (pair x y).realize ρ = pk (x.realize ρ) (y.realize ρ) := by
  simp [pair,ea,eb]; rfl

theorem gp : Good (@pk) :=
  ⟨Pack.packPR.of_eq fun x y => (Update.packStd x y).symm,_,.bounded (.equal (v 0) (pair (v 1) (v 2))),
   fun _ _ => by simp⟩

theorem gf : Good (fun _ x _ => fst x) :=
  ⟨(Pack.decodePR.1.comp .fst).to₂.of_eq fun x _ => (decodeStd x).1.symm,
   _,fieldsPos (.bounded (.equal (v 0) (v 3))),fun M ρ => by simp [fieldsSat,fill]⟩
theorem gr : Good (fun _ x _ => snd x) :=
  ⟨(Pack.decodePR.2.comp .fst).to₂.of_eq fun x _ => (decodeStd x).2.symm,
   _,fieldsPos (.bounded (.equal (v 0) (v 4))),fun M ρ => by simp [fieldsSat,fill]⟩
theorem gg : Good (@PARecCodes.get) := by
  have p : Positive getF := .bounded (both
    (.imp (.cmp true _ _) (rdDelta _ _ _ _ (by decide))) (.imp (.cmp false _ _) (.equal _ _)))
  exact ⟨Records.operationsPR.2.2.2.2.1.of_eq fun x y => (getStd x y).symm,
    _,fieldsPos p,fun M ρ => by simp [fieldsSat,getSat,fill,recordOp,PARecCodes.get]⟩

def sel (x y a b : N) := if x = y then a else b

theorem chooseGood (hf : Good f) (hg : Good g) (hh : Good h) (hk : Good k) :
    Good (fun M x y => sel (f M x y) (g M x y) (h M x y) (k M x y)) := by
  refine ⟨(Primrec.ite (Primrec.eq.comp hf.pr hg.pr) hh.pr hk.pr).to₂.of_eq
    (fun x y => by unfold sel; congr 1 <;> exact Subsingleton.elim _ _),?_⟩
  let fs : Fin 4 → BinaryFn := ![f,g,h,k]
  have H : ∀ i, Good (fs i) := by
    intro i
    refine Fin.cases hf (Fin.cases hg (Fin.cases hh (Fin.cases hk (fun i => Fin.elim0 i)))) i
  suffices Rep fun M ρ => ∃ a : Fin 4 → M, (∀ i, a i = fs i M (ρ 1) (ρ 2)) ∧
      ρ 0 = sel (a 0) (a 1) (a 2) (a 3) from this.iff fun M ρ => by
    constructor
    · rintro ⟨a,e,r⟩
      rw [e,e,e,e] at r
      exact r
    · exact fun r => ⟨_,fun _ => rfl,r⟩
  refine bindVec {0,1,2} ?_ ?_
  · intro M ρ i hi u w
    simp at hi
    simp [update,Ne.symm hi.1,Ne.symm hi.2.1,Ne.symm hi.2.2]
  intro a
  refine (repAll (P := fun i M ρ => vals a ρ i = fs i M (ρ 1) (ρ 2))
    (fun i => (H i).terms (v 1) (v 2) (a i))).and ?_
  refine ⟨_,.bounded (both (.imp (.equal (a 0) (a 1)) (.equal (v 0) (a 2)))
    (.imp (.neg (.equal (a 0) (a 1))) (.equal (v 0) (a 3)))),?_⟩
  intro M ρ
  by_cases e : (a 0).realize ρ = (a 1).realize ρ <;> simp [vals,sel,e]

def Good.upd (hf : Good f) : Update 0 where
  fn M x := f M (x 0) (x 1)
  build x y := hf.terms (x 0) (x 1) y
  f x := f std (x 0) (x 1)
  pr := hf.pr.comp (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1))
  correct _ := rfl

def hist (hf : Good f) (x : N) := hf.upd.hist (fun _ => Z) x

theorem gh (hf : Good f) : Good (fun _ x _ => hist hf x) := by
  constructor
  · exact (hf.upd.histPR (.const (fun _ => 0)) Primrec.fst).to₂.of_eq fun x _ =>
      (hf.upd.histStd _ x).symm
  · exact (hf.upd.buildsHist (fun _ => zero) (v 1) (v 0)).iff fun M ρ => by
      rw [hist,Subsingleton.elim (vals (fun _ : Fin 0 => zero) ρ) (fun _ => Z)]; rfl

theorem entry (hf : Good f) {i j : N} (hij : R i j) :
    PARecCodes.get (hist hf j) i = f N i (hist hf i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,L⟩ := listGraphs
  obtain ⟨_,_,d⟩ := hf.upd.resultGraph
  have e := hf.upd.entry d L.size L.access (fun _ => Z) i j hij
  simp only [Good.upd] at e
  exact e

def cmpStep (i r : N) :=
  let x := fst i
  let y := snd i
  sel x Z (sel y Z Z (S Z)) (sel y Z Z
    (sel (fst x) (fst y) (PARecCodes.get r (pk (snd x) (snd y)))
      (PARecCodes.get r (pk (fst x) (fst y)))))

theorem gc : Good (@cmpStep) :=
  chooseGood gf gz (chooseGood gr gz gz go1) (chooseGood gr gz gz
    (chooseGood (gf.comp gf gz) (gf.comp gr gz)
      (gg.comp gy (gp.comp (gr.comp gf gz) (gr.comp gr gz)))
      (gg.comp gy (gp.comp (gf.comp gf gz) (gf.comp gr gz)))))

def cmp (x y : N) := cmpStep (pk x y) (hist gc (pk x y))
theorem gcmp : Good (@cmp) := gc.comp gp ((gh gc).comp gp gz)

def valStep (x r : N) :=
  let a := fst x
  let t := snd x
  sel x Z (S Z) (sel (pk a t) x
    (sel (PARecCodes.get r a) (S Z)
      (sel (PARecCodes.get r t) (S Z)
        (sel t Z (S Z) (sel (fst t) a (S Z) (cmp (fst t) a))) Z) Z) Z)

theorem gv : Good (@valStep) :=
  chooseGood gx gz go1 (chooseGood (gp.comp gf gr) gx
    (chooseGood (gg.comp gy gf) go1 (chooseGood (gg.comp gy gr) go1
      (chooseGood gr gz go1 (chooseGood (gf.comp gr gz) gf go1
        (gcmp.comp (gf.comp gr gz) gf))) gz) gz) gz)

def check (x : N) := valStep x (hist gv x)
theorem gcheck : Good (fun _ x _ => check x) := gv.comp gx (gh gv)

theorem pk_ne (x y : N) : pk x y ≠ Z := nz _

theorem childBounds {x : N} (hx : x ≠ Z) : R (fst x) x ∧ R (snd x) x := by
  by_cases h : ∃ a b, pk a b = x
  · obtain ⟨a,b,rfl⟩ := h
    simp only [fstPk,sndPk]
    exact pairBounds a b
  have e := ((decodeIff x _ _).mpr ⟨rfl,rfl⟩).2 (fun a _ b _ e => h ⟨a,b,e⟩)
  rw [e.1,e.2]
  exact ⟨PAUnits.positive hx,PAUnits.positive hx⟩

theorem pkLt {x y a b : N} (h : R x a) (k : D y b) : R (pk x y) (pk a b) := by
  apply apart
  apply shift ((plusR x a y).mpr h)
  change D (A a y) (A a b)
  rw [ac a y,ac a b]
  exact (plusD _ _ _).mpr k

theorem pkLe {x y n : N} (h : D x n) (k : D y n) : D (pk x y) (pk n n) := by
  rcases splitD h with h|rfl
  · exact weakR (pkLt h k)
  rcases splitD k with k|rfl
  · apply weakR
    apply apart
    change R (A x y) (A x x)
    rw [ac x y]
    exact (plusR _ _ _).mpr k
  exact reflD _

theorem cmpEq (x y : N) : cmp x y =
    if x = Z then (if y = Z then Z else S Z) else if y = Z then Z else
    if fst x = fst y then cmp (snd x) (snd y) else cmp (fst x) (fst y) := by
  unfold cmp
  conv => lhs; rw [cmpStep]
  simp only [fstPk,sndPk,sel]
  by_cases hx : x = Z
  · simp [hx]
  by_cases hy : y = Z
  · simp [hy,hx]
  rw [entry gc (pkLt (childBounds hx).1 (weakR (childBounds hy).1)),
    entry gc (pkLt (childBounds hx).2 (weakR (childBounds hy).2))]

def LTc (x y : N) := S Z = cmp x y
def OK (x : N) := S Z = check x

theorem checkZero : OK (N := N) Z := by simp [OK,check,valStep,sel]
theorem validPair {x : N} (hx : OK x) (ne : x ≠ Z) : x = pk (fst x) (snd x) := by
  by_contra e
  simp [OK,check,valStep,sel,ne,Ne.symm e,nz] at hx

theorem checkPair (a t : N) : OK (pk a t) ↔
    OK a ∧ OK t ∧ (t = Z ∨ fst t = a ∨ LTc (fst t) a) := by
  unfold OK check
  conv => lhs; rhs; rw [valStep]
  simp only [fstPk,sndPk,sel,pk_ne,ite_false,ite_true,entry gv (pairBounds a t).1,
    entry gv (pairBounds a t).2,LTc]
  split_ifs <;> simp_all only [(nz (M := N) Z).symm,or_true,true_or,and_true,true_and,false_and,and_false,false_or,eq_comm]

theorem first (x : N) : (LTc Z x ↔ x ≠ Z) ∧ ¬ LTc x Z := by
  unfold LTc
  rw [cmpEq Z x,cmpEq x Z]
  by_cases h : x = Z <;> simp [h,nz]

/-- Complete induction, using a PA formula for the property at slot 1. -/
theorem strong (p : N → Prop) (a : F) (ha : ∀ ρ : Nat → N, sat ρ a ↔ p (ρ 1))
    (step : ∀ x, (∀ y, R y x → p y) → p x) : ∀ x, p x := by
  have H : ∀ n : N, ∀ y, R y n → p y := by
    refine ind (.all 1 ((Arithmetic.lt (v 1) (v 0)).imp a)) 0 (fun _ => Z)
      (fun n => ∀ y, R y n → p y) ?_ ?_ ?_
    · intro m
      simp only [alln,impn,ltn,ev,ha,update_self,update_of_ne (by decide : 0 ≠ 1)]
    · exact fun y h => (excl h (botD _)).elim
    intro m ih y hy
    rcases splitD (succD.mp hy) with h|rfl
    · exact ih y h
    exact step _ ih
  exact fun x => step x (H x)

theorem cGraph : ∃ c, V (@cmp) c := by
  obtain ⟨c,_,hc⟩ := binaryGraph _ _ (fun _ _ => rfl) gcmp.rep
  exact ⟨c,hc⟩

theorem aGraph : ∃ a, U (fun _ => check) a := by
  obtain ⟨a,_,ha⟩ := unaryGraph (fun _ => check) _ (fun _ => rfl) gcheck.rep
  exact ⟨a,ha⟩

theorem irref (x : N) : ¬ LTc x x := by
  obtain ⟨c,hc⟩ := cGraph
  refine strong (fun y : N => ¬ LTc y y) (before c (v 1) (v 1)).neg ?_ ?_ x
  · intro ρ
    simp [before,hc N,LTc]
  intro y ih
  by_cases e : y = Z
  · subst y; exact (first Z).2
  unfold LTc
  rw [cmpEq]
  simpa only [ite_eq_right e,ite_true,LTc] using ih _ (childBounds e).2

theorem lexEq (a t b u : N) :
    LTc (pk a t) (pk b u) ↔ LTc a b ∨ a = b ∧ LTc t u := by
  unfold LTc
  rw [cmpEq]
  by_cases h : a = b
  · subst b
    simp [pk_ne,show S Z ≠ cmp a a from irref a]
  simp [pk_ne,h]

theorem bits : ∀ x y : N, Z = cmp x y ∨ LTc x y := by
  obtain ⟨c,hc⟩ := cGraph
  refine strong (fun x : N => ∀ y, Z = cmp x y ∨ LTc x y)
    (.all 2 ((at2 c (v 1) (v 2) zero).disj (before c (v 1) (v 2)))) ?_ ?_
  · intro ρ
    simp [before,hc N,LTc]
  intro x ih y
  unfold LTc
  rw [cmpEq]
  split_ifs with h k l m
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl rfl
  · exact ih _ (childBounds h).2 _
  · exact ih _ (childBounds h).1 _

theorem vbits (x : N) : Z = check x ∨ OK x := by
  unfold OK check
  rw [valStep]
  simp only [sel]
  split_ifs <;> first | exact .inl rfl | exact .inr rfl | exact bits _ _

theorem casesOK {x : N} (hx : OK x) : x = Z ∨ ∃ a t, x = pk a t :=
  or_iff_not_imp_left.mpr fun ne => ⟨_,_,validPair hx ne⟩

local infixr:30 " ⟹ " => Formula.imp
local infixr:32 " ⋎ " => Formula.disj
local infixr:35 " ⋏ " => Formula.conj
local infix:50 " ≐ " => Formula.equal

theorem triC : ∀ x : N, OK x → ∀ y, OK y → LTc x y ∨ x = y ∨ LTc y x := by
  obtain ⟨c,hc⟩ := cGraph
  obtain ⟨a,ha⟩ := aGraph
  refine strong (fun x : N => OK x → ∀ y, OK y → LTc x y ∨ x = y ∨ LTc y x)
    (yes a (v 1) ⟹ .all 2 (yes a (v 2) ⟹ before c (v 1) (v 2) ⋎ v 1 ≐ v 2 ⋎
      before c (v 2) (v 1))) ?_ ?_
  · intro ρ
    simp [yes,before,hc N,ha N,OK,LTc]
  intro x ih hx y hy
  rcases casesOK hx with rfl|⟨b,t,rfl⟩
  · by_cases h : y = Z
    · exact .inr (.inl h.symm)
    exact .inl ((first y).1.mpr h)
  rcases casesOK hy with rfl|⟨d,u,rfl⟩
  · exact .inr (.inr ((first _).1.mpr (pk_ne _ _)))
  rw [lexEq,lexEq]
  obtain ⟨hb,ht,_⟩ := (checkPair _ _).mp hx
  obtain ⟨hd,hu,_⟩ := (checkPair _ _).mp hy
  rcases ih b (pairBounds b t).1 hb d hd with h|rfl|h
  · exact .inl (.inl h)
  · rcases ih t (pairBounds b t).2 ht u hu with h|rfl|h
    · exact .inl (.inr ⟨rfl,h⟩)
    · exact .inr (.inl rfl)
    exact .inr (.inr (.inr ⟨rfl,h⟩))
  exact .inr (.inr (.inl h))

theorem transC : ∀ x : N, OK x → ∀ y z, OK y → OK z → LTc x y → LTc y z → LTc x z := by
  obtain ⟨c,hc⟩ := cGraph
  obtain ⟨a,ha⟩ := aGraph
  refine strong (fun x : N => OK x → ∀ y z, OK y → OK z → LTc x y → LTc y z → LTc x z)
    (yes a (v 1) ⟹ .all 2 (.all 3 (yes a (v 2) ⟹ yes a (v 3) ⟹ before c (v 1) (v 2) ⟹
      before c (v 2) (v 3) ⟹ before c (v 1) (v 3)))) ?_ ?_
  · intro ρ
    simp [yes,before,hc N,ha N,OK,LTc]
  intro x ih hx y z hy hz h k
  rcases casesOK hz with rfl|⟨e,w,rfl⟩
  · exact ((first _).2 k).elim
  rcases casesOK hy with rfl|⟨d,u,rfl⟩
  · exact ((first _).2 h).elim
  rcases casesOK hx with rfl|⟨b,t,rfl⟩
  · exact (first _).1.mpr (pk_ne _ _)
  rw [lexEq] at h k ⊢
  obtain ⟨hb,ht,_⟩ := (checkPair _ _).mp hx
  obtain ⟨hd,hu,_⟩ := (checkPair _ _).mp hy
  obtain ⟨he,hw,_⟩ := (checkPair _ _).mp hz
  rcases h with h|⟨rfl,h⟩ <;> rcases k with k|⟨rfl,k⟩
  · exact .inl (ih _ (pairBounds b t).1 hb _ _ hd he h k)
  · exact .inl h
  · exact .inl k
  exact .inr ⟨rfl,ih _ (pairBounds b t).2 ht _ _ hu hw h k⟩

theorem subterm : ∀ x : N, OK x → ∀ e t, x = pk e t → LTc e x ∧ LTc t x := by
  obtain ⟨c,hc⟩ := cGraph
  obtain ⟨a,ha⟩ := aGraph
  refine strong (fun x : N => OK x → ∀ e t, x = pk e t → LTc e x ∧ LTc t x)
    (yes a (v 1) ⟹ .all 2 (.all 3 (v 1 ≐ pair (v 2) (v 3) ⟹
      before c (v 2) (v 1) ⋏ before c (v 3) (v 1)))) ?_ ?_
  · intro ρ
    simp [yes,before,hc N,ha N,OK,LTc]
  rintro x ih hx e t rfl
  obtain ⟨he,ht,sort⟩ := (checkPair _ _).mp hx
  constructor
  · rcases casesOK he with rfl|⟨b,u,rfl⟩
    · exact (first _).1.mpr (pk_ne _ _)
    exact (lexEq _ _ _ _).mpr (.inl (ih _ (pairBounds _ t).1 he _ _ rfl).1)
  rcases casesOK ht with rfl|⟨b,u,rfl⟩
  · exact (first _).1.mpr (pk_ne _ _)
  simp only [pk_ne,fstPk,false_or] at sort
  exact (lexEq _ _ _ _).mpr (sort.symm.imp_right fun h =>
    ⟨h,(ih _ (pairBounds e _).2 ht _ _ rfl).2⟩)

theorem nonzeroLex {x y : N} (hx : x ≠ Z) (hy : y ≠ Z) :
    LTc x y ↔ LTc (fst x) (fst y) ∨ fst x = fst y ∧ LTc (snd x) (snd y) := by
  unfold LTc
  rw [cmpEq,ite_eq_right hx,ite_eq_right hy]
  by_cases h : fst x = fst y
  · simp [h,show S Z ≠ cmp (fst y) (fst y) from irref _]
  simp [h]

open private evalStep children from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CantorCodes

theorem ltStd (x y : Nat) : LTc (N := std) x y ↔ Cantor.Lt x y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    have e := congrArg (fun p : Cantor.Entry => p.1)
      (evalStep (Nat.le_add_right x y) (Nat.le_add_left y x))
    have b := children x
    have d := children y
    simp only [Cantor.step,Cantor.stable (x+y) (Pack.left x) (Pack.left y) (by omega) (by omega),
      Cantor.stable (x+y) (Pack.right x) (Pack.right y) (by omega) (by omega)] at e
    rw [Cantor.Lt,e]
    by_cases hx : x = 0
    · subst x
      simp only [ite_true,decide_eq_true_eq]
      exact (first (N := std) y).1
    by_cases hy : y = 0
    · subst y
      simp only [hx,ite_false,ite_true,Bool.false_eq_true]
      exact iff_of_false (first (N := std) x).2 id
    have m := nonzeroLex (N := std) (x := x) (y := y) hx hy
    erw [(decodeStd x).1,(decodeStd y).1,(decodeStd x).2,(decodeStd y).2] at m
    refine m.trans ?_
    simp only [hx,hy,ite_false,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact or_congr (ih _ (by omega : Pack.left x < x) _)
      (and_congr_right fun _ => ih _ (by omega : Pack.right x < x) _)

theorem okStd (x : Nat) : OK (N := std) x ↔ Cantor.Term x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x = 0
    · subst x; exact iff_of_true checkZero Cantor.zero.1
    by_cases p : ∃ a t, Pack.pack a t = x
    · obtain ⟨a,t,rfl⟩ := p
      have h := ih a (Pack.bounds a t).1
      have k := ih t (Pack.bounds a t).2
      erw [Cantor.cell,← Update.packStd,checkPair,h,k]
      have d : fst (N := std) t = Pack.left t := (decodeStd t).1
      erw [d,ltStd]
      rfl
    have q : ¬ OK (N := std) x := by
      intro hx
      exact p ⟨_,_,(Update.packStd _ _).symm.trans (validPair hx e).symm⟩
    exact iff_of_false q (Cantor.reject x e fun a t h => p ⟨a,t,h⟩)

theorem bitStd {n : Nat} {b : Bool} (h : 0 = n ∨ 1 = n) (k : 1 = n ↔ b = true) :
    n = b.toNat := by
  cases b <;> simp_all

theorem cmpStd (x y : Nat) : cmp (N := std) x y = (Cantor.less x y).toNat :=
  bitStd (bits (N := std) x y) (ltStd x y)
theorem checkStd (x : Nat) : check (N := std) x = (Cantor.valid x).toNat :=
  bitStd (vbits (N := std) x) (okStd x)

def square (n : N) := hist gc (S (pk n n))
def line (n : N) := hist gv (S n)

theorem squareGood : Good (fun _ n _ => square n) :=
  (gh gc).comp (gs.comp (gp.comp gx gx) gz) gz

theorem lineGood : Good (fun _ n _ => line n) := (gh gv).comp gs gz

theorem identical {x y : N} (hx : OK x) (hy : OK y) :
    (¬ LTc x y ∧ ¬ LTc y x) ↔ x = y := by
  constructor
  · intro h
    exact ((triC x hx y hy).resolve_left h.1).resolve_right h.2
  rintro rfl
  exact ⟨irref _,irref _⟩

theorem tableLaws {l r g c a h k : F} (hl : U (@fst) l) (hr : U (@snd) r)
    (hg : V (@PARecCodes.get) g) (hc : V (@cmp) c) (ha : U (fun _ => check) a)
    (hh : U (fun _ => square) h) (hk : U (fun _ => line) k) : Laws l r g c a h k := by
  constructor
  · intro x y
    apply validOf
    intro M ρ
    simp [hl M,hr M]
  · intro n x y t z
    apply validOf
    intro M ρ
    simp only [impn,len,hh M,equivSat,hg M,hc M,evalPair]
    intro hx hy ht
    rw [ht,square,entry gc (succD.mpr (pkLe hx hy))]
    rfl
  · intro n x t z
    apply validOf
    intro M ρ
    simp only [impn,len,hk M,equivSat,hg M,ha M]
    intro hx ht
    rw [ht,line,entry gv (succD.mpr hx)]
    rfl
  · intro x y
    apply validOf
    intro M ρ
    simp only [before,disjn,hc M,ez,es]
    exact bits _ _
  · intro x
    apply validOf
    intro M ρ
    simp only [yes,disjn,ha M,ez,es]
    exact vbits _
  · apply validOf
    intro M ρ
    simp only [yes,ha M,ez,es]
    exact checkZero
  · intro x t b
    apply validOf
    intro M ρ
    simp only [impn,hl M,equivSat,yes,before,ha M,hc M,evalPair,eqn,ez,es,conjn,disjn]
    intro he
    rw [he]
    exact checkPair _ _
  · intro x e t
    apply validOf
    intro M ρ
    simp only [impn,yes,ha M,hl M,hr M,evalPair,eqn,negn,ez,es]
    intro hx hn he ht
    rw [he,ht]
    exact validPair hx hn
  · intro x
    apply validOf
    intro M ρ
    simp only [conjn,equivSat,before,hc M,negn,eqn,es,ez]
    exact first _
  · intro x t y u
    apply validOf
    intro M ρ
    simp only [equivSat,before,hc M,evalPair,disjn,conjn,eqn,es,ez]
    exact lexEq _ _ _ _
  · intro x y
    apply validOf
    intro M ρ
    simp only [impn,yes,before,ha M,hc M,disjn,eqn,es,ez]
    exact fun hx hy => triC _ hx _ hy
  · intro x y
    apply validOf
    intro M ρ
    simp only [impn,yes,before,ha M,hc M,equivSat,negn,conjn,eqn,es,ez]
    exact fun hx hy => identical hx hy
  · intro x y z
    apply validOf
    intro M ρ
    simp only [impn,yes,before,ha M,hc M,es,ez]
    exact fun hx => transC _ hx _ _
  · intro e t
    apply validOf
    intro M ρ
    simp only [impn,yes,before,ha M,hc M,conjn,ltn,evalPair,es,ez]
    exact ⟨(pairBounds _ _).1,(pairBounds _ _).2,fun hx => subterm _ hx _ _ rfl⟩

theorem comparison : expected := by
  obtain ⟨l,ul,hl⟩ := unaryGraph (@fst) Pack.left (fun x => (decodeStd x).1) gf.rep
  obtain ⟨r,ur,hr⟩ := unaryGraph (@snd) Pack.right (fun x => (decodeStd x).2) gr.rep
  obtain ⟨g,ug,hg⟩ := binaryGraph (@PARecCodes.get) Records.read getStd gg.rep
  obtain ⟨c,uc,hc⟩ := binaryGraph (@cmp) _ cmpStd gcmp.rep
  obtain ⟨a,ua,ha⟩ := unaryGraph (fun _ => check) _ checkStd gcheck.rep
  obtain ⟨h,uh,hh⟩ := unaryGraph (fun _ => square) _ (fun _ => rfl) squareGood.rep
  obtain ⟨k,uk,hk⟩ := unaryGraph (fun _ => line) _ (fun _ => rfl) lineGood.rep
  exact ⟨l,r,g,c,a,h,k,_,_,ul,ur,ug,uc,ua,squareGood.pr.comp .id (.const 0),
    lineGood.pr.comp .id (.const 0),uh,uk,tableLaws hl hr hg hc ha hh hk⟩

end
end PC2D1.FND04.CantorCompare
