import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorAdd
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CantorCompare
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.CantorAdd
open Arithmetic PABase Graph HilbertSyntax PACollect FiniteRecords PARecCodes Function CantorCompare
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
attribute [local simp] ez es ev eqn impn alln exn conjn len ltn negn disjn
variable {N : Model}
local infixr:30 " ⟹ " => Formula.imp
local infixr:32 " ⋎ " => Formula.disj
local infixr:35 " ⋏ " => Formula.conj
local infix:50 " ≐ " => Formula.equal

def addStep (i r : N) :=
  let x := fst i
  let y := snd i
  sel y Z x (sel x Z y (sel (cmp (fst x) (fst y)) (S Z) y
    (pk (fst x) (PARecCodes.get r (pk (snd x) y)))))

theorem ga : Good (@addStep) :=
  chooseGood gr gz gf (chooseGood gf gz gr
    (chooseGood (gcmp.comp (gf.comp gf gz) (gf.comp gr gz)) go1 gr
      (gp.comp (gf.comp gf gz) (gg.comp gy (gp.comp (gr.comp gf gz) gr)))))

def plus (x y : N) := addStep (pk x y) (hist ga (pk x y))
theorem gplus : Good (@plus) := ga.comp gp ((gh ga).comp gp gz)
theorem rightZ (x : N) : plus x Z = x := by simp [plus,addStep,sel]
theorem leftZ (x : N) : plus Z x = x := by simp [plus,addStep,sel]; exact Eq.symm
theorem plusEq (x t y u : N) : plus (pk x t) (pk y u) =
    if LTc x y then pk y u else pk x (plus t (pk y u)) := by
  unfold plus
  conv => lhs; rw [addStep]
  simp only [sel,fstPk,sndPk,pk_ne,ite_false,entry ga (pkLt (pairBounds x t).2 (reflD (pk y u)))]
  simp [LTc,eq_comm]

def sizeStep (x r : N) := sel x Z Z (S (PARecCodes.get r (snd x)))
theorem gn : Good (@sizeStep) := chooseGood gx gz gz (gs.comp (gg.comp gy gr) gz)
def size (x : N) := sizeStep x (hist gn x)
theorem gsize : Good (fun _ x _ => size x) := gn.comp gx (gh gn)
theorem sizeZ : size (N := N) Z = Z := by simp [size,sizeStep,sel]
theorem sizeEq {x : N} (h : x ≠ Z) : size x = S (size (snd x)) := by
  unfold size
  conv => lhs; rw [sizeStep]
  simp only [sel,h,ite_false,entry gn (childBounds h).2]
theorem sizePk (x t : N) : size (pk x t) = S (size t) := by rw [sizeEq (pk_ne _ _),sndPk]

open private evalStep children from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CantorCodes
theorem sizeStd (x : Nat) : size (N := std) x = Cantor.length x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x = 0
    · subst x
      exact (sizeZ (N := std)).trans Cantor.zero.2.symm
    have d := children x
    have e := congrArg (fun p : Cantor.Entry => p.2.2) (evalStep (le_refl x) (Nat.zero_le _))
    simp only [Cantor.step,h,ite_false,Cantor.stable x (Pack.right x) 0 (by omega) (by omega)] at e
    erw [sizeEq (N := std) (x := x) h,(decodeStd x).2,ih _ (by omega : Pack.right x < x), e]
    rfl

def prev (x : N) := if h : x = Z then Z else (pred x h).choose
theorem prevS (x : N) : prev (S x) = x := by
  rw [prev,dite_eq_right (nz _)]
  exact inj (pred (S x) (nz _)).choose_spec.symm
theorem gprev : Good (fun _ x _ => prev x) := by
  constructor
  · refine (Primrec.pred.comp Primrec.fst).to₂.of_eq ?_
    intro x y
    cases x with
    | zero => exact (show prev (N := std) Z = Z by simp [prev]).symm
    | succ x => exact (prevS (N := std) x).symm
  refine ⟨_,.bounded (both (.imp (.equal (v 1) zero) (.equal (v 0) zero))
    (.imp (.neg (.equal (v 1) zero)) (.equal (succ (v 0)) (v 1)))),?_⟩
  intro M ρ
  by_cases h : ρ 1 = Z
  · simp [h,prev]
  obtain ⟨j,hj⟩ := pred _ h
  simp [hj,nz,prevS,show ∀ x y : M, S x = S y ↔ x = y from fun _ _ => ⟨inj,congrArg S⟩]

def repStep (i r : N) := sel (fst i) Z Z
  (pk (snd i) (PARecCodes.get r (pk (prev (fst i)) (snd i))))
theorem gm : Good (@repStep) := chooseGood gf gz gz
  (gp.comp gr (gg.comp gy (gp.comp (gprev.comp gf gz) gr)))
def copies (e i : N) := repStep (pk i e) (hist gm (pk i e))
theorem gcopies : Good (@copies) :=
  gm.comp (gp.comp gy gx) ((gh gm).comp (gp.comp gy gx) gz)
theorem copiesZ (e : N) : copies e Z = Z := by simp [copies,repStep,sel]
theorem copiesS (e i : N) : copies e (S i) = pk e (copies e i) := by
  unfold copies
  conv => lhs; rw [repStep]
  simp only [sel,fstPk,sndPk,nz,ite_false,prevS,entry gm (pkLt
    (show R i (S i) from reflD _) (reflD e))]

theorem sGraph : ∃ s, V (@plus) s := by
  obtain ⟨s,_,hs⟩ := binaryGraph _ _ (fun _ _ => rfl) gplus.rep
  exact ⟨s,hs⟩

theorem reverseLe {x y : N} (hx : OK x) (hy : OK y) (h : ¬ LTc x y) :
    y = x ∨ LTc y x :=
  ((triC _ hx _ hy).resolve_left h).imp_left Eq.symm

theorem asym {x y : N} (hx : OK x) (hy : OK y) (h : LTc x y) : ¬ LTc y x :=
  fun k => irref x (transC _ hx _ _ hy hx h k)

theorem headSum {b : N} (hb : OK b) (y u : N) :
    ∃ z, plus b (pk y u) = pk y z ∨ (b ≠ Z ∧ plus b (pk y u) = pk (fst b) z) := by
  rcases casesOK hb with rfl|⟨x,t,rfl⟩
  · exact ⟨_,.inl (leftZ _)⟩
  rw [plusEq,fstPk]
  split
  · exact ⟨_,.inl rfl⟩
  exact ⟨_,.inr ⟨pk_ne _ _,rfl⟩⟩

theorem sorted : ∀ b : N, OK b → ∀ d, OK d → OK (plus b d) := by
  obtain ⟨a,ha⟩ := aGraph
  obtain ⟨s,hs⟩ := sGraph
  refine strong (fun b : N => OK b → ∀ d, OK d → OK (plus b d))
    (yes a (v 1) ⟹ .all 2 (yes a (v 2) ⟹ .all 3
      (at2 s (v 1) (v 2) (v 3) ⟹ yes a (v 3)))) ?_ ?_
  · intro ρ
    simp [yes,ha N,hs N,OK]
  intro b ih hb d hd
  rcases casesOK hd with rfl|⟨y,u,rfl⟩
  · rwa [rightZ]
  rcases casesOK hb with rfl|⟨x,t,rfl⟩
  · rwa [leftZ]
  obtain ⟨hx,ht,hle⟩ := (checkPair _ _).mp hb
  rw [plusEq]
  split
  · exact hd
  next h =>
    refine (checkPair _ _).mpr ⟨hx,ih _ (pairBounds _ _).2 ht _ hd,.inr ?_⟩
    obtain ⟨z,hz|⟨hn,hz⟩⟩ := headSum ht y u
    · rw [hz,fstPk]
      exact reverseLe hx ((checkPair _ _).mp hd).1 h
    rw [hz,fstPk]
    exact hle.resolve_left hn

theorem assoc : ∀ b : N, OK b → ∀ d f, OK d → OK f →
    plus (plus b d) f = plus b (plus d f) := by
  obtain ⟨a,ha⟩ := aGraph
  obtain ⟨s,hs⟩ := sGraph
  refine strong (fun b : N => OK b → ∀ d f, OK d → OK f →
    plus (plus b d) f = plus b (plus d f))
    (yes a (v 1) ⟹ .all 2 (.all 3 (yes a (v 2) ⟹ yes a (v 3) ⟹
      .all 4 (at2 s (v 1) (v 2) (v 4) ⟹ .all 5 (at2 s (v 2) (v 3) (v 5) ⟹
        .all 6 (at2 s (v 4) (v 3) (v 6) ⟹ at2 s (v 1) (v 5) (v 6))))))) ?_ ?_
  · intro ρ
    simp [yes,ha N,hs N,OK]
  intro b ih hb d f hd hf
  rcases casesOK hb with rfl|⟨x,t,rfl⟩
  · simp only [leftZ]
  rcases casesOK hd with rfl|⟨y,u,rfl⟩
  · simp only [leftZ,rightZ]
  rcases casesOK hf with rfl|⟨z,w,rfl⟩
  · simp only [rightZ]
  obtain ⟨hx,ht,_⟩ := (checkPair _ _).mp hb
  have hy := ((checkPair _ _).mp hd).1
  have hz := ((checkPair _ _).mp hf).1
  have H := ih t (pairBounds x t).2 ht _ _ hd hf
  by_cases h : LTc x y
  · by_cases k : LTc y z
    · simp only [plusEq,h,k,transC _ hx _ _ hy hz h k,ite_true]
    simp only [plusEq,h,k,ite_true,ite_false]
  rw [plusEq,ite_eq_right h,plusEq,H]
  by_cases k : LTc y z
  · rw [plusEq y,ite_eq_left k,plusEq]
  have l : ¬ LTc x z := by
    intro l
    rcases reverseLe hx hy h with rfl|r
    · exact k l
    exact k (transC _ hy _ _ hx hz r l)
  rw [ite_eq_right l,plusEq y,ite_eq_right k,plusEq,ite_eq_right h]

theorem sumHead {t : N} (ht : OK t) (y u : N) :
    plus t (pk y u) ≠ Z ∧ ¬ LTc (fst (plus t (pk y u))) y := by
  rcases casesOK ht with rfl|⟨x,r,rfl⟩
  · rw [leftZ,fstPk]
    exact ⟨pk_ne _ _,irref _⟩
  rw [plusEq]
  split <;> rw [fstPk]
  · exact ⟨pk_ne _ _,irref _⟩
  next h => exact ⟨pk_ne _ _,h⟩

theorem diff : ∀ b : N, OK b → ∀ c, OK c → LTc b c →
    ∃ d, OK d ∧ d ≠ Z ∧ c = plus b d := by
  obtain ⟨a,ha⟩ := aGraph
  obtain ⟨s,hs⟩ := sGraph
  obtain ⟨l,hl⟩ := cGraph
  refine strong (fun b : N => OK b → ∀ c, OK c → LTc b c →
    ∃ d, OK d ∧ d ≠ Z ∧ c = plus b d)
    (yes a (v 1) ⟹ .all 2 (yes a (v 2) ⟹ before l (v 1) (v 2) ⟹
      .ex 3 (yes a (v 3) ⋏ (v 3 ≐ zero).neg ⋏ at2 s (v 1) (v 3) (v 2)))) ?_ ?_
  · intro ρ
    simp [yes,before,ha N,hs N,hl N,OK,LTc]
  intro b ih hb c hc h
  rcases casesOK hb with rfl|⟨x,t,rfl⟩
  · exact ⟨c,hc,(first _).1.mp h,(leftZ _).symm⟩
  rcases casesOK hc with rfl|⟨z,w,rfl⟩
  · exact ((first _).2 h).elim
  rcases (lexEq _ _ _ _).mp h with k|⟨rfl,k⟩
  · exact ⟨_,hc,pk_ne _ _,by rw [plusEq,ite_eq_left k]⟩
  obtain ⟨hx,ht,_⟩ := (checkPair _ _).mp hb
  obtain ⟨_,hw,hh⟩ := (checkPair _ _).mp hc
  obtain ⟨d,hd,hn,rfl⟩ := ih t (pairBounds x t).2 ht w hw k
  obtain ⟨y,u,rfl⟩ := (casesOK hd).resolve_left hn
  have q := sumHead ht y u
  have j : ¬ LTc x y := by
    intro j
    apply q.2
    rcases hh.resolve_left q.1 with e|e
    · rwa [e]
    have ho : OK (fst (plus t (pk y u))) := by
      have h' := hw
      rw [validPair hw q.1] at h'
      exact ((checkPair _ _).mp h').1
    exact transC _ ho _ _ hx ((checkPair _ _).mp hd).1 e j
  exact ⟨_,hd,hn,by rw [plusEq,ite_eq_right j]⟩

theorem grows : ∀ b : N, OK b → ∀ d, OK d → d ≠ Z → LTc b (plus b d) := by
  obtain ⟨a,ha⟩ := aGraph
  obtain ⟨s,hs⟩ := sGraph
  obtain ⟨l,hl⟩ := cGraph
  refine strong (fun b : N => OK b → ∀ d, OK d → d ≠ Z → LTc b (plus b d))
    (yes a (v 1) ⟹ .all 2 (yes a (v 2) ⟹ (v 2 ≐ zero).neg ⟹
      .all 3 (at2 s (v 1) (v 2) (v 3) ⟹ before l (v 1) (v 3)))) ?_ ?_
  · intro ρ
    simp [yes,before,ha N,hs N,hl N,OK,LTc]
  intro b ih hb d hd hn
  rcases casesOK hb with rfl|⟨x,t,rfl⟩
  · rw [leftZ]; exact (first _).1.mpr hn
  obtain ⟨y,u,rfl⟩ := (casesOK hd).resolve_left hn
  rw [plusEq]
  split
  next h => exact (lexEq _ _ _ _).mpr (.inl h)
  exact (lexEq _ _ _ _).mpr (.inr ⟨rfl,ih _ (pairBounds x t).2
    ((checkPair _ _).mp hb).2.1 _ hd hn⟩)

theorem strict {b d f : N} (hb : OK b) (hd : OK d) (hf : OK f) (h : LTc d f) :
    LTc (plus b d) (plus b f) := by
  obtain ⟨x,hx,hn,rfl⟩ := diff _ hd _ hf h
  rw [← assoc b hb _ _ hd hx]
  exact grows _ (sorted _ hb _ hd) _ hx hn

theorem interval {b c x : N} (hb : OK b) (hc : OK c) (hx : OK x)
    (h : b = c ∨ LTc b c) (k : LTc c (plus b (pk x Z))) :
    ∃ d, OK d ∧ LTc d (pk x Z) ∧ c = plus b d := by
  rcases h with rfl|h
  · exact ⟨_,checkZero,(first _).1.mpr (pk_ne _ _),(rightZ _).symm⟩
  obtain ⟨d,hd,_,rfl⟩ := diff _ hb _ hc h
  have hp := (checkPair x Z).mpr ⟨hx,checkZero,.inl rfl⟩
  refine ⟨_,hd,?_,rfl⟩
  rcases triC _ hd _ hp with j|rfl|j
  · exact j
  · exact (irref _ k).elim
  exact (asym hc (sorted _ hb _ hp) k (strict hb hp hd j)).elim

theorem mGraph : ∃ m, V (@copies) m := by
  obtain ⟨m,_,hm⟩ := binaryGraph _ _ (fun _ _ => rfl) gcopies.rep
  exact ⟨m,hm⟩

theorem multiple : ∀ i : N, ∀ e, OK e → OK (copies e i) ∧
    copies e (S i) = plus (copies e i) (pk e Z) := by
  obtain ⟨m,hm⟩ := mGraph
  obtain ⟨a,ha⟩ := aGraph
  obtain ⟨s,hs⟩ := sGraph
  refine strong (fun i : N => ∀ e, OK e → OK (copies e i) ∧
      copies e (S i) = plus (copies e i) (pk e Z))
    (.all 2 (yes a (v 2) ⟹ .all 3 (at2 m (v 2) (v 1) (v 3) ⟹ .all 4
      (at2 m (v 2) (succ (v 1)) (v 4) ⟹ yes a (v 3) ⋏ at2 s (v 3) (pair (v 2) zero) (v 4))))) ?_ ?_
  · intro ρ
    simp [yes,ha N,hm N,hs N,OK]
  intro i ih e he
  by_cases h : i = Z
  · rw [h,copiesS,copiesZ,leftZ]
    exact ⟨checkZero,rfl⟩
  obtain ⟨j,rfl⟩ := pred _ h
  obtain ⟨hj,H⟩ := ih j (reflD _) e he
  constructor
  · rw [H]
    exact sorted _ hj _ ((checkPair _ _).mpr ⟨he,checkZero,.inl rfl⟩)
  rw [copiesS e (S j),copiesS e j,plusEq,ite_eq_right (irref _),← H,copiesS]

theorem limitCopies : ∀ b : N, OK b → ∀ e t, b = pk e t → LTc b (copies e (S (size b))) := by
  obtain ⟨m,hm⟩ := mGraph
  obtain ⟨a,ha⟩ := aGraph
  obtain ⟨c,hc⟩ := cGraph
  obtain ⟨n,_,hn⟩ := unaryGraph (fun _ => size) _ sizeStd gsize.rep
  refine strong (fun b : N => OK b → ∀ e t, b = pk e t → LTc b (copies e (S (size b))))
    (yes a (v 1) ⟹ .all 2 (.all 3 (v 1 ≐ pair (v 2) (v 3) ⟹
      .all 4 (at1 n (v 1) (v 4) ⟹ .all 5 (at2 m (v 2) (succ (v 4)) (v 5) ⟹
        before c (v 1) (v 5)))))) ?_ ?_
  · intro ρ
    simp [yes,before,ha N,hm N,hn N,hc N,OK,LTc]
  rintro b ih hb e t rfl
  obtain ⟨_,ht,h⟩ := (checkPair _ _).mp hb
  rw [sizePk,copiesS,lexEq]
  refine .inr ⟨rfl,?_⟩
  rcases casesOK ht with rfl|⟨x,u,rfl⟩
  · rw [copiesS]
    exact (first _).1.mpr (pk_ne _ _)
  simp only [pk_ne,fstPk,false_or] at h
  rcases h with rfl|h
  · exact ih _ (pairBounds _ _).2 ht _ _ rfl
  rw [copiesS,lexEq]
  exact .inl h

theorem laws {c a s n m : F} (hc : V (@cmp) c) (ha : U (fun _ => check) a)
    (hs : V (@plus) s) (hn : U (fun _ => size) n) (hm : V (@copies) m) :
    CantorAdd.Laws c a s n m := by
  constructor
  all_goals
    repeat intro
    apply validOf
    intro M ρ
    simp only [impn,conjn,exn,eqn,disjn,negn,yes,before,power,hc M,ha M,hs M,hn M,hm M,
      es,ez,ev,evalPair]
  · exact ⟨(rightZ _).symm,(leftZ _).symm⟩
  · intro h
    rw [plusEq,ite_eq_left (show LTc _ _ from h)]
  · intro h hz
    rw [plusEq,ite_eq_right (show ¬ LTc _ _ from h),hz]
  · intro hb hd hz
    rw [hz]
    exact sorted _ hb _ hd
  · intro hb hd hf hx hy hz
    rw [hz,hx,hy]
    exact assoc _ hb _ _ hd hf
  · intro hb hd hf hx hy h
    rw [hx,hy]
    exact strict hb hd hf h
  · intro hb hd hf h hz k
    rw [hz] at k
    simp only [update_self,update_of_ne (by decide : 1 ≠ (0 : Nat)),
      update_of_ne (by decide : 2 ≠ (0 : Nat)),update_of_ne (by decide : 3 ≠ (0 : Nat))]
    exact interval hb hd hf h k
  · exact sizeZ.symm
  · intro h
    rw [h,sizePk]
  · exact (copiesZ _).symm
  · intro h
    rw [h,copiesS]
  · intro he hz hw
    rw [hz,hw]
    exact multiple _ _ he
  · intro hb _ h hj hz
    rw [hz,hj]
    refine ⟨?_,limitCopies _ hb _ _ rfl⟩
    exact ((lexEq _ _ _ _).mp h).resolve_right fun k => (first _).2 k.2

theorem addition : CantorAdd.expected := by
  obtain ⟨l,ul,hl⟩ := unaryGraph (@fst) Pack.left (fun x => (decodeStd x).1) gf.rep
  obtain ⟨r,ur,hr⟩ := unaryGraph (@snd) Pack.right (fun x => (decodeStd x).2) gr.rep
  obtain ⟨g,ug,hg⟩ := binaryGraph (@PARecCodes.get) Records.read getStd gg.rep
  obtain ⟨c,uc,hc⟩ := binaryGraph (@cmp) _ cmpStd gcmp.rep
  obtain ⟨a,ua,ha⟩ := unaryGraph (fun _ => check) _ checkStd gcheck.rep
  obtain ⟨h,uh,hh⟩ := unaryGraph (fun _ => square) _ (fun _ => rfl) squareGood.rep
  obtain ⟨k,uk,hk⟩ := unaryGraph (fun _ => line) _ (fun _ => rfl) lineGood.rep
  obtain ⟨s,us,hs⟩ := binaryGraph (@plus) _ (fun _ _ => rfl) gplus.rep
  obtain ⟨n,un,hn⟩ := unaryGraph (fun _ => size) _ sizeStd gsize.rep
  obtain ⟨m,um,hm⟩ := binaryGraph (@copies) _ (fun _ _ => rfl) gcopies.rep
  exact ⟨l,r,g,c,a,h,k,s,n,m,_,_,_,_,ul,ur,ug,uc,ua,squareGood.pr.comp .id (.const 0),
    lineGood.pr.comp .id (.const 0),uh,uk,tableLaws hl hr hg hc ha hh hk,
    gplus.pr,us,un,gcopies.pr,um,laws hc ha hs hn hm⟩

end
end PC2D1.FND04.CantorAdd
