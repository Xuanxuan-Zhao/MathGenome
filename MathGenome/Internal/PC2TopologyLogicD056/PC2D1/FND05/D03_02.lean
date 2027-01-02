import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMExtension
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.IVT
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMArithmetic RMReals RMExtension Function
open D03 hiding unchanged shift
open Arithmetic (zero succ add)
open private unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
local notation "D" => Derives RCA0
variable (w : World)
local notation "N" => w.Num

def Sign (f : Nat) (a : N) (b : Bool) :=
  ∃ i y, Row w f a i y ∧ (if b then ¬ z0 w ≤ bump i (val w y) else ¬ low i (val w y) ≤ z0 w)
theorem sSign (r : Env w) (f a b) (ha : a = 8 ∨ a = 9 ∨ a = 18) :
    S w r (signF f a b) ↔ Sign w f (r a) b := by
  simp only [signF,sEx,sAnd,readF,row,getF,powF,sEq,sG,sPower,sUnpack _ _ 11 14 _ (by decide)]
  rcases ha with rfl|rfl|rfl <;> cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false,lower,upper,sLtF,evA,evalRaw] <;> simp [ep,de,Z,natF,evalF,Less,Sign,Row]
  all_goals
    simp only [show ∀ x y : Pt w, x ≤ y ↔ C w x.q y.q ≤ C w y.q x.q from fun _ _ => Iff.rfl,not_le]
    rfl

theorem sRoot (r : Env w) (f m x) : S w r (root f m x) ↔
    ((Full w x ∧ Agree w x x) ∧ ∀ i a, G w x i a →
      z0 w ≤ bump i (val w a) ∧ low i (val w a) ≤ z1 w) ∧
    ∀ i y, Eval w f m x i y → low i (val w y) ≤ z0 w ∧ z0 w ≤ bump i (val w y) := by
  simp only [root,sAnd,sPoint,sAll,sImp,sEval,sEx,sEq,powF,sPower,
    sUnpack _ _ 11 14 _ (by decide),leF,sNeg,sLtF,lower,upper,evA,evalRaw]
  simp [de,evalF,Z,natF,Less]
  intros; rfl

def startF := names true 3 Z
def cutF (f : Nat) (b : Bool) := Formula.ex 8 (.ex 19
  (.conj (powF (succ (v 1)) (v 19))
    (.conj (unpack 2 20 (names true 8 (inc (raw true 20) 19)))
      (.conj (rat 8 50) (.disj (.conj (signF f 8 b) (.equal (v 3) (v 8)))
        (.conj (signF f 8 (!b)) (.equal (v 3) (v 2))))))))
def Start (a : N) := Name w true a (z0 w).q
def Cut (f : Nat) (b : Bool) (i a y : N) :=
  ∃ t, Name w true t (bump (i+1) (val w a)).q ∧ Inside w t ∧
    (Sign w f t b ∧ y = t ∨ Sign w f t (!b) ∧ y = a)
def Path (f : Nat) (b : Bool) := Run w (Start w) (Cut w f b)

theorem sStart (r : Env w) : S w r startF ↔ Start w (r 3) := by
  simp [startF,sNames,Z,natF,evalF]; rfl
theorem sCut (r : Env w) (f b) : S w r (cutF f b) ↔ Cut w f b (r 1) (r 2) (r 3) := by
  simp only [cutF,sEx,sAnd,sOr,sRat _ _ 8 50 (by decide) (by decide),sSign _ _ _ 8 _ (by decide),sEq,powF,sPower,
    sUnpack _ _ 2 20 _ (by decide),names,sUnpack _ _ 8 30 _ (by decide),
    sMin _ _ true 8 (by decide),sEqF,inc,evA,evalRaw]
  simp [de,evalF,Cut,Name,Canon,valF,bump,val,U']

theorem signP (f a b) : Pos (signF f a b) := by
  have h : Delta0 (if b = true then ltF (upper 10) Z else ltF Z (lower 10)) := by
    cases b <;> exact .cmp true .. 
  exact .ex _ (.ex _ (.ex _ (.both (.ex _ (.ex _ (.both (.basic (.equal ..))
    (.both (.basic (.equal ..)) (.basic (.mem ..))))))
    (.both (.ex _ (.ex _ (.ex _ (.both (.basic (.equal ..)) (.both (.basic (.equal ..))
      (.both (.basic (.equal ..)) powP)))))) (.basic (unpackD (by decide) h))))))
theorem powFP (i j) : Pos (powF i j) :=
  .ex _ (.ex _ (.ex _ (.both (.basic (.equal ..)) (.both (.basic (.equal ..))
      (.both (.basic (.equal ..)) powP)))))
theorem nameD (i) (hi : i < 30) (x) : Delta0 (names true i x) :=
  unpackD hi (dc (minD _ _ _ (by omega)) (.equal ..))
theorem ratD (i) (hi : i < 30) : Delta0 (rat i 50) :=
  dc (unpackD hi (minD _ _ _ (by omega))) (unpackD (by omega)
    (dc (.neg (.cmp true ..)) (.neg (.cmp true ..))))
theorem pathP (f b) : Pos (history startF (cutF f b)) :=
  historyP (.basic (nameD _ (by decide) _))
    (.ex _ (.ex _ (.both (powFP ..) (.both (.basic (unpackD (by decide) (nameD _ (by decide) _)))
      (.both (.basic (ratD 8 (by decide))) (.either (.both (signP ..) (.basic (.equal ..))) (.both (signP ..) (.basic (.equal ..)))))))))
theorem sPath (r : Env w) (f b) :
    S w r (history startF (cutF f b)) ↔ Path w f b (r 7) (r 3) := by
  simp only [history,sEx,sAnd,sRead,sLoop _ _ 1 7 _ (by decide),sStart,sCut]
  simp [Path,Run,Trace,and_assoc]

def Good (f : Nat) (b : Bool) (i a c : N) :=
  Inside w a ∧ Inside w c ∧ Name w true c (bump i (val w a)).q ∧
  Sign w f a b ∧ Sign w f c (!b)
def Box (f : Nat) (b : Bool) (l u i : N) :=
  ∃ a c, Path w f b i a ∧ Good w f b i a c ∧ val w l ≤ val w a ∧ val w c ≤ val w u
def boxF (f : Nat) (b : Bool) := Formula.ex 7 (.conj (.equal (v 7) (add (v 70) (v 71)))
  (.ex 3 (.ex 8 (.conj (history startF (cutF f b))
    (.conj (.conj (rat 3 50) (.conj (rat 8 50)
      (.conj (.ex 19 (.conj (.ex 18 (.conj (.equal (v 18) (v 7)) (powF (v 18) (v 19))))
        (unpack 3 20 (names true 8 (inc (raw true 20) 19)))))
        (.conj (.ex 18 (.conj (.equal (v 18) (v 3)) (signF f 18 b))) (signF f 8 (!b))))))
      (.conj (compareF true true 3 5).neg (compareF true true 6 8).neg))))))
theorem boxP (f b) : Pos (boxF f b) := by
  have cmp (i j) (hi : i < 10) (hj : j < 20) : Pos (compareF true true i j).neg :=
    .basic (.neg (unpackD hi (unpackD hj (.cmp true ..))))
  exact .ex _ (.both (.basic (.equal ..)) (.ex _ (.ex _ (.both (pathP ..)
    (.both (.both (.basic (ratD _ (by decide))) (.both (.basic (ratD _ (by decide)))
      (.both (.ex _ (.both (.ex _ (.both (.basic (.equal ..)) (powFP ..))) (.basic (unpackD (by decide) (nameD _ (by decide) _)))))
        (.both (.ex _ (.both (.basic (.equal ..)) (signP ..))) (signP ..)))))
      (.both (cmp _ _ (by decide) (by decide)) (cmp _ _ (by decide) (by decide))))))))
theorem sBox (r : Env w) (f b) :
    S w r (boxF f b) ↔ Box w f b (r 5) (r 6) (r 70 + r 71) := by
  simp only [boxF,sEx,sAnd,sEq,ea,sPath,sRat _ _ 3 50 (by decide) (by decide),
    sRat _ _ 8 50 (by decide) (by decide),sSign _ _ _ 18 _ (by decide),
    sSign _ _ _ 8 _ (by decide),sNeg,powF,sPower,compareF,
    sUnpack _ _ 3 10 _ (by decide),sUnpack _ _ 5 20 _ (by decide),
    sUnpack _ _ 6 10 _ (by decide),sUnpack _ _ 8 20 _ (by decide),
    sUnpack _ _ 3 20 _ (by decide),names,sUnpack _ _ 8 30 _ (by decide),
    sMin _ _ true 8 (by decide),sEqF,inc,evA,evalRaw,ite_true,sLtF]
  simp [de,evalF,Less,Box]
  rfl


theorem totalPt (x y : Pt w) : x ≤ y ∨ y ≤ x := le_total (C w x.q y.q) (C w y.q x.q)
theorem exclusive {f m a} (h : Data w f m) (p : Inside w a) (b : Bool)
    (l : Sign w f a b) (u : Sign w f a (!b)) : False := by
  have aux : Sign w f a true → Sign w f a false → False := by
    rintro ⟨i,y,g,k⟩ ⟨j,z,t,e⟩
    have s : low j (val w z) ≤ bump i (val w y) := (h.2.1 a p).2 j z t i y g
    exact (show ¬ low j (val w z) ≤ z0 w from e)
      (s.trans ((totalPt w _ _).resolve_left k))
  cases b
  · exact aux u l
  · exact aux l u

theorem pathUnique {f m} (h : Data w f m) (b i) : Un w (Path w f b i) := by
  rintro _ ⟨u,t,k,rfl⟩ _ ⟨v',s,l,rfl⟩
  refine agreeTrace w _ _ (nameTot w true _ (z0 w).h (by simp)).2 ?_ l k le_rfl
  rintro j a y ⟨x,e,p,r⟩ z ⟨x',e',_,r'⟩
  obtain rfl := (nameTot w true _ (bump (j+1) (val w a)).h (by simp)).2 _ e _ e'
  rcases r with ⟨g,rfl⟩|⟨g,rfl⟩ <;> rcases r' with ⟨t',rfl⟩|⟨t',rfl⟩
  · rfl
  · exact (exclusive w h p b g t').elim
  · exact (exclusive w h p b t' g).elim
  · rfl

theorem appendPath {f b i a y} (h : Path w f b i a) (g : Cut w f b i a y) :
    Path w f b (i+1) y := by
  obtain ⟨c,t,⟨p,q⟩,rfl⟩ := h
  obtain ⟨u,s,k,l⟩ := push w c t (i+1) y
  have hi := (w.discrete i (i+1)).mp le_rfl
  refine ⟨u,s,⟨?_,?_⟩,l.symm⟩
  · rw [k 0 ((w.nn _).trans_lt hi)]; exact p
  intro j hj
  rw [k j hj]
  rcases below w hj with e|rfl
  · rw [k (j+1) (add_lt_add_left e _)]; exact q j e
  · rw [l]; exact g

theorem sides {a} {x : Pt w} (h : Name w true a x.q) : val w a ≤ x ∧ x ≤ val w a :=
  ⟨(show C w (val w a).q x.q = C w x.q (val w a).q from h.2).le,
   (show C w (val w a).q x.q = C w x.q (val w a).q from h.2).ge⟩
theorem mkName {a} {x : Pt w} (h : Canon w true a) (l : val w a ≤ x) (u : x ≤ val w a) :
    Name w true a x.q := ⟨h, le_antisymm (show C w (val w a).q x.q ≤ _ from l) u⟩
theorem otherHalf (i : N) (x : Pt w) : bump i x ≤ bump (i+1) (bump (i+1) x) := by
  change C w (U' w _ _) (U' w (U' w x.q _) _) ≤ C w _ _
  apply le_of_eq; simp only [bump,C,U',A,ds]; ring


def Race (f : Nat) (b : Bool) := ∀ t, Inside w t → Sign w f t b ∨ Sign w f t (!b)
theorem nextBox {f b l u i} (race : Race w f b) (h : Box w f b l u i) :
    Box w f b l u (i+1) := by
  obtain ⟨a,c,g,⟨ha,hc,n,p,q⟩,lo,hi⟩ := h
  obtain ⟨s,r⟩ := sides w (x := bump i (val w a)) n
  let mid := bump (i+1) (val w a)
  obtain ⟨t,ht⟩ := (nameTot w true mid.q mid.h (by simp)).1
  obtain ⟨e,k⟩ := sides w (x := mid) ht
  have at' := (grow (i+1) (val w a)).trans k
  have tc := e.trans ((anti (plus1 w i) _).trans r)
  have pt : Inside w t := ⟨ht.1,ha.2.1.trans at',tc.trans hc.2.2⟩
  rcases race _ pt with j|j
  · have name : Name w true c (bump (i+1) (val w t)).q :=
      mkName w (x := bump (i+1) (val w t)) hc.1
        (s.trans ((otherHalf w i _).trans (mono _ k))) ((mono _ e).trans ((half ..).trans r))
    exact ⟨t,c,appendPath w g ⟨t,ht,pt,.inl ⟨j,rfl⟩⟩,⟨pt,hc,name,j,q⟩,lo.trans at',hi⟩
  · exact ⟨a,t,appendPath w g ⟨t,ht,pt,.inr ⟨j,rfl⟩⟩,⟨ha,pt,ht,p,j⟩,lo,tc.trans hi⟩

theorem later {f b l u i j} (race : Race w f b) (h : Box w f b l u i) (e : i ≤ j) :
    Box w f b l u j := by
  obtain ⟨k,rfl⟩ := w.diff e
  rw [add_comm i k]
  let r := update (update (update (fun _ : Nat => (0 : N)) 5 l) 6 u) 71 i
  refine ind w r 70 (boxP f b) (fun t => Box w f b l u (t+i))
    (by intro x; simp [sBox,r]) (by simpa using h) ?_ k
  intro t p
  rw [add_right_comm]
  exact nextBox w race p

def Ends (f : Nat) (b : Bool) := ∃ a c, Start w a ∧ Name w true c (z1 w).q ∧
  Sign w f a b ∧ Sign w f c (!b)
theorem sEnds (r : Env w) (f b) : S w r (ends f b) ↔ Ends w f b := by
  simp only [ends,sEx,sAnd,sSign _ _ _ 8 _ (by decide),sSign _ _ _ 9 _ (by decide),
    names,sUnpack _ _ 8 30 _ (by decide),sUnpack _ _ 9 30 _ (by decide),
    sMin _ _ true 8 (by decide),sMin _ _ true 9 (by decide),sEqF,evalRaw]
  simp [evalF,Z,U,natF,Ends,Start,Name,Canon,valF,z0,z1]

theorem reach {f b} (race : Race w f b) (h : Ends w f b) (i : N) :
    ∃ a c, Path w f b i a ∧ Good w f b i a c := by
  obtain ⟨a,c,p,q,g,k⟩ := h
  obtain ⟨al,la⟩ := sides w (x := z0 w) p
  obtain ⟨cu,uc⟩ := sides w (x := z1 w) q
  have e : d w 0 = 1 := by
    obtain ⟨_,_,⟨t,_⟩,s⟩ := dp w 0
    exact s.trans t
  have r : bump 0 (z0 w) = z1 w := by
    simp [bump,z0,z1,U',A,e]
  have n := mkName w (x := bump 0 (val w a)) q.1
    (cu.trans (r ▸ mono 0 la : z1 w ≤ bump 0 (val w a)))
    ((mono 0 al).trans (r.le.trans uc))
  obtain ⟨v',u,z,⟨t,_⟩,rfl⟩ := startRun w (Start w) (Cut w f b) ⟨a,p⟩
  have s : entry w u z 0 = a := (nameTot w true _ (z0 w).h (by simp)).2 _ p _ t
  have path : Path w f b 0 a := by
    exact ⟨u,z,⟨t,fun j hj => ((w.nn j).not_gt hj).elim⟩,s.symm⟩
  have init : Box w f b a c 0 := ⟨a,c,path,
    ⟨⟨p.1,la,al.trans (zeroOne w)⟩,⟨q.1,(zeroOne w).trans uc,cu⟩,n,g,k⟩,le_rfl,le_rfl⟩
  obtain ⟨x,y,o,d',_⟩ := later w race init (w.nn i)
  exact ⟨x,y,o,d'⟩


theorem pathTot {f m b} (h : Data w f m) (r : Race w f b) (e : Ends w f b) (i) :
    Tot w (Path w f b i) := by
  obtain ⟨a,_,p,_⟩ := reach w r e i
  exact ⟨⟨a,p⟩,pathUnique w h b i⟩
theorem goodAt {f m b i a} (h : Data w f m) (r : Race w f b) (e : Ends w f b)
    (p : Path w f b i a) : ∃ c, Good w f b i a c := by
  obtain ⟨t,c,g,k⟩ := reach w r e i
  obtain rfl := pathUnique w h b i _ p _ g
  exact ⟨c,k⟩
theorem nested {f m b i j a t} (h : Data w f m) (r : Race w f b) (e : Ends w f b)
    (p : Path w f b i a) (q : Path w f b j t) (l : i ≤ j) :
    val w a ≤ val w t ∧ val w t ≤ bump i (val w a) := by
  obtain ⟨c,g⟩ := goodAt w h r e p
  obtain ⟨x,y,k,d',lo,hi⟩ := later w r (l := a) (u := c) ⟨a,c,p,g,le_rfl,le_rfl⟩ l
  obtain rfl := pathUnique w h b j _ q _ k
  exact ⟨lo,(grow _ _).trans ((sides w (x := bump j (val w x)) d'.2.2.1).2.trans
    (hi.trans (sides w (x := bump i (val w a)) g.2.2.1).1))⟩

theorem rootFrom {f m x} (r : Env w) (full : Full w x)
    (ins : ∀ i a, G w x i a → Inside w a)
    (nest : ∀ i a, G w x i a → ∀ j t, G w x j t → i ≤ j →
      val w a ≤ val w t ∧ val w t ≤ bump i (val w a))
    (out : ∀ i u a y, MaxAt w m (i+1+1) u → G w x (u+1+1) a →
      Row w f a (i+1+1) y → low i (val w y) ≤ z0 w ∧ z0 w ≤ bump i (val w y)) :
    S w r (root f m x) := by
  rw [sRoot,agreeIff]
  have fits : Fits w (G w x) (G w x) id := by
    intro i a g j t k
    apply (RMExtension.shift ..).mpr
    rcases le_total i j with h|h
    · exact ((nest i a g j t k h).1.trans (grow ..)).trans (grow ..)
    · exact (nest j t k i a g h).2.trans (grow ..)
  refine ⟨⟨⟨full,fits,fits⟩,?_⟩,?_⟩
  · intro i a g
    have p := ins i a g
    exact ⟨p.2.1.trans (grow ..),(RMExtension.shift ..).mpr (p.2.2.trans (grow ..))⟩
  · rintro i y ⟨u,a,t,l,g,c,o⟩
    have p := ins _ _ g
    have s : Clip w a a := .inr (.inr ⟨p.2,p.1,rfl⟩)
    obtain rfl := (clipTot w _).2 _ s _ c
    exact out i u t y l g o

theorem signedEstimate {f m i u a t y} (h : Data w f m) (p : MaxAt w m (i+1+1) u)
    (ha : Inside w a) (ht : Inside w t) (l : Near w (val w a) (val w t) u)
    (o : Row w f a (i+1+1) y) (b : Bool) (s : Sign w f t b) :
    if b then low i (val w y) ≤ z0 w else z0 w ≤ bump i (val w y) := by
  obtain ⟨j,z,g,k⟩ := s
  cases b
  · have zlo : z0 w ≤ low j (val w z) := (totalPt w _ _).resolve_right k
    exact zlo.trans ((modUse w h p ht ha ⟨l.2,l.1⟩ _ _ g _ _ o).trans
      ((half ..).trans (anti (plus1 w i) _)))
  · have zhi : bump j (val w z) ≤ z0 w := (totalPt w _ _).resolve_left k
    exact (RMExtension.shift ..).mpr (((RMExtension.shift ..).mp (modUse w h p ha ht l _ _ o _ _ g)).trans
      ((half ..).trans ((anti (plus1 w i) _).trans (mono _ zhi))))

theorem pathRoot {f m b x} (ρ : Env w) (h : Data w f m) (r : Race w f b) (e : Ends w f b)
    (g : G w x = Path w f b) : S w ρ (root f m x) := by
  apply rootFrom w ρ
  · rw [Full,g]; exact pathTot w h r e
  · rw [g]; intro i a p; exact (goodAt w h r e p).choose_spec.1
  · rw [g]; exact fun _ _ p _ _ q => nested w h r e p q
  rw [g]
  intro i u a y l k o
  obtain ⟨c,ha,hc,n,s,t⟩ := goodAt w h r e k
  have a1 := signedEstimate w h l ha ha ⟨grow ..,grow ..⟩ o b s
  obtain ⟨lo,hi⟩ := sides w (x := bump (u+1+1) (val w a)) n
  have a2 := signedEstimate w h l ha hc
    ⟨((grow _ _).trans hi).trans (grow ..),lo.trans (anti (plus2 w u) _)⟩ o (!b) t
  cases b
  · exact ⟨a2,a1⟩
  · exact ⟨a1,a2⟩

theorem constRoot {f m x a} (ρ : Env w) (p : Inside w a)
    (s : ¬ Sign w f a true) (t : ¬ Sign w f a false)
    (g : G w x = fun _ y => y = a) : S w ρ (root f m x) := by
  apply rootFrom w ρ
  · rw [Full,g]; simp [Tot,Un]
  · rw [g]; rintro _ _ rfl; exact p
  · rw [g]; rintro i _ rfl j _ rfl _; exact ⟨le_rfl,grow ..⟩
  rw [g]
  rintro i u _ y _ rfl o
  have lo : low (i+1+1) (val w y) ≤ z0 w := by
    by_contra e; exact t ⟨_,_,o,e⟩
  have hi : z0 w ≤ bump (i+1+1) (val w y) := by
    by_contra e; exact s ⟨_,_,o,e⟩
  exact ⟨(RMExtension.shift ..).mpr (((RMExtension.shift ..).mp lo).trans (anti (plus2 w i) _)),hi.trans (anti (plus2 w i) _)⟩


theorem mapSet {x : Nat} {h a b : Formula} (hx : x ∉ h.fs)
    (existsA : D (.imp h (.exSet x a))) (step : D (.imp h (.imp a b))) :
    D (.imp h (.exSet x b)) := by
  let t := Formula.conj h (.allSet x b.neg)
  have freshT : x ∉ t.fs := by simp [t,Formula.conj,Formula.fs,hx]
  have inst : D (.imp (.allSet x b.neg) b.neg) := by
    refine ⟨.instSet _ _ x _ ?_⟩
    have e : update id x x = (id : Nat → Nat) := by
      funext j; by_cases h' : j = x <;> simp [h']
    unfold Formula.instSet
    rw [e,unchanged]
    rfl
  have k : D (.imp t a.neg) := by
    apply complete
    intro W
    rw [W.imp,W.conj,W.neg]
    exact fun g l => (W.neg _).mp (W.elim inst g.2) (W.elim₂ step g.1 l)
  have z : D (.imp t (.allSet x a.neg)) :=
    ⟨.mp (.distSet _ _ _ freshT) (.genSet x k.some)⟩
  apply complete
  intro W
  rw [W.imp,Formula.exSet,W.neg]
  exact fun g l => (W.neg _).mp (W.elim existsA g) (W.elim z ((W.conj ..).mpr ⟨g,l⟩))

theorem memPair (r : Env w) (x) (i y : N) :
    S w (update r 9 (pairN w i y)) (.mem (v 9) x) ↔ G w x i y := by
  let t := update (update r 0 i) 3 y
  let u := (pair (v 0) (v 3)).subst (rep w ∘ t)
  have e : w.val u = pairN w i y := by
    change E w t (pair (v 0) (v 3)) = _
    simp [ep,t]
  have z := congSat w (.mem (v 9) x) (rep w ∘ update r 9 (pairN w i y)) (fun _ => u)
    (by intro j hj
        have l : j = 9 := by simpa [Formula.fv,v,FirstOrder.Language.Term.varFinset] using hj
        simp [l,e])
  have g := sG w t x
  simp only [t,update_self,update_of_ne (by decide : (0:Nat) ≠ 3)] at g
  exact z.trans g

def Rel (r : Env w) (a : Formula) (i y : N) := S w (update (update r 0 i) 3 y) a
theorem readCode {p a : Formula} (r : Env w) (x : Nat) (h9 : 9 ∉ a.fv)
    (dp : D (.iff (code false a) p))
    (g : S w r (.all 9 (.iff (.mem (v 9) x) p))) : G w x = Rel w r a := by
  funext i y
  apply propext
  have t := (sAll ..).mp g (pairN w i y)
  rw [sIff,memPair,normS _ _ dp] at t
  apply t.trans
  simp [code,sEx,sAnd,sEq,ep,update_comm (show (9:Nat) ≠ 0 by decide),
    update_comm (show (9:Nat) ≠ 3 by decide),sIdle w _ h9]
  constructor
  · rintro ⟨u,z,e,h⟩
    obtain ⟨rfl,rfl⟩ := pInj w e
    exact h
  · exact fun h => ⟨i,y,rfl,h⟩

/-- Comprehension at any sufficiently fresh set variable, followed by
elimination of the graph predicate in favor of the required property. -/
theorem realizeGraph (h a : Formula) (goal : Nat → Formula) (ha : Pos a)
    (h4 : 4 ∉ a.fv) (h9 : 9 ∉ a.fv)
    (totality : ∀ W r, S W r h → ∀ i, Tot W (Rel W r a i))
    (ok : ∀ W r x, S W r h → G W x = Rel W r a → S W r (goal x)) :
    ∃ n : Nat, ∀ x, n ≤ x → D (.imp h (.exSet x (goal x))) := by
  have hn : Pos (negative false a) := .either (.basic (.neg (rangeD _)))
    (codeP _ (.ex 4 (.both (.basic (.equal ..))
      (.ex 3 (.both ha (.basic (.neg (.equal ..))))))))
  obtain ⟨p,hp,dp⟩ := normal _ (codeP false ha)
  obtain ⟨q,hq,dq⟩ := normal _ hn
  let l := h.fs ∪ p.fs ∪ q.fs
  refine ⟨fresh l,?_⟩
  intro x hx
  have e : x ∉ h.fs ∪ p.fs ∪ q.fs := fun t => hx.not_gt (freshGt l _ t)
  simp only [Finset.mem_union,not_or] at e
  have c : D (.imp h (.all 9 (.iff p q.neg))) := by
    apply prove
    intro W r
    simp only [sImp,sAll,sIff,sNeg,normS _ _ dp,normS _ _ dq]
    intro t
    apply complement W r false a h4 h9
    simp only [function,inputs,Bool.false_eq_true,ite_false,sAll,sTotal _ _ 3 a (by decide) h4]
    exact totality W r t
  have mem : deltaInstance 9 x p q ∈ RCA0 := Or.inr ⟨9,x,p,q,hp,hq,e.1.2,e.2,rfl⟩
  have ex : D (.imp h (.exSet x (.all 9 (.iff (.mem (v 9) x) p)))) :=
    applyD (liftD h (RMLogic.specializeClosure ⟨.premise _ mem⟩)) c
  apply mapSet e.1.1 ex
  apply prove
  intro W r
  rw [sImp,sImp]
  exact fun t g => ok W r x t (readCode W r x h9 dp g)

def rationalCase (f : Nat) :=
  Formula.conj (rat 8 50) (.conj (signF f 8 true).neg (signF f 8 false).neg)
def constantF := Formula.equal (v 3) (v 8)
theorem sRationalCase (r : Env w) (f) : S w r (rationalCase f) ↔
    Inside w (r 8) ∧ ¬ Sign w f (r 8) true ∧ ¬ Sign w f (r 8) false := by
  simp only [rationalCase,sAnd,sRat _ _ 8 50 (by decide) (by decide),sNeg,
    sSign _ _ _ 8 _ (by decide)]
theorem relConst (r : Env w) : Rel w r constantF = fun _ y => y = r 8 := by
  simp [Rel,constantF,sEq,funext_iff]
theorem rationalBranch (f m : Nat) :
    ∃ n : Nat, ∀ x, n ≤ x → D (.imp (rationalCase f) (.exSet x (root f m x))) := by
  apply realizeGraph (rationalCase f) constantF _ (.basic (.equal ..)) (by decide) (by decide)
  · intro W r _
    rw [relConst]; simp [Tot,Un]
  · intro W r x h g
    rw [sRationalCase] at h
    rw [relConst] at g
    exact constRoot W r h.1 h.2.1 h.2.2 g

def bisectCase (f m : Nat) (b : Bool) :=
  Formula.conj (dataF f m) (.conj (ends f b)
    (.all 8 (.imp (rat 8 50) (.disj (signF f 8 b) (signF f 8 (!b))))))
def bisectF (f : Nat) (b : Bool) :=
  Formula.ex 7 (.conj (.equal (v 7) (v 0)) (history startF (cutF f b)))
theorem sBisectCase (r : Env w) (f m b) : S w r (bisectCase f m b) ↔
    Data w f m ∧ Ends w f b ∧ Race w f b := by
  simp [bisectCase,sAnd,sData,sEnds,sAll,sImp,sOr,sRat _ _ 8 50 (by decide) (by decide),
    sSign _ _ _ 8 _ (by decide),Race]
theorem relBisect (r : Env w) (f b) : Rel w r (bisectF f b) = Path w f b := by
  simp [Rel,bisectF,sEx,sAnd,sEq,sPath,funext_iff]
theorem bisectBranch (f m : Nat) (b : Bool) :
    ∃ n : Nat, ∀ x, n ≤ x → D (.imp (bisectCase f m b) (.exSet x (root f m x))) := by
  have freshB (i : Nat) (hi : i = 4 ∨ i = 9) : i ∉ (bisectF f b).fv := by
    change i ∉ (bisectF 0 b).fv
    rcases hi with rfl|rfl <;> cases b <;> decide
  apply realizeGraph (bisectCase f m b) (bisectF f b) _
    (.ex _ (.both (.basic (.equal ..)) (pathP ..))) (freshB 4 (.inl rfl)) (freshB 9 (.inr rfl))
  · intro W r h
    rw [sBisectCase] at h
    rw [relBisect]
    exact pathTot W h.1 h.2.2 h.2.1
  · intro W r x h g
    rw [sBisectCase] at h
    rw [relBisect] at g
    exact pathRoot W r h.1 h.2.2 h.2.1 g

theorem intermediate : Expected.intermediate := by
  refine ⟨RMExtension.extension,?_⟩
  intro f m b
  obtain ⟨n,p⟩ := rationalBranch f m
  obtain ⟨k,q⟩ := bisectBranch f m b
  let x := n+k+f+m+1
  refine ⟨x,by unfold x; omega,by unfold x; omega,?_⟩
  have a := p x (by unfold x; omega)
  have c := q x (by unfold x; omega)
  apply prove
  intro W r
  rw [sImp,sData,sImp,sEnds]
  intro data signs
  by_cases h : Race W f b
  · exact (sImp ..).mp (sound W r c) ((sBisectCase ..).mpr ⟨data,signs,h⟩)
  · unfold Race at h
    push Not at h
    obtain ⟨t,i,l,u⟩ := h
    have z := sound W (update r 8 t) a
    rw [sImp,sRationalCase,update_self] at z
    have fresh8 : 8 ∉ (Formula.exSet x (root f m x)).fv := by
      change 8 ∉ (Formula.exSet 0 (root 0 0 0)).fv
      decide
    apply (sIdle W r fresh8 t).mp
    apply z
    cases b
    · exact ⟨i,u,l⟩
    · exact ⟨i,l,u⟩

end
end PC2D1.FND05.IVT
