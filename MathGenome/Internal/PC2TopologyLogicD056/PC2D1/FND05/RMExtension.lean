import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMExtension
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMReals

namespace PC2D1.FND05.RMExtension
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs D03 RMArithmetic RMReals Function
open Arithmetic (zero succ)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable (w : World)
local notation "N" => w.Num

def d (i : N) := (powTot w 0 i).1.choose
theorem dp (i : N) : Pow w 0 i (d w i) := (powTot w 0 i).1.choose_spec
theorem de (i p : N) : Pow w 0 i p ↔ p = d w i :=
  ⟨(powTot w 0 i).2 _ (dp w i) _, by rintro rfl; exact dp ..⟩
theorem dpPos (i : N) : 0 < d w i := (w.nn i).trans_lt (powBound w (dp w i))
theorem ds (i : N) : d w (i+1) = d w i*(1+1) := by
  simpa using ((de w _ _).mp (powNext w (dp w i))).symm
theorem dm : Monotone (d w) := by
  intro i j h
  obtain ⟨k,rfl⟩ := w.diff h
  rw [add_comm i k]
  let a := Formula.ex 7 (.ex 3 (.conj (.equal (v 7) (Arithmetic.add (v 8) (v 10)))
    (.conj power (le (v 11) (v 3)))))
  have p : Pos a := .ex _ (.ex _ (.both (.basic (.equal ..)) (.both powP (.basic (.cmp false ..)))))
  refine ind w (update (update (fun _ => 0) 10 i) 11 (d w i)) 8 p
    (fun t => d w i ≤ d w (t+i)) ?_ (by simp) ?_ k
  · intro x; simp [a,sEx,sAnd,sEq,ea,sPower,sLe,de]
  · intro t ht
    rw [add_right_comm,ds,mul_add,mul_one]
    exact ht.trans (le_add_of_nonneg_right (w.nn _))

/-- Cross multiplication gives a preorder because different fractions can name the same rational. -/
structure Pt where
  q : F N
  h : 0 < q.d
variable {w}
instance : Preorder (Pt w) where
  le x y := C w x.q y.q ≤ C w y.q x.q
  le_refl _ := le_rfl
  le_trans x y z a b := by
    apply (mul_le_mul_iff_left₀ y.h).mp
    apply (add_le_add_iff_right ((y.q.p+y.q.n)*x.q.d*z.q.d)).mp
    calc
      _ = C w x.q y.q*z.q.d + C w y.q z.q*x.q.d := by unfold C; ring
      _ ≤ C w y.q x.q*z.q.d + C w z.q y.q*x.q.d :=
        add_le_add (mul_le_mul_of_nonneg_right a z.h.le) (mul_le_mul_of_nonneg_right b x.h.le)
      _ = _ := by unfold C; ring

def bump (i : N) (x : Pt w) : Pt w := ⟨U' w x.q (d w i),mul_pos x.h (dpPos w i)⟩
def low (i : N) (x : Pt w) : Pt w := ⟨B w x.q (d w i),mul_pos x.h (dpPos w i)⟩
theorem shift (i : N) (x y : Pt w) : low i x ≤ y ↔ x ≤ bump i y := by
  change C w (B w x.q _) y.q ≤ C w y.q (B w x.q _) ↔
    C w x.q (U' w y.q _) ≤ C w (U' w y.q _) x.q
  simp [C,B,U',A]; ring_nf
theorem mono (i : N) {x y : Pt w} (e : x ≤ y) : bump i x ≤ bump i y :=
  le_of_not_gt fun h => (not_lt_of_ge (show C w x.q y.q ≤ _ from e))
    ((addRules w y.q x.q ⟨1,0,d w i⟩ (dpPos w i)).1.mp h)
theorem grow (i : N) (x : Pt w) : x ≤ bump i x := by
  change C w x.q (U' w _ _) ≤ C w (U' w _ _) x.q
  simp [C,U',A]; ring_nf; exact le_add_of_nonneg_right (w.nn _)
theorem anti {i j : N} (h : i ≤ j) (x : Pt w) : bump j x ≤ bump i x := by
  change C w (U' w x.q (d w j)) (U' w x.q (d w i)) ≤ C w _ _
  calc
    _ = C w x.q x.q * d w i * d w j + d w i * (x.q.d*x.q.d) := by simp only [C,U',A]; ring
    _ ≤ C w x.q x.q * d w i * d w j + d w j * (x.q.d*x.q.d) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (dm w h) (w.nn _))
    _ = _ := by simp only [bump,C,U',A]; ring
theorem half (i : N) (x : Pt w) : bump (i+1) (bump (i+1) x) ≤ bump i x := by
  change C w (U' w (U' w x.q _) _) (U' w x.q _) ≤ C w _ _
  apply le_of_eq; simp only [bump,C,U',A,ds]; ring
theorem swap (i j : N) (x : Pt w) : bump i (bump j x) ≤ bump j (bump i x) := by
  change C w (U' w (U' w x.q _) _) (U' w _ _) ≤ C w _ _
  apply le_of_eq; simp only [bump,C,U',A]; ring
theorem limit {x y : Pt w} (h : ∀ i, x ≤ bump i y) : x ≤ y := by
  let i := x.q.d*y.q.d
  by_contra e
  have a := (w.discrete ..).mpr (lt_of_not_ge (show ¬ C w x.q y.q ≤ C w y.q x.q from e))
  apply not_lt_of_ge (show C w x.q (U' w y.q (d w i)) ≤ C w (U' w y.q (d w i)) x.q from h i)
  calc
    _ = C w y.q x.q * d w i + i := by unfold i; simp only [C,U',A]; ring
    _ < C w y.q x.q * d w i + d w i := add_lt_add_right (powBound w (dp w i)) _
    _ = (C w y.q x.q + 1)*d w i := by ring
    _ ≤ C w x.q y.q * d w i := mul_le_mul_of_nonneg_right a (w.nn _)
    _ = _ := by simp only [C,U',A]; ring

variable (w)
def val (a : N) : Pt w := ⟨valF w true a,den ..⟩
def z0 : Pt w := ⟨⟨0,0,1⟩,zero_lt_one⟩
def z1 : Pt w := ⟨⟨1,0,1⟩,zero_lt_one⟩
def Inside (a : N) := Canon w true a ∧ z0 w ≤ val w a ∧ val w a ≤ z1 w
abbrev RelN := N → N → Prop
def Row (f : Nat) (a : N) : RelN w := fun i => G w f (pairN w a i)
/-- Every lower endpoint of s lies below every upper endpoint of t after the indicated shift. -/
def Fits (s t : RelN w) (b : Pt w → Pt w) :=
  ∀ i a, s i a → ∀ j c, t j c → low i (val w a) ≤ b (bump j (val w c))
def Near (x y : Pt w) (k : N) := x ≤ bump k y ∧ y ≤ bump k x
def MaxAt (m : Nat) (k u : N) :=
  k ≤ u ∧ (∀ i, i ≤ k → ∃ a, G w m i a ∧ a ≤ u) ∧ (k = u ∨ ∃ i, i ≤ k ∧ G w m i u)
theorem sMax (r : Env w) (m) : S w r (maximumF m) ↔ MaxAt w m (r 40) (r 41) := by
  simp [maximumF,sAnd,sLe,sEx,sEq,sLoop _ _ 45 44 _ (by decide),sOr,getF,sG,MaxAt,ltNext]
theorem maxP (m) : Pos (maximumF m) := by
  have p (i j) : Pos (getF m i j) := .ex _ (.ex _ (.both (.basic (.equal ..))
    (.both (.basic (.equal ..)) (.basic (.mem ..)))))
  exact .both (.basic (.cmp false ..)) (.both (.ex _ (.both (.basic (.equal ..))
    (.loop _ _ (by decide) (.ex _ (.both (p ..) (.basic (.cmp false ..)))))))
    (.either (.basic (.equal ..)) (.ex _ (.both (.basic (.cmp false ..)) (p ..)))))
theorem maxMono {m i j a b} (f : Full w m) (ha : MaxAt w m i a) (hb : MaxAt w m j b)
    (h : i ≤ j) : a ≤ b := by
  rcases ha.2.2 with rfl|⟨k,l,g⟩
  · exact h.trans hb.1
  obtain ⟨t,e,u⟩ := hb.2.1 k (l.trans h)
  rwa [(f k).2 _ e _ g]

theorem maxTot {m} (f : Full w m) (k) : Tot w (MaxAt w m k) := by
  refine ⟨?_,fun _ a _ b => le_antisymm (maxMono w f b a le_rfl) (maxMono w f a b le_rfl)⟩
  refine ind w (fun _ => 0) 40 (.ex 41 (maxP m)) (fun i => ∃ u, MaxAt w m i u)
    (by intro i; simp [sEx,sMax]) ?_ ?_ k
  · obtain ⟨a,g⟩ := (f 0).1
    refine ⟨a,w.nn _,?_,.inr ⟨0,le_rfl,g⟩⟩
    intro i h; rw [le_antisymm h (w.nn _)]; exact ⟨a,g,le_rfl⟩
  · rintro i ⟨a,ha⟩
    obtain ⟨b,g⟩ := (f (i+1)).1
    refine ⟨max (max a (i+1)) b,(le_max_right ..).trans (le_max_left ..),?_,?_⟩
    · intro j h
      rcases h.eq_or_lt with rfl|l
      · exact ⟨_,g,le_max_right ..⟩
      obtain ⟨t,e,u⟩ := ha.2.1 j ((ltNext w).mp l)
      exact ⟨_,e,u.trans ((le_max_left ..).trans (le_max_left ..))⟩
    · rcases le_total (max a (i+1)) b with h|h
      · rw [max_eq_right h]; exact .inr ⟨_,le_rfl,g⟩
      rw [max_eq_left h]
      rcases le_total a (i+1) with l|l
      · exact .inl (max_eq_right l).symm
      rw [max_eq_left l]
      rcases ha.2.2 with rfl|⟨j,u,e⟩
      · exact False.elim ((not_le_of_gt (lt_add_of_pos_right i zero_lt_one)) l)
      exact .inr ⟨_,u.trans (le_add_of_nonneg_right (w.nn _)),e⟩

theorem sFull (r : Env w) (x) :
    S w r (function false (graphAt x (v 0) (v 3))) ↔ Full w x := by
  simp [function,inputs,sAll,sTotal _ _ 3 _ (by decide)
    (show 4 ∉ (graphAt x (v 0) (v 3)).fv by change 4 ∉ (graphAt 0 (v 0) (v 3)).fv; decide),sG,Full]
theorem normGraph (m) : graph false (function false (graphAt m (v 0) (v 3))) (normalize m) := by
  have a : Pos (normalize m) := .ex _ (.ex _ (.both (.basic (.equal ..))
    (.both (.basic (.equal ..)) (maxP m))))
  have h (i : Nat) (hi : i = 4 ∨ i = 9) : i ∉ (normalize m).fv := by
    change i ∉ (normalize 0).fv
    rcases hi with rfl|rfl <;> decide
  refine makeGraph a (h _ (.inl rfl)) (h _ (.inr rfl)) (prove _ ?_)
  intro W r
  rw [sImp,sFull]
  simp only [function,inputs,Bool.false_eq_true,ite_false,sAll,sTotal _ _ 3 _ (by decide) (h _ (.inl rfl))]
  simp [normalize,sEx,sEq,sAnd,sMax]
  exact maxTot W

theorem sRat (r : Env w) (i a) (hi : i < 30) (ha : i < a) :
    S w r (rat i a) ↔ Inside w (r i) := by
  simp only [rat,sAnd,sDomain _ _ _ _ hi,sUnpack _ _ _ _ _ ha,unitF,leF,sNeg,sLtF,
    evalRaw]
  simp [Inside,Less,evalF,Z,U,natF]
  intro; rfl

def view (r : Env w) (s : Stream) : RelN w :=
  match s.row with
  | none => G w s.g
  | some i => Row w s.g (r i)
def Legal (s : Stream) := s.row = none ∨ s.row = some 8 ∨ s.row = some 9

theorem sBoundF (r : Env w) (s t : Stream) (hs : Legal s) (ht : Legal t) :
    S w r (bound s t none) ↔ Fits w (view w r s) (view w r t) id := by
  simp only [bound,probe,sAll,sImp,sUnpack _ _ 11 14 _ (by decide),
    sUnpack _ _ 21 24 _ (by decide),powF,getF,readF,sEx,sAnd,sEq,sPower,sG,
    leF,sNeg,sLtF,lower,upper,evA,evalRaw]
  rcases hs with h|h|h <;> rcases ht with k|k|k <;>
    simp [h,k,ep,de,evalF,Less,Fits,view,Row] <;> rfl
theorem sDist (r : Env w) (s t : Stream) (hs : Legal s) (ht : Legal t) (j : Nat)
    (hj : j = 42 ∨ j = 43) (n : N) (e : r j = d w n) :
    S w r (bound s t (some j)) ↔ Fits w (view w r s) (view w r t) (bump n) := by
  simp only [bound,probe,sAll,sImp,sUnpack _ _ 11 14 _ (by decide),
    sUnpack _ _ 21 24 _ (by decide),powF,getF,readF,sEx,sAnd,sEq,sPower,sG,
    leF,sNeg,sLtF,lower,upper,inc,evA,evalRaw]
  have h0 : j ≠ 10 := by omega
  have h1 : j ≠ 11 := by omega
  have h2 : j ≠ 12 := by omega
  have h3 : j ≠ 14 := by omega
  have h4 : j ≠ 15 := by omega
  have h5 : j ≠ 16 := by omega
  have h6 : j ≠ 17 := by omega
  have h7 : j ≠ 20 := by omega
  have h8 : j ≠ 21 := by omega
  have h9 : j ≠ 22 := by omega
  have h10 : j ≠ 24 := by omega
  have h11 : j ≠ 25 := by omega
  have h12 : j ≠ 26 := by omega
  have h13 : j ≠ 27 := by omega
  rcases hs with h|h|h <;> rcases ht with k|k|k <;>
    simp [h,k,ep,de,evalF,Less,Fits,view,Row,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,e] <;> rfl

def Rows (f : Nat) := ∀ a, Inside w a →
  (∀ i, Tot w (Row w f a i)) ∧ Fits w (Row w f a) (Row w f a) id
def Mod (f m : Nat) := ∀ k u, G w m k u → ∀ a b, Inside w a → Inside w b →
  Near w (val w a) (val w b) u → Fits w (Row w f a) (Row w f b) (bump k)
def Data (f m : Nat) := Full w m ∧ Rows w f ∧ Mod w f m
theorem sRows (r : Env w) (f) : S w r (rows f) ↔ Rows w f := by
  simp only [rows,sAll,sImp,sRat _ _ 8 50 (by decide) (by decide),sAnd,
    sBoundF _ _ (row f 8) (row f 8) (.inr (.inl rfl)) (.inr (.inl rfl))]
  simp [sEx,readF,getF,row,sEq,sAnd,sG,ep,Rows,view,Tot,Un,Row,eq_comm]
  constructor
  · intro h a ha; exact ⟨fun i => ⟨((h a ha).1 i).1,fun x hx y hy => ((h a ha).1 i).2 x y hx hy⟩,(h a ha).2⟩
  · intro h a ha; exact ⟨fun i => ⟨((h a ha).1 i).1,fun x y hx hy => ((h a ha).1 i).2 x hx y hy⟩,(h a ha).2⟩
theorem sMod (r : Env w) (f m) : S w r (modulusF f m) ↔ Mod w f m := by
  simp only [modulusF,sAll,sImp,getF,powF,sEx,sAnd,sEq,sG,sPower,
    sRat _ _ 8 50 (by decide) (by decide),sRat _ _ 9 60 (by decide) (by decide),
    sUnpack _ _ 8 50 _ (by decide),sUnpack _ _ 9 60 _ (by decide),near,leF,sNeg,sLtF,inc,evA,evalRaw]
  simp [de,evalF,Less]
  have e (k u a b : N) := sDist w
    (update (update (update (update (update (update r 40 k) 41 u) 42 (d w u)) 43 (d w k)) 8 a) 9 b)
    (row f 8) (row f 9) (.inr (.inl rfl)) (.inr (.inr rfl)) 43 (.inr rfl) k (by simp)
  simp [view,row] at e
  constructor
  · intro h k u g a b ha hb l
    exact (e k u a b).mp (h k u _ _ g rfl rfl a b ha hb l.1 l.2)
  · rintro h k u _ _ g rfl rfl a b ha hb l t
    exact (e k u a b).mpr (h k u g a b ha hb ⟨l,t⟩)

theorem sData (r : Env w) (f m) : S w r (dataF f m) ↔ Data w f m := by
  simp only [dataF,sAnd,sFull,sRows,sMod,Data]

theorem hit {x i a} (g : G w x i a) : Hit w x (val w a).q (d w i) := by
  refine ⟨i,L w (L w a),H w (L w a),H w a,?_,dp ..,rfl⟩
  rwa [← splitP,← splitP]
theorem fitsIff (x y) : Fits w (G w x) (G w y) id ↔ ¬ Sep w y x := by
  constructor
  · rintro h ⟨_,_,⟨j,a,b,c,g,p,rfl⟩,_,_,⟨i,u,t,l,e,q,rfl⟩,s⟩
    rw [(de w _ _).mp p,(de w _ _).mp q] at s
    have z := h _ _ e _ _ g
    simp only [id,val,valF,lp,hp] at z
    exact not_lt_of_ge (show C w (B w (Q w u t l) (d w i)) (U' w (Q w a b c) (d w j)) ≤ _ from z) s
  · intro h i a g j b e
    exact le_of_not_gt fun l => h ⟨_,_,hit w e,_,_,hit w g,l⟩
theorem agreeIff (x y) : Agree w x y ↔ Fits w (G w x) (G w y) id ∧ Fits w (G w y) (G w x) id := by
  rw [fitsIff,fitsIff]; exact and_comm

def Clip (a b : N) := Less w (val w a).q (z0 w).q ∧ Name w true b (z0 w).q ∨
  Less w (z1 w).q (val w a).q ∧ Name w true b (z1 w).q ∨
  (z0 w ≤ val w a ∧ val w a ≤ z1 w) ∧ Name w true b (val w a).q
theorem sClip (r : Env w) :
    S w r (unpack 11 14 (clampF (raw true 14))) ↔ Clip w (r 11) (r 8) := by
  simp only [sUnpack _ _ 11 14 _ (by decide),clampF,sOr,sAnd,unitF,leF,sNeg,sLtF,
    names,sUnpack _ _ 8 30 _ (by decide),sMin _ _ true 8 (by decide),sEqF,evalRaw]
  simp [Z,U,natF,evalF,Less]
  rfl
def Eval (f m x : Nat) (i y : N) :=
  ∃ u a b, MaxAt w m (i+1+1) u ∧ G w x (u+1+1) a ∧ Clip w a b ∧ Row w f b (i+1+1) y
theorem sEval (r : Env w) (f m x) :
    S w r (evaluate f m x) ↔ Eval w f m x (r 0) (r 3) := by
  simp [evaluate,sEx,sAnd,sEq,twice,sMax,sClip,getF,sG,readF,row,ep,Eval,Row]

theorem zeroOne : z0 w ≤ z1 w := by
  change C w (z0 w).q (z1 w).q ≤ C w (z1 w).q (z0 w).q
  simp [z0,z1,C]
theorem clipTot (a : N) : Tot w (Clip w a) := by
  have e (b) : Clip w a b ↔
      (¬ z0 w ≤ val w a) ∧ Name w true b (z0 w).q ∨
      (¬ val w a ≤ z1 w) ∧ Name w true b (z1 w).q ∨
      (z0 w ≤ val w a ∧ val w a ≤ z1 w) ∧ Name w true b (val w a).q := by
    change _ ↔ (¬ C w (z0 w).q (val w a).q ≤ C w (val w a).q (z0 w).q) ∧ _ ∨
      (¬ C w (val w a).q (z1 w).q ≤ C w (z1 w).q (val w a).q) ∧ _ ∨ _
    simp only [not_le,Clip,Less]
  have t (x : Pt w) := nameTot w true x.q x.h (by simp)
  by_cases h : z0 w ≤ val w a
  · by_cases l : val w a ≤ z1 w
    · rw [show Clip w a = fun b => Name w true b (val w a).q by funext b; exact propext (by simp [e,h,l])]
      exact t _
    · rw [show Clip w a = fun b => Name w true b (z1 w).q by funext b; exact propext (by simp [e,h,l])]
      exact t _
  · have l : val w a ≤ z1 w := le_trans (b := z0 w)
      (le_of_not_ge (show ¬ C w (z0 w).q (val w a).q ≤ C w (val w a).q (z0 w).q from h)) (zeroOne w)
    rw [show Clip w a = fun b => Name w true b (z0 w).q by funext b; exact propext (by simp [e,h,l])]
    exact t _

theorem clipFacts {a b} (h : Clip w a b) :
    Inside w b ∧ (val w b ≤ z0 w ∨ val w b ≤ val w a) ∧
    (z1 w ≤ val w b ∨ val w a ≤ val w b) := by
  have e {x : Pt w} (n : Name w true b x.q) : val w b ≤ x ∧ x ≤ val w b :=
    ⟨(show C w (val w b).q x.q = C w x.q (val w b).q from n.2).le, (show C w (val w b).q x.q = C w x.q (val w b).q from n.2).ge⟩
  rcases h with ⟨l,n⟩|⟨l,n⟩|⟨⟨l,u⟩,n⟩
  · obtain ⟨r,s⟩ := e (x := z0 w) n
    have k : val w a ≤ z0 w := le_of_lt (show C w (val w a).q _ < _ from l)
    exact ⟨⟨n.1,s,r.trans (zeroOne w)⟩,.inl r,.inr (k.trans s)⟩
  · obtain ⟨r,s⟩ := e (x := z1 w) n
    have k : z1 w ≤ val w a := le_of_lt (show C w (z1 w).q _ < _ from l)
    exact ⟨⟨n.1,(zeroOne w).trans s,r⟩,.inr (r.trans k),.inl s⟩
  · obtain ⟨r,s⟩ := e (x := val w a) n
    exact ⟨⟨n.1,l.trans s,r.trans u⟩,.inr r,.inr s⟩
theorem clipLe {a b c t i} (h : Clip w a b) (g : Clip w c t)
    (e : val w a ≤ bump i (val w c)) : val w b ≤ bump i (val w t) := by
  obtain ⟨p,l,_⟩ := clipFacts w h
  obtain ⟨q,_,r⟩ := clipFacts w g
  rcases l with l|l
  · exact (l.trans q.2.1).trans (grow ..)
  rcases r with r|r
  · exact (p.2.2.trans r).trans (grow ..)
  exact (l.trans e).trans (mono _ r)

theorem evalTot {f m x} (h : Data w f m) (g : Full w x) (i) : Tot w (Eval w f m x i) := by
  constructor
  · obtain ⟨u,e⟩ := (maxTot w h.1 (i+1+1)).1
    obtain ⟨a,l⟩ := (g (u+1+1)).1
    obtain ⟨b,c⟩ := (clipTot w a).1
    obtain ⟨y,t⟩ := ((h.2.1 b (clipFacts w c).1).1 (i+1+1)).1
    exact ⟨y,u,a,b,e,l,c,t⟩
  · rintro y ⟨u,a,b,e,l,c,t⟩ z ⟨v,j,k,d',p,q,r⟩
    obtain rfl := (maxTot w h.1 _).2 _ e _ d'
    obtain rfl := (g _).2 _ l _ p
    obtain rfl := (clipTot w _).2 _ c _ q
    exact ((h.2.1 _ (clipFacts w c).1).1 _).2 _ t _ r

theorem clipP : Pos (unpack 11 14 (clampF (raw true 14))) := by
  have n (x) : Delta0 (names true 8 x) :=
    unpackD (by decide) (dc (minD _ _ _ (by decide)) (.equal ..))
  have dis {a b} (p : Delta0 a) (q : Delta0 b) : Delta0 (.disj a b) := .imp (.neg p) q
  exact .basic (unpackD (by decide) (dis (dc (.cmp true ..) (n _))
    (dis (dc (.cmp true ..) (n _)) (dc (dc (.neg (.cmp true ..)) (.neg (.cmp true ..))) (n _)))))
theorem evalP (f m x) : Pos (evaluate f m x) := by
  have p (g i j) : Pos (getF g i j) := .ex _ (.ex _ (.both (.basic (.equal ..))
    (.both (.basic (.equal ..)) (.basic (.mem ..)))))
  exact .ex _ (.ex _ (.ex _ (.ex _ (.ex _ (.ex _
    (.both (.basic (.equal ..)) (.both (.basic (.equal ..)) (.both (maxP m)
      (.both (.basic (.equal ..)) (.both (p ..) (.both clipP (p ..))))))))))))
theorem evalGraph (f m x) : graph false (hyp f m x) (evaluate f m x) := by
  have h (i : Nat) (hi : i = 4 ∨ i = 9) : i ∉ (evaluate f m x).fv := by
    change i ∉ (evaluate 0 0 0).fv
    rcases hi with rfl|rfl <;> decide
  refine makeGraph (evalP ..) (h _ (.inl rfl)) (h _ (.inr rfl)) (prove _ ?_)
  intro W r
  simp only [sImp,hyp,sAnd,sData,point,sFast,function,inputs,Bool.false_eq_true,ite_false,
    sAll,sTotal _ _ 3 _ (by decide) (h _ (.inl rfl)),sEval]
  simp only [update_self, update_of_ne (by decide : (0 : Nat) ≠ 3)]
  exact fun a => evalTot W a.1 a.2.1.1

theorem plus1 (i : N) : i ≤ i+1 := le_add_of_nonneg_right (w.nn _)
theorem plus2 (i : N) : i ≤ i+1+1 := (plus1 w i).trans (plus1 w _)
theorem squeeze {i j k : N} {a b : Pt w} (p : k+1 ≤ i) (q : k+1 ≤ j)
    (h : low i a ≤ bump j b) : a ≤ bump k b :=
  ((shift ..).mp h).trans ((anti p _).trans ((mono _ (anti q _)).trans (half ..)))

theorem modUse {f m k u a b} (h : Data w f m) (p : MaxAt w m k u)
    (ha : Inside w a) (hb : Inside w b) (l : Near w (val w a) (val w b) u) :
    Fits w (Row w f a) (Row w f b) (bump k) := by
  obtain ⟨v,g,e⟩ := p.2.1 k le_rfl
  exact h.2.2 _ _ g _ _ ha hb ⟨l.1.trans (anti e _),l.2.trans (anti e _)⟩

/-- The two extra bits used when sampling the input absorb both input errors. -/
theorem closeClip {x z : Nat} {a b c t u i j : N}
    (e : Agree w x z) (p : u ≤ i) (q : u ≤ j)
    (g : G w x (i+1+1) a) (l : G w z (j+1+1) c) (r : Clip w a b) (s : Clip w c t) :
    Near w (val w b) (val w t) u := by
  have h := (agreeIff w x z).mp e
  have p' := add_le_add_left (p.trans (plus1 w i)) (1 : N)
  have q' := add_le_add_left (q.trans (plus1 w j)) (1 : N)
  exact ⟨clipLe w r s (squeeze w p' q' (h.1 _ _ g _ _ l)),
    clipLe w s r (squeeze w q' p' (h.2 _ _ l _ _ g))⟩

theorem evalFits {f m x z} (h : Data w f m) (e : Agree w x z) :
    Fits w (Eval w f m x) (Eval w f m z) id := by
  rintro i y ⟨u,a,b,p,g,r,l⟩ j t ⟨v,c,d',q,k,s,o⟩
  apply (shift ..).mpr
  rcases le_total i j with aij|aji
  · have uv := maxMono w h.1 p q (add_le_add_left (add_le_add_left aij _) _)
    have z' := modUse w h p (clipFacts w r).1 (clipFacts w s).1
      (closeClip w e le_rfl uv g k r s) _ _ l _ _ o
    exact ((shift ..).mp z').trans ((half ..).trans ((anti (plus1 w i) _).trans
      (mono i (anti (plus2 w j) _))))
  · have vu := maxMono w h.1 q p (add_le_add_left (add_le_add_left aji _) _)
    have z' := modUse w h q (clipFacts w r).1 (clipFacts w s).1
      (closeClip w e vu le_rfl g k r s) _ _ l _ _ o
    exact ((shift ..).mp z').trans ((anti (plus2 w i) _).trans
      (mono i ((half ..).trans (anti (plus1 w j) _))))

theorem constClip {x a b i} (hb : Inside w b) (c : Const w x (val w b).q)
    (g : G w x i a) : Clip w a b := by
  have e : C w (val w a).q (val w b).q = C w (val w b).q (val w a).q := c _ _ (hit w g)
  exact .inr (.inr ⟨⟨hb.2.1.trans e.ge,le_trans (a := val w a) e.le hb.2.2⟩,hb.1,e.symm⟩)
theorem extendsRow {f m x b} (h : Data w f m) (hx : Agree w x x)
    (hb : Inside w b) (c : Const w x (val w b).q) :
    Fits w (Eval w f m x) (Row w f b) id ∧ Fits w (Row w f b) (Eval w f m x) id := by
  constructor
  · rintro i y ⟨u,a,t,p,g,r,l⟩ j z o
    have s := constClip w hb c g
    have e := modUse w h p (clipFacts w r).1 hb (closeClip w hx le_rfl le_rfl g g r s)
    apply (shift ..).mpr
    exact ((shift ..).mp (e _ _ l _ _ o)).trans ((half ..).trans (anti (plus1 w i) _))
  · rintro j z o i y ⟨u,a,t,p,g,r,l⟩
    have s := constClip w hb c g
    have e := modUse w h p hb (clipFacts w r).1 (closeClip w hx le_rfl le_rfl g g s r)
    exact (e _ _ o _ _ l).trans ((half ..).trans (anti (plus1 w i) _))

theorem margin {x z : Nat} {u v a b : N} (l : u ≤ v)
    (e : Fits w (G w x) (G w z) (bump (u+1)))
    (g : G w x (v+1+1) a) (h : G w z (v+1+1) b) :
    val w a ≤ bump u (val w b) := by
  have p := add_le_add_left (add_le_add_left l (1 : N)) (1 : N)
  apply ((shift ..).mp (e _ _ g _ _ h)).trans
  exact (swap ..).trans ((mono _ (squeeze w p p ((shift ..).mpr le_rfl))).trans (half ..))

/-- Combine two late output samples with their row estimates. The four error terms are at most one unit at precision i. -/
theorem pass {a b y t : Pt w} {i k n : N} (l : i+1+1 ≤ n)
    (p : a ≤ bump n y) (q : low (n+1+1) y ≤ bump k (bump (n+1+1) t))
    (r : low n t ≤ b) : a ≤ bump i (bump k b) := by
  have pair (x : Pt w) : bump n (bump n x) ≤ bump (i+1) x :=
    (anti l _).trans ((mono _ (anti l _)).trans (half ..))
  have e : bump (n+1+1) t ≤ bump (i+1) b :=
    (anti (plus2 w n) _).trans ((mono n ((shift ..).mp r)).trans (pair _))
  have u : y ≤ bump n (bump k (bump (n+1+1) t)) :=
    ((shift ..).mp q).trans (anti (plus2 w n) _)
  exact (p.trans (mono n u)).trans ((pair _).trans
    ((mono _ ((mono k e).trans (swap ..))).trans (half ..)))

/-- At precision r take the same late index on both sides. The limit lemma eliminates the remaining dyadic error by discreteness. -/
theorem continuous {f m x z k u} (h : Data w f m)
    (fx : Full w x) (fz : Full w z) (ax : Agree w x x) (az : Agree w z z)
    (p : MaxAt w m k u) (e : Fits w (G w x) (G w z) (bump (u+1)))
    (e' : Fits w (G w z) (G w x) (bump (u+1))) :
    Fits w (Eval w f m x) (Eval w f m z) (bump k) := by
  intro i y g j t l
  apply limit
  intro r
  let n := max (r+1+1) k
  obtain ⟨b,hb⟩ := (evalTot w h fx n).1
  obtain ⟨c,hc⟩ := (evalTot w h fz n).1
  refine pass w (le_max_left _ _) (evalFits w h ax _ _ g _ _ hb) ?_
    (evalFits w h az _ _ hc _ _ l)
  obtain ⟨v,a,s,dv,ga,ca,o⟩ := hb
  obtain ⟨v',a',s',dv',ga',ca',o'⟩ := hc
  obtain rfl := (maxTot w h.1 _).2 _ dv _ dv'
  have uv := maxMono w h.1 p dv ((le_max_right ..).trans (plus2 w n))
  exact modUse w h p (clipFacts w ca).1 (clipFacts w ca').1
    ⟨clipLe w ca ca' (margin w uv e ga ga'),clipLe w ca' ca (margin w uv e' ga' ga)⟩
    _ _ o _ _ o'

theorem sPoint (r : Env w) (x) : S w r (point x) ↔
    (Full w x ∧ Agree w x x) ∧ ∀ i a, G w x i a →
      z0 w ≤ bump i (val w a) ∧ low i (val w a) ≤ z1 w := by
  simp only [point,sAnd,sFast,probe,sAll,sImp,sUnpack _ _ 11 14 _ (by decide),
    powF,getF,readF,sEx,sEq,sPower,sG,leF,sNeg,sLtF,lower,upper,evA,evalRaw]
  simp [single,de,evalF,Z,U,natF,Less]
  intros
  rfl

theorem sResult (r : Env w) (f m x y) :
    S w r (resultF f m x y) ↔ G w y = Eval w f m x := by
  simp [resultF,sAll,sIff,sG,sEval,funext_iff]
theorem sExt (r : Env w) (f x y) :
    S w r (extendsF f x y) ↔ ∀ b, Inside w b → Const w x (val w b).q →
      Fits w (G w y) (Row w f b) id ∧ Fits w (Row w f b) (G w y) id := by
  simp only [extendsF,sAll,sImp,sRat _ _ 8 50 (by decide) (by decide),
    sUnpack _ _ 8 30 _ (by decide),sConst,evalRaw,closeF,sAnd,
    sBoundF _ _ (single y) (row f 8) (.inl rfl) (.inr (.inl rfl)),
    sBoundF _ _ (row f 8) (single y) (.inr (.inl rfl)) (.inl rfl)]
  simp [view,single,row]
  rfl

theorem sClose (r : Env w) (x z j) (hj : j = 42 ∨ j = 43) (k) (e : r j = d w k) :
    S w r (closeF (single x) (single z) (some j)) ↔
      Fits w (G w x) (G w z) (bump k) ∧ Fits w (G w z) (G w x) (bump k) := by
  rw [closeF,sAnd,sDist _ _ _ _ (.inl rfl) (.inl rfl) _ hj k e,
    sDist _ _ _ _ (.inl rfl) (.inl rfl) _ hj k e]
  rfl

theorem sContinuous (r : Env w) {f m x z y t} (h : Data w f m)
    (fx : Full w x ∧ Agree w x x) (fz : Full w z ∧ Agree w z z)
    (ey : G w y = Eval w f m x) (et : G w t = Eval w f m z) :
    S w r (continuousF m x z y t) := by
  simp [continuousF,sAll,sImp,sLt,sMax,powF,sEx,sAnd,sEq,sPower,de]
  rintro k u _ _ _ p rfl rfl
  rw [sClose _ _ _ _ _ (.inl rfl) (u+1) (by simp),sClose _ _ _ _ _ (.inr rfl) k (by simp),ey,et]
  exact fun a => ⟨continuous w h fx.1 fz.1 fx.2 fz.2 p a.1 a.2,
    continuous w h fz.1 fx.1 fz.2 fx.2 p a.2 a.1⟩

theorem extension : Expected.extension := by
  refine ⟨normGraph,evalGraph,?_,?_⟩
  · intro f m x y
    apply prove
    intro W r
    simp only [sImp,sData,atPoint,sAnd,point,sFast,sResult,sExt]
    rintro h ⟨⟨⟨g,a⟩,_⟩,e⟩
    rw [agreeIff,Full,e]
    exact ⟨⟨evalTot W h g,evalFits W h a,evalFits W h a⟩,fun _ => extendsRow W h a⟩
  · intro f m x z y t
    apply prove
    intro W r
    simp only [sImp,sData,atPoint,sAnd,point,sFast,sResult,sAgree]
    rintro h ⟨⟨g,_⟩,e⟩ ⟨⟨l,_⟩,d'⟩
    refine ⟨?_,sContinuous W r h g l e d'⟩
    intro a
    rw [agreeIff,e,d']
    exact ⟨evalFits W h a,evalFits W h (rev W a)⟩
end
end PC2D1.FND05.RMExtension
