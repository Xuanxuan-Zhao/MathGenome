import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMReals
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMArithmetic

namespace PC2D1.FND05.RMReals
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs D03 RMArithmetic Function
open Arithmetic (zero succ)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (w : World)
local notation "N" => w.Num

def G (x : Nat) (i j : N) :=
  S w (update (update (fun _ => 0) 0 i) 3 j) (graphAt x (v 0) (v 3))
theorem sG (r : Env w) (x) :
    S w r (graphAt x (v 0) (v 3)) ↔ G w x (r 0) (r 3) := by
  apply congSat
  intro j hj
  have h : j = 0 ∨ j = 3 := by
    simp [graphAt,pairMem,pair,v,Arithmetic.add,Arithmetic.mul,Arithmetic.succ,
      Formula.fv,FirstOrder.Language.Term.varFinset] at hj
    tauto
  rcases h with rfl|rfl <;> simp

def Q (a b c : N) : F N := ⟨a,b,c+1⟩
def U' (q : F N) (p : N) := A w q ⟨1,0,p⟩
def B (q : F N) (p : N) := A w q ⟨0,1,p⟩
def Hit (x : Nat) (q : F N) (p : N) :=
  ∃ i a b c, G w x i (P w (P w a b) c) ∧ Pow w 0 i p ∧ q = Q w a b c
def Full (x : Nat) := ∀ i, Tot w (G w x i)
def Sep (x y : Nat) :=
  ∃ q p, Hit w x q p ∧ ∃ t s, Hit w y t s ∧ Less w (U' w q p) (B w t s)
def Agree (x y : Nat) := ¬ Sep w x y ∧ ¬ Sep w y x
def Before (x : Nat) (z : F N) := ∃ q p, Hit w x q p ∧ Less w (U' w q p) z
def After (x : Nat) (z : F N) := ∃ q p, Hit w x q p ∧ Less w z (B w q p)
def Const (x : Nat) (z : F N) := ∀ q p, Hit w x q p → Eqv w q z

def fill (r : Env w) (a : Nat) (i j p d u t c : N) :=
  update (update (update (update (update (update (update r a i) (a+1) j) (a+2) p)
    (a+3) d) (a+4) u) (a+5) t) (a+6) c

theorem sSample (r : Env w) (x a : Nat) (ha : 7 < a) (f : Formula)
    (T : F N → N → Prop)
    (h : ∀ i j p d u t c, S w (fill w r a i j p d u t c) f ↔ T (Q w u t c) p) :
    S w r (sample x a f) ↔ ∃ q p, Hit w x q p ∧ T q p := by
  have h0 : 0 ≠ a := by omega
  have h3 : 3 ≠ a := by omega
  have h7 : 7 ≠ a := by omega
  simp only [sample,sEx,sAnd]
  unfold fill at h
  simp only [h,entryAt,dyadic,sEx,sAnd,sEq,sG,sPower,sTri,ev,ez]
  simp [Ne.symm h0,Ne.symm h3,Ne.symm h7,
    show a+1 ≠ 3 by omega,show a+2 ≠ 3 by omega,show a+2 ≠ 7 by omega]
  constructor
  · rintro ⟨i,p,u,t,c,g,e,k⟩
    exact ⟨_,_,⟨i,u,t,c,g,e,rfl⟩,k⟩
  · rintro ⟨_,p,⟨i,u,t,c,g,e,rfl⟩,k⟩
    exact ⟨i,p,u,t,c,g,e,k⟩

theorem sSep (r : Env w) (x y) : S w r (separated x y) ↔ Sep w x y := by
  apply sSample w r x 10 (by decide) _ (fun q p =>
    ∃ t s, Hit w y t s ∧ Less w (U' w q p) (B w t s))
  intros
  apply sSample w _ y 20 (by decide) _ (fun t s => Less w _ (B w t s))
  intros
  simp only [sLtF,upper,lower,evA]
  simp [fill,U',B,Q,evalF,raw]

theorem sAgree (r : Env w) (x y) : S w r (agree x y) ↔ Agree w x y := by
  simp only [agree,sAnd,sNeg,sSep,Agree]

theorem sFast (r : Env w) (x) : S w r (fast x) ↔ Full w x ∧ Agree w x x := by
  simp [fast,sAnd,sAgree,function,inputs,sAll,sTotal _ _ 3 _ (by decide)
    (show 4 ∉ (graphAt x (v 0) (v 3)).fv by change 4 ∉ (graphAt 0 (v 0) (v 3)).fv; decide),sG,Full]

theorem sGapL (r : Env w) (x) :
    S w r (gap true x) ↔ Before w x (evalF w r (raw true 30)) := by
  apply sSample w r x 10 (by decide) _ (fun q p => Less w (U' w q p) _)
  intros
  simp only [ite_true,sLtF,upper,evA]
  simp [fill,U',Q,evalF,raw]

theorem sGapR (r : Env w) (x) :
    S w r (gap false x) ↔ After w x (evalF w r (raw true 30)) := by
  apply sSample w r x 10 (by decide) _ (fun q p => Less w _ (B w q p))
  intros
  simp only [Bool.false_eq_true,ite_false,sLtF,lower,evA]
  simp [fill,B,Q,evalF,raw]

theorem sConst (r : Env w) (x) :
    S w r (constantName x) ↔ Const w x (evalF w r (raw true 30)) := by
  rw [constantName,sNeg,sSample w r x 10 (by decide) _
    (fun q _ => ¬ Eqv w q (evalF w r (raw true 30)))]
  · simp [Const]
  · intros; simp [sNeg,sEqF,fill,Q,evalF,raw]

theorem valid {x q p} (h : Hit w x q p) : 0 < q.d ∧ 0 < p := by
  obtain ⟨i,a,b,c,_,e,rfl⟩ := h
  exact ⟨pos w c,(w.nn i).trans_lt (powBound w e)⟩

theorem up {x q p} (h : Hit w x q p) : 0 < (U' w q p).d :=
  mul_pos (valid w h).1 (valid w h).2
theorem down {x q p} (h : Hit w x q p) : 0 < (B w q p).d :=
  mul_pos (valid w h).1 (valid w h).2

theorem bridge {x z : F N} {y} (full : Full w y) (h : Less w x z) :
    After w y x ∨ Before w y z := by
  let i := (1+1)*x.d*z.d
  obtain ⟨j,g⟩ := (full i).1
  obtain ⟨c,d,e⟩ := ontoP w j
  obtain ⟨a,b,f⟩ := ontoP w c
  rw [e,f] at g
  obtain ⟨p,hp⟩ := (powTot w 0 i).1
  let q := Q w a b d
  have hit : Hit w y q p := ⟨i,a,b,d,g,hp,rfl⟩
  by_cases k : Less w x (B w q p)
  · exact .inl ⟨_,_,hit,k⟩
  refine .inr ⟨_,_,hit,?_⟩
  by_contra l
  have m := add_le_add
    (mul_le_mul_of_nonneg_right (le_of_not_gt k) (w.nn z.d))
    (mul_le_mul_of_nonneg_right (le_of_not_gt l) (w.nn x.d))
  have n : C w x z*p + i < C w z x*p := calc
    _ < C w x z*p + p := add_lt_add_right (powBound w hp) _
    _ = (C w x z+1)*p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((w.discrete ..).mpr h) (w.nn _)
  apply (not_lt_of_ge m)
  calc
    _ = (C w x z*p+i)*q.d + (q.p+q.n)*p*x.d*z.d := by unfold i; simp only [C,B,U',A]; ring
    _ < C w z x*p*q.d + (q.p+q.n)*p*x.d*z.d :=
      add_lt_add_left (mul_lt_mul_of_pos_right n (valid w hit).1) _
    _ = _ := by simp only [C,B,U',A]; ring

theorem moveL {x y z} (f : Full w y) (e : Agree w x y) (a : Before w x z) :
    Before w y z := by
  obtain ⟨q,p,h,k⟩ := a
  exact (bridge w f k).resolve_left fun b => e.1 ⟨q,p,h,b⟩

theorem moveR {x y z} (f : Full w y) (e : Agree w x y) (a : After w x z) :
    After w y z := by
  obtain ⟨q,p,h,k⟩ := a
  refine (bridge w f k).resolve_right ?_
  rintro ⟨t,s,g,l⟩
  exact e.2 ⟨t,s,g,q,p,h,l⟩

theorem move {x y u v} (fu : Full w u) (fv : Full w v)
    (ex : Agree w x u) (ey : Agree w y v) (a : Sep w x y) : Sep w u v := by
  obtain ⟨q,p,h,t,s,g,k⟩ := a
  obtain ⟨b,d,e,l⟩ := moveL w fu ex (z := B w t s) ⟨q,p,h,k⟩
  exact ⟨b,d,e,moveR w fv ey (z := U' w b d) ⟨t,s,g,l⟩⟩

theorem rev {x y} (e : Agree w x y) : Agree w y x := ⟨e.2,e.1⟩

theorem chain {x y z} (f : Full w y) (a : Agree w x y) (b : Agree w y z) :
    ¬ Sep w x z := by
  rintro ⟨q,p,h,t,s,g,k⟩
  exact a.1 ⟨q,p,h,moveR w f (rev w b) (z := U' w q p) ⟨t,s,g,k⟩⟩

theorem equality : Expected.equality := by
  intro x y z
  refine ⟨prove _ ?_, prove _ ?_, prove _ ?_⟩
  · intro W r; simp only [sImp,sFast,sAgree]; exact And.right
  · intro W r; simp only [sIff,sAgree]; exact ⟨rev W,rev W⟩
  · intro W r; simp only [sImp,sFast,sAgree]
    exact fun f a b => ⟨chain W f.1 a b,chain W f.1 (rev W b) (rev W a)⟩

theorem replacement : Expected.replacement := by
  intro x y u v
  apply prove
  intro W r
  simp only [sImp,sFast,sAnd,sIff,sAgree,sSep]
  intro a b c d e f
  have l : Sep W x y ↔ Sep W u v :=
    ⟨move W c.1 d.1 e f,move W a.1 b.1 (rev W e) (rev W f)⟩
  have k : Sep W y x ↔ Sep W v u :=
    ⟨move W d.1 c.1 f e,move W b.1 a.1 (rev W f) (rev W e)⟩
  exact ⟨and_congr (not_congr l) (not_congr k),l⟩

theorem brackets {y q p} {z : F N} (hz : 0 < z.d) (c : Const w y z) (h : Hit w y q p) :
    Less w (B w q p) z ∧ Less w z (U' w q p) := by
  have e : C w q z = C w z q := c q p h
  have t := mul_pos (valid w h).1 hz
  constructor
  · calc
      C w (B w q p) z = C w q z*p := by simp only [B,A,C]; ring
      _ < C w z q*p + q.d*z.d := by rw [e]; exact lt_add_of_pos_right _ t
      _ = _ := by simp only [B,A,C]; ring
  · calc
      C w z (U' w q p) = C w z q*p := by simp only [U',A,C]; ring
      _ < C w q z*p + q.d*z.d := by rw [e]; exact lt_add_of_pos_right _ t
      _ = _ := by simp only [U',A,C]; ring

theorem leftConst {x y} {z : F N} (hz : 0 < z.d) (f : Full w y) (c : Const w y z) :
    Before w x z ↔ Sep w x y := by
  constructor
  · rintro ⟨q,p,h,k⟩
    refine ⟨q,p,h,(bridge w f k).resolve_right ?_⟩
    rintro ⟨t,s,g,l⟩
    exact (not_lt_of_ge (le_of_lt (brackets w hz c g).2)) l
  · rintro ⟨q,p,h,t,s,g,k⟩
    exact ⟨q,p,h,transLess w _ _ _ (up w h) (down w g) hz k (brackets w hz c g).1⟩

theorem rightConst {x y} {z : F N} (hz : 0 < z.d) (f : Full w y) (c : Const w y z) :
    After w x z ↔ Sep w y x := by
  constructor
  · rintro ⟨q,p,h,k⟩
    have a : Before w y (B w q p) := (bridge w f k).resolve_left (by
      rintro ⟨t,s,g,l⟩
      exact (not_lt_of_ge (le_of_lt (brackets w hz c g).1)) l)
    obtain ⟨t,s,g,l⟩ := a
    exact ⟨t,s,g,q,p,h,l⟩
  · rintro ⟨q,p,h,t,s,g,k⟩
    exact ⟨t,s,g,transLess w _ _ _ hz (up w h) (down w g) (brackets w hz c h).2 k⟩

theorem samplePos (x a) {f} (h : Pos f) : Pos (sample x a f) := by
  have g : Pos (entryAt x a) :=
    .ex _ (.ex _ (.both (.basic (.equal ..)) (.both (.basic (.equal ..)) (.basic (.mem ..)))))
  have d : Pos (dyadic a) :=
    .ex _ (.ex _ (.ex _ (.both (.basic (.equal ..)) (.both (.basic (.equal ..))
      (.both (.basic (.equal ..)) powP)))))
  exact .ex _ (.ex _ (.ex _ (.ex _ (.ex _ (.ex _ (.ex _
    (.both g (.both d (.both (.basic (.equal ..)) (.both (.basic (.equal ..)) h))))))))))

theorem searches : Expected.searches := by
  constructor
  · intro x y
    exact normal _ (samplePos x 10 (samplePos y 20 (.basic (.cmp true _ _))))
  intro x y b
  refine ⟨normal _ (samplePos x 10 ?_),prove _ ?_,prove _ ?_⟩
  · cases b <;> exact .basic (.cmp true _ _)
  · intro W r
    cases b <;> simp only [sImp,sFast,sAgree,sIff,sGapL,sGapR] <;> intro a d e
    · exact ⟨moveR W d.1 e,moveR W a.1 (rev W e)⟩
    · exact ⟨moveL W d.1 e,moveL W a.1 (rev W e)⟩
  · intro W r
    have hz : 0 < (evalF W r (raw true 30)).d := by simp [evalRaw,digit,pos]
    cases b <;> simp only [sImp,sFast,sConst,sIff,sGapL,sGapR,Bool.false_eq_true,
      ite_false,ite_true,sSep] <;> intro a c
    · exact rightConst W hz a.1 c
    · exact leftConst W hz a.1 c

end
end PC2D1.FND05.RMReals
