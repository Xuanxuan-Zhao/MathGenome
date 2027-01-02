import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMOracle
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMOracleBounded

namespace PC2D1.FND05.RMOracle
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function RMOracleBounded
open D03 hiding unchanged
open RMOracleBounded.Compiler
open Arithmetic (zero numeral add mul)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem numbering : Expected.numbering := by
  refine ⟨transcripts, standard, assembly, testing, fun u => normal _ ?_⟩
  exact .ex _ (.both (.basic (.equal ..)) (.ex _ (transcripts u).1))

theorem bounded {i j : Nat} (h : i ≠ j) {a} (ha : Delta0 a) :
    Delta0 (boundedEx false i (v j) a) :=
  .ex _ _ _ (by simp [v,h]) ha

theorem andD {a b} (ha : Delta0 a) (hb : Delta0 b) :
    Delta0 (.conj a b) := .neg (.imp ha (.neg hb))

theorem suffixD (k d) : Delta0 (suffixGraph k d) := by
  induction k generalizing d with
  | zero => exact .equal ..
  | succ k ih => exact bounded (by omega : d+1 ≠ d) (andD (.equal ..) (ih _))

variable (w : World)
local notation "N" => w.Num

def tagsN (f : Env w) : Nat → N
  | 0 => 0
  | k+1 => P w (f (k+1)) (tagsN f k)

theorem tagsCong {f g : Env w} (k : Nat) (h : ∀ i, 0 < i → i ≤ k → f i = g i) :
    tagsN w f k = tagsN w g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tagsN,tagsN,h _ (by omega) le_rfl,ih (fun i a b => h i a (by omega))]

def args (ρ : Env w) : Env w := fun i => ρ (60+i)

theorem suffixS (ρ : Env w) (k d : Nat) (h : 60+k < d) :
    S w ρ (suffixGraph k d) ↔ ρ d = tagsN w (args w ρ) k := by
  induction k generalizing d ρ with
  | zero => simp [suffixGraph,sEq,tagsN]
  | succ k ih =>
    rw [suffixGraph,sBound _ _ _ _ _ (by omega)]
    have g (x : N) : tagsN w (args w (update ρ (d+1) x)) k = tagsN w (args w ρ) k :=
      tagsCong w k (fun i _ hi => update_of_ne (by omega) ..)
    simp only [sAnd,sTri,ev,ih _ _ (by omega : 60+k < d+1),g,update_self,
      update_of_ne (by omega : d ≠ d+1),update_of_ne (by omega : 60+(k+1) ≠ d+1),tagsN]
    constructor
    · rintro ⟨x,_,e,rfl⟩; exact e
    · intro e
      exact ⟨_,e.symm ▸ (coord w _ _).2,e,rfl⟩

def indexN (p : Oracle.Program) (k : Nat) (ρ : Env w) :=
  P w (textCode p) (tagsN w (args w ρ) k)

theorem indexS (ρ : Env w) (p k) :
    S w ρ (indexGraph p k) ↔ ρ 0 = indexN w p k ρ := by
  rw [indexGraph,sBound _ _ _ _ _ (by omega)]
  have g (x : N) : tagsN w (args w (update ρ (61+k) x)) k = tagsN w (args w ρ) k :=
    tagsCong w k (fun i _ hi => update_of_ne (by omega) ..)
  simp only [sAnd,sTri,ev,enumE,suffixS _ _ k _ (by omega : 60+k < 61+k),g,
    update_self,update_of_ne (by omega : 0 ≠ 61+k),indexN]
  constructor
  · rintro ⟨x,_,e,rfl⟩; exact e
  · intro e
    exact ⟨_,e.symm ▸ (coord w _ _).2,e,rfl⟩

/-- At numeral parameters the bounded graph gives precisely the
external primitive recursive index, in every base world. -/
theorem indexNumerals (ρ : Env w) (p : Oracle.Program) (k : Nat) (f : Nat → Nat)
    (h : ∀ i, 0 < i → i ≤ k → ρ (60+i) = (f i : N)) :
    S w ρ (indexGraph p k) ↔ ρ 0 = (Oracle.encodeProgram p (tag f k) : N) := by
  have ht : tagsN w (args w ρ) k = (tag f k : N) := by
    induction k with
    | zero => simp [tagsN,tag]
    | succ k ih =>
      rw [tagsN,tag,castPair,ih (fun i hi l => h i hi (by omega))]
      exact congrArg (fun x => P w x _) (h _ (by omega) le_rfl)
  rw [indexS,indexN,ht,Oracle.encodeProgram,castPair]
  rfl

theorem coding : Expected.coding := by
  intro p k
  refine ⟨bounded (by omega : 61+k ≠ 0) (andD (.equal ..) (suffixD ..)),prove _ ?_,?_⟩
  · intro W ρ
    have g (σ : Env W) (j : Nat) (hj : j < 60) (x : W.Num) :
        indexN W p k (update σ j x) = indexN W p k σ :=
      congrArg (P W (textCode p)) (tagsCong W (f:=args W (update σ j x)) (g:=args W σ) k (fun i _ hi => update_of_ne (by omega : 60+i ≠ j) ..))
    simp [total,unique,sAnd,sEx,sAll,sImp,sEq,indexS,g _ 0 (by decide),g _ 4 (by decide)]
  · intro α inst f hf
    have pair := StringCodes.pairing.2.2.1.2.1
    apply pair.comp (Primrec.const (textCode p))
    induction k with
    | zero => exact Primrec.const 0
    | succ k ih => exact pair.comp (hf _) ih

def splitPair (d i : Nat) (a : Formula) :=
  boundedEx false i (v d) (boundedEx false (d+1) (v d)
    (.conj (tri (v i) (v (d+1)) (v d)) a))

theorem splitD {d i : Nat} (h : i < d) {a} (ha : Delta0 a) :
    Delta0 (splitPair d i a) :=
  bounded h.ne (bounded (by omega : d+1 ≠ d) (andD (.equal ..) ha))

theorem splitFS (d i a) : (splitPair d i a).fs = a.fs := by
  have e (x y : Tm) : (comparison false x y).fs = ∅ := leFS x y
  simp [splitPair,boundedEx,Formula.ex,Formula.conj,Formula.fs,tri,e]

theorem splitS (ρ : Env w) {d i : Nat} (h : i < d) (a : Formula) (x y : N)
    (e : ρ d = P w x y) :
    S w ρ (splitPair d i a) ↔ S w (update (update ρ i x) (d+1) y) a := by
  rw [splitPair,sBound _ _ _ _ _ h.ne]
  simp only [sBound _ _ (d+1) d _ (by omega),sAnd,sTri,ev,update_self,
    update_of_ne (by omega : i ≠ d+1),update_of_ne (by omega : d ≠ d+1),
    update_of_ne h.ne',e]
  constructor
  · rintro ⟨b,_,c,_,p,g⟩
    obtain ⟨rfl,rfl⟩ := inject w p
    exact g
  · exact fun g => ⟨x,(coord w x y).1,y,(coord w x y).2,rfl,g⟩

def unpack (a : Formula) : Nat → Nat → Formula
  | 0,_ => a
  | k+1,d => splitPair d (k+1) (unpack a k (d+1))

theorem unpackD {a} (ha : Delta0 a) (k d : Nat) (h : k < d) : Delta0 (unpack a k d) := by
  induction k generalizing d with
  | zero => exact ha
  | succ k ih => exact splitD h (ih _ (by omega))

theorem unpackFS (a k d) : (unpack a k d).fs = a.fs := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [unpack,splitFS,ih]

theorem unpackS (a : Formula) (K : Nat) (hk : ∀ i ∈ a.fv, i ≤ K)
    (f ρ : Env w) (k d : Nat) (l : k ≤ K) (h : K < d) (e : ρ d = tagsN w f k)
    (g : ∀ j, j ≤ K → (j = 0 ∨ k < j) → ρ j = f j) :
    S w ρ (unpack a k d) ↔ S w f a := by
  induction k generalizing ρ d with
  | zero =>
    rw [unpack]
    apply congSat
    intro j hj
    simp [g j (hk _ hj) (by omega)]
  | succ k ih =>
    rw [unpack,splitS w _ (by omega : k+1 < d) _ _ _ (by rw [tagsN] at e; exact e)]
    apply ih _ _ (by omega) (by omega) (by simp)
    intro j hj hj'
    rw [update_of_ne (by omega : j ≠ d+1)]
    by_cases p : j = k+1
    · simp [p]
    · rw [update_of_ne p,g j hj (by omega)]

def init (e : N) : State w := fun j => if j = 0 then e else 0
def state (e y : N) := update (init w e) 1 y

theorem decoder (a : Formula) (ha : Delta0 a) (k : Nat) (hk : ∀ i ∈ a.fv, i ≤ k) :
    ∃ c : Block, ∀ (W : World) (u : Nat) (ρ : Env W) (t y : W.Num),
      Columns W u a → Decides u c (state W (P W t (tagsN W (args W ρ) k)) y)
        (S W (update (args W ρ) 0 y) a) := by
  let b := splitPair (k+2) (k+1) (unpack a k (k+3))
  have hb : Delta0 b := splitD (by omega : k+1 < k+2) (unpackD ha _ _ (by omega))
  let σ : Nat → Nat := fun j => if j = 0 then 1 else 0
  obtain ⟨c,hc⟩ := compileFormula b hb σ 2 (by intro j; unfold σ; split <;> decide)
  refine ⟨c,?_⟩
  intro W u ρ t y cols
  let f := update (args W ρ) 0 y
  have eq : tagsN W f k = tagsN W (args W ρ) k :=
    tagsCong W k (fun i hi _ => update_of_ne hi.ne' ..)
  let s := state W (P W t (tagsN W (args W ρ) k)) y
  have clean : Clean s 2 := by
    intro j hj
    simp [s,state,init,show j ≠ 1 by omega,show j ≠ 0 by omega]
  have col : Columns W u b := by unfold Columns b; rw [splitFS,unpackFS]; exact cols
  have z := hc W u s clean col
  have e : (s ∘ σ) (k+2) = P W t (tagsN W f k) := by simp [σ,s,state,init,eq]
  unfold b at z
  rw [splitS W _ (by omega : k+1 < k+2) _ _ _ e,
    unpackS W a k hk f _ k (k+3) le_rfl (by omega) (by simp) (by
      intro j hj hj'
      have : j = 0 := by omega
      simp [this,f,σ,s,state])] at z
  exact z

/-- The counter cannot grow faster than elapsed time. This induction
uses only the bounded test on one entry of the flattened table. -/
theorem counterBound {u l b d W p q B Q n} (hw : 1 < W)
    (base : 0 = row w W B Q 0 1)
    (hist : ∀ t, t < n → NextRow w u l b d W p q B Q t) :
    row w W B Q n 1 ≤ n := by
  let a := Formula.disj (lt (v 1) (v 0)) (.ex 6 (.conj
    (read (v 2) (v 3) (add (mul (v 0) (v 4)) one) (v 6)) (le (v 6) (v 0))))
  let ρ : Env w := fun i => match i with
    | 1 => n
    | 2 => B
    | 3 => Q
    | 4 => W
    | _ => 0
  have pa : Pos a := .either (.basic (.cmp true ..))
    (.ex _ (.both (.basic (readD ..)) (.basic (.cmp false ..))))
  suffices n < n ∨ row w W B Q n 1 ≤ n from this.resolve_left (lt_irrefl _)
  refine ind w ρ 0 pa (fun t => n < t ∨ row w W B Q t 1 ≤ t) ?_ (.inr base.ge) ?_ n
  · intro t
    simp [a,sOr,sLt,sEx,sAnd,sRead,sLe,ea,D03.em,ρ,row]
  intro t ih
  rcases lt_or_ge n (t+1) with h|h
  · exact .inl h
  have lt := (w.discrete ..).mp h
  have ih' := ih.resolve_left lt.not_gt
  right
  obtain ⟨c,m,r,i,j,x,y,_,_,_,_,rfl,rfl,f,eff⟩ := hist t lt
  have ht : t ≤ t+1 := le_add_of_nonneg_right (w.nn _)
  rcases f 1 hw with e|e
  · subst r
    rcases eff with ⟨_,e⟩|⟨_,⟨e,_⟩|⟨_,e,_⟩⟩|⟨_,e,_⟩
    · rw [e]; exact add_le_add_left ih' _
    · rw [e] at ih'
      exact (le_add_of_nonneg_right (w.nn _)).trans (ih'.trans ht)
    · rw [e]; exact w.nn _
    · rw [e]; exact ih'.trans ht
  · rw [← e]; exact ih'.trans ht

variable {w}
theorem initInput {a : Machine w} {e B Q : w.Num} (hw : 1 < a.W)
    (ha : a.init = init w e)
    (g : ∀ j : Nat, j < a.W → a.init j = row w a.W B Q 0 j) :
    input w e a.W B Q := by
  constructor
  · simpa [ha,init] using g 0 (by omega)
  intro i hi
  obtain ⟨j,hj,rfl⟩ := belowCast w i a.W hi
  by_cases h : j = 0
  · left; simp [h]
  · right; simpa [ha,init,h] using g j hj

theorem finishSearch {a : Machine w} {e tagVal : w.Num} {s : State w} {m : Nat}
    (hw : 1 < a.W) (ha : a.init = init w e)
    (he : e = P w (textCode a.p) tagVal)
    (halt : a.p[m]? = some (.ordinary .halt)) (h : Reach a m s) :
    Record w a.u e (s 0) (input w e) := by
  obtain ⟨n,p,q,B,Q,p0,pc,g,hist⟩ := h
  obtain ⟨hm,op⟩ := a.L.get _ _ halt
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,he,a.L.packed,?_,p0,
    initInput hw ha (fun j hj => (g j hj).1),hist,pc.symm.trans_lt hm,?_,?_⟩
  · exact_mod_cast (show 0 < a.W by omega)
  · rw [← pc,op]; simp [Oracle.encodeInstr,Register.encodeInstr]
  · simpa using (g 0 (by omega)).2

/-- If there is a halting history then the reachable counters at
the loop head are bounded by its length, even for a different width. -/
theorem boundedSearch {a : Machine w} {e tagVal y : w.Num}
    (hw : 1 < a.W) (ha : a.init = init w e)
    (he : e = P w (textCode a.p) tagVal)
    (halt : Record w a.u e y (input w e)) :
    ∃ n : w.Num, ∀ z, Reach a 0 (state w e z) → z ≤ n := by
  obtain ⟨c,t,l,b,d,W,n,p,q,B,Q,hc,h,_,h0,hi,f,hl,op,_⟩ := halt
  obtain ⟨rfl,_⟩ := inject w (hc.symm.trans he)
  obtain rfl := lenEq w h a.L.packed
  refine ⟨n,?_⟩
  intro z reach
  obtain ⟨m,p',q',C,R,p0,_,g,hist⟩ := reach
  have h1 : (1:w.Num) < a.W := by exact_mod_cast hw
  have hz : z ≤ m := by
    have startVal : 0 = row w a.W C R 0 1 := by simpa [ha,init] using (g 1 hw).1
    have endVal : z = row w a.W C R m 1 := by simpa [state] using (g 1 hw).2
    rw [endVal]
    exact counterBound w h1 startVal hist
  apply hz.trans
  by_contra! lt
  let A : Table w := ⟨W,p,q,B,Q⟩
  let U : Table w := ⟨a.W,p',q',C,R⟩
  have same : A.same U n := by
    refine Table.sameInd A U n ⟨h0.symm.trans p0,inputCoherent w e _ _ _ _ _ _ hi
      (initInput hw ha (fun j hj => (g j hj).1))⟩ ?_
    intro j hj
    exact Table.nextSame A U (f j hj) (hist j (hj.trans lt)) (dataEq w h a.L.packed)
  have pc : entry w p q n = entry w p' q' n := same.1
  rw [dataEq w h a.L.packed _ hl,pc] at op
  obtain ⟨_,_,_,_,_,_,_,_,rfl,_,_,_,_,_,eff⟩ := hist n lt
  exact effectNonzero w eff op.symm

def size (c : Block) := (layout c 0 0 0).length
def program (c : Block) : Oracle.Program :=
  layout c 0 (size c + 1) (size c) ++ [.ordinary (.inc 1 0),.ordinary .halt]

theorem correct (c : Block) (u : Nat) (t : w.Num) (R : w.Num → Prop)
    (dec : ∀ y, Decides u c (state w (P w (textCode (program c)) t) y) (R y)) :
    let e := P w (textCode (program c)) t
    (∃ out, Record w u e out (input w e)) ↔ ∃ y, R y := by
  intro e
  obtain ⟨L⟩ := textExists w (program c)
  let a : Machine w := ⟨program c,L,u,max (width c) 2,init w e⟩
  have hw : 1 < a.W := Nat.lt_of_lt_of_le (by decide : 1 < 2) (le_max_right ..)
  have he : e = P w (textCode a.p) t := rfl
  have place : Placed a.p 0 (program c) := fun i op h => by rwa [zero_add]
  unfold program at place
  obtain ⟨body,tail⟩ := placedAppend place
  rw [zero_add,layoutLength] at tail
  have incOp : a.p[size c]? = some (.ordinary (.inc 1 0)) := tail 0 _ rfl
  have halt : a.p[size c+1]? = some (.ordinary .halt) := tail 1 _ rfl
  have flow := layoutFlow a c 0 (size c+1) (size c) (le_max_left ..) body
  have success (y) (h : Reach a 0 (state w e y)) (r : R y) :
      ∃ out, Record w u e out (input w e) := by
    have z : Reach a (size c+1) (state w e y) := (dec y).1 r _ _ _ flow h
    exact ⟨_,finishSearch hw rfl he halt z⟩
  have advance (y) (h : Reach a 0 (state w e y)) (r : ¬R y) :
      Reach a 0 (state w e (y+1)) := by
    have z : Reach a (size c) (state w e y) := (dec y).2 r _ _ _ flow h
    refine reachStep incOp hw z ?_ ⟨0,0,.inl ⟨Text.incCast ..,by simp [state]⟩⟩
    intro j _ hj
    simp [state,hj]
  have iterate (m : w.Num) (step : ∀ y, Reach a 0 (state w e y) → ¬R y) :
      Reach a 0 (state w e m) := by
    have lin : Linear (w:=w) (fun y _ => state w e y) := by
      simpa [state] using linAcc (linConst (init w e)) 1 0 1
    refine reachClosed a 0 m _ lin ?_ (fun i _ _ h => advance i h (step i h))
    have initial : state w e 0 = a.init := by
      funext j
      by_cases hj : j = 1
      · simp [hj,state,a,init]
      · simp [state,hj,a]
    rw [initial]
    exact start a
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨n,bound⟩ := boundedSearch hw rfl he (y:=out) h
    by_contra none
    have bad := bound (n+1) (iterate _ (fun y _ hy => none ⟨y,hy⟩))
    exact (show n < n+1 from (ltNext w).mpr le_rfl).not_ge bad
  · rintro ⟨y,hy⟩
    by_contra none
    exact none (success y (iterate y (fun i h r => none (success i h r))) hy)

variable (w)
theorem diagonalS (ρ : Env w) (u) :
    S w ρ (diagonal u) ↔ ∃ out, Record w u (ρ 0) out (input w (ρ 0)) := by
  simp [diagonal,halts,sEx,sAnd,sEq,sResult]

theorem witnessS (ρ : Env w) (a) :
    S w ρ (.ex 60 (truth a)) ↔ ∃ y, S w (update (args w ρ) 0 y) a := by
  rw [sEx]
  apply exists_congr
  intro y
  rw [sTruth]
  have e : (fun i => update ρ 60 y (60+i)) = update (args w ρ) 0 y := by
    funext i
    by_cases h : i = 0
    · simp [h]
    · simp [args,h]
  rw [e]

theorem search : Expected.search := by
  intro a ha k hk
  obtain ⟨c,test⟩ := decoder a ha k hk
  refine ⟨program c,fun u hu => ⟨columnsExist u a hu,prove _ ?_⟩⟩
  intro W ρ
  rw [sImp,sColumns,sImp,indexS,sIff,diagonalS,witnessS]
  intro cols he
  rw [he]
  exact correct c u (tagsN W (args W ρ) k) (fun y => S W (update (args W ρ) 0 y) a)
    (fun y => test W u ρ _ y cols)
end
end PC2D1.FND05.RMOracle
