import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D03_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMSeparation

namespace PC2D1.FND05.D03_03
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function RMTrees RMSeparation
open Arithmetic (zero succ add)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (w : World) (r : Env w)
local notation "N" => World.Num w
local notation "D" => Derives RCA0

def Box (h m d : N) :=
  ∀ i, i < h → ∀ b, b < m → ∀ x : N, x ≤ 1 →
    ∃ u, u < m ∧ Same w i b d u d ∧ x = entry w u d i

theorem stage {h d : N} (g : w.Good h 0 0 d) (i : N) :
    w.Stage h 0 0 0 d i := by
  let σ := rep w ∘ (update (update (fun _ : Nat => (0 : N)) 0 h) 4 d)
  have a : w.Good (w.val (σ 0)) (w.val (σ 1)) (w.val (σ 3)) (w.val (σ 4)) := by
    simpa [σ] using g
  simpa [σ] using w.allStages σ a i

theorem boxes (h : N) : ∃ m d, 0 < m ∧ Box w h m d := by
  obtain ⟨d,p,q⟩ := w.common (0+0+1) (h+1)
  have g : w.Good h 0 0 d := ⟨p,q⟩
  obtain ⟨_,m,a⟩ := stage w g (h+1)
  obtain ⟨_,pos,dvd,_⟩ := a le_rfl
  refine ⟨m,d,pos,?_⟩
  intro i hi b _ x hx
  obtain ⟨_,u,e⟩ := stage w g i
  obtain ⟨_,_,dv,inv⟩ := e (hi.le.trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨t,ht⟩ := World.adjust (inv i hi.le le_rfl) b
    (hx.trans_lt (g.pos.trans (World.mdLarge ..)))
  obtain ⟨z,hz⟩ := w.divRem (b+u*t) m pos
  have reduce (j : N) (hj : j ≤ i) (y : N) (hy : w.Rem (b+u*t) (w.md j d) y) :
      y = entry w z d j := by
    obtain ⟨k,hk,_⟩ := hz
    have h1 := (remEntry w z d j).preserve (dvd j (D03.ltNext w |>.mpr (hj.trans hi.le))) k
    rw [mul_comm m k,add_comm z,← hk] at h1
    exact ((entryIff ..).mp hy).trans ((entryIff ..).mp h1).symm
  exact ⟨z,hz.lt,fun j hj => reduce j hj.le _ ((remEntry ..).preserve (dv j hj) t),
    reduce i le_rfl x ht⟩

def boxF := boundedAll true 4 (v 3) (boundedAll true 5 (v 6)
  (boundedAll false 7 one (.ex 8 (.conj (lt (v 8) (v 6))
    (.conj (agrees (v 4) (v 5) (v 9) (v 8) (v 9)) (read (v 8) (v 9) (v 4) (v 7)))))))

-- Keep the search for the new dividend bounded.
def checkBox := boundedAll true 4 (v 3) (boundedAll true 5 (v 6)
  (boundedAll false 7 one (boundedEx true 8 (v 6)
    (.conj (agrees (v 4) (v 5) (v 9) (v 8) (v 9)) (read (v 8) (v 9) (v 4) (v 7))))))

theorem boxD : Delta0 checkBox :=
  dl (by decide) (dl (by decide) (.all false _ _ (by decide) (.ex true _ _ (by decide)
    (dc (agreesD ..) (readD ..)))))

theorem sBox : S w r checkBox ↔ Box w (r 3) (r 6) (r 9) := by
  change S w r boxF ↔ _
  simp [boxF,sLoop _ _ 4 3 _ (by decide),sLoop _ _ 5 6 _ (by decide),
    ba _ _ 7 one _ (by decide),sEx,sAnd,sLt,sa,sRead,Box]

theorem pm {a b c d : N} (h : a ≤ b) (k : c ≤ d) : pairN w a c ≤ pairN w b d := by
  unfold pairN
  have t := add_le_add h k
  exact add_le_add_left (add_le_add (mul_le_mul t t (w.nn _) (w.nn _)) h) _

theorem boundedCode {h m d b z : N} (pos : 0 < m) (box : Box w h m d)
    (bits : ∀ i, i < h → entry w b z i ≤ 1) (c : Can w h b z) :
    C w h b z ≤ C w h m d := by
  let ρ := update (update (update (update (update (fun _ : Nat => (0 : N)) 1 b) 2 z) 3 h) 6 m) 9 d
  let P := fun i => i ≤ h → ∃ u, u < m ∧ Same w i b z u d
  have all : ∀ i, P i := by
    refine inductionS w ρ 4 (.ex 8 (.imp (le (v 4) (v 3)) (.conj (lt (v 8) (v 6))
      (agrees (v 4) (v 1) (v 2) (v 8) (v 9)))))
      (sx _ (sd (.imp (.cmp false ..) (dc (.cmp true ..) (agreesD ..))))) P ?_ ?_ ?_
    · intro i
      simp [sEx,sImp,sLe,sAnd,sLt,sa,ρ,P]
      by_cases hi : i ≤ h <;> simp [hi]
    · exact fun _ => ⟨0,pos,fun j hj => ((w.nn j).not_gt hj).elim⟩
    · intro i ih hi
      have hl := (w.discrete ..).mp hi
      obtain ⟨u,hu,s⟩ := ih hl.le
      obtain ⟨a,ha,t,e⟩ := box i hl u hu _ (bits i hl)
      refine ⟨a,ha,?_⟩
      intro j hj
      rcases below w hj with k|rfl
      · exact (s j k).trans (t j k)
      · exact e
  obtain ⟨u,hu,s⟩ := all h le_rfl
  exact (c u d s).trans (pm w le_rfl (pm w hu.le le_rfl))


structure Infinite : Prop where
  tree : Tree w 0
  level : ∀ l, ∃ b d, Node w 0 l b d
  bits : ∀ l b d, Node w 0 l b d → ∀ i, i < l → 0 = entry w b d i ∨ 1 = entry w b d i

variable {w} (T : Infinite w)
include T in
theorem prefixOf {h a c : N} (m : M w 0 (C w h a c)) :
    Can w h a c ∧ ∀ j, j ≤ h → ∃ u z, Node w 0 j u z ∧ Same w j a c u z := by
  obtain ⟨l,b,d,e,hc,p⟩ := T.tree _ m
  obtain ⟨rfl,k⟩ := pInj w e
  obtain ⟨rfl,rfl⟩ := pInj w k
  exact ⟨hc,p⟩

variable (w)
def Ext (l b d h x : N) := ∃ u z,
  M w 0 (C w h u z) ∧ Same w l b d u z ∧ x = entry w u z l

def reach (x : Tm) := boundedEx false 11 (v 10) (boundedEx false 12 (v 10)
  (.conj (.mem (recordCode (v 3) (v 11) (v 12)) 0)
    (.conj (agrees (v 0) (v 1) (v 2) (v 11) (v 12)) (read (v 11) (v 12) (v 0) x))))

theorem reachD (x) : Delta0 (reach x) :=
  .ex false _ _ (by decide) (.ex false _ _ (by decide)
    (dc (.mem ..) (dc (agreesD ..) (readD ..))))

def cert (a : Formula) := Formula.ex 6 (.ex 9 (.ex 10
  (.conj (lt zero (v 6)) (.conj checkBox
    (.conj (.equal (v 10) (recordCode (v 3) (v 6) (v 9))) a)))))

theorem certP {a} (d : Delta0 a) : Pos (cert a) :=
  .ex _ (.ex _ (.ex _ (.basic (dc (.cmp true ..) (dc boxD (dc (.equal ..) d))))))

variable {w}
include T in
theorem sReach (x : Tm) (pos : 0 < r 6) (box : Box w (r 3) (r 6) (r 9))
    (eq : r 10 = C w (r 3) (r 6) (r 9))
    (y : N) (hy : ∀ u z, E w (update (update r 11 u) 12 z) x = y) :
    S w r (reach x) ↔ Ext w (r 0) (r 1) (r 2) (r 3) y := by
  simp [reach,sBound _ _ 11 10 _ (by decide),sBound _ _ 12 10 _ (by decide),sAnd,
    sm,ec,sa,sRead,hy,Ext]
  constructor
  · rintro ⟨u,_,z,_,e,f,g⟩; exact ⟨u,z,e,f,g⟩
  · rintro ⟨u,z,e,f,g⟩
    have c := (prefixOf T e).1
    have h := boundedCode w pos box (b := u) (z := z) (by
      intro i hi
      rcases T.bits _ _ _ ⟨c,e⟩ i hi with a|a <;> rw [← a] ; simp) c
    rw [← eq] at h
    exact ⟨u,(cb w ..).2.1.trans h,z,(cb w ..).2.2.trans h,e,f,g⟩

def bit (a : Bool) : Tm := if a then one else zero
def digit (w : World) (a : Bool) : w.Num := if a then 1 else 0

theorem sCert {a} (P : Prop)
    (test : ∀ m d n, 0 < m → Box w (r 3) m d → n = C w (r 3) m d →
      (S w (update (update (update r 6 m) 9 d) 10 n) a ↔ P)) :
    S w r (cert a) ↔ P := by
  simp [cert,sEx,sAnd,sLt,sBox,sEq,ec]
  constructor
  · rintro ⟨m,p,d,q,h⟩; exact (test m d _ p q rfl).mp h
  · intro h
    obtain ⟨m,d,p,q⟩ := boxes w (r 3)
    exact ⟨m,p,d,q,(test m d _ p q rfl).mpr h⟩

include T in
theorem sBit (a : Bool) (m d n : N) (p : 0 < m) (q : Box w (r 3) m d)
    (e : n = C w (r 3) m d) :
    S w (update (update (update r 6 m) 9 d) 10 n) (reach (bit a)) ↔
      Ext w (r 0) (r 1) (r 2) (r 3) (digit w a) := by
  let ρ := update (update (update r 6 m) 9 d) 10 n
  simpa [ρ] using sReach ρ T (bit a) (by simpa [ρ] using p) (by simpa [ρ] using q)
    (by simpa [ρ] using e) (digit w a) (by cases a <;> simp [digit,bit])

def prefer (a : Bool) := Formula.ex 0 (.ex 1 (.ex 2 (.ex 3
  (.conj (.equal (v 13) (recordCode (v 0) (v 1) (v 2)))
    (.conj (lt (v 0) (v 3)) (cert (.conj (reach (bit a)) (reach (bit (!a))).neg)))))))

theorem preferP (a) : Pos (prefer a) :=
  .ex _ (.ex _ (.ex _ (.ex _ (.both (.basic (.equal ..))
    (.both (.basic (.cmp true ..)) (certP (dc (reachD _) (.neg (reachD _)))))))))

def Prefer (w : World) (a : Bool) (n : w.Num) := ∃ l b d h,
  n = C w l b d ∧ l < h ∧ Ext w l b d h (digit w a) ∧ ¬ Ext w l b d h (digit w (!a))

include T in
theorem sPrefer (a) : S w r (prefer a) ↔ Prefer w a (r 13) := by
  have aux (ρ : Env w) : S w ρ (cert (.conj (reach (bit a)) (reach (bit (!a))).neg)) ↔
      Ext w (ρ 0) (ρ 1) (ρ 2) (ρ 3) (digit w a) ∧
      ¬ Ext w (ρ 0) (ρ 1) (ρ 2) (ρ 3) (digit w (!a)) := by
    apply sCert
    intro m d n p q e
    rw [sAnd,sNeg,sBit ρ T a m d n p q e,sBit ρ T (!a) m d n p q e]
  simp [prefer,sEx,sAnd,sEq,ec,sLt,aux,Prefer]

include T in
theorem shorten {l b d h x j : N} (e : Ext w l b d h x) (lj : l < j) (jh : j ≤ h) :
    Ext w l b d j x := by
  obtain ⟨u,z,m,s,f⟩ := e
  obtain ⟨a,c,k,t⟩ := (prefixOf T m).2 j jh
  exact ⟨a,c,k.2,fun i hi => (s i hi).trans (t i (hi.trans lj)), f.trans (t l lj)⟩

include T in
theorem exclusive (n : N) : Prefer w true n → ¬ Prefer w false n := by
  rintro ⟨l,b,d,h,rfl,p,x,y⟩ ⟨j,u,z,k,e,q,a,c⟩
  obtain ⟨rfl,g⟩ := pInj w e
  obtain ⟨rfl,rfl⟩ := pInj w g
  rcases le_total h k with t|t
  · exact y (shorten T a p t)
  · exact c (shorten T x q t)


variable (w)
def ChoiceAt (s : Nat) (b d i : N) :=
  ∃ u z, Can w i u z ∧ Same w i b d u z ∧
    (M w s (C w i u z) → 1 = entry w b d i) ∧ (¬ M w s (C w i u z) → 0 = entry w b d i)

def Walk (s : Nat) (l b d : N) := ∀ i, i < l → ChoiceAt w s b d i

def walkF (s : Nat) :=
  let m := Formula.mem (recordCode (v 4) (v 5) (v 6)) s
  boundedAll true 4 (v 0) (.ex 5 (.ex 6
    (.conj (canonical (v 4) (v 5) (v 6)) (.conj (agrees (v 4) (v 1) (v 2) (v 5) (v 6))
      (.conj (.imp m (read (v 1) (v 2) (v 4) one))
        (.imp m.neg (read (v 1) (v 2) (v 4) zero)))))))

theorem walkP (s) : Pos (walkF s) := by
  have c : Delta0 (canonical (v 4) (v 5) (v 6)) := by
    unfold canonical
    exact .all false _ _ (by decide) (.all false _ _ (by decide)
      (.imp (agreesD ..) (.cmp false ..)))
  exact .loop _ _ (by decide) (.ex _ (.ex _ (.basic (dc c (dc (agreesD ..)
    (dc (.imp (.mem ..) (readD ..)) (.imp (.neg (.mem ..)) (readD ..))))))))

theorem sWalk (s) : S w r (walkF s) ↔ Walk w s (r 0) (r 1) (r 2) := by
  simp [walkF,sLoop _ _ 4 0 _ (by decide),sEx,sAnd,sc,sa,sImp,sNeg,sm,ec,sRead,Walk,ChoiceAt]

theorem walkExists (s : Nat) (l : N) : ∃ b d, Walk w s l b d := by
  refine D03.ind w (fun _ => 0) 0 (.ex 1 (.ex 2 (walkP s)))
    (fun j => ∃ b d, Walk w s j b d) (by intro; simp [sEx,sWalk])
    ⟨0,0,fun i hi => ((w.nn i).not_gt hi).elim⟩ ?_ l
  rintro i ⟨b,d,h⟩
  obtain ⟨u,z,c,t⟩ := canon w i b d
  classical
  obtain ⟨a,f,g,e⟩ := push w b d i (if M w s (C w i u z) then 1 else 0)
  refine ⟨a,f,?_⟩
  intro j hj
  rcases below w hj with k|rfl
  · obtain ⟨v',r',p,q,x,y⟩ := h j k
    exact ⟨v',r',p,fun n hn => (g n (hn.trans k)).trans (q n hn),
      fun m => (x m).trans (g j k).symm,fun m => (y m).trans (g j k).symm⟩
  · exact ⟨u,z,c,fun n hn => (g n hn).trans (t n hn),
      fun m => by simp [e,m],fun m => by simp [e,m]⟩

theorem walksAgree {s : Nat} {l b d k u z : N} (a : Walk w s l b d) (c : Walk w s k u z)
    (n : N) (h : n ≤ l) (g : n ≤ k) : Same w n b d u z := by
  let ρ := update (update (update (update (update (fun _ : Nat => (0 : N)) 1 b) 2 d) 3 u) 4 z) 5 n
  refine inductionS w ρ 0 (.imp (le (v 0) (v 5)) (agrees (v 0) (v 1) (v 2) (v 3) (v 4)))
    (sd (.imp (.cmp false ..) (agreesD ..))) (fun i => i ≤ n → Same w i b d u z)
    (by intro; simp [ρ,sImp,sLe,sa]) (fun _ j hj => ((w.nn j).not_gt hj).elim) ?_ n le_rfl
  intro i ih hi j hj
  have t := (w.discrete ..).mp hi
  have eq := ih t.le
  rcases below w hj with m|rfl
  · exact eq j m
  obtain ⟨x,y,p,q,e,f⟩ := a _ (t.trans_le h)
  obtain ⟨X',Y',P,Q,E',F'⟩ := c _ (t.trans_le g)
  have same : Same w _ x y X' Y' :=
    fun j hj => (q j hj).symm.trans ((eq j hj).trans (Q j hj))
  have ce := (p _ _ same).antisymm (P _ _ fun j hj => (same j hj).symm)
  rw [← ce] at E' F'
  by_cases m : M w s (C w j x y)
  · exact (e m).symm.trans (E' m)
  · exact (f m).symm.trans (F' m)


def Live (l b d h : N) := Ext w l b d h 0 ∨ Ext w l b d h 1
def liveF := cert (.disj (reach zero) (reach one))
theorem liveP : Pos liveF := certP (.imp (.neg (reachD _)) (reachD _))

variable {w}
include T in
theorem sLive : S w r liveF ↔ Live w (r 0) (r 1) (r 2) (r 3) := by
  apply sCert
  intro m d n p q e
  exact (sOr ..).trans (or_congr (sBit r T false m d n p q e) (sBit r T true m d n p q e))

def Selects (w : World) (s : Nat) := ∀ n,
  (Prefer w true n → M w s n) ∧ (Prefer w false n → ¬ M w s n)

theorem changeRep {i b d u z h x : N} (t : Same w i b d u z) :
    Ext w i b d h x ↔ Ext w i u z h x := by
  constructor
  · rintro ⟨a,c,m,k,e⟩
    exact ⟨a,c,m,fun j hj => (t j hj).symm.trans (k j hj),e⟩
  · rintro ⟨a,c,m,k,e⟩
    exact ⟨a,c,m,fun j hj => (t j hj).trans (k j hj),e⟩

theorem chosen {s : Nat} (sep : Selects w s) {i b d h : N}
    (a : ChoiceAt w s b d i) (ih : i < h) (live : Live w i b d h) :
    Ext w i b d h (entry w b d i) := by
  obtain ⟨u,z,_,t,p,q⟩ := a
  by_cases m : M w s (C w i u z)
  · rw [← p m]
    by_contra f
    exact (sep _).2 ⟨i,u,z,h,rfl,ih,(changeRep t).mp (live.resolve_right f),
      fun e => f ((changeRep t).mpr e)⟩ m
  · rw [← q m]
    by_contra f
    exact m ((sep _).1 ⟨i,u,z,h,rfl,ih,(changeRep t).mp (live.resolve_left f),
      fun e => f ((changeRep t).mpr e)⟩)

include T in
theorem liveOf {l b d h a c : N} (ih : l < h) (m : M w 0 (C w h a c))
    (t : Same w l b d a c) : Live w l b d h := by
  rcases T.bits h a c ⟨(prefixOf T m).1,m⟩ l ih with e|e
  · exact Or.inl ⟨a,c,m,t,e⟩
  · exact Or.inr ⟨a,c,m,t,e⟩

/- Fix a single target height. Induction only asks for an extension
at that height, never at all heights simultaneously. -/
include T in
theorem walkNode {s : Nat} (sep : Selects w s) {l b d : N} (a : Walk w s l b d) :
    ∃ u z, Node w 0 l u z ∧ Same w l b d u z := by
  let h := l+1
  let ρ := update (update (update (update (fun _ : Nat => (0 : N)) 1 b) 2 d) 3 h) 14 l
  let P := fun i => l < i ∨ Live w i b d h
  have f : ∀ i, P i := by
    refine D03.ind w ρ 0 (a := .disj (lt (v 14) (v 0)) liveF)
      (.either (.basic (.cmp true ..)) liveP) P ?_ ?_ ?_
    · intro i; simp [sOr,sLt,sLive _ T,ρ,P]
    · obtain ⟨u,z,e⟩ := T.level h
      exact Or.inr (liveOf T (add_pos_of_nonneg_of_pos (w.nn l) zero_lt_one) e.2
        (fun i hi => ((w.nn i).not_gt hi).elim))
    · intro i ih
      by_cases k : l < i+1
      · exact Or.inl k
      have il := (w.discrete ..).mp (le_of_not_gt k)
      obtain ⟨u,z,m,t,e⟩ := chosen sep (a _ il) ((D03.ltNext w).mpr il.le)
        (ih.resolve_left il.not_gt)
      refine Or.inr (liveOf T ((D03.ltNext w).mpr (le_of_not_gt k)) m ?_)
      intro j hj
      rcases below w hj with g|rfl
      · exact t j g
      · exact e
  have v' := (f l).resolve_left (lt_irrefl _)
  have done (x) (e : Ext w l b d h x) : ∃ u z, Node w 0 l u z ∧ Same w l b d u z := by
    obtain ⟨u,z,m,t,_⟩ := e
    obtain ⟨p,q,k,y⟩ := (prefixOf T m).2 l (le_add_of_nonneg_right zero_le_one)
    exact ⟨p,q,k,fun i hi => (t i hi).trans (y i hi)⟩
  exact v'.elim (done _) (done _)


def report (s : Nat) (yes : Bool) :=
  let test := read (v 1) (v 2) (v 14) (v 15)
  Formula.ex 14 (.ex 15 (.conj (.equal (v 13) (pair (v 14) (v 15)))
    (.ex 0 (.ex 1 (.ex 2 (.conj (lt (v 14) (v 0))
      (.conj (walkF s) (if yes then test else test.neg))))))))

theorem reportP (s yes) : Pos (report s yes) := by
  refine .ex _ (.ex _ (.both (.basic (.equal ..)) (.ex _ (.ex _ (.ex _
    (.both (.basic (.cmp true ..)) (.both (walkP _) (.basic ?_))))))))
  cases yes
  · exact .neg (readD ..)
  · exact readD ..

variable (w)
def Report (s : Nat) (yes : Bool) (n : N) := ∃ i y, n = pairN w i y ∧
  ∃ l b d, i < l ∧ Walk w s l b d ∧ (if yes then y = entry w b d i else y ≠ entry w b d i)

theorem sReport (s yes) : S w r (report s yes) ↔ Report w s yes (r 13) := by
  cases yes <;> simp [report,sEx,sAnd,sEq,ep,sLt,sWalk,sRead,sNeg,Report,Ne]

theorem uniqueReports (s : Nat) (n : N) : Report w s true n → ¬ Report w s false n := by
  simp only [Report,ite_true,Bool.false_eq_true,ite_false]
  rintro ⟨i,y,rfl,l,b,d,h,a,rfl⟩ ⟨j,z,e,k,u,t,g,c,f⟩
  obtain ⟨rfl,rfl⟩ := pInj w e
  exact f (walksAgree w a c (i+1) ((w.discrete ..).mpr h) ((w.discrete ..).mpr g)
    _ ((w.discrete ..).mp le_rfl))

def Reports (s g : Nat) := ∀ n,
  (Report w s true n → M w g n) ∧ (Report w s false n → ¬ M w g n)

variable {w}
include T in
theorem pathOf {s g : Nat} (sel : Selects w s) (repG : Reports w s g) :
    S w r (path 0 g) := by
  have edge {l b d i : N} (h : i < l) (a : Walk w s l b d) (y : N) :
      Edge w g i y ↔ y = entry w b d i := by
    constructor
    · intro e
      by_contra f
      exact (repG _).2 ⟨i,y,rfl,l,b,d,h,a,f⟩ e
    · intro e
      exact (repG _).1 ⟨i,y,rfl,l,b,d,h,a,e⟩
  rw [sp]
  constructor
  · intro i
    obtain ⟨b,d,a⟩ := walkExists w s (i+1)
    have h : i < i+1 := (w.discrete ..).mp le_rfl
    exact ⟨_,(edge h a _).mpr rfl,fun y => (edge h a y).mp⟩
  · intro l
    obtain ⟨b,d,a⟩ := walkExists w s l
    obtain ⟨u,z,k,t⟩ := walkNode T sel a
    exact ⟨u,z,k,fun i hi y _ e => (edge hi a y).mpr (e.trans (t i hi).symm)⟩


def failure := Formula.conj (GoodTree 0) (.allSet 1 (path 0 1).neg)

theorem failTree (f : S w r failure) : Infinite w := by
  obtain ⟨⟨t,l⟩,_,b⟩ := (sg w r 0).mp ((sAnd ..).mp f).1
  exact ⟨t,l,b⟩

theorem failPath (f : S w r failure) (g : Nat) : ¬ S w r (path 0 g) := by
  have d : D (.imp (.allSet 1 (path 0 1).neg) (path 0 g).neg) := by
    refine ⟨.instSet 1 _ g _ ?_⟩
    simp only [Formula.instSet,Formula.subst,subPath,update_self,update_of_ne (by decide : 0 ≠ 1),id_eq]
    rfl
  exact (sNeg ..).mp ((sImp ..).mp (sound w r d) ((sAnd ..).mp f).2)

theorem useSep {a p q : Formula} {u : Nat} (freshU : u ∉ a.fs)
    (ax : ∀ W ρ, S W ρ a → S W ρ (separationInstance 13 u p q).val)
    (dis : ∀ W ρ, S W ρ a → ∀ n, S W (update ρ 13 n) p → ¬ S W (update ρ 13 n) q)
    (bad : D (Formula.conj a (separates 13 u p q)).neg) : D a.neg := by
  apply cutSet freshU _ bad
  apply prove
  intro W ρ
  rw [sImp]
  intro h
  have e := (sImp ..).mp (sound W ρ (openClose (.imp (disjointTests 13 p q)
    (.exSet u (separates 13 u p q))))) (ax W ρ h)
  apply (sImp ..).mp e
  simp only [disjointTests,sAll,sImp,sNeg]
  exact dis W ρ h

theorem readSep {p q : Formula} {u : Nat} (h : S w r (separates 13 u p q)) (n : N) :
    (S w (update r 13 n) p → M w u n) ∧ (S w (update r 13 n) q → ¬ M w u n) := by
  simp only [separates,sAll,sAnd,sImp,sNeg,sm,ev,update_self] at h
  exact h n

def contextF (A B : Sentence) := Formula.conj failure (.conj A.val B.val)

theorem avoids {u : Nat} {A B : Sentence} (h : u ∉ failure.fs) :
    u ∉ (contextF A B).fs := by
  simp only [contextF,Formula.conj,Formula.fs,A.property.2,B.property.2,Finset.mem_union,
    Finset.notMem_empty,or_false]
  exact h

theorem refute {p q a b : Formula} {s g : Nat}
    (hs : s ∉ failure.fs) (hg : g ∉ failure.fs) (hk : g ∉ (separates 13 s p q).fs)
    (hp : D (.iff (prefer true) p)) (hq : D (.iff (prefer false) q))
    (ha : D (.iff (report s true) a)) (hb : D (.iff (report s false) b)) :
    D (contextF (separationInstance 13 s p q) (separationInstance 13 g a b)).neg := by
  refine useSep (p := p) (q := q) (avoids hs)
    (fun _ _ h => ((sAnd ..).mp ((sAnd ..).mp h).2).1) ?_ ?_
  · intro W ρ h n
    have t := failTree ρ ((sAnd ..).mp h).1
    rw [normS W _ hp,normS W _ hq,sPrefer _ t,sPrefer _ t,update_self]
    exact exclusive t n
  have fr : g ∉ (Formula.conj (contextF (separationInstance 13 s p q)
      (separationInstance 13 g a b)) (separates 13 s p q)).fs := by
    simp only [Formula.conj,Formula.fs,Finset.mem_union,not_or]
    exact ⟨avoids hg,hk⟩
  refine useSep (p := a) (q := b) fr
    (fun _ _ h => ((sAnd ..).mp ((sAnd ..).mp ((sAnd ..).mp h).1).2).2) ?_ ?_
  · intro W ρ _ n
    rw [normS W _ ha,normS W _ hb,sReport,sReport,update_self]
    exact uniqueReports W s n
  apply prove
  intro W ρ
  rw [sNeg,sAnd,sAnd]
  rintro ⟨⟨h,sel⟩,out⟩
  have f := ((sAnd ..).mp h).1
  have t := failTree ρ f
  apply failPath ρ f g
  apply pathOf ρ t (s := s)
  · intro n
    have e := readSep ρ sel n
    rw [normS W _ hp,normS W _ hq,sPrefer _ t,sPrefer _ t,update_self] at e
    exact e
  · intro n
    have e := readSep ρ out n
    rw [normS W _ ha,normS W _ hb,sReport,sReport,update_self] at e
    exact e

theorem conclude {A B : Sentence} (ha : A ∈ separation) (hb : B ∈ separation)
    (d : D (contextF A B).neg) : Proves (RCA0 ∪ separation) weakKonig := by
  have k : D (.imp A.val (.imp B.val (.imp (GoodTree 0) (.exSet 1 (path 0 1))))) := by
    apply prove
    intro W ρ
    have e := (sNeg ..).mp (sound W ρ d)
    rw [sImp,sImp,sImp]
    intro x y z
    apply (sNeg ..).mpr
    intro h
    exact e ((sAnd ..).mpr ⟨(sAnd ..).mpr ⟨z,h⟩,(sAnd ..).mpr ⟨x,y⟩⟩)
  have l := RMLogic.weaken (show RCA0 ⊆ RCA0 ∪ separation from fun _ h => Or.inl h) k
  exact generalizeAll ⟨.mp (.mp l.some (.premise A (Or.inr ha))) (.premise B (Or.inr hb))⟩

theorem reverse : Proves (RCA0 ∪ separation) weakKonig := by
  obtain ⟨p,sp',hp⟩ := normal _ (preferP true)
  obtain ⟨q,sq,hq⟩ := normal _ (preferP false)
  let s := fresh (failure.fs ∪ (p.fs ∪ q.fs))
  have hs : s ∉ failure.fs ∪ (p.fs ∪ q.fs) := fun e => lt_irrefl _ (freshGt _ _ e)
  simp only [Finset.mem_union,not_or] at hs
  obtain ⟨a,sa',ha⟩ := normal _ (reportP s true)
  obtain ⟨b,sb',hb⟩ := normal _ (reportP s false)
  let g := fresh (failure.fs ∪ (separates 13 s p q).fs ∪ (a.fs ∪ b.fs))
  have hg : g ∉ failure.fs ∪ (separates 13 s p q).fs ∪ (a.fs ∪ b.fs) :=
    fun e => lt_irrefl _ (freshGt _ _ e)
  simp only [Finset.mem_union,not_or] at hg
  exact conclude ⟨13,s,p,q,sp',sq,hs.2.1,hs.2.2,rfl⟩ ⟨13,g,a,b,sa',sb',hg.2.1,hg.2.2,rfl⟩
    (refute hs.1 hg.1.1 hg.1.2 hp hq ha hb)

theorem equivalence : Expected.equivalence := by
  refine ⟨forward,?_⟩
  rintro _ (rfl : _ = weakKonig)
  exact reverse

end
end PC2D1.FND05.D03_03

