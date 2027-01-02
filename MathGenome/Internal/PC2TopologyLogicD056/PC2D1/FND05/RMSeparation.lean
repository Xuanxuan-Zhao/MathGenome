/- FND05-D03-03, forward direction. Henkin worlds below are used only
   through completeness for RCA₀ derivations. Set witnesses are eliminated
   by Hilbert generalization with the freshness conditions checked. -/
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSeparation
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMGraphs

namespace PC2D1.FND05.RMSeparation
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function RMTrees
open Arithmetic (zero succ)
local notation "D" => Derives RCA0
noncomputable section
set_option maxHeartbeats 1600000
variable (w : World) (ρ : Env w)
local notation "N" => World.Num w

def M (T : Nat) (x : N) := w.holds (.mem (rep w x) T)
theorem sm (T : Nat) (t : Tm) : S w ρ (.mem t T) ↔ M w T (E w ρ t) := by
  have h := congSat w (.mem (v 0) T) (fun _ => t.subst (rep w ∘ ρ))
    (fun _ => rep w (E w ρ t)) (by intro i _; rw [vr]; rfl)
  exact h

theorem ba (i : Nat) (t : Tm) (a : Formula) (h : i ∉ t.varFinset) :
    S w ρ (boundedAll false i t a) ↔ ∀ x, x ≤ E w ρ t → S w (update ρ i x) a := by
  change S w ρ (.all i (.imp (le (v i) t) a)) ↔ _
  have e (x : N) : E w (update ρ i x) t = E w ρ t := by
    unfold E
    rw [comp_update,w.eUpd _ _ _ _ h]
  simp [sAll,sImp,sLe,e]

def Same (l b d u z : N) := ∀ i, i < l → entry w b d i = entry w u z i

theorem sa (l b d u z : Nat) :
    S w ρ (agrees (v l) (v b) (v d) (v u) (v z)) ↔
      Same w (ρ l) (ρ b) (ρ d) (ρ u) (ρ z) := by
  let s := (v l).varFinset ∪ (v b).varFinset ∪ (v d).varFinset ∪ (v u).varFinset ∪ (v z).varFinset
  let i := fresh s
  have big (x) (h : x ∈ s) : x < i := freshGt _ _ h
  have hl := big l (by simp [s,v,FirstOrder.Language.Term.varFinset])
  have hb := big b (by simp [s,v,FirstOrder.Language.Term.varFinset])
  have hd := big d (by simp [s,v,FirstOrder.Language.Term.varFinset])
  have hu := big u (by simp [s,v,FirstOrder.Language.Term.varFinset])
  have hz := big z (by simp [s,v,FirstOrder.Language.Term.varFinset])
  unfold agrees
  dsimp only
  change S w ρ (boundedAll true i (v l) (boundedAll false (i+1) (v b) (.imp (read (v b) (v d) (v i) (v (i+1))) (read (v u) (v z) (v i) (v (i+1)))))) ↔ _
  simp [sLoop _ _ i l _ hl.ne',ba _ _ (i+1) (v b) _ (by
    simp [v,FirstOrder.Language.Term.varFinset]; omega),sImp,sRead,hb.ne,hd.ne,hu.ne,hz.ne,
    show b ≠ i+1 by omega,show d ≠ i+1 by omega,show u ≠ i+1 by omega,show z ≠ i+1 by omega,Same]
  constructor
  · intro h i hi; exact h i hi _ (remEntry ..).le rfl
  · intro h i hi y _ e; exact e.trans (h i hi)

def C (l b d : N) := pairN w l (pairN w b d)
theorem cb (l b d : N) : l ≤ C w l b d ∧ b ≤ C w l b d ∧ d ≤ C w l b d :=
  ⟨(pBound w ..).1,(pBound w ..).1.trans (pBound w ..).2,(pBound w ..).2.trans (pBound w ..).2⟩
def Can (l b d : N) := ∀ u z, Same w l b d u z → C w l b d ≤ C w l u z
theorem ec (l b d : Tm) :
    E w ρ (recordCode l b d) = C w (E w ρ l) (E w ρ b) (E w ρ d) := by
  simp only [recordCode,ep,C]

theorem sc (l b d : Nat) :
    S w ρ (canonical (v l) (v b) (v d)) ↔ Can w (ρ l) (ρ b) (ρ d) := by
  let s := (v l).varFinset ∪ (v b).varFinset ∪ (v d).varFinset
  let i := fresh s
  let n := recordCode (v l) (v b) (v d)
  have big (x) (h : x ∈ s) : x < i := freshGt _ _ h
  have hl := big l (by simp [s,v,FirstOrder.Language.Term.varFinset])
  have hb := big b (by simp [s,v,FirstOrder.Language.Term.varFinset])
  have hd := big d (by simp [s,v,FirstOrder.Language.Term.varFinset])
  have hn (j) (e : i ≤ j) : j ∉ n.varFinset := by
    simp [n,recordCode,pair,Arithmetic.add,Arithmetic.mul,succ,FirstOrder.Language.Term.varFinset,v,
      Finset.mem_biUnion]
    grind
  change S w ρ (boundedAll false i n (boundedAll false (i+1) n
    (.imp (agrees (v l) (v b) (v d) (v i) (v (i+1))) (le n (recordCode (v l) (v i) (v (i+1))))))) ↔ _
  simp only [ba _ _ i n _ (hn i le_rfl),ba _ _ (i+1) n _ (hn _ (by omega)),sImp,sa,sLe]
  simp [n,ec,hl.ne,hb.ne,hd.ne,show l ≠ i+1 by omega,show b ≠ i+1 by omega,show d ≠ i+1 by omega]
  constructor
  · intro h u z e
    by_contra! bad
    exact bad.not_ge (h u ((cb w _ u z).2.1.trans bad.le) z ((cb w _ u z).2.2.trans bad.le) e)
  · exact fun h u _ z _ => h u z

def candidate := boundedEx false 4 (v 3) (boundedEx false 5 (v 3)
  (.conj (.equal (v 3) (recordCode (v 0) (v 4) (v 5)))
    (agrees (v 0) (v 1) (v 2) (v 4) (v 5))))
def Represents (l b d n : N) := ∃ u z, n = C w l u z ∧ Same w l b d u z
theorem cand : S w ρ candidate ↔ Represents w (ρ 0) (ρ 1) (ρ 2) (ρ 3) := by
  simp [candidate,sBound _ _ 4 3 _ (by decide),sBound _ _ 5 3 _ (by decide),sAnd,sEq,ec,sa]
  constructor
  · rintro ⟨u,_,z,_,e,g⟩; exact ⟨u,z,e,g⟩
  · rintro ⟨u,z,e,g⟩
    exact ⟨u,e.symm ▸ (cb w _ u z).2.1,z,e.symm ▸ (cb w _ u z).2.2,e,g⟩

/-- Bounded induction on absence of a smaller representative gives a canonical record. -/
theorem canon (l b d : N) : ∃ u z, Can w l u z ∧ Same w l b d u z := by
  let r : Env w := update (update (update (fun _ => 0) 0 l) 1 b) 2 d
  have test : Delta0 candidate := .ex false 4 (v 3) (by decide)
    (.ex false 5 (v 3) (by decide) (dc (.equal ..) (agreesD ..)))
  let P := fun n => ∀ j, j < n → ¬ Represents w l b d j
  suffices ∃ j, Represents w l b d j ∧ P j by
    obtain ⟨_,⟨u,z,rfl,h⟩,g⟩ := this
    exact ⟨u,z,fun a c e => le_of_not_gt fun bad =>
      g _ bad ⟨a,c,rfl,fun i hi => (h i hi).trans (e i hi)⟩,h⟩
  by_contra bad
  have ind : ∀ n, P n := inductionS w r 6 (boundedAll true 3 (v 6) candidate.neg)
    (sd (dl (by decide) (.neg test))) P
    (by intro n; simp only [sLoop _ _ 3 6 _ (by decide),sNeg,cand]; simp [P,r])
    (fun j hj => ((w.nn j).not_gt hj).elim)
    (by
      intro n h j hj e
      rcases below w hj with g|rfl
      · exact h j g e
      · exact bad ⟨_,e,h⟩)
  exact ind (C w l b d + 1) _ ((w.discrete ..).mp le_rfl) ⟨b,d,rfl,fun _ _ => rfl⟩

def Node (t : Nat) (l b d : N) := Can w l b d ∧ M w t (C w l b d)
theorem sn (t l b d : Nat) :
    S w ρ (node t (v l) (v b) (v d)) ↔ Node w t (ρ l) (ρ b) (ρ d) := by
  simp only [node,sAnd,sc,sm,ec,ev,Node]

def Tree (t : Nat) := ∀ n, M w t n → ∃ l b d, n = C w l b d ∧ Can w l b d ∧
  ∀ k, k ≤ l → ∃ u z, Node w t k u z ∧ Same w k b d u z
def GoodTree (t : Nat) := Formula.conj (infiniteTree t) (binaryTree t)
theorem st (t : Nat) : S w ρ (tree t) ↔ Tree w t := by
  simp [tree,sAll,sImp,sm,sEx,sAnd,sEq,ec,sc,ba _ _ 4 (v 1) _ (by decide),sn,sa,Tree]
theorem sg (t : Nat) : S w ρ (GoodTree t) ↔
    (Tree w t ∧ ∀ l, ∃ b d, Node w t l b d) ∧ Tree w t ∧
    ∀ l b d, Node w t l b d → ∀ i, i < l → 0 = entry w b d i ∨ 1 = entry w b d i := by
  simp only [GoodTree,infiniteTree,binaryTree,allNodes,sAnd,st,sAll,sEx,sImp,sn,
    sLoop _ _ 3 0 _ (by decide),sOr,sRead,ez,eo,ev]
  simp

def Edge (g : Nat) (i y : N) := M w g (pairN w i y)
theorem sp (t g : Nat) : S w ρ (path t g) ↔
    (∀ i, ∃ y, Edge w g i y ∧ ∀ z, Edge w g i z → z = y) ∧
    ∀ l, ∃ b d, Node w t l b d ∧ ∀ i, i < l → ∀ y, y ≤ b →
      y = entry w b d i → Edge w g i y := by
  have vv (r : Env w) (i : Nat) : E w r (.var i) = r i := ev ..
  simp only [path,totalGraph,functionOn,graphAt,pairMem,sAnd,sAll,sEx,sImp,sEq,sm,ep,sn,
    sLoop _ _ 3 0 _ (by decide),ba _ _ 4 (v 1) _ (by decide),sRead,ev,vv,ez,Edge]
  simp

def Rule (P Q : N → N → Prop) (k i y : N) :=
  (0 = y ∨ 1 = y) ∧ (P i k → 1 = y) ∧ (Q i k → 0 = y)
def Fits (P Q : N → N → Prop) (l b d : N) :=
  ∀ i, i < l → Rule w P Q l i (entry w b d i)
def Allowed (P Q : N → N → Prop) (n : N) :=
  ∃ l b d, n = C w l b d ∧ Can w l b d ∧ Fits w P Q l b d

theorem readNode {t : Nat} {P Q : N → N → Prop} (h : ∀ n, M w t n ↔ Allowed w P Q n)
    {l b d} (a : Node w t l b d) : Fits w P Q l b d := by
  obtain ⟨k,u,z,e,_,r⟩ := (h _).mp a.2
  obtain ⟨rfl,e'⟩ := pInj w e
  obtain ⟨rfl,rfl⟩ := pInj w e'
  exact r
/- The stage k bounds the two monotone tests. A separate slot m counts
   the entries already constructed while k stays fixed. -/

structure Slots (x k : Nat) (p q : Formula) where
  b : Nat
  d : Nat
  m : Nat
  n : Nat
  xk : x ≠ k
  xb : x ≠ b
  xd : x ≠ d
  xm : x ≠ m
  kb : k ≠ b
  kd : k ≠ d
  km : k ≠ m
  bd : b ≠ d
  bm : b ≠ m
  dm : d ≠ m
  nk : n ≠ k
  nb : n ≠ b
  nd : n ≠ d
  free : ∀ a ∈ [p,q], b ∉ a.fv ∧ d ∉ a.fv ∧ m ∉ a.fv ∧ n ∉ a.fv

variable {x k : Nat} {p q : Formula} (s : Slots x k p q)
include s in
theorem canD : Delta0 (canonical (v k) (v s.b) (v s.d)) := by
  let i := fresh ((v k).varFinset ∪ (v s.b).varFinset ∪ (v s.d).varFinset)
  let n := recordCode (v k) (v s.b) (v s.d)
  have hn (j) (e : i ≤ j) : j ∉ n.varFinset := by
    have big (x) (h : x ∈ (v k).varFinset ∪ (v s.b).varFinset ∪ (v s.d).varFinset) :
        x < i := freshGt _ _ h
    have hl := big k (by simp [v,FirstOrder.Language.Term.varFinset])
    have hb := big s.b (by simp [v,FirstOrder.Language.Term.varFinset])
    have hd := big s.d (by simp [v,FirstOrder.Language.Term.varFinset])
    simp [n,recordCode,pair,Arithmetic.add,Arithmetic.mul,succ,FirstOrder.Language.Term.varFinset,v,
      Finset.mem_biUnion]
    grind
  exact .all false i n (hn _ le_rfl) (.all false (i+1) n (hn _ (by omega))
    (.imp (agreesD ..) (.cmp false ..)))

def checkBits (m : Nat) :=
  let r := read (v s.b) (v s.d) (v x)
  boundedAll true x (v m) (.conj (.disj (r zero) (r one))
    (.conj (.imp p (r one)) (.imp q (r zero))))

def testTree :=
  boundedEx false k (v s.n) (boundedEx false s.b (v s.n) (boundedEx false s.d (v s.n)
    (.conj (.equal (v s.n) (recordCode (v k) (v s.b) (v s.d)))
      (.conj (canonical (v k) (v s.b) (v s.d)) (checkBits s k)))))

theorem bitsD (hp : Delta0 p) (hq : Delta0 q) (m) (h : x ≠ m) : Delta0 (checkBits s m) :=
  dl h (dc (.imp (.neg (readD ..)) (readD ..))
    (dc (.imp hp (readD ..)) (.imp hq (readD ..))))

theorem testD (hp : Delta0 p) (hq : Delta0 q) : Delta0 (testTree s) :=
  .ex false k (v s.n) (by simp [v,FirstOrder.Language.Term.varFinset,s.nk.symm])
    (.ex false s.b (v s.n) (by simp [v,FirstOrder.Language.Term.varFinset,s.nb.symm])
      (.ex false s.d (v s.n) (by simp [v,FirstOrder.Language.Term.varFinset,s.nd.symm])
        (dc (.equal ..) (dc (canD s) (bitsD s hp hq k s.xk)))))

def A (x k : Nat) (p : Formula) (i l : N) := S w (update (update ρ x i) k l) p

theorem sb (m) (h : x ≠ m) : S w ρ (checkBits s m) ↔
    ∀ i, i < ρ m → Rule w (A w ρ x k p) (A w ρ x k q) (ρ k) i (entry w (ρ s.b) (ρ s.d) i) := by
  simp only [checkBits,sLoop _ _ _ _ _ h,sAnd,sOr,sImp,sRead,ez,eo,ev,Rule,A]
  simp [s.xb.symm,s.xd.symm,update_comm s.xk,update_eq_self]

theorem atCode (n : N) : S w (update ρ s.n n) (testTree s) ↔
    Allowed w (A w ρ x k p) (A w ρ x k q) n := by
  obtain ⟨bp,dp,_,np⟩ := s.free p (by simp)
  obtain ⟨bq,dq,_,nq⟩ := s.free q (by simp)
  simp only [testTree,sBound _ _ _ _ _ s.nk.symm,sBound _ _ _ _ _ s.nb.symm,
    sBound _ _ _ _ _ s.nd.symm,sAnd,sEq,ec,ev,sc,sb _ _ s k s.xk]
  have aux (a) (ha : a ∈ [p,q]) (l b d : N) :
      A w (update (update (update (update ρ s.n n) k l) s.b b) s.d d) x k a = A w ρ x k a := by
    obtain ⟨hb,hd,_,hn⟩ := s.free a ha
    funext i j
    apply propext
    apply congSat
    intro z hz
    simp [update_apply,show z ≠ s.b from fun e => hb (e ▸ hz),
      show z ≠ s.d from fun e => hd (e ▸ hz),show z ≠ s.n from fun e => hn (e ▸ hz)]
    split_ifs <;> simp_all
  simp only [aux p (by simp),aux q (by simp),update_self,update_of_ne s.nk,update_of_ne s.nb,
    update_of_ne s.nd,update_of_ne s.kb,update_of_ne s.kd,update_of_ne s.bd]
  constructor
  · rintro ⟨l,_,b,_,d,_,e,c,r⟩; exact ⟨l,b,d,e,c,r⟩
  · rintro ⟨l,b,d,rfl,c,r⟩
    obtain ⟨h,f,g⟩ := cb w l b d
    exact ⟨l,h,b,f,d,g,rfl,c,r⟩

include s in
theorem fillBits (hp : Delta0 p) (hq : Delta0 q)
    (dis : ∀ i l, A w ρ x k p i l → ¬ A w ρ x k q i l) (l : N) :
    ∃ b d, Fits w (A w ρ x k p) (A w ρ x k q) l b d := by
  let P := A w ρ x k p
  let Q := A w ρ x k q
  let R := fun m => ∃ b d, ∀ i, i < m → Rule w P Q l i (entry w b d i)
  let f := Formula.ex s.b (.ex s.d (checkBits s s.m))
  have aux (a) (ha : a ∈ [p,q]) (m b d : N) :
      A w (update (update (update (update ρ k l) s.m m) s.b b) s.d d) x k a = A w ρ x k a := by
    obtain ⟨hb,hd,hm,_⟩ := s.free a ha
    funext i j
    apply propext
    apply congSat
    intro z hz
    simp [update_apply,show z ≠ s.b from fun e => hb (e ▸ hz),
      show z ≠ s.d from fun e => hd (e ▸ hz),show z ≠ s.m from fun e => hm (e ▸ hz)]
    split_ifs <;> simp_all
  refine inductionS w (update ρ k l) s.m f (sx _ (sx _ (sd (bitsD s hp hq _ s.xm))))
    R ?_ ⟨0,0,fun i h => ((w.nn i).not_gt h).elim⟩ ?_ l
  · intro m
    simp only [f,sEx,sb _ _ s _ s.xm,aux p (by simp),aux q (by simp),update_self,
      update_of_ne s.bm.symm,update_of_ne s.dm.symm,update_of_ne s.km,
      update_of_ne s.kb,update_of_ne s.kd,update_of_ne s.bd]
    rfl
  · rintro m ⟨b,d,h⟩
    have choice : ∃ y, Rule w P Q l m y := by
      by_cases e : P m l
      · exact ⟨1,.inr rfl,fun _ => rfl,fun g => (dis m l e g).elim⟩
      · exact ⟨0,.inl rfl,fun g => (e g).elim,fun _ => rfl⟩
    obtain ⟨y,hy⟩ := choice
    obtain ⟨B,Z,u,v'⟩ := push w b d m y
    refine ⟨B,Z,fun i hi => ?_⟩
    rcases below w hi with g|rfl
    · rw [u i g]; exact h i g
    · rwa [v']

theorem grow {P Q : N → N → Prop} {t}
    (hp : ∀ i, Monotone (P i)) (hq : ∀ i, Monotone (Q i))
    (mem : ∀ n, M w t n ↔ Allowed w P Q n)
    (inf : ∀ l, ∃ b d, Fits w P Q l b d) : S w ρ (GoodTree t) := by
  have liftNode (l b d) (e : Fits w P Q l b d) :
      ∃ u z, Node w t l u z ∧ Same w l b d u z := by
    obtain ⟨u,z,c,h⟩ := canon w l b d
    exact ⟨u,z,⟨c,(mem _).mpr ⟨l,u,z,rfl,c,fun i hi => by rw [← h i hi]; exact e i hi⟩⟩,h⟩
  have tr : Tree w t := by
    intro n hn
    obtain ⟨l,b,d,e,c,r⟩ := (mem n).mp hn
    refine ⟨l,b,d,e,c,fun m hm => liftNode m b d ?_⟩
    intro i hi
    obtain ⟨a,f,g⟩ := r i (hi.trans_le hm)
    exact ⟨a,fun y => f (hp i hm y),fun y => g (hq i hm y)⟩
  refine (sg ..).mpr ⟨⟨tr,?_⟩,tr,fun _ _ _ h i hi => (readNode w mem h i hi).1⟩
  intro l
  obtain ⟨b,d,r⟩ := inf l
  obtain ⟨u,z,h,_⟩ := liftNode l b d r
  exact ⟨u,z,h⟩

theorem followPath {P Q : N → N → Prop} {t g}
    (hp : ∀ i, Monotone (P i)) (hq : ∀ i, Monotone (Q i))
    (mem : ∀ n, M w t n ↔ Allowed w P Q n)
    (pathH : S w ρ (path t g)) (i : N) :
    ((∃ l, P i l) → Edge w g i 1) ∧ ((∃ l, Q i l) → ¬ Edge w g i 1) := by
  obtain ⟨total,branches⟩ := (sp ..).mp pathH
  have decideAt (l : N) : ∃ y, Edge w g i y ∧ Rule w P Q l i y := by
    let m := max (i+1) l
    have hi : i < m := (w.discrete ..).mp (le_max_left ..)
    obtain ⟨b,d,h,e⟩ := branches m
    obtain ⟨a,f,r⟩ := readNode w mem h i hi
    exact ⟨_,e i hi _ (remEntry ..).le rfl,a,fun y => f (hp i (le_max_right ..) y),
      fun y => r (hq i (le_max_right ..) y)⟩
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨y,e,_,f,_⟩ := decideAt l
    rwa [f h]
  · rintro ⟨l,h⟩ e
    obtain ⟨y,r,_,_,f⟩ := decideAt l
    obtain ⟨z,_,u⟩ := total i
    exact zero_ne_one ((f h).trans ((u y r).trans (u 1 e).symm))

open RMLogic.Derivation
open private unchanged updateId from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
local notation "V" => FirstOrder.Language.Term.var
theorem subAll (i : Nat) (a : Formula) (τ : Nat → Nat) :
    (Formula.all i a).subst V τ = .all i (a.subst V τ) := by
  simp [Formula.subst,Formula.binder]
theorem subAr (a : Arithmetic.Fm []) (τ : Nat → Nat) :
    (ofArithmetic a).subst V τ = ofArithmetic a := by
  induction a with
  | atom r => exact Fin.elim0 r.val
  | all => simp_all only [ofArithmetic,subAll]
  | _ => simp_all [ofArithmetic,Formula.subst,tid]
theorem fsAr (a : Arithmetic.Fm []) : (ofArithmetic a).fs = ∅ := by
  induction a with
  | atom r => exact Fin.elim0 r.val
  | _ => simp_all [ofArithmetic,Formula.fs]

private theorem subNeg (a : Formula) (τ : Nat → Nat) :
    a.neg.subst V τ = (a.subst V τ).neg := rfl
private theorem subImp (a b : Formula) (τ : Nat → Nat) :
    (a.imp b).subst V τ = (a.subst V τ).imp (b.subst V τ) := rfl
private theorem subMem (t : Tm) (g : Nat) (τ : Nat → Nat) :
    (Formula.mem t g).subst V τ = .mem t (τ g) := by simp [Formula.subst,tid]
private theorem subEq (t u : Tm) (τ : Nat → Nat) :
    (Formula.equal t u).subst V τ = .equal t u := by simp [Formula.subst,tid]

theorem subPath (t g : Nat) (τ : Nat → Nat) :
    (path t g).subst V τ = path (τ t) (τ g) := by
  simp only [path,totalGraph,functionOn,node,canonical,agrees,RMRecords.read,residue,division,graphAt,
    pairMem,Formula.conj,Formula.ex,boundedAll,boundedEx,le,lt,comparison,subAr,
    subNeg,subImp,subMem,subEq,subAll]

theorem subGood (t : Nat) (τ : Nat → Nat) : (GoodTree t).subst V τ = GoodTree (τ t) := by
  simp only [GoodTree,infiniteTree,binaryTree,tree,allNodes,node,canonical,agrees,RMRecords.read,residue,
    division,Formula.conj,Formula.disj,Formula.ex,boundedAll,boundedEx,le,lt,comparison,subAr,
    subNeg,subImp,subMem,subEq,subAll]

theorem fsPath (t g : Nat) : (path t g).fs = {t,g} := by
  have hc : (canonical (v 0) (v 1) (v 2)).fs = ∅ := by decide
  have hr : (RMRecords.read (v 1) (v 2) (v 3) (v 4)).fs = ∅ := by decide
  simp only [path,totalGraph,functionOn,node,hc,hr,graphAt,pairMem,Formula.conj,Formula.ex,
    boundedAll,comparison,fsAr,Formula.fs]
  ext; simp

theorem openClose (a : Formula) : D (.imp (close a).val a) := by
  have go {c : Formula} (l : List Nat) (d : D (.imp c (l.foldr Formula.all a))) :
      D (.imp c a) := by
    induction l with
    | nil => exact d
    | cons i l ih =>
      apply ih
      exact composeD ⟨.inst i _ (v i) _ (by simp [Formula.Alpha,Formula.inst,FOL.single,v,unchanged])⟩ d
  have gs (b : Formula) {c : Formula} (l : List Nat) (d : D (.imp c (l.foldr Formula.allSet b))) :
      D (.imp c b) := by
    induction l with
    | nil => exact d
    | cons i l ih =>
      apply ih
      exact composeD ⟨.instSet i _ i _ (by simp [Formula.Alpha,Formula.instSet,unchanged,updateId])⟩ d
  exact go (a.fv.sort (· ≤ ·)) (gs _ (a.fs.sort (· ≤ ·)) (assumeD _))

/-- Eliminate an existential set under the current hypothesis. -/
theorem cutSet {a b : Formula} {u : Nat} (freshU : u ∉ a.fs)
    (ex : D (.imp a (.exSet u b))) (bad : D (Formula.conj a b).neg) : D a.neg := by
  have d : D (.imp a b.neg) := by
    apply prove
    intro W r
    have h := sound W r bad
    simp only [sNeg,sAnd] at h
    simp only [sImp,sNeg]
    exact fun ha hb => h ⟨ha,hb⟩
  have e : D (.imp a (.allSet u b.neg)) := ⟨.mp (.distSet u _ _ freshU) (.genSet u d.some)⟩
  apply prove
  intro W r
  rw [sNeg]
  exact fun ha => (sNeg ..).mp ((sImp ..).mp (sound W r ex) ha) ((sImp ..).mp (sound W r e) ha)

theorem takeSet {a : Formula} (i : Nat) (b : Formula) (db : Delta0 b)
    (bad : ∀ u, u ≠ 1 → u ∉ a.fs → u ∉ b.fs →
      D (Formula.conj a (.all i (.iff (.mem (v i) u) b))).neg) : D a.neg := by
  let u := fresh (insert 1 (a.fs ∪ b.fs))
  have hu : u ∉ insert 1 (a.fs ∪ b.fs) := fun e => lt_irrefl _ (freshGt _ _ e)
  simp only [Finset.mem_insert,not_or] at hu
  have h := hu.2
  simp only [Finset.mem_union,not_or] at h
  have mem : deltaInstance i u b b.neg ∈ RCA0 :=
    Or.inr ⟨i,u,b,b.neg,sd db,sd (.neg db),h.2,h.2,rfl⟩
  have taut : D (.all i (.iff b b.neg.neg)) := by
    apply prove
    intro W r
    simp [sAll,sIff,sNeg]
  exact cutSet h.1 (liftD _ (mp (RMLogic.specializeClosure ⟨.premise _ mem⟩) taut))
    (bad u hu.1 h.1 h.2)

theorem wk (t : Nat) (ht : t ≠ 1) :
    D (.imp weakKonig.val (.imp (GoodTree t) (.exSet 1 (path t 1)))) := by
  let τ := update id 0 t
  have h := RMLogic.parameters V τ
    (openClose (.imp (GoodTree 0) (.exSet 1 (path 0 1))))
  have hw : (weakKonig.val.subst V τ).Alpha weakKonig.val := by
    have e := substCongr weakKonig.val _ V V τ id rfl (by intros; rfl)
      (by intro i hi; rw [weakKonig.property.2] at hi; simp at hi)
    rwa [unchanged] at e
  have b : Formula.binder 1 (((path 0 1).fs.erase 1).image τ) = 1 := by
    have e : 1 ∉ (((path 0 1).fs.erase 1).image τ) := by
      simp only [fsPath,Finset.mem_image,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      rintro ⟨i,⟨h,rfl|rfl⟩,e⟩
      · simp [τ,ht] at e
      · contradiction
    exact ite_eq_right e
  change D (.imp (weakKonig.val.subst V τ)
    (.imp ((GoodTree 0).subst V τ) ((Formula.exSet 1 (path 0 1)).subst V τ))) at h
  have r : (Formula.exSet 1 (path 0 1)).subst V τ = Formula.exSet 1 (path t 1) := by
    change Formula.neg (.allSet (Formula.binder 1 (((path 0 1).fs.erase 1).image τ))
      (((path 0 1).subst V (update τ 1 (Formula.binder 1 (((path 0 1).fs.erase 1).image τ)))).neg)) = _
    rw [b,subPath]
    simp [τ,Formula.exSet]
  rw [r,subGood,show τ 0 = t by simp [τ]] at h
  exact composeD h (alphaImp (Eq.symm hw))


theorem takePath {a : Formula} (t : Nat) (ht : t ≠ 1)
    (h : D (.imp a (.conj weakKonig.val (GoodTree t))))
    (bad : ∀ g, D (Formula.conj a (path t g)).neg) : D a.neg := by
  let g := fresh (insert t a.fs)
  have hg : g ∉ insert t a.fs := fun e => lt_irrefl _ (freshGt _ _ e)
  simp only [Finset.mem_insert,not_or] at hg
  apply cutSet hg.2 _ (bad g)
  have inst : D (.imp (.allSet g (path t g).neg) (path t 1).neg) := by
    refine ⟨.instSet g _ 1 _ ?_⟩
    simp only [Formula.instSet,Formula.subst,subPath,update_self,update_of_ne (Ne.symm hg.1),id_eq]
    rfl
  have fr : 1 ∉ (Formula.allSet g (path t g).neg).fs := by
    simp [Formula.fs,fsPath,Ne.symm ht]
  have d : D (.imp (.allSet g (path t g).neg) (.allSet 1 (path t 1).neg)) :=
    ⟨.mp (.distSet 1 _ _ fr) (.genSet 1 inst.some)⟩
  apply prove
  intro W r
  rw [sImp]
  intro ha
  obtain ⟨e,f⟩ := (sAnd ..).mp ((sImp ..).mp (sound W r h) ha)
  have z := (sImp ..).mp ((sImp ..).mp (sound W r (wk t ht)) e) f
  exact (sNeg ..).mpr fun l => (sNeg ..).mp z ((sImp ..).mp (sound W r d) l)

theorem output {u : Nat} (hu : u ∉ p.fs) (hv : u ∉ q.fs) (g : Nat)
    (h : S w ρ (.allSet u (separates x u p q).neg)) :
    ¬ S w ρ (separates x g p q) := by
  let τ := update id u g
  have fixed (a : Formula) (ha : u ∉ a.fs) (r : Env w) :
      S w r (a.subst V τ) ↔ S w r a := by
    have e := substCongr a a V V τ id rfl (by intros; rfl)
      (fun j hj => update_of_ne (fun (z : j = u) => ha (z ▸ hj)) _ _)
    rw [unchanged] at e
    exact w.alpha (substCongr _ _ _ _ _ _ e (by intros; rfl) (by intros; rfl))
  have d : D (.imp (.allSet u (separates x u p q).neg)
      ((separates x u p q).subst V τ).neg) := ⟨.instSet u _ g _ rfl⟩
  have e := (sNeg ..).mp ((sImp ..).mp (sound w ρ d) h)
  simp only [separates,subAll,Formula.conj,Formula.subst,sAll,sNeg,sImp,
    fixed p hu,fixed q hv,show τ u = g from update_self ..,tid] at e ⊢
  exact e

theorem slots (x k : Nat) (p q : Formula) (h : x ≠ k) : Nonempty (Slots x k p q) := by
  let l := insert x (insert k (p.fv ∪ q.fv))
  let b := fresh l
  have hx : x < b := freshGt _ _ (by simp [l])
  have hk : k < b := freshGt _ _ (by simp [l])
  refine ⟨⟨b,b+1,b+2,b+3,h,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega,?_⟩⟩
  intro a ha
  have big (i) (hi : i ∈ a.fv) : i < b := by
    apply freshGt
    simp at ha
    rcases ha with rfl|rfl <;> simp [l,hi]
  exact ⟨fun e => lt_irrefl _ (big _ e),fun e => by have := big _ e; omega,
    fun e => by have := big _ e; omega,fun e => by have := big _ e; omega⟩

/-- Refute failure of separation by constructing the tree, taking a path,
    and forming the set of indices at which its graph has value one. -/
theorem decision {a b : Formula} {u : Nat}
    (hu : u ∉ a.fs) (hv : u ∉ b.fs) (hp : Approx a p k) (hq : Approx b q k)
    (s : Slots x k p q) :
    D (Formula.conj weakKonig.val (.conj (disjointTests x a b)
      (.allSet u (separates x u a b).neg))).neg := by
  apply takeSet s.n _ (testD s hp.1 hq.1)
  intro t ht _ _
  apply takePath t ht
  · apply prove
    intro W r
    rw [sImp,sAnd,sAnd,sAnd,sAnd]
    rintro ⟨⟨hw,dis,_⟩,treeEq⟩
    simp only [disjointTests,sAll,sImp,sNeg] at dis
    simp only [sAll,sIff,sm,ev,update_self,atCode] at treeEq
    refine ⟨hw,grow W r (fun i => (hp.2 W (update r x i)).2)
      (fun i => (hq.2 W (update r x i)).2) treeEq (fillBits W r s hp.1 hq.1 ?_)⟩
    exact fun i l f g => dis i ((hp.2 W _).1.mpr ⟨l,f⟩) ((hq.2 W _).1.mpr ⟨l,g⟩)
  intro g
  apply takeSet x (graphAt g (v x) one) (.mem ..)
  intro z _ _ _
  apply prove
  intro W r
  rw [sNeg,sAnd,sAnd,sAnd,sAnd,sAnd]
  rintro ⟨⟨⟨⟨_,_,no⟩,treeEq⟩,branch⟩,out⟩
  simp only [sAll,sIff,sm,ev,update_self,atCode] at treeEq
  simp only [graphAt,pairMem,sAll,sIff,sm,ev,ep,eo,update_self] at out
  apply output W r hu hv z no
  simp only [separates,sAll,sAnd,sImp,sNeg,sm,ev,update_self]
  intro i
  have h := followPath W r (fun j => (hp.2 W (update r x j)).2)
    (fun j => (hq.2 W (update r x j)).2) treeEq branch i
  exact ⟨fun e => (out i).mpr (h.1 ((hp.2 W _).1.mp e)),
    fun e f => h.2 ((hq.2 W _).1.mp e) ((out i).mp f)⟩

theorem generalizeAll {T : Theory} {a : Formula} (h : Derives T a) :
    Proves T (close a) := by
  have n (l : List Nat) : Derives T (l.foldr Formula.all a) := by
    induction l with
    | nil => exact h
    | cons i _ ih => exact ⟨.gen i ih.some⟩
  have g (l : List Nat) : Derives T (l.foldr Formula.allSet
      ((a.fv.sort (· ≤ ·)).foldr Formula.all a)) := by
    induction l with
    | nil => exact n _
    | cons i _ ih => exact ⟨.genSet i ih.some⟩
  exact g (a.fs.sort (· ≤ ·))

theorem forward : Expected.forward := by
  rintro _ ⟨x,u,a,b,ha,hb,hu,hv,rfl⟩
  obtain ⟨l,f⟩ := approx (sigma _ ha)
  obtain ⟨m,g⟩ := approx (sigma _ hb)
  let k := fresh (insert x (l ∪ m))
  have hk : k ∉ insert x (l ∪ m) := fun e => lt_irrefl _ (freshGt _ _ e)
  simp only [Finset.mem_insert,Finset.mem_union,not_or] at hk
  obtain ⟨p,hp⟩ := f k hk.2.1
  obtain ⟨q,hq⟩ := g k hk.2.2
  obtain ⟨s⟩ := slots x k p q (Ne.symm hk.1)
  have d := decision hu hv hp hq s
  have e : D (.imp weakKonig.val (.imp (disjointTests x a b) (.exSet u (separates x u a b)))) := by
    apply prove
    intro W r
    have h := sound W r d
    simp only [sNeg,sAnd] at h
    simp only [sImp,Formula.exSet,sNeg]
    exact fun i j l => h ⟨i,j,l⟩
  have wkProof : Derives WKL0 weakKonig.val := ⟨.premise _ (Or.inr rfl)⟩
  have E' := RMLogic.weaken (show RCA0 ⊆ WKL0 from fun _ h => Or.inl h) e
  exact generalizeAll ⟨.mp E'.some wkProof.some⟩

end
end PC2D1.FND05.RMSeparation
