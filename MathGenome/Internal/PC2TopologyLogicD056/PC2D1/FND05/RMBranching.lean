import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMBranching
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMTrees
namespace PC2D1.FND05.RMBranching
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs Function RMProjection RMTrees
open Arithmetic (zero succ)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
variable (w : World)
local notation "N" => w.Num

def Eqn (l b d c e : N) := ∀ i, i < l → entry w b d i = entry w c e i
def codeN (l b d : N) := pairN w l (pairN w b d)
def Can (l b d : N) := ∀ c e, Eqn w l b d c e → codeN w l b d ≤ codeN w l c e
def Node (t : Nat) (l b d : N) := Can w l b d ∧ belongs w t (codeN w l b d)
def Child (t : Nat) (l b d x : N) :=
  ∃ c e, Node w t (l+1) c e ∧ Eqn w l b d c e ∧ x = entry w c e l

theorem eu (r : Env w) (t : Tm) (i : Nat) (h : i ∉ t.varFinset) (x : N) :
    E w (update r i x) t = E w r t := by
  unfold E
  rw [show rep w ∘ update r i x = update (rep w ∘ r) i (rep w x) by
    funext j; by_cases e : j = i <;> simp [e]]
  exact w.eUpd _ _ _ _ h

theorem ba (r : Env w) (i : Nat) (t a) :
    S w r (boundedAll false i t a) ↔ ∀ x, x ≤ E w (update r i x) t → S w (update r i x) a := by
  change S w r (.all i (.imp (le (v i) t) a)) ↔ _
  simp only [sAll,sImp,sLe,ev,update_self]

theorem bl (r : Env w) (i : Nat) (t a) :
    S w r (boundedAll true i t a) ↔ ∀ x, x < E w (update r i x) t → S w (update r i x) a := by
  change S w r (.all i (.imp (lt (v i) t) a)) ↔ _
  simp only [sAll,sImp,sLt,ev,update_self]

theorem bounds (l b d : N) : l ≤ codeN w l b d ∧ b ≤ codeN w l b d ∧ d ≤ codeN w l b d :=
  ⟨(pBound w l _).1,(pBound w b d).1.trans (pBound w l _).2,
    (pBound w b d).2.trans (pBound w l _).2⟩

theorem sagrees (r : Env w) (l b d c e : Tm) :
    S w r (agrees l b d c e) ↔ Eqn w (E w r l) (E w r b) (E w r d) (E w r c) (E w r e) := by
  let s := l.varFinset ∪ b.varFinset ∪ d.varFinset ∪ c.varFinset ∪ e.varFinset
  let i := fresh s
  have hl (j) (hj : i ≤ j) : j ∉ l.varFinset := by
    intro h; exact (not_lt_of_ge hj) (freshGt s j (by simp only [s,Finset.mem_union]; tauto))
  have hb (j) (hj : i ≤ j) : j ∉ b.varFinset := by
    intro h; exact (not_lt_of_ge hj) (freshGt s j (by simp only [s,Finset.mem_union]; tauto))
  have hd (j) (hj : i ≤ j) : j ∉ d.varFinset := by
    intro h; exact (not_lt_of_ge hj) (freshGt s j (by simp only [s,Finset.mem_union]; tauto))
  have hc (j) (hj : i ≤ j) : j ∉ c.varFinset := by
    intro h; exact (not_lt_of_ge hj) (freshGt s j (by simp only [s,Finset.mem_union]; tauto))
  have he (j) (hj : i ≤ j) : j ∉ e.varFinset := by
    intro h; exact (not_lt_of_ge hj) (freshGt s j (by simp only [s,Finset.mem_union]; tauto))
  unfold agrees
  dsimp only
  generalize hk : fresh (l.varFinset ∪ b.varFinset ∪ d.varFinset ∪ c.varFinset ∪ e.varFinset) = k
  have ik : i = k := hk
  clear hk
  subst k
  simp only [ba,bl,sImp,sRead,sLe,sEx,sAnd,recordCode,ep,es,ev,update_self,update_of_ne (show i ≠ i+1 by omega),
    eu w _ l i (hl _ le_rfl), eu w _ l (i+1) (hl _ (by omega)),
    eu w _ b i (hb _ le_rfl), eu w _ b (i+1) (hb _ (by omega)),
    eu w _ d i (hd _ le_rfl), eu w _ d (i+1) (hd _ (by omega)),
    eu w _ c i (hc _ le_rfl), eu w _ c (i+1) (hc _ (by omega)),
    eu w _ e i (he _ le_rfl), eu w _ e (i+1) (he _ (by omega))]
  exact ⟨fun h j hj => h j hj _ (remEntry w _ _ _).le rfl,
    fun h j hj _ _ eq => eq.trans (h j hj)⟩
theorem scanonical (r : Env w) (l b d : Tm) :
    S w r (canonical l b d) ↔ Can w (E w r l) (E w r b) (E w r d) := by
  let s := l.varFinset ∪ b.varFinset ∪ d.varFinset
  let i := fresh s
  have hl (j) (hj : i ≤ j) : j ∉ l.varFinset := by
    intro h; exact (not_lt_of_ge hj) (freshGt s j (by simp only [s,Finset.mem_union]; tauto))
  have hb (j) (hj : i ≤ j) : j ∉ b.varFinset := by
    intro h; exact (not_lt_of_ge hj) (freshGt s j (by simp only [s,Finset.mem_union]; tauto))
  have hd (j) (hj : i ≤ j) : j ∉ d.varFinset := by
    intro h; exact (not_lt_of_ge hj) (freshGt s j (by simp only [s,Finset.mem_union]; tauto))
  unfold canonical
  dsimp only
  generalize hk : fresh (l.varFinset ∪ b.varFinset ∪ d.varFinset) = k
  have ik : i = k := hk
  clear hk
  subst k
  simp only [ba,bl,sImp,sRead,sLe,sEx,sAnd,sagrees,recordCode,ep,es,ev,update_self,update_of_ne (show i ≠ i+1 by omega),
    eu w _ l i (hl _ le_rfl), eu w _ l (i+1) (hl _ (by omega)),
    eu w _ b i (hb _ le_rfl), eu w _ b (i+1) (hb _ (by omega)),
    eu w _ d i (hd _ le_rfl), eu w _ d (i+1) (hd _ (by omega))]
  constructor
  · intro h u v' he
    rcases le_total (codeN w (E w r l) (E w r b) (E w r d)) (codeN w (E w r l) u v') with k|k
    · exact k
    · exact h u ((bounds w _ u v').2.1.trans k) v' ((bounds w _ u v').2.2.trans k) he
  · exact fun h u _ v' _ he => h u v' he

theorem snode (r : Env w) (t : Nat) (l b d : Tm) :
    S w r (node t l b d) ↔ Node w t (E w r l) (E w r b) (E w r d) := by
  simp only [node,sAnd,scanonical,sMem,recordCode,ep,Node,codeN]
theorem schildLabel (r : Env w) (t : Nat) (l b d x : Tm) :
    S w r (childLabel t l b d x) ↔ Child w t (E w r l) (E w r b) (E w r d) (E w r x) := by
  let s := l.varFinset ∪ b.varFinset ∪ d.varFinset ∪ x.varFinset
  let i := fresh s
  have hl (j) (hj : i ≤ j) : j ∉ l.varFinset := by
    intro h; exact (not_lt_of_ge hj) (freshGt s j (by simp only [s,Finset.mem_union]; tauto))
  have hb (j) (hj : i ≤ j) : j ∉ b.varFinset := by
    intro h; exact (not_lt_of_ge hj) (freshGt s j (by simp only [s,Finset.mem_union]; tauto))
  have hd (j) (hj : i ≤ j) : j ∉ d.varFinset := by
    intro h; exact (not_lt_of_ge hj) (freshGt s j (by simp only [s,Finset.mem_union]; tauto))
  have hx (j) (hj : i ≤ j) : j ∉ x.varFinset := by
    intro h; exact (not_lt_of_ge hj) (freshGt s j (by simp only [s,Finset.mem_union]; tauto))
  unfold childLabel
  dsimp only
  generalize hk : fresh (l.varFinset ∪ b.varFinset ∪ d.varFinset ∪ x.varFinset) = k
  have ik : i = k := hk
  clear hk
  subst k
  simp only [ba,bl,sImp,sRead,sLe,sEx,sAnd,sagrees,snode,recordCode,ep,es,ev,update_self,update_of_ne (show i ≠ i+1 by omega),
    eu w _ l i (hl _ le_rfl), eu w _ l (i+1) (hl _ (by omega)),
    eu w _ b i (hb _ le_rfl), eu w _ b (i+1) (hb _ (by omega)),
    eu w _ d i (hd _ le_rfl), eu w _ d (i+1) (hd _ (by omega)),
    eu w _ x i (hx _ le_rfl), eu w _ x (i+1) (hx _ (by omega))]
  rfl

def Tree (t : Nat) := ∀ n, belongs w t n → ∃ l b d,
  n = codeN w l b d ∧ Can w l b d ∧
  ∀ m, m ≤ l → ∃ c e, Node w t m c e ∧ Eqn w m b d c e
def InfT (t : Nat) := Tree w t ∧ ∀ l, ∃ b d, Node w t l b d
def FinB (t : Nat) := Tree w t ∧ ∀ l b d, Node w t l b d →
  ∃ k, ∀ x, Child w t l b d x → x < k
def Two (t : Nat) := Tree w t ∧ ∀ l b d, Node w t l b d →
  ∃ y z, ∀ x, Child w t l b d x → x = y ∨ x = z
def Graph (g : Nat) := ∀ i, ∃ y, edge w g i y ∧ ∀ z, edge w g i z → z = y
def PathN (t g : Nat) := Graph w g ∧ ∀ l, ∃ b d, Node w t l b d ∧
  ∀ i, i < l → edge w g i (entry w b d i)

theorem stree (r : Env w) (t) : S w r (tree t) ↔ Tree w t := by
  simp [tree,sAll,sImp,sEx,sAnd,sEq,sMem,recordCode,ep,scanonical,ba,snode,sagrees,Tree,codeN]
theorem sinf (r : Env w) (t) : S w r (infiniteTree t) ↔ InfT w t := by
  simp [infiniteTree,sAnd,sAll,sEx,stree,snode,InfT]
theorem sfin (r : Env w) (t) : S w r (finitelyBranching t) ↔ FinB w t := by
  simp [finitelyBranching,allNodes,sAnd,sAll,sEx,sImp,stree,snode,schildLabel,sLt,FinB]
theorem stwo (r : Env w) (t) : S w r (atMostTwo t) ↔ Two w t := by
  simp [atMostTwo,allNodes,sAnd,sAll,sEx,sImp,stree,snode,schildLabel,sOr,sEq,Two]
theorem spath (r : Env w) (t g) : S w r (path t g) ↔ PathN w t g := by
  simp [path,totalGraph,functionOn,graphAt,pairMem,sAnd,sAll,sEx,sEq,sImp,sMem,ep,
    show ∀ i, (FirstOrder.Language.Term.var i : Tm) = v i from fun _ => rfl,
    snode,bl,ba,sRead,PathN,Graph,edge]
  exact fun _ => by
    apply forall_congr'; intro l
    apply exists_congr; intro b
    apply exists_congr; intro d
    apply and_congr_right; intro _
    apply forall_congr'; intro i
    apply imp_congr_right; intro _
    exact ⟨fun h => h _ (remEntry w b d i).le rfl, fun h x _ e => e.symm ▸ h⟩

open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
open private avoid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
local notation "V" => (FirstOrder.Language.Term.var : Nat → Tm)
theorem subAll (i : Nat) (a : Formula) (τ : Nat → Nat) :
    (Formula.all i a).subst V τ = .all i (a.subst V τ) := by
  simp [Formula.subst,Formula.binder]
theorem subAr (a : Arithmetic.Fm []) (τ : Nat → Nat) :
    (ofArithmetic a).subst V τ = ofArithmetic a := by
  induction a with
  | atom r _ => exact Fin.elim0 r.val
  | _ => simp_all only [ofArithmetic,subAll,Formula.subst,tid]

theorem subPath (t g) (τ : Nat → Nat) :
    (path t g).subst V τ = path (τ t) (τ g) := by
  simp only [path,totalGraph,functionOn,graphAt,pairMem,node,canonical,agrees,RMRecords.read,
    residue,division,boundedAll,boundedEx,comparison,lt,le,Formula.ex,Formula.conj,
    Formula.subst.eq_1,Formula.subst.eq_3,Formula.subst.eq_4,Formula.subst.eq_5,subAr,subAll,tid]
theorem subHyp (t) (τ : Nat → Nat) :
    (Formula.conj (infiniteTree t) (atMostTwo t)).subst V τ =
    .conj (infiniteTree (τ t)) (atMostTwo (τ t)) := by
  simp only [infiniteTree,tree,atMostTwo,allNodes,childLabel,node,canonical,agrees,RMRecords.read,
    residue,division,boundedAll,boundedEx,comparison,lt,le,Formula.ex,Formula.conj,
    Formula.disj,Formula.subst.eq_1,Formula.subst.eq_3,Formula.subst.eq_4,Formula.subst.eq_5,subAr,subAll,tid]

theorem exPath {T} (W : Full T) (r : Env W.toWorld) (t g : Nat) (h : t ≠ g) :
    S W.toWorld r (.exSet g (path t g)) ↔ ∃ j, PathN W.toWorld t j := by
  simp only [sExistsSet,Formula.instSet,subPath,update_self,update_of_ne h,id_eq,spath]

theorem useTwo (W : Full (RCA0 ∪ pathsFor atMostTwo)) (r : Env W.toWorld) (t : Nat)
    (ht : InfT W.toWorld t) (hb : Two W.toWorld t) : ∃ g, PathN W.toWorld t g := by
  have d : Derives (RCA0 ∪ pathsFor atMostTwo)
      (.imp (.conj (infiniteTree 0) (atMostTwo 0)) (.exSet 1 (path 0 1))) :=
    RMLogic.specializeClosure ⟨.premise _ (Or.inr rfl)⟩
  let τ := fun _ : Nat => t
  let s := (((path 0 1).neg.fs.erase 1).image τ)
  let j := Formula.binder 1 s
  have ne : t ≠ j := by
    intro e
    apply avoid 1 s
    exact Finset.mem_image.mpr ⟨0,by
      simp [path,node,Formula.fs,Formula.conj,Formula.ex,Formula.disj],e⟩
  apply (exPath W r t j ne).mp
  have h : S W.toWorld r _ := W.valid (RMLogic.parameters _ _ (RMLogic.parameters V τ d))
  rw [Formula.subst,subHyp,sImp] at h
  specialize h ((sAnd ..).mpr ⟨(sinf ..).mpr ht,(stwo ..).mpr hb⟩)
  simpa only [Formula.exSet,Formula.subst,subPath,update_self,
    update_of_ne (show 0 ≠ (1:Nat) by decide)] using h

theorem next (x : N) : x < x+1 := (w.discrete ..).mp le_rfl

theorem hasInd {P : N → Prop} (h : Has w P) (z : P 0)
    (s : ∀ i, P i → P (i+1)) : ∀ i, P i := by
  obtain ⟨j,hj⟩ := h
  exact inductionS w (fun _ => 0) 0 _ (sd (.mem (v 0) j)) P
    (by simp [sMem,hj]) z s

theorem hasMin {P : N → Prop} (h : Has w P) (e : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨t,ht⟩ := h
  by_contra bad
  have k : ∀ i : N, ∀ x, x < i → ¬ P x := by
    refine inductionS w (fun _ => 0) 0 _ (sd (dl (show 1 ≠ 0 by decide)
      (.neg (.mem (v 1) t)))) _ ?_ (fun x h => ((w.nn x).not_gt h).elim) ?_
    · simp [bl,sNeg,sMem,ht]
    · intro i hi x hx
      rcases below w hx with l|rfl
      · exact hi _ l
      · exact fun p => bad ⟨x,p,fun j hj => le_of_not_gt fun lt => hi j lt hj⟩
  obtain ⟨i,hi⟩ := e
  exact k _ i (next w i) hi

theorem canon (ca : Closed w Delta0) (l b d : N) :
    ∃ c e, Can w l c e ∧ Eqn w l b d c e := by
  let P := fun n => ∃ c e, n = codeN w l c e ∧ Eqn w l b d c e
  let r : Env w := update (update (fun _ => l) 2 b) 3 d
  have h : Has w P := by
    apply moveHas w (ca _ (boundD (show 0 ≠ 4 by decide) (boundD (show 0 ≠ 5 by decide)
      (dc (.equal (v 0) (recordCode (v 1) (v 4) (v 5)))
        (agreesD (v 1) (v 2) (v 3) (v 4) (v 5))))) 0 r)
    intro n
    simp [RMGraphs.sBound _ _ 4 0 _ (by decide),RMGraphs.sBound _ _ 5 0 _ (by decide),
      sAnd,sEq,sagrees,recordCode,ep,r,P,codeN]
    exact ⟨fun ⟨c,_,e,_,k,u⟩ => ⟨c,e,k,u⟩,fun ⟨c,e,k,u⟩ =>
      ⟨c,k.symm ▸ (bounds w l c e).2.1,e,k.symm ▸ (bounds w l c e).2.2,k,u⟩⟩
  obtain ⟨_,⟨c,e,rfl,hc⟩,hm⟩ := hasMin w h ⟨_,b,d,rfl,fun _ _ => rfl⟩
  exact ⟨c,e,fun a f ha => hm _ ⟨a,f,rfl,fun i hi => (hc i hi).trans (ha i hi)⟩,hc⟩

def Label (g : Nat) (k i x : N) :=
  (x = 0 → ∀ j, j < k → ¬ edge w g j i) ∧
  (x = 0 ∨ ∃ j, x = j+1 ∧ edge w g j i)
def OK (g : Nat) (k l b d : N) := ∀ i, i < l → Label w g k i (entry w b d i)
def okF (g k : Nat) :=
  boundedAll true 3 (v 0) (.conj
    (.imp (RMRecords.read (v 1) (v 2) (v 3) zero)
      (boundedAll true 4 (v k) (graphAt g (v 4) (v 3)).neg))
    (.disj (RMRecords.read (v 1) (v 2) (v 3) zero)
      (boundedEx false 4 (v 1) (.conj
        (RMRecords.read (v 1) (v 2) (v 3) (succ (v 4))) (graphAt g (v 4) (v 3))))))
theorem okD (g k) (h : k ≠ 4) : Delta0 (okF g k) :=
  dl (by decide) (dc (.imp (readD ..) (dl (Ne.symm h) (.neg (.mem ..))))
    (.imp (.neg (readD ..)) (boundD (by decide) (dc (readD ..) (.mem ..)))))

theorem sok (r : Env w) (g k) (h : k ≠ 4) (u : k ≠ 3) :
    S w r (okF g k) ↔ OK w g (r k) (r 0) (r 1) (r 2) := by
  simp [okF,bl,sAnd,sImp,sRead,sNeg,graphAt,pairMem,sMem,ep,sOr,
    RMGraphs.sBound _ _ 4 1 _ (by decide),h,u,OK,Label,edge]
  apply forall_congr'; intro i
  apply imp_congr_right; intro _
  rw [eq_comm]
  apply and_congr_right; intro _
  apply or_congr_right
  apply exists_congr; intro j
  rw [eq_comm]
  exact ⟨And.right,fun a => ⟨(next w j).le.trans (a.1 ▸ (remEntry w (r 1) (r 2) i).le),a⟩⟩

theorem level (g : Nat) (k : N) : ∀ l, ∃ b d, OK w g k l b d := by
  refine inductionS w (fun _ => k) 0 _ (sx 1 (sx 2 (sd (okD g 5 (by decide))))) _
    (by simp [sEx,sok _ _ _ 5 (by decide) (by decide)]) ⟨0,0,fun i h => ((w.nn i).not_gt h).elim⟩ ?_
  rintro l ⟨b,d,h⟩
  have ex : ∃ x, Label w g k l x := by
    by_cases a : ∃ j, j < k ∧ edge w g j l
    · obtain ⟨j,_,hj⟩ := a
      exact ⟨j+1,fun e => ((w.nn j).not_gt (e ▸ next w j)).elim, Or.inr ⟨j,rfl,hj⟩⟩
    · exact ⟨0,fun _ j hj e => a ⟨j,hj,e⟩,Or.inl rfl⟩
  obtain ⟨x,hx⟩ := ex
  obtain ⟨B,D,hb,hd⟩ := RMGraphs.push w b d l x
  refine ⟨B,D,fun i hi => ?_⟩
  rcases below w hi with a|rfl
  · rw [hb i a]; exact h i a
  · rw [hd]; exact hx

theorem codeInj {l b d m c e : N} (h : codeN w l b d = codeN w m c e) :
    l = m ∧ b = c ∧ d = e :=
  ⟨(pInj w h).1,pInj w (pInj w h).2⟩

theorem treeSet (ca : Closed w Delta0) (g : Nat) :
    Has w (fun n => ∃ l b d, n = codeN w l b d ∧ Can w l b d ∧ OK w g l l b d) := by
  have hd : Delta0 (canonical (v 0) (v 1) (v 2)) :=
    .all false _ _ (by decide) (.all false _ _ (by decide) (.imp (agreesD ..) (.cmp false ..)))
  apply moveHas w (ca _ (boundD (show 6 ≠ 0 by decide) (boundD (show 6 ≠ 1 by decide)
    (boundD (show 6 ≠ 2 by decide) (dc (.equal (v 6) (recordCode (v 0) (v 1) (v 2)))
      (dc hd (okD g 0 (by decide))))))) 6 (fun _ => 0))
  intro n
  simp [RMGraphs.sBound _ _ 0 6 _ (by decide),RMGraphs.sBound _ _ 1 6 _ (by decide),
    RMGraphs.sBound _ _ 2 6 _ (by decide),sAnd,sEq,recordCode,ep,scanonical,
    sok _ _ _ 0 (by decide) (by decide),codeN]
  constructor
  · exact fun ⟨l,_,b,_,d,_,h⟩ => ⟨l,b,d,h⟩
  · rintro ⟨l,b,d,rfl,h⟩
    have a := bounds w l b d
    exact ⟨l,a.1,b,a.2.1,d,a.2.2,rfl,h⟩

theorem buildTree (ca : Closed w Delta0) (g : Nat)
    (inj : ∀ x y z, edge w g x z → edge w g y z → x = y) :
    ∃ t, InfT w t ∧ Two w t ∧ ∀ l b d, Node w t l b d → OK w g l l b d := by
  obtain ⟨t,ht⟩ := treeSet w ca g
  have valid (l b d) (h : Node w t l b d) : OK w g l l b d := by
    obtain ⟨m,c,e,k,_,a⟩ := (ht _).mp h.2
    obtain ⟨rfl,rfl,rfl⟩ := codeInj w k
    exact a
  have pre (l b d) (h : OK w g l l b d) (m) (hm : m ≤ l) :
      ∃ c e, Node w t m c e ∧ Eqn w m b d c e := by
    obtain ⟨c,e,u,a⟩ := canon w ca m b d
    refine ⟨c,e,⟨u,(ht _).mpr ⟨m,c,e,rfl,u,?_⟩⟩,a⟩
    intro i hi
    rw [← a i hi]
    have p := h i (hi.trans_le hm)
    exact ⟨fun z j hj => p.1 z j (hj.trans_le hm),p.2⟩
  have tr : Tree w t := by
    intro n hn
    obtain ⟨l,b,d,e,u,a⟩ := (ht n).mp hn
    exact ⟨l,b,d,e,u,pre l b d a⟩
  refine ⟨t,⟨tr,?_⟩,⟨tr,?_⟩,valid⟩
  · intro l
    obtain ⟨b,d,h⟩ := level w g l l
    obtain ⟨c,e,a,_⟩ := pre l b d h l le_rfl
    exact ⟨c,e,a⟩
  · intro l b d _
    have lab (x) (h : Child w t l b d x) : x = 0 ∨ ∃ j, x = j+1 ∧ edge w g j l := by
      obtain ⟨c,e,u,_,rfl⟩ := h
      exact (valid _ _ _ u l (next w l)).2
    by_cases h : ∃ j, edge w g j l
    · obtain ⟨j,hj⟩ := h
      refine ⟨0,j+1,fun x hx => (lab x hx).imp_right ?_⟩
      rintro ⟨k,rfl,hk⟩
      rw [inj k j l hk hj]
    · exact ⟨0,0,fun x hx => Or.inl ((lab x hx).resolve_right fun ⟨j,_,e⟩ => h ⟨j,e⟩)⟩

theorem graphUnique {g} (h : Graph w g) {i x y} (a : edge w g i x) (b : edge w g i y) :
    x = y := by
  obtain ⟨_,_,u⟩ := h i
  exact (u x a).trans (u y b).symm

theorem reverseTwo : provesScheme (RCA0 ∪ pathsFor atMostTwo) ranges := by
  intro s hs
  have e : s = close (.imp (injection 0) (imageExists 0)) := hs
  rw [e]
  apply viaFull Set.subset_union_left
  intro W r
  let U := W.toWorld
  rw [sImp]
  intro hi
  have inj : ∀ x y z, edge U 0 x z → edge U 0 y z → x = y := by
    simp [injection,sAnd,sAll,sImp,sEq,graphAt,pairMem,sMem,ep,
      show ∀ i, (FirstOrder.Language.Term.var i : Tm) = v i from fun _ => rfl] at hi
    exact hi.2
  obtain ⟨t,ht,hb,ok⟩ := buildTree U (boundedCA W) 0 inj
  obtain ⟨g,hg,hp⟩ := useTwo W r t ht hb
  apply (sCollect W r 1 1 (.ex 0 (graphAt 0 (v 0) (v 1)))
    (by simp [Formula.ex,graphAt,pairMem,Formula.fs])).mpr
  apply moveHas U (boundedCA W _ (.neg (.mem (pair (v 1) zero) g)) 1 r)
  intro i
  simp only [sEx,graphAt,pairMem,sMem,sNeg,ep,ev,ez,update_self,update_of_ne (show 1 ≠ (0:Nat) by decide)]
  change (¬ edge U g i 0) ↔ ∃ j, edge U 0 j i
  constructor
  · intro h
    obtain ⟨b,d,a,k⟩ := hp (i+1)
    rcases (ok _ _ _ a i (next U i)).2 with z|⟨j,_,hj⟩
    · exact (h (z ▸ k i (next U i))).elim
    · exact ⟨j,hj⟩
  · rintro ⟨j,hj⟩ z
    obtain ⟨b,d,a,k⟩ := hp (max i j+1)
    have il := (le_max_left i j).trans_lt (next U _)
    exact (ok _ _ _ a i il).1 (graphUnique U hg (k i il) z) j
      ((le_max_right i j).trans_lt (next U _)) hj

theorem twoFin {t} (h : Two w t) : FinB w t := by
  refine ⟨h.1,fun l b d n => ?_⟩
  obtain ⟨y,z,a⟩ := h.2 l b d n
  refine ⟨max y z+1,fun x hx => lt_of_le_of_lt ?_ (next w _)⟩
  rcases a x hx with rfl|rfl
  · exact le_max_left ..
  · exact le_max_right ..

theorem restrictPaths : provesScheme (RCA0 ∪ pathsFor finitelyBranching) (pathsFor atMostTwo) := by
  intro s hs
  have e : s = close (.imp (.conj (infiniteTree 0) (atMostTwo 0)) (.exSet 1 (path 0 1))) := hs
  rw [e]
  apply viaFull Set.subset_union_left
  intro W r
  have d : Derives (RCA0 ∪ pathsFor finitelyBranching)
      (.imp (.conj (infiniteTree 0) (finitelyBranching 0)) (.exSet 1 (path 0 1))) :=
    RMLogic.specializeClosure ⟨.premise _ (Or.inr rfl)⟩
  have h : S W.toWorld r _ := W.valid (RMLogic.parameters _ _ d)
  rw [sImp,sAnd,sfin] at h
  rw [sImp,sAnd,stwo]
  exact fun a => h ⟨a.1,twoFin _ a.2⟩

/-- A threshold is viable if arbitrarily long extensions use a smaller label. -/
def Viable (t : Nat) (l b d k : N) := ∀ n, ∃ m c e,
  n < m ∧ Node w t m c e ∧ Eqn w l b d c e ∧ entry w c e l < k
def Mark (t : Nat) (l b d : N) := Node w t l b d ∧
  ∀ n, ∃ m c e, n < m ∧ Node w t m c e ∧ Eqn w l b d c e
def Leftmost (t : Nat) (l b d : N) := Mark w t l b d ∧
  ∀ i, i < l → ¬ Viable w t i b d (entry w b d i)

def viableF (t : Nat) :=
  Formula.all 5 (.ex 6 (.ex 7 (.ex 8 (.conj (lt (v 5) (v 6))
    (.conj (node t (v 6) (v 7) (v 8)) (.conj (agrees (v 3) (v 1) (v 2) (v 7) (v 8))
      (.ex 9 (.conj (RMRecords.read (v 7) (v 8) (v 3) (v 9)) (lt (v 9) (v 4))))))))))
def leftF (t : Nat) :=
  Formula.conj (.conj (node t (v 0) (v 1) (v 2))
    (.all 5 (.ex 6 (.ex 7 (.ex 8 (.conj (lt (v 5) (v 6))
      (.conj (node t (v 6) (v 7) (v 8)) (agrees (v 0) (v 1) (v 2) (v 7) (v 8)))))))))
    (.all 3 (.imp (lt (v 3) (v 0)) (.all 4
      (.imp (RMRecords.read (v 1) (v 2) (v 3) (v 4)) (viableF t).neg))))

open RMAcaBridge (deltaArithmetic)
theorem nodeD (t i j k : Nat) : Delta0 (node t (v i) (v j) (v k)) := by
  let s := (v i).varFinset ∪ (v j).varFinset ∪ (v k).varFinset
  have h (a) (ha : fresh s ≤ a) : a ∉ (recordCode (v i) (v j) (v k)).varFinset := by
    intro e
    apply (not_lt_of_ge ha)
    apply freshGt
    simp [recordCode,pair,Arithmetic.succ,Arithmetic.add,Arithmetic.mul,
      FirstOrder.Language.Term.varFinset,v,s] at e ⊢
    tauto
  exact dc (.all false _ _ (h _ le_rfl) (.all false _ _ (h _ (Nat.le_succ _))
    (.imp (agreesD ..) (.cmp false ..)))) (.mem ..)

theorem va (t) : (viableF t).IsArithmetic :=
  ⟨deltaArithmetic (.cmp true ..),deltaArithmetic (nodeD ..),deltaArithmetic (agreesD ..),
    deltaArithmetic (readD ..),deltaArithmetic (.neg (.cmp true ..))⟩
theorem la (t) : (leftF t).IsArithmetic :=
  ⟨⟨deltaArithmetic (nodeD ..),deltaArithmetic (.cmp true ..),deltaArithmetic (nodeD ..),
    deltaArithmetic (.neg (agreesD ..))⟩,deltaArithmetic (.cmp true ..),deltaArithmetic (readD ..),va t⟩

theorem sviable (r : Env w) (t) :
    S w r (viableF t) ↔ Viable w t (r 3) (r 1) (r 2) (r 4) := by
  simp [viableF,sAll,sEx,sAnd,sLt,snode,sagrees,sRead,Viable]
theorem sleft (r : Env w) (t) :
    S w r (leftF t) ↔ Leftmost w t (r 0) (r 1) (r 2) := by
  simp [leftF,sAll,sEx,sAnd,sLt,snode,sagrees,sRead,sImp,sNeg,sviable,Leftmost,Mark]

theorem truncate {t} (tr : Tree w t) {m c e} (a : Node w t m c e) {l} (h : l ≤ m) :
    ∃ b d, Node w t l b d ∧ Eqn w l c e b d := by
  obtain ⟨_,_,_,k,_,p⟩ := tr _ a.2
  obtain ⟨rfl,rfl,rfl⟩ := codeInj w k
  exact p l h

theorem viableSome {t} (f : FinB w t) {l b d} (h : Mark w t l b d) :
    ∃ k, Viable w t l b d k := by
  obtain ⟨k,hk⟩ := f.2 _ _ _ h.1
  refine ⟨k,fun n => ?_⟩
  obtain ⟨m,c,e,nm,a,u⟩ := h.2 (max n l)
  obtain ⟨B,D,y,z⟩ := truncate w f.1 a ((w.discrete ..).mpr ((le_max_right ..).trans_lt nm))
  exact ⟨m,c,e,(le_max_left ..).trans_lt nm,a,u,hk _ ⟨B,D,y,
    fun i hi => (u i hi).trans (z i (hi.trans (next w l))),z l (next w l)⟩⟩

theorem shiftViable {t i b d c e x} (h : Eqn w i b d c e) (a : Viable w t i c e x) :
    Viable w t i b d x := by
  intro n
  obtain ⟨m,B,D,k,p,u,y⟩ := a n
  exact ⟨m,B,D,k,p,fun j hj => (h j hj).trans (u j hj),y⟩

theorem leastLabel (ca : Closed w Formula.IsArithmetic) {t} (f : FinB w t)
    {l b d} (h : Mark w t l b d) :
    ∃ x, (¬ Viable w t l b d x) ∧ ∀ n, ∃ m c e,
      n < m ∧ Node w t m c e ∧ Eqn w l b d c e ∧ entry w c e l = x := by
  have has : Has w (Viable w t l b d) := by
    apply moveHas w (ca _ (va t) 4 (update (update (fun _ => l) 1 b) 2 d))
    simp [sviable]
  obtain ⟨k,hk,minimal⟩ := hasMin w has (viableSome w f h)
  obtain ⟨_,_,_,_,_,_,u⟩ := hk 0
  obtain ⟨x,hx⟩ := w.diff (w.oneLe ((w.nn _).trans_lt u))
  have eq : k = x+1 := hx.symm.trans (add_comm ..)
  clear hx
  subst k
  have bad : ¬ Viable w t l b d x := fun a => (next w x).not_ge (minimal _ a)
  refine ⟨x,bad,?_⟩
  unfold Viable at bad
  rw [not_forall] at bad
  obtain ⟨q,hq⟩ := bad
  intro n
  obtain ⟨m,c,e,p,v',a,y⟩ := hk (max n q)
  refine ⟨m,c,e,(le_max_left ..).trans_lt p,v',a,?_⟩
  exact (below w y).resolve_left fun z => hq ⟨m,c,e,(le_max_right ..).trans_lt p,v',a,z⟩

theorem extendLeft (ca : Closed w Formula.IsArithmetic) {t} (f : FinB w t)
    {l b d} (h : Leftmost w t l b d) : ∃ c e, Leftmost w t (l+1) c e := by
  obtain ⟨x,bad,long⟩ := leastLabel w ca f h.1
  obtain ⟨m,B,D,lm,a,u,y⟩ := long l
  obtain ⟨c,e,v',z⟩ := truncate w f.1 a ((w.discrete ..).mpr lm)
  have same : Eqn w l b d c e := fun i hi => (u i hi).trans (z i (hi.trans (next w l)))
  have last : entry w c e l = x := (z _ (next w l)).symm.trans y
  refine ⟨c,e,⟨v',?_⟩,?_⟩
  · intro n
    obtain ⟨m',C,E',k,p,r,s⟩ := long n
    refine ⟨m',C,E',k,p,fun i hi => ?_⟩
    rcases below w hi with j|rfl
    · exact (same i j).symm.trans (r i j)
    · exact last.trans s.symm
  · intro i hi
    rcases below w hi with j|rfl
    · rw [← same i j]
      exact fun g => h.2 i j (shiftViable w (fun a ha => same a (ha.trans j)) g)
    · rw [last]
      exact fun g => bad (shiftViable w same g)

theorem leftLevels (ca : Closed w Formula.IsArithmetic) {t} (infT : InfT w t) (f : FinB w t) :
    ∀ l, ∃ b d, Leftmost w t l b d := by
  have has : Has w (fun l => ∃ b d, Leftmost w t l b d) := by
    apply moveHas w (ca (.ex 1 (.ex 2 (leftF t))) (la t) 0 (fun _ => 0))
    simp [sEx,sleft]
  apply hasInd w has
  · obtain ⟨b,d,h⟩ := infT.2 0
    refine ⟨b,d,⟨h,?_⟩,fun i hi => ((w.nn i).not_gt hi).elim⟩
    intro n
    obtain ⟨c,e,u⟩ := infT.2 (n+1)
    exact ⟨_,c,e,next w n,u,fun i hi => ((w.nn i).not_gt hi).elim⟩
  · rintro l ⟨b,d,h⟩
    exact extendLeft w ca f h

theorem leftLe {t l b d m c e i} (a : Leftmost w t l b d) (p : Leftmost w t m c e)
    (hi : i < l) (hj : i < m) (u : Eqn w i b d c e) :
    entry w b d i ≤ entry w c e i := by
  apply le_of_not_gt
  intro h
  apply a.2 i hi
  intro n
  obtain ⟨q,B,D,k,y,z⟩ := p.1.2 n
  exact ⟨q,B,D,k,y,fun j h' => (u j h').trans (z j (h'.trans hj)),
    (z i hj) ▸ h⟩

theorem consistent (ca : Closed w Formula.IsArithmetic) {t l b d m c e i}
    (a : Leftmost w t l b d) (p : Leftmost w t m c e) (hi : i < l) (hj : i < m) :
    entry w b d i = entry w c e i := by
  by_contra h
  have has : Has w (fun j => entry w b d j ≠ entry w c e j) := by
    let r : Env w := update (update (update (fun _ => b) 2 d) 3 c) 4 e
    let q := Formula.ex 5 (.conj (RMRecords.read (v 1) (v 2) (v 0) (v 5))
      (RMRecords.read (v 3) (v 4) (v 0) (v 5)))
    have ar : q.neg.IsArithmetic := by
      unfold q
      exact ⟨deltaArithmetic (readD ..),deltaArithmetic (.neg (readD ..))⟩
    apply moveHas w (ca _ ar 0 r)
    simp [q,sNeg,sEx,sAnd,sRead,r]
  obtain ⟨j,ne,k⟩ := hasMin w has ⟨i,h⟩
  have u : Eqn w j b d c e := fun z hz => by_contra fun f => hz.not_ge (k z f)
  have jl := (k i h).trans_lt hi
  have jm := (k i h).trans_lt hj
  exact ne (le_antisymm (leftLe w a p jl jm u) (leftLe w p a jm jl (fun z hz => (u z hz).symm)))

def graphF (t : Nat) :=
  Formula.ex 0 (.ex 1 (.ex 2 (.ex 3 (.ex 4
    (.conj (.equal (v 5) (pair (v 3) (v 4))) (.conj (lt (v 3) (v 0))
      (.conj (RMRecords.read (v 1) (v 2) (v 3) (v 4)) (leftF t))))))))
theorem graphSet (ca : Closed w Formula.IsArithmetic) (t : Nat) :
    ∃ g, ∀ i x, edge w g i x ↔ ∃ l b d, i < l ∧ x = entry w b d i ∧ Leftmost w t l b d := by
  have ar : (graphF t).IsArithmetic :=
    ⟨trivial,deltaArithmetic (.cmp true ..),deltaArithmetic (readD ..),la t⟩
  obtain ⟨g,hg⟩ := ca _ ar 5 (fun _ => 0)
  refine ⟨g,fun i x => ?_⟩
  simp only [edge,hg,graphF,sEx,sAnd,sEq,ep,sLt,sRead,sleft,ev,update_self,
    update_of_ne (by decide : (5:Nat) ≠ 4)]
  simp
  constructor
  · rintro ⟨l,b,d,j,y,h,k⟩
    obtain ⟨rfl,rfl⟩ := pInj w y
    exact ⟨l,h,b,d,rfl,k⟩
  · rintro ⟨l,h,b,d,rfl,k⟩
    exact ⟨l,b,d,i,rfl,h,k⟩

theorem forward : provesScheme ACA0 (pathsFor finitelyBranching) := by
  intro s hs
  have e : s = close (.imp (.conj (infiniteTree 0) (finitelyBranching 0)) (.exSet 1 (path 0 1))) := hs
  rw [e]
  apply viaFull (T := ACA0) Set.subset_union_left
  intro W r
  let U := W.toWorld
  rw [sImp,sAnd,sinf,sfin,exPath W r _ _ (by decide)]
  rintro ⟨infT,f⟩
  have ca : Closed U Formula.IsArithmetic := ofScheme W Set.subset_union_right
  have levels := leftLevels U ca infT f
  obtain ⟨g,hg⟩ := graphSet U ca 0
  refine ⟨g,?_,?_⟩
  · intro i
    obtain ⟨b,d,a⟩ := levels (i+1)
    refine ⟨_,(hg i _).mpr ⟨_,b,d,next U i,rfl,a⟩,?_⟩
    intro z hz
    obtain ⟨l,c,e',k,rfl,p⟩ := (hg i z).mp hz
    exact consistent U ca p a k (next U i)
  · intro l
    obtain ⟨b,d,a⟩ := levels l
    exact ⟨b,d,a.1.1,fun i hi => (hg i _).mpr ⟨l,b,d,hi,rfl,a⟩⟩

theorem branching : Expected.branching := by
  have rev : provesScheme (RCA0 ∪ pathsFor atMostTwo) arithmeticComprehension :=
    RMLogic.transfer Set.subset_union_left reverseTwo D03.rangesAndJumps.1.2
  exact ⟨⟨forward,RMLogic.transfer Set.subset_union_left restrictPaths rev⟩,
    ⟨RMLogic.transfer Set.subset_union_left forward restrictPaths,rev⟩⟩

end
end PC2D1.FND05.RMBranching
