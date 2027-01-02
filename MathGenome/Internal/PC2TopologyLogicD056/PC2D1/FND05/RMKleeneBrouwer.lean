import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMKleeneBrouwer
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMProjection

namespace PC2D1.FND05.RMKleeneBrouwer
open PC2D1.FND04 TwoSort RM RMRecords RMTrees Henkin RMGraphs Function RMProjection
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Interface
def before := RMKleeneBrouwer.before
def comparison := RMKleeneBrouwer.comparison
def kb := RMKleeneBrouwer.kb
end Interface
variable (w : World)
local notation "N" => w.Num
structure Str where
  len : w.Num
  b : w.Num
  d : w.Num

def code (s : Str w) := pairN w s.len (pairN w s.b s.d)
def digit (s : Str w) := entry w s.b s.d
def same (n : N) (s t : Str w) := ∀ i, i < n → digit w s i = digit w t i
def prior (s t : Str w) := ∃ i, i < s.len ∧ same w i s t ∧
  (i = t.len ∨ i < t.len ∧ digit w s i < digit w t i)
def canon (s : Str w) := ∀ b, b ≤ code w s → ∀ d, d ≤ code w s →
  same w s.len s ⟨s.len,b,d⟩ → code w s ≤ code w ⟨s.len,b,d⟩
def member (T : Nat) (s : Str w) := belongs w T (code w s)
def Tree (T : Nat) := ∀ x, belongs w T x → ∃ s, x = code w s ∧ canon w s ∧
  ∀ n, n ≤ s.len → ∃ b d, (canon w ⟨n,b,d⟩ ∧ member w T ⟨n,b,d⟩) ∧ same w n s ⟨n,b,d⟩
def Graph (G : Nat) := ∀ x, ∃ y, edge w G x y ∧ ∀ z, edge w G x z → z = y
def Path (T G : Nat) := Graph w G ∧ ∀ n, ∃ b d,
  (canon w ⟨n,b,d⟩ ∧ member w T ⟨n,b,d⟩) ∧ ∀ i, i < n → edge w G i (entry w b d i)
def Desc (T R G : Nat) := Graph w G ∧ ∀ i x, edge w G i x →
  belongs w T x ∧ ∀ y, edge w G (i+1) y → edge w R y x
def OrderCode (T R : Nat) := ∀ x, belongs w R x ↔ ∃ s t,
  x = pairN w (code w s) (code w t) ∧ member w T s ∧ member w T t ∧ prior w s t


theorem sBA (r : Env w) (i : Nat) (t : Tm) (a : Formula) :
    S w r (boundedAll false i t a) ↔ ∀ x, E w (update r i x) (v i) ≤ E w (update r i x) t →
      S w (update r i x) a := by
  change S w r (.all i (.imp (le (v i) t) a)) ↔ _
  simp only [sAll,sImp,sLe]

theorem sBL (r : Env w) (i : Nat) (t : Tm) (a : Formula) :
    S w r (boundedAll true i t a) ↔ ∀ x, E w (update r i x) (v i) < E w (update r i x) t →
      S w (update r i x) a := by
  change S w r (.all i (.imp (lt (v i) t) a)) ↔ _
  simp only [sAll,sImp,sLt]

theorem reduceRead (b d i : N) (p : N → Prop) :
    (∀ x, x ≤ b → x = entry w b d i → p x) ↔ p (entry w b d i) :=
  ⟨fun h => h _ (remEntry w b d i).le rfl, fun h _ _ e => e.symm ▸ h⟩

theorem sAgree (r : Env w) (l b d u z : Nat) :
    S w r (agrees (v l) (v b) (v d) (v u) (v z)) ↔
    ∀ i, i < r l → entry w (r b) (r d) i = entry w (r u) (r z) i := by
  let f := (v l).varFinset ∪ (v b).varFinset ∪ (v d).varFinset ∪ (v u).varFinset ∪ (v z).varFinset
  have ne (k) (h : k ∈ f) : k ≠ fresh f ∧ k ≠ fresh f + 1 := by
    have := freshGt f k h
    omega
  have L := ne l (by simp [f,v,FirstOrder.Language.Term.varFinset])
  have B := ne b (by simp [f,v,FirstOrder.Language.Term.varFinset])
  have D := ne d (by simp [f,v,FirstOrder.Language.Term.varFinset])
  have U := ne u (by simp [f,v,FirstOrder.Language.Term.varFinset])
  have Z := ne z (by simp [f,v,FirstOrder.Language.Term.varFinset])
  unfold agrees
  try generalize hf : fresh f = a at *
  simp [sBL,sBA,sImp,sRead,L,B,D,U,Z,reduceRead]

theorem sCanon (r : Env w) (l b d : Nat) :
    S w r (canonical (v l) (v b) (v d)) ↔ canon w ⟨r l,r b,r d⟩ := by
  let f := (v l).varFinset ∪ (v b).varFinset ∪ (v d).varFinset
  have ne (k) (h : k ∈ f) : k ≠ fresh f ∧ k ≠ fresh f + 1 := by
    have := freshGt f k h
    omega
  have L := ne l (by simp [f,v,FirstOrder.Language.Term.varFinset])
  have B := ne b (by simp [f,v,FirstOrder.Language.Term.varFinset])
  have D := ne d (by simp [f,v,FirstOrder.Language.Term.varFinset])
  unfold canonical
  try generalize hf : fresh f = a at *
  simp [sBA,sImp,sAgree,sLe,recordCode,ep,L,B,D,canon,same,digit,code]

theorem strEx (p : Str w → Prop) : (∃ s, p s) ↔ ∃ l b d, p ⟨l,b,d⟩ := by
  constructor
  · rintro ⟨⟨l,b,d⟩,h⟩; exact ⟨l,b,d,h⟩
  · rintro ⟨l,b,d,h⟩; exact ⟨_,h⟩
theorem sTree (r : Env w) (T : Nat) : S w r (tree T) ↔ Tree w T := by
  simp [tree,node,sAll,sImp,sMem,sEx,sAnd,sEq,sCanon,sBA,sAgree,recordCode,ep,
    Tree,member,code,same,digit, strEx]


theorem sGraph (r : Env w) (G : Nat) : S w r (totalGraph G) ↔ Graph w G := by
  simp [totalGraph,functionOn,graphAt,pairMem,sAll,sImp,sEx,sAnd,sMem,sEq,ep,Graph,edge,
    show ∀ i, (FirstOrder.Language.Term.var i : Tm) = v i from fun _ => rfl]

theorem sPath (r : Env w) (T G : Nat) : S w r (path T G) ↔ Path w T G := by
  simp [path,sGraph,sAnd,sAll,sEx,node,sCanon,sMem,recordCode,ep,sBL,sBA,sImp,sRead,
    graphAt,pairMem,reduceRead,Path,member,code,edge]

theorem sDesc (r : Env w) (T R G : Nat) : S w r (descending T R G) ↔ Desc w T R G := by
  simp [descending,sGraph,sAnd,sAll,sImp,sMem,graphAt,pairMem,ep,Desc,edge]

theorem sBefore (r : Env w) : S w r before ↔
    prior w ⟨r 1,r 2,r 3⟩ ⟨r 4,r 5,r 6⟩ := by
  simp [before,sEx,sAnd,sLt,sAgree,sOr,sEq,sRead,prior,same,digit]

theorem sKB (r : Env w) (T R : Nat) : S w r (kb T R) ↔ OrderCode w T R := by
  simp [kb,RMKleeneBrouwer.comparison,sAll,sIff,sEx,sAnd,sEq,sMem,sBefore,recordCode,
    ep,OrderCode,strEx,member,code]


theorem inj {s t : Str w} (h : code w s = code w t) : s = t := by
  obtain ⟨e,f⟩ := pInj w h
  obtain ⟨g,k⟩ := pInj w f
  cases s; cases t
  simp_all

theorem leastCode {s t : Str w} (c : canon w s) (l : s.len = t.len)
    (e : same w s.len s t) : code w s ≤ code w t := by
  by_contra! h
  have k := (pBound w t.len (pairN w t.b t.d)).2.trans h.le
  obtain ⟨b,d⟩ := pBound w t.b t.d
  have eq : Str.mk (w := w) s.len t.b t.d = t := by rw [l]
  apply h.not_ge
  simpa only [eq] using c t.b (b.trans k) t.d (d.trans k) (by rwa [eq])

theorem uniqueCode {s t : Str w} (c : canon w s) (d : canon w t)
    (l : s.len = t.len) (e : same w s.len s t) : code w s = code w t :=
  le_antisymm (leastCode w c l e) (leastCode w d l.symm fun i hi =>
    (e i (l.symm ▸ hi)).symm)

theorem ir (s : Str w) : ¬prior w s s := by
  rintro ⟨i,h,_,e|⟨_,k⟩⟩
  · exact h.ne e
  · exact lt_irrefl _ k

theorem tr {s t u : Str w} (a : prior w s t) (b : prior w t u) : prior w s u := by
  obtain ⟨i,hi,f,x⟩ := a
  obtain ⟨j,hj,g,y⟩ := b
  rcases lt_trichotomy i j with h|rfl|h
  · refine ⟨i,hi,fun k hk => (f k hk).trans (g k (hk.trans h)),Or.inr ⟨?_,?_⟩⟩
    · exact h.trans_le (y.elim Eq.le fun p => p.1.le)
    · rw [← g i h]
      exact (x.resolve_left (h.trans hj).ne).2
  · refine ⟨i,hi,fun k hk => (f k hk).trans (g k hk),?_⟩
    exact y.imp_right fun p => ⟨p.1,((x.resolve_left hj.ne).2.trans p.2)⟩
  · refine ⟨j,h.trans hi,fun k hk => (f k (hk.trans h)).trans (g k hk),?_⟩
    rwa [f j h]

def CA := Closed w Formula.IsArithmetic
theorem indSet {p : N → Prop} (h : Has w p) (b : p 0)
    (s : ∀ n, p n → p (n+1)) : ∀ n, p n := by
  obtain ⟨j,hj⟩ := h
  exact inductionS w (fun _ => 0) 0 (.mem (v 0) j) (sd (.mem ..)) p
    (by simp [sMem,hj]) b s

theorem leastSet {p : N → Prop} (h : Has w p) (e : ∃ n, p n) :
    ∃ n, p n ∧ ∀ i, i < n → ¬p i := by
  obtain ⟨j,hj⟩ := h
  by_contra bad
  let q := fun n : N => ∀ i, i < n → ¬p i
  have step (n) (hn : q n) : q (n+1) := by
    intro i hi
    rcases below w hi with a|rfl
    · exact hn _ a
    · exact fun k => bad ⟨i,k,hn⟩
  have allq := inductionS w (fun _ => 0) 1 _
    (sd (dl (show 2 ≠ 1 by decide) (.neg (.mem (v 2) j)))) q
    (by intro y; simp [sBL,sNeg,sMem,hj,q])
    (fun i hi => ((w.nn i).not_gt hi).elim) step
  obtain ⟨i,k⟩ := e
  exact allq (i+1) i ((w.discrete ..).mp le_rfl) k


theorem total (ca : CA w) (s t : Str w) (c : canon w s) (d : canon w t) :
    code w s = code w t ∨ prior w s t ∨ prior w t s := by
  let p := fun i => digit w s i ≠ digit w t i
  have hp : Has w p := by
    let a := Formula.ex 5 (.conj (read (v 1) (v 2) (v 0) (v 5))
      (read (v 3) (v 4) (v 0) (v 5)).neg)
    let r : Env w := fun i => if i = 1 then s.b else if i = 2 then s.d else
      if i = 3 then t.b else t.d
    apply moveHas w (ca a (by exact ⟨by trivial,by trivial⟩) 0 r)
    intro x
    simp [a,sEx,sAnd,sRead,sNeg,r,p,digit]
  by_cases h : ∃ i, i < s.len ∧ i < t.len ∧ p i
  · obtain ⟨j,x,y,k⟩ := h
    obtain ⟨i,u,v⟩ := leastSet w hp ⟨j,k⟩
    have l : i ≤ j := le_of_not_gt fun e => v j e k
    have f : same w i s t := fun z hz => not_not.mp (v z hz)
    rcases lt_or_gt_of_ne u with a|a
    · exact .inr (.inl ⟨i,l.trans_lt x,f,.inr ⟨l.trans_lt y,a⟩⟩)
    · exact .inr (.inr ⟨i,l.trans_lt y,fun z hz => (f z hz).symm,.inr ⟨l.trans_lt x,a⟩⟩)
  have f (i) (a : i < s.len) (b : i < t.len) : digit w s i = digit w t i :=
    Classical.byContradiction fun k => h ⟨i,a,b,k⟩
  rcases lt_trichotomy s.len t.len with a|a|a
  · exact .inr (.inr ⟨_,a,fun i hi => (f i hi (hi.trans a)).symm,.inl rfl⟩)
  · exact .inl (uniqueCode w c d a fun i hi => f i hi (hi.trans_le a.le))
  · exact .inr (.inl ⟨_,a,fun i hi => f i (hi.trans a) hi,.inl rfl⟩)

theorem linear (ca : CA w) (r : Env w) {T R} (t : Tree w T) (k : OrderCode w T R) :
    S w r (linearOrder T R) := by
  simp only [linearOrder,sAnd,sAll,sImp,sEx,sMem,sEq,sNeg,sOr,pairMem,ep,ev]
  simp
  refine ⟨?_,?_,?_,?_⟩
  · intro x h
    obtain ⟨s,u,e,a,b,_⟩ := (k x).mp h
    exact ⟨_,_,e,a,b⟩
  · intro x h
    obtain ⟨s,u,e,_,_,a⟩ := (k _).mp h
    obtain ⟨b,c⟩ := pInj w e
    have := inj w (b.symm.trans c)
    subst u
    exact ir w s a
  · intro x y z a b
    obtain ⟨s,u,e,c,_,h⟩ := (k _).mp a
    obtain ⟨v,q,f,_,d,g⟩ := (k _).mp b
    obtain ⟨rfl,yu⟩ := pInj w e
    obtain ⟨yv,rfl⟩ := pInj w f
    have := inj w (yu.symm.trans yv)
    subst v
    exact (k _).mpr ⟨s,q,rfl,c,d,tr w h g⟩
  · intro x y a b
    obtain ⟨s,rfl,c,_⟩ := t x a
    obtain ⟨u,rfl,d,_⟩ := t y b
    exact (total w ca s u c d).imp_right fun h =>
      h.imp (fun e => (k _).mpr ⟨s,u,rfl,a,b,e⟩) fun e => (k _).mpr ⟨u,s,rfl,b,a,e⟩


theorem funEq {G} (g : Graph w G) {x y z} (a : edge w G x y) (b : edge w G x z) :
    y = z := by
  obtain ⟨_,_,u⟩ := g x
  exact (u _ a).trans (u _ b).symm

theorem makeEdges (ca : CA w) (a : Formula) (ha : a.IsArithmetic)
    (p : N → N → Prop) (h : ∀ r, S w r a ↔ p (r 1) (r 2)) :
    ∃ G, ∀ x y, edge w G x y ↔ p x y := by
  let f := Formula.ex 1 (.ex 2 (.conj (.equal (v 0) (pair (v 1) (v 2))) a))
  obtain ⟨G,g⟩ := ca f ⟨trivial,ha⟩ 0 (fun _ => 0)
  refine ⟨G,fun x y => (g _).trans ?_⟩
  simp [f,sEx,sAnd,sEq,ep,h]
  constructor
  · rintro ⟨u,v,e,k⟩
    obtain ⟨rfl,rfl⟩ := pInj w e
    exact k
  · exact fun k => ⟨_,_,rfl,k⟩

def follows (G : Nat) (s : Str w) := ∀ i, i < s.len → edge w G i (digit w s i)

theorem forward (ca : CA w) {T R G} (t : Tree w T) (k : OrderCode w T R)
    (p : Path w T G) : ∃ H, Desc w T R H := by
  let a := Formula.ex 3 (.ex 4 (.conj (.equal (v 2) (recordCode (v 1) (v 3) (v 4)))
    (.conj (.mem (v 2) T) (boundedAll true 5 (v 1) (boundedAll false 6 (v 3)
      (.imp (read (v 3) (v 4) (v 5) (v 6)) (graphAt G (v 5) (v 6))))))))
  let q := fun n x => ∃ b d, x = code w ⟨n,b,d⟩ ∧ belongs w T x ∧ follows w G ⟨n,b,d⟩
  obtain ⟨H,h⟩ := makeEdges w ca a (by repeat' constructor) q (by
    intro r
    simp [a,sEx,sAnd,sEq,recordCode,ep,sMem,sBL,sBA,sImp,sRead,graphAt,pairMem,
      reduceRead,q,code,follows,edge,digit])
  have agree {s u} (a : follows w G s) (b : follows w G u) (l : s.len ≤ u.len) :
      same w s.len s u := fun i hi => funEq w p.1 (a i hi) (b i (hi.trans_le l))
  refine ⟨H,?_,?_⟩
  · intro n
    obtain ⟨b,d,⟨c,m⟩,f⟩ := p.2 n
    refine ⟨_,(h _ _).mpr ⟨b,d,rfl,m,f⟩,?_⟩
    intro z hz
    obtain ⟨B,D,rfl,u,g⟩ := (h _ _).mp hz
    obtain ⟨s,e,j,_⟩ := t _ u
    have := inj w e
    subst s
    exact uniqueCode w j c rfl (agree g f le_rfl)
  · intro i x hx
    obtain ⟨b,d,rfl,m,f⟩ := (h _ _).mp hx
    refine ⟨m,?_⟩
    intro y hy
    obtain ⟨B,D,rfl,u,g⟩ := (h _ _).mp hy
    have l : i < i+1 := (w.discrete ..).mp le_rfl
    exact (k _).mpr ⟨⟨_,B,D⟩,⟨_,b,d⟩,rfl,u,m,i,l,
      fun j hj => (agree f g l.le j hj).symm,.inl rfl⟩


/-- The function s is a presentation of an internal sequence, with its
graph witnessed by G even at nonstandard indices. -/
def presents (G : Nat) (s : N → Str w) := ∀ i x, edge w G i x ↔ x = code w (s i)

def atNode (G i : Nat) (a : Formula) :=
  Formula.ex 10 (.ex 11 (.ex 12 (.conj
    (graphAt G (v i) (recordCode (v 10) (v 11) (v 12))) a)))

theorem atS {G s} (g : presents w G s) (r : Env w) (i : Nat)
    (hi : i < 10) (a : Formula) :
    S w r (atNode G i a) ↔
    S w (update (update (update r 10 (s (r i)).len) 11 (s (r i)).b) 12 (s (r i)).d) a := by
  have h (l b d : N) : edge w G (r i) (pairN w l (pairN w b d)) ↔
      l = (s (r i)).len ∧ b = (s (r i)).b ∧ d = (s (r i)).d := by
    rw [g]
    constructor
    · intro e
      have u := pInj w e
      exact ⟨u.1,pInj w u.2⟩
    · rintro ⟨rfl,rfl,rfl⟩
      rfl
  have j : i ≠ 10 := by omega
  have k : i ≠ 11 := by omega
  have m : i ≠ 12 := by omega
  unfold edge at h
  simp [atNode,sEx,sAnd,graphAt,pairMem,sMem,recordCode,ep,j,k,m,h]

def Stable (s : N → Str w) (n : N) := ∃ b d a, ∀ i, a ≤ i →
  n ≤ (s i).len ∧ same w n ⟨n,b,d⟩ (s i)

theorem stableHas (ca : CA w) {G s} (g : presents w G s) : Has w (Stable w s) := by
  let a := Formula.conj (le (v 0) (v 10)) (agrees (v 0) (v 1) (v 2) (v 11) (v 12))
  let f := Formula.ex 1 (.ex 2 (.ex 3 (.all 4 (.imp (le (v 3) (v 4)) (atNode G 4 a)))))
  apply moveHas w (ca f (by repeat' constructor) 0 (fun _ => 0))
  intro n
  simp [f,sEx,sAll,sImp,sLe,atS w g _ 4 (by decide),a,sAnd,sAgree,Stable,same,digit]

theorem digitMin (ca : CA w) {G s} (g : presents w G s) (n a : N) :
    ∃ j, a ≤ j ∧ ∀ i, a ≤ i → digit w (s j) n ≤ digit w (s i) n := by
  let p := fun x => ∃ i, a ≤ i ∧ x = digit w (s i) n
  have hp : Has w p := by
    let f := Formula.ex 3 (.conj (le (v 1) (v 3))
      (atNode G 3 (read (v 11) (v 12) (v 2) (v 0))))
    apply moveHas w (ca f (by repeat' constructor) 0 (update (fun _ => n) 1 a))
    intro x
    simp [f,sEx,sAnd,sLe,atS w g _ 3 (by decide),sRead,p,digit]
  obtain ⟨_,⟨j,hj,rfl⟩,m⟩ := leastSet w hp ⟨_,a,le_rfl,rfl⟩
  exact ⟨j,hj,fun i hi => le_of_not_gt fun e => m _ e ⟨i,hi,rfl⟩⟩

theorem persist (ca : CA w) {G s} (g : presents w G s) (n j : N)
    (step : ∀ i, j ≤ i → digit w (s (i+1)) n ≤ digit w (s i) n) :
    ∀ i, j ≤ i → digit w (s i) n ≤ digit w (s j) n := by
  let p := fun i => j ≤ i → digit w (s i) n ≤ digit w (s j) n
  have hp : Has w p := by
    let a := Formula.ex 4 (.conj (read (v 11) (v 12) (v 2) (v 4)) (le (v 4) (v 3)))
    let f := Formula.imp (le (v 1) (v 0)) (atNode G 0 a)
    apply moveHas w (ca f (by repeat' constructor) 0
      (update (update (fun _ => n) 1 j) 3 (digit w (s j) n)))
    intro x
    simp [f,sImp,sLe,atS w g _ 0 (by decide),a,sEx,sAnd,sRead,p,digit]
  apply indSet w hp
  · intro h
    rw [le_antisymm h (w.nn j)]
  · intro i ih h
    rcases h.lt_or_eq with e|e
    · have u : j ≤ i := le_of_add_le_add_right ((w.discrete ..).mpr e)
      exact (step i u).trans (ih u)
    · rw [e]


theorem stabilize (ca : CA w) {G s} (g : presents w G s)
    (down : ∀ i, prior w (s (i+1)) (s i)) : ∀ n, Stable w s n := by
  apply indSet w (stableHas w ca g)
  · exact ⟨0,0,0,fun i _ => ⟨w.nn _,fun j hj => ((w.nn j).not_gt hj).elim⟩⟩
  intro n h
  obtain ⟨b,d,a,f⟩ := h
  have inc (i : N) : i < i+1 := (w.discrete ..).mp le_rfl
  have cmp (i) (hi : a ≤ i) :
      n < (s (i+1)).len ∧ (n < (s i).len → digit w (s (i+1)) n ≤ digit w (s i) n) := by
    obtain ⟨k,hk,e,u⟩ := down i
    have l : n ≤ k := by
      by_contra! z
      have r := (f i hi).1
      have y := (u.resolve_left (z.trans_le r).ne).2
      exact y.ne (((f _ (hi.trans (inc i).le)).2 k z).symm.trans ((f i hi).2 k z))
    refine ⟨l.trans_lt hk,fun x => ?_⟩
    rcases l.lt_or_eq with v|rfl
    · exact (e n v).le
    · exact (u.resolve_left x.ne).2.le
  have long (i) (hi : a+1 ≤ i) : n < (s i).len := by
    obtain ⟨t,ht⟩ := hi
    rw [← ht,← add_assoc]
    exact (cmp _ ⟨t,rfl⟩).1
  obtain ⟨j,hj,m⟩ := digitMin w ca g n (a+1)
  have aJ := (inc a).le.trans hj
  have upper := persist w ca g n j fun i hi =>
    (cmp i (aJ.trans hi)).2 (long i (hj.trans hi))
  refine ⟨(s j).b,(s j).d,j,fun i hi =>
    ⟨(w.discrete ..).mpr (long i (hj.trans hi)),fun k hk => ?_⟩⟩
  rcases below w hk with l|rfl
  · exact ((f j aJ).2 k l).symm.trans ((f i (aJ.trans hi)).2 k l)
  · exact le_antisymm (m i (hj.trans hi)) (upper i hi)

def finalDigit (s : N → Str w) (n x : N) :=
  ∃ a, ∀ i, a ≤ i → n < (s i).len ∧ x = digit w (s i) n

theorem extractPath (ca : CA w) {T G s} (t : Tree w T) (g : presents w G s)
    (mem : ∀ i, member w T (s i)) (st : ∀ n, Stable w s n) : ∃ H, Path w T H := by
  let f := Formula.ex 3 (.all 4 (.imp (le (v 3) (v 4)) (atNode G 4
    (.conj (lt (v 1) (v 10)) (read (v 11) (v 12) (v 1) (v 2))))))
  obtain ⟨H,e⟩ := makeEdges w ca f (by repeat' constructor) (finalDigit w s) (by
    intro r
    simp [f,sEx,sAll,sImp,sLe,atS w g _ 4 (by decide),sAnd,sLt,sRead,finalDigit,digit])
  have fixed (n) : ∃ b d a, ∀ i, a ≤ i → n ≤ (s i).len ∧ same w n ⟨n,b,d⟩ (s i) := st n
  refine ⟨H,?_,?_⟩
  · intro n
    obtain ⟨b,d,a,h⟩ := fixed (n+1)
    have u : n < n+1 := (w.discrete ..).mp le_rfl
    refine ⟨entry w b d n,(e ..).mpr ⟨a,fun i hi =>
      ⟨u.trans_le (h i hi).1,(h i hi).2 n u⟩⟩,?_⟩
    intro y hy
    obtain ⟨c,k⟩ := (e ..).mp hy
    exact (k (max a c) (le_max_right ..)).2.trans
      ((h _ (le_max_left a c)).2 n u).symm
  · intro n
    obtain ⟨b,d,a,h⟩ := fixed n
    obtain ⟨u,q,_,l⟩ := t _ (mem a)
    have := inj w q
    subst u
    obtain ⟨B,D,m,r⟩ := l n (h a le_rfl).1
    refine ⟨B,D,m,fun j hj => (e ..).mpr ⟨a,fun i hi =>
      ⟨hj.trans_le (h i hi).1,?_⟩⟩⟩
    exact (r j hj).symm.trans (((h a le_rfl).2 j hj).symm.trans ((h i hi).2 j hj))

theorem backward (ca : CA w) {T R G} (t : Tree w T) (k : OrderCode w T R)
    (d : Desc w T R G) : ∃ H, Path w T H := by
  have nodes (i) : ∃ u, edge w G i (code w u) ∧ member w T u := by
    obtain ⟨x,e,_⟩ := d.1 i
    have m := (d.2 i x e).1
    obtain ⟨u,rfl,_⟩ := t x m
    exact ⟨u,e,m⟩
  let s := fun i => (nodes i).choose
  have f (i) : edge w G i (code w (s i)) ∧ member w T (s i) := (nodes i).choose_spec
  have g : presents w G s := fun i _ =>
    ⟨fun e => funEq w d.1 e (f i).1,fun e => e.symm ▸ (f i).1⟩
  apply extractPath w ca t g (fun i => (f i).2)
  apply stabilize w ca g
  intro i
  obtain ⟨u,v,e,_,_,h⟩ := (k _).mp ((d.2 i _ (f i).1).2 _ (f (i+1)).1)
  obtain ⟨x,y⟩ := pInj w e
  rwa [inj w x,inj w y]


open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub

theorem subAr (a : Arithmetic.Fm []) (τ : Nat → Nat) :
    (ofArithmetic a).subst FirstOrder.Language.Term.var τ = ofArithmetic a := by
  induction a with
  | atom r _ => exact Fin.elim0 r.val
  | _ => simp_all [ofArithmetic,Formula.subst,Formula.binder,tid]

theorem subPath (j : Nat) : (path 0 2).instSet 2 j = path 0 j := by
  simp [path,totalGraph,functionOn,graphAt,pairMem,node,canonical,agrees,RMRecords.read,residue,
    division,boundedAll,boundedEx,TwoSort.comparison,le,lt,Formula.instSet,
    Formula.ex,Formula.conj,Formula.subst,Formula.binder,tid,subAr]

theorem subDesc (j : Nat) : (descending 0 1 2).instSet 2 j = descending 0 1 j := by
  simp [descending,totalGraph,functionOn,graphAt,pairMem,Formula.instSet,
    Formula.ex,Formula.conj,Formula.subst,Formula.binder,tid]

theorem derive {a : Formula} (h : ∀ W : Full ACA0, ∀ r, S W.toWorld r a) :
    Derives ACA0 a :=
  RMLogic.specializeClosure (viaFull Set.subset_union_left h)

theorem linearization : Expected.linearization := by
  constructor
  · apply derive
    intro W r
    apply (sCollect W r 0 1 (RMKleeneBrouwer.comparison 0) (by decide)).mpr
    exact ofScheme W (C := Formula.IsArithmetic) Set.subset_union_right _ (by repeat' constructor) 0 r
  apply derive
  intro W r
  let V := W.toWorld
  have ca : CA V := ofScheme W (C := Formula.IsArithmetic) Set.subset_union_right
  rw [sImp,sTree,sImp,sKB,sAnd,sAnd,sIff,sIff,wellOrder,sAnd,sNeg,sNeg]
  intro t k
  have l := linear V ca r t k
  have e : S V r (.exSet 2 (path 0 2)) ↔ S V r (.exSet 2 (descending 0 1 2)) := by
    simp only [V,sExistsSet W,subPath,subDesc,sPath,sDesc]
    exact ⟨fun ⟨_,p⟩ => forward V ca t k p, fun ⟨_,d⟩ => backward V ca t k d⟩
  exact ⟨l,e,⟨fun h => mt e.mp h.2,fun h => ⟨l,mt e.mpr h⟩⟩⟩

end
end PC2D1.FND05.RMKleeneBrouwer

