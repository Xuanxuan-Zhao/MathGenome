import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMATRtoSep
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_11

/-! # ATR₀ proves analytic separation (FND05-D03-12, forward implication)

Use full Henkin worlds throughout, so every path, tree family, history and
separator is witnessed by a set name. Model numbers include nonstandard
lengths. The state of the recursion is the canonical record for the input
followed by paired digits. Two arithmetic relations tabulate the available
left moves and all matching joint children before the recursion starts.

For a fixed path on either side, the wrong bit defines an arithmetic set
of positions compatible with that path. Every such position has a child
in the same set. The internal least-search construction in RMWellOrder
then produces a descending graph, contradicting the KB test. -/

namespace PC2D1.FND05.RMATRtoSep
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMProjection Function RMTrees
open RMAnalyticTree RMLogic.Derivation
open RMKleeneBrouwer (Str Tree Graph Path Desc OrderCode prior digit member)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Interface
def separationInstance := RMATRtoSep.separationInstance
def analyticSeparation := RMATRtoSep.analyticSeparation
end Interface

variable {w : World}
local notation "M" => World.Num w
local notation "R" => Env w

theorem satNot (r : R) (τ : Nat → Nat) (a : Formula) :
    Sat w a.neg τ r ↔ ¬ Sat w a τ r := sNeg ..
theorem satOr (r : R) (τ : Nat → Nat) (a b : Formula) :
    Sat w (.disj a b) τ r ↔ Sat w a τ r ∨ Sat w b τ r := sOr ..

/-- Extend the set-valuation lemma to theories before ACA has been derived. -/
theorem existsSat {T} (W : Full T) (r : Env W.toWorld) (τ : Nat → Nat) (i : Nat) (a : Formula) :
    Sat W.toWorld (.exSet i a) τ r ↔ ∃ j, Sat W.toWorld a (update τ i j) r := by
  let s := (a.fs.erase i).image τ
  let k := Formula.binder i s
  have hk : k ∉ s := by
    unfold k Formula.binder
    split
    · exact fun h => lt_irrefl _ (freshGt _ _ h)
    · assumption
  change S _ _ (.exSet k (a.subst v (update τ i k))) ↔ _
  rw [sExistsSet]
  refine exists_congr fun j => W.alpha (substCongr _ _ _ _ _ _ ?_ (by intros; rfl) (by intros; rfl))
  refine (substComp ..).trans (substCongr _ _ _ _ _ _ rfl (by intros; rfl) ?_)
  intro z hz
  by_cases h : z = i
  · simp [h]
  have ne : τ z ≠ k := fun e => hk (Finset.mem_image.mpr ⟨z,Finset.mem_erase.mpr ⟨h,hz⟩,e⟩)
  simp [h,ne]

theorem satLinear (r : R) (τ : Nat → Nat) (f g : Nat) :
    Sat w (linearOrder f g) τ r ↔ S w r (linearOrder (τ f) (τ g)) := by
  simp only [linearOrder,pairMem,satAnd,satAll,satImp,satEx,satEq,satMem,satNot,satOr,
    sAnd,sAll,sImp,sEx,sEq,sMem,sNeg,sOr]

theorem satDesc (r : R) (τ : Nat → Nat) (f g j : Nat) :
    Sat w (descending f g j) τ r ↔ Desc w (τ f) (τ g) (τ j) := by
  apply Iff.trans _ (RMKleeneBrouwer.sDesc w r (τ f) (τ g) (τ j))
  simp only [descending,totalGraph,functionOn,graphAt,pairMem,satAnd,satAll,satImp,
    satEx,satEq,satMem,sAnd,sAll,sImp,sEx,sEq,sMem]

def WO (w : World) (f g : Nat) :=
  (∀ r, S w r (linearOrder f g)) ∧ ¬ ∃ j, Desc w f g j

theorem satWO {T} (W : Full T) (r : Env W.toWorld) (τ : Nat → Nat) (f g : Nat)
    (h : WO W.toWorld (τ f) (τ g)) : Sat W.toWorld (wellOrder f g) τ r := by
  have a : f ≠ max f g + 1 := by omega
  have b : g ≠ max f g + 1 := by omega
  simp only [wellOrder,satAnd,satLinear,satNot,existsSat W,satDesc,update_self,
    update_of_ne a,update_of_ne b]
  exact ⟨h.1 r,h.2⟩

def Earlier (w : World) (g H Z : Nat) (x : w.Num) :=
  ∀ z, belongs w Z z ↔ belongs w H z ∧ ∃ y m, z = pairN w y m ∧ edge w g y x

theorem satHistory (r : R) (τ : Nat → Nat) (g H Z a : Nat) :
    Sat w (RMTrees.history g H Z a) τ r ↔ Earlier w (τ g) (τ H) (τ Z) (r a) := by
  simp [RMTrees.history,satAll,satIff,satMem,satAnd,satEx,satEq,pairMem,ep,Earlier,edge]

theorem recurse (W : Full ATR0) (f g : Nat) (h : WO W.toWorld f g)
    (r : Env W.toWorld) (a m Z : Nat) (θ : Formula) (ne : a ≠ m) (ar : θ.IsArithmetic) :
    ∃ H, ∀ x, belongs W.toWorld f x → ∃ j, Earlier W.toWorld g H j x ∧
      ∀ y, edge W.toWorld H x y ↔ Sat W.toWorld θ (update id Z j) (update (update r a x) m y) := by
  let F := fresh (insert Z θ.fs)
  let τ := update (update id F f) (F+1) g
  have d : Proves ATR0 (atrInstance a m Z θ) :=
    ⟨.premise _ (Or.inr ⟨a,m,Z,θ,ne,ar,rfl⟩)⟩
  unfold atrInstance at d
  have s := W.valid (RMLogic.parameters (rep W.toWorld ∘ r) id
    (RMLogic.parameters v τ (RMLogic.specializeClosure d)))
  change Sat W.toWorld _ τ r at s
  rw [satImp] at s
  have l : WO W.toWorld (τ F) (τ (F+1)) := by simp [τ,h]
  obtain ⟨H,t⟩ := (existsSat W ..).mp (s (satWO W _ _ _ _ l))
  have k := (satAnd ..).mp t |>.2
  have z : Z < F := freshGt _ _ (by simp)
  have e (i) (hi : i ∈ θ.fs) : i < F := freshGt _ _ (by simp [hi])
  simp only [satAll,satImp,satMem,existsSat W,satAnd,satHistory,satIff,column,pairMem,ep,ev,
    update_self] at k
  simp only [← show F = fresh (insert Z θ.fs) from rfl] at k
  refine ⟨H,fun x hx => ?_⟩
  obtain ⟨j,hj,b⟩ := k x (by simp [τ,hx])
  refine ⟨j,?_,fun y => ?_⟩
  · simpa [τ,show F+1 ≠ Z by omega,show F+2 ≠ Z by omega] using hj
  have u := b y
  have eq : (θ.subst v (update (update τ (F+2) H) Z j)).Alpha (θ.subst v (update id Z j)) := by
    refine substCongr _ _ _ _ _ _ rfl (by intros; rfl) ?_
    intro i hi
    have := e i hi
    by_cases hz : i = Z <;> simp [τ,hz,this.ne,show i ≠ F+1 by omega,show i ≠ F+2 by omega]
  apply Iff.trans _ (W.alpha (substCongr _ _ _ _ _ _ eq (by intros; rfl) (by intros; rfl)))
  simpa [edge,ne,show F+2 ≠ Z by omega] using! u

theorem onePoint (W : Full ATR0) : CA W.toWorld := by
  let V := W.toWorld
  obtain ⟨f,hf⟩ := boundedCA W (Formula.equal (v 0) Arithmetic.zero) (.equal ..) 0 (fun _ => 0)
  obtain ⟨g,hg⟩ := boundedCA W (Formula.equal (v 0) (v 0)).neg (.neg (.equal ..)) 0 (fun _ => 0)
  simp [sNeg,sEq] at hf hg
  have wo : WO W.toWorld f g := by
    constructor
    · intro r
      simp [linearOrder,pairMem,sAnd,sAll,sImp,sEx,sMem,sEq,sNeg,sOr,hf,hg]
    rintro ⟨j,h,k⟩
    obtain ⟨x,e,_⟩ := h 0
    obtain ⟨y,d,_⟩ := h (0+1)
    exact hg _ ((k _ _ e).2 _ d)
  intro θ ar m r
  let a := fresh (insert m θ.fv)
  have ma : m < a := freshGt _ _ (by simp)
  have ha : a ∉ θ.fv := fun h => lt_irrefl a (freshGt _ _ (Finset.mem_insert_of_mem h))
  obtain ⟨H,k⟩ := recurse W f g wo r a m (fresh θ.fs) θ ma.ne' ar
  obtain ⟨j,_,e⟩ := k 0 ((hf _).mpr rfl)
  apply moveHas _ (boundedCA W (.mem (RM.pair Arithmetic.zero (v 0)) H) (.mem ..) 0 r)
  intro y
  simp only [sMem,ep,ez,ev,update_self]
  refine (e y).trans ((satFixed _ ?_).trans ?_)
  · intro i hi
    exact update_of_ne (freshGt _ _ hi).ne _ _
  rw [update_comm ma.ne']
  exact sIdle _ _ ha _

theorem comprehensionFromATR : Expected.comprehensionFromATR := by
  rintro s (h|h)
  · exact ⟨.premise _ (.inl h)⟩
  exact toScheme (C := Formula.IsArithmetic) Set.subset_union_left onePoint s h

theorem wellFoundedKB (W : Full ATR0) {f : Nat} (t : Tree W.toWorld f)
    (no : ∀ j, ¬ Path W.toWorld f j) :
    ∃ g, OrderCode W.toWorld f g ∧ WO W.toWorld f g := by
  let V := W.toWorld
  let r : Env V := fun _ => 0
  have ca := onePoint W
  obtain ⟨g,h⟩ := ca (RMKleeneBrouwer.comparison f) (by repeat' constructor) 0 r
  have k : OrderCode V f g := by
    apply (RMKleeneBrouwer.sKB V r f g).mp
    simp only [RMKleeneBrouwer.kb,sAll,sIff,sMem,ev,update_self]
    exact h
  refine ⟨g,k,fun ρ => RMKleeneBrouwer.linear V ca ρ t k,?_⟩
  rintro ⟨j,d⟩
  obtain ⟨u,p⟩ := RMKleeneBrouwer.backward V ca t k d
  exact no u p

/-- A nonempty arithmetic invariant admitting a smaller next position
would yield an internal descending graph by the RCA search theorem. -/
theorem noSearch (W : Full ATR0) {f g} (wo : WO W.toWorld f g)
    {P : W.toWorld.Num → Prop} (hp : Has W.toWorld P)
    (sub : ∀ x, P x → belongs W.toWorld f x)
    (step : ∀ x, P x → ∃ y, P y ∧ edge W.toWorld g y x) : ¬ ∃ x, P x := by
  obtain ⟨u,hu⟩ := hp
  let τ : Nat → Nat := fun i => if i = 0 then f else if i = 1 then g else u
  let r : Env W.toWorld := fun _ => 0
  have k : Sat W.toWorld (.imp (RMWellOrder.leastProperty 0 1 3).neg
      (Formula.allSet 2 (descending 0 1 2).neg).neg) τ r :=
    W.toWorld.satProof _ (RMLogic.parameters v τ RMWellOrder.fromBad)
  change Sat _ (.imp _ (.exSet 2 (descending 0 1 2))) _ _ at k
  rw [satImp,existsSat W] at k
  intro ex
  apply wo.2
  have bad : ¬ Sat W.toWorld (RMWellOrder.leastProperty 0 1 3) τ r := by
    simp only [RMWellOrder.leastProperty,satImp,satAnd,satAll,satEx,satMem,satNot,
      pairMem,ep,ev,update_self,update_of_ne (by decide : (0:Nat) ≠ 1)]
    change ¬ (( (∀ x, belongs _ u x → belongs _ f x) ∧ (∃ x, belongs _ u x)) →
      ∃ x, belongs _ u x ∧ ∀ y, belongs _ u y → ¬ edge _ g y x)
    simp only [hu]
    intro h
    obtain ⟨x,a,b⟩ := h ⟨sub,ex⟩
    obtain ⟨y,c,d⟩ := step x a
    exact b y c d
  obtain ⟨j,d⟩ := k ((satNot ..).mpr bad)
  exact ⟨j,(satDesc ..).mp d⟩

abbrev sc (s : Str w) := RMKleeneBrouwer.code w s
def canonicalS (s : Str w) := Canon s.len s.b s.d
def agreesTo (l : M) (s t : Str w) := ∀ i, i < l → digit w s i = digit w t i
def child (s t : Str w) := t.len = s.len+1 ∧ agreesTo s.len s t
def inside (A : Nat) (n : M) (s : Str w) := edge w A n (sc s)
def follows (j : Nat) (s : Str w) := ∀ i, i < s.len → edge w j i (digit w s i)
def empty (w : World) : Str w := ⟨0,0,0⟩

theorem weakCanon {s : Str w} (h : canonicalS s) : RMKleeneBrouwer.canon w s :=
  fun b _ d _ => h b d

theorem unique {s t : Str w} (h : canonicalS s) (k : canonicalS t)
    (l : s.len = t.len) (a : agreesTo s.len s t) : s = t :=
  RMKleeneBrouwer.inj w (RMKleeneBrouwer.uniqueCode w (weakCanon h) (weakCanon k) l a)

def Branch (A : Nat) (n : M) (j : Nat) := Graph w j ∧
  ∀ l, ∃ s : Str w, s.len = l ∧ inside A n s ∧ follows j s

structure Family (w : World) (A : Nat) : Prop where
  root : ∀ n : w.Num, inside A n (empty w)
  canon : ∀ {n : w.Num} {s}, inside A n s → canonicalS s
  cut : ∀ {n : w.Num} {s}, inside A n s → ∀ l, l ≤ s.len →
    ∃ t, t.len = l ∧ inside A n t ∧ agreesTo l s t

theorem represent (W : Full ATR0) (r : Env W.toWorld) (x : Nat) (p : Formula) (hp : Analytic p) :
    ∃ A, Family W.toWorld A ∧ ∀ n, S W.toWorld (update r x n) p ↔ ∃ j, Branch A n j := by
  let U : Full ACA0 := ⟨W.toWorld,fun d => W.valid (RMLogic.compose comprehensionFromATR d),W.sets⟩
  have ca := onePoint W
  obtain ⟨c⟩ := searchExists U p hp
  obtain ⟨A,h⟩ := family ca c r x
  have mem (n) (s : Str W.toWorld) : inside A n s ↔
      Canon s.len s.b s.d ∧ Good c (update r x n) s.len s.b s.d :=
    (h n _).trans (memberCode ..)
  have can {n s} (e : inside A (w := W.toWorld) n s) : canonicalS s := ((mem n s).mp e).1
  refine ⟨A,⟨fun n => (mem n _).mpr ⟨rootCanon _,Or.inl rfl⟩,can,?_⟩,?_⟩
  · intro n s hs l le
    obtain ⟨T,t⟩ := columnOf ca A n
    have k := treeOf ca c (update r x n) id T (fun z => (t z).trans (h n z))
    obtain ⟨a,b,d,e,_,cut⟩ := (satTree ..).mp k _ ((t _).mpr hs)
    have eq : s = ⟨a,b,d⟩ := RMKleeneBrouwer.inj _ e
    subst s
    obtain ⟨u,v,⟨_,m⟩,f⟩ := cut l le
    exact ⟨⟨l,u,v⟩,rfl,(t _).mp m,f⟩
  intro n
  obtain ⟨T,t⟩ := columnOf ca A n
  let ρ := update r x n
  have col (z) := (t z).trans (h n z)
  rw [← satFixed (τ := id) _ (fun _ _ => rfl)]
  constructor
  · intro a
    obtain ⟨j,k⟩ := RMAnalyticTree.forward ca c ρ id T (T+1) (by omega) col a
    simp only [satPath,update_self,update_of_ne (by omega : T ≠ T+1),id_eq,t] at k
    refine ⟨j,k.1,fun l => ?_⟩
    obtain ⟨b,d,⟨_,e⟩,m⟩ := k.2 l
    exact ⟨⟨l,b,d⟩,rfl,e,m⟩
  rintro ⟨j,g,b⟩
  apply RMAnalyticTree.backward c ρ id T j col
  rw [satPath]
  refine ⟨g,fun l => ?_⟩
  obtain ⟨⟨k,u,v⟩,rfl,e,m⟩ := b l
  exact ⟨u,v,⟨can e,(t _).mpr e⟩,m⟩

theorem nextAlong {A j} {n : M} (a : Branch A n j) {s : Str w} (f : follows j s) :
    ∃ u, inside A n u ∧ child s u ∧ follows j u := by
  obtain ⟨u,l,e,g⟩ := a.2 (s.len+1)
  refine ⟨u,e,⟨l,fun i h => RMKleeneBrouwer.funEq w a.1 (f i h) (g i ?_)⟩,g⟩
  rw [l]
  exact lt_trans h ((w.discrete ..).mp le_rfl)

theorem casesNum (x : M) : x = 0 ∨ ∃ y, x = y+1 := by
  rcases (w.nn x).eq_or_lt with e|l
  · exact .inl e.symm
  obtain ⟨y,h⟩ := w.diff (w.oneLe l)
  exact .inr ⟨y,h.symm.trans (add_comm ..)⟩

def sync (n : M) (s t p : Str w) :=
  canonicalS p ∧ s.len = t.len ∧ p.len = s.len+1 ∧ digit w p 0 = n ∧
  ∀ i, i < s.len → digit w p (i+1) = pairN w (digit w s i) (digit w t i)

def position (A B : Nat) (n : M) (s t p : Str w) :=
  inside A n s ∧ inside B n t ∧ sync n s t p

def domain (A B : Nat) (x : M) :=
  x = sc (empty w) ∨ ∃ n s t p, x = sc p ∧ position A B n s t p

theorem syncUnique {A B} (a : Family w A) (b : Family w B)
    {n m : M} {s t p u v q : Str w} (h : position A B n s t p)
    (k : position A B m u v q) (e : sc p = sc q) : n = m ∧ s = u ∧ t = v := by
  have eq := RMKleeneBrouwer.inj w e
  subst q
  obtain ⟨hs,ht,_,l,z,r,d⟩ := h
  obtain ⟨hu,hv,_,l',z',r',d'⟩ := k
  have len := add_right_cancel (z.symm.trans z')
  have agree (i) (hi : i < s.len) := pInj w ((d i hi).symm.trans (d' i (len ▸ hi)))
  exact ⟨r.symm.trans r',unique (a.canon hs) (a.canon hu) len (fun i h => (agree i h).1),
    unique (b.canon ht) (b.canon hv) (l.symm.trans (len.trans l'))
      (fun i h => (agree i (l.symm ▸ h)).2)⟩

theorem syncPrefix {n : M} {s t p u v q : Str w} (h : sync n s t p)
    (k : sync n u v q) (l : s.len ≤ u.len) (e : agreesTo s.len s u)
    (f : agreesTo t.len t v) : agreesTo p.len p q := by
  intro i hi
  rcases casesNum i with rfl|⟨j,rfl⟩
  · exact h.2.2.2.1.trans k.2.2.2.1.symm
  rw [h.2.2.1] at hi
  have g : j < s.len := by simpa using hi
  rw [h.2.2.2.2 j g,k.2.2.2.2 j (g.trans_le l),e j g,f j (h.2.1 ▸ g)]

/-- Quantify over three model numbers, without assuming standard length. -/
theorem exStr {B : R → Str w → Prop}
    (h : DefP (w := w) (fun r => B (shift (shift (shift r))) ⟨r 2,r 1,r 0⟩)) :
    DefP (fun r => ∃ s, B r s) := by
  apply DefP.congr (P := fun r => ∃ l b d, B r ⟨l,b,d⟩)
  · apply dex
    apply dex
    apply dex
    exact h
  exact fun r => (RMKleeneBrouwer.strEx w (B r)).symm

local macro "defineRelations" : tactic => `(tactic|
  repeat' first
    | assumption
    | apply DefP.and
    | apply DefP.or
    | apply DefP.neg
    | apply DefP.imp
    | apply exStr
    | apply dex
    | apply dall
    | apply DefF.mem
    | apply DefF.eq
    | apply DefF.lt
    | apply DefF.le
    | apply DefF.pair
    | apply DefF.read
    | apply DefF.add
    | apply dv
    | apply DefF.up
    | apply dcst; assumption)

theorem makeSync (ca : CA w) (n : M) (s t : Str w) (l : s.len = t.len) :
    ∃ p, sync n s t p := by
  let P := fun k : M => ∃ b d, entry w b d 0 = n ∧
    ∀ i, i < k → entry w b d (i+1) = pairN w (digit w s i) (digit w t i)
  have all : ∀ k, P k := by
    apply indCA ca (A := P)
    · unfold P digit
      defineRelations
    · obtain ⟨b,d,_,e⟩ := RMGraphs.push w 0 0 0 n
      exact ⟨b,d,e,fun i h => ((w.nn i).not_gt h).elim⟩
    rintro k ⟨b,d,e,f⟩
    obtain ⟨u,v,g,h⟩ := RMGraphs.push w b d (k+1) (pairN w (digit w s k) (digit w t k))
    refine ⟨u,v,(g 0 (lt_of_le_of_lt (w.nn k) ((w.discrete ..).mp le_rfl))).trans e,?_⟩
    intro i hi
    rcases below w hi with a|rfl
    · exact (g _ (by simpa using a)).trans (f i a)
    exact h
  obtain ⟨b,d,e,f⟩ := all s.len
  obtain ⟨u,v,c,g⟩ := canonExists ca (s.len+1) b d
  exact ⟨⟨_,u,v⟩,c,l,rfl,(g 0 (lt_of_le_of_lt (w.nn _) ((w.discrete ..).mp le_rfl))).symm.trans e,
    fun i hi => (g (i+1) (by simpa using hi)).symm.trans (f i hi)⟩

theorem treeDomain (ca : CA w) {A B F} (a : Family w A) (b : Family w B)
    (m : ∀ x, belongs w F x ↔ domain A B x) : Tree w F := by
  have root : member w F (empty w) := (m _).mpr (.inl rfl)
  intro x hx
  rcases (m x).mp hx with rfl|⟨n,s,t,p,rfl,hs,ht,h⟩
  · refine ⟨empty w,rfl,weakCanon (rootCanon w),fun i hi => ?_⟩
    have e : i = 0 := le_antisymm hi (w.nn _)
    subst i
    exact ⟨0,0,⟨weakCanon (rootCanon w),root⟩,fun _ _ => rfl⟩
  refine ⟨p,rfl,weakCanon h.1,fun i hi => ?_⟩
  rcases casesNum i with rfl|⟨j,rfl⟩
  · exact ⟨0,0,⟨weakCanon (rootCanon w),root⟩,fun k e => ((w.nn k).not_gt e).elim⟩
  rw [h.2.2.1] at hi
  have le : j ≤ s.len := by simpa using hi
  obtain ⟨u,lu,hu,eu⟩ := a.cut hs j le
  obtain ⟨v,lv,hv,ev'⟩ := b.cut ht j (h.2.1 ▸ le)
  obtain ⟨q,k⟩ := makeSync ca n u v (lu.trans lv.symm)
  have e := syncPrefix k h (lu ▸ le) (fun i g => (eu i (lu ▸ g)).symm)
    (fun i g => (ev' i (lv ▸ g)).symm)
  have mq : member w F q := (m _).mpr (.inr ⟨n,u,v,q,rfl,hu,hv,k⟩)
  have eq : q.len = j+1 := by rw [k.2.2.1,lu]
  have r : Str.mk (w := w) (j+1) q.b q.d = q := by rw [← eq]
  refine ⟨q.b,q.d,?_⟩
  rw [r]
  exact ⟨⟨weakCanon k.1,mq⟩,fun i g => (e i (eq.symm ▸ g)).symm⟩

theorem splitPath (ca : CA w) {A B F} (m : ∀ x, belongs w F x ↔ domain A B x)
    {j} (p : Path w F j) : ∃ n : M, ∃ u v, Branch A n u ∧ Branch B n v := by
  choose f hf kf using p.1
  have int : Internal f := internalOf (j := j) (fun i y =>
    ⟨kf i y,fun e => e.symm ▸ hf i⟩)
  have left : Internal (w := w) (fun i => pack (fun x _ => x) (f (i+1))) := fun i h =>
    packD ca (a := fun _ x _ => x) (fun _ _ _ e _ => e) (int _ (h.add (dcst ca 1)))
  have right : Internal (w := w) (fun i => pack (fun _ y => y) (f (i+1))) := fun i h =>
    packD ca (a := fun _ _ y => y) (fun _ _ _ _ e => e) (int _ (h.add (dcst ca 1)))
  obtain ⟨u,hu⟩ := graphOf ca left
  obtain ⟨v,hv⟩ := graphOf ca right
  have graph {g} {a : M → M} (h : ∀ i y, edge w g i y ↔ y = a i) : Graph w g :=
    fun i => ⟨_,(h _ _).mpr rfl,fun _ e => (h ..).mp e⟩
  have levels (l : M) : ∃ s t : Str w, s.len = l ∧ t.len = l ∧ inside A (f 0) s ∧
      inside B (f 0) t ∧ follows u s ∧ follows v t := by
    obtain ⟨b,d,⟨_,e⟩,g⟩ := p.2 (l+1)
    let q : Str w := ⟨l+1,b,d⟩
    have pos : 0 < l+1 := lt_of_le_of_lt (w.nn _) ((w.discrete ..).mp le_rfl)
    rcases (m (sc q)).mp e with eq|⟨n,s,t,z,eq,a,c,_,l',r,h,k⟩
    · exact (pos.ne' (congrArg Str.len (RMKleeneBrouwer.inj w eq))).elim
    have eq' : q = z := RMKleeneBrouwer.inj w eq
    subst z
    have len : s.len = l := add_right_cancel r.symm
    have first : n = f 0 := h.symm.trans (kf _ _ (g 0 pos))
    clear h
    subst n
    have dig (i) (hi : i < l) : f (i+1) = pairN w (digit w s i) (digit w t i) :=
      (kf _ _ (g (i+1) (by simpa using hi))).symm.trans (k i (len.symm ▸ hi))
    refine ⟨s,t,len,l'.symm.trans len,a,c,fun i hi => (hu ..).mpr ?_,fun i hi => (hv ..).mpr ?_⟩
    · rw [dig i (len ▸ hi),packAt]
    · rw [dig i ((l'.symm.trans len) ▸ hi),packAt]
  refine ⟨f 0,u,v,⟨graph hu,fun l => ?_⟩,graph hv,fun l => ?_⟩
  · obtain ⟨s,_,e,_,h,_,g,_⟩ := levels l
    exact ⟨s,e,h,g⟩
  obtain ⟨_,t,_,e,_,h,_,g⟩ := levels l
  exact ⟨t,e,h,g⟩

theorem domainSet (ca : CA w) (A B : Nat) : Has w (domain A B) := by
  apply hasOf ca
  unfold domain position inside sync canonicalS Canon Agree RMAnalyticTree.code sc RMKleeneBrouwer.code edge digit empty
  defineRelations

def tag (n : M) (s t p : Str w) := pairN w n (pairN w (sc s) (pairN w (sc t) (sc p)))

theorem positionSet (ca : CA w) (A B : Nat) :
    ∃ J, ∀ (n : M) s t p, belongs w J (tag n s t p) ↔ position A B n s t p := by
  let P := fun x : M => ∃ n s t p, x = tag n s t p ∧ position A B n s t p
  have h : Has w P := by
    apply hasOf ca
    unfold P tag position inside sync canonicalS Canon Agree RMAnalyticTree.code sc RMKleeneBrouwer.code edge digit
    defineRelations
  obtain ⟨J,k⟩ := h
  refine ⟨J,fun n s t p => (k _).trans ⟨?_,fun e => ⟨n,s,t,p,rfl,e⟩⟩⟩
  rintro ⟨m,u,v,q,e,h⟩
  obtain ⟨rfl,f⟩ := pInj w e
  obtain ⟨i,g⟩ := pInj w f
  obtain ⟨j,l⟩ := pInj w g
  rwa [RMKleeneBrouwer.inj w i,RMKleeneBrouwer.inj w j,RMKleeneBrouwer.inj w l]

def move (A B : Nat) (x i : M) := ∃ n s t p, x = sc p ∧ position A B n s t p ∧
  ∃ u, inside A n u ∧ child s u ∧ digit w u s.len = i

def reply (A B : Nat) (x i y : M) := ∃ n s t p, x = sc p ∧ position A B n s t p ∧
  ∃ u v q, y = sc q ∧ position A B n u v q ∧ child s u ∧ child t v ∧ digit w u s.len = i

theorem binarySet (ca : CA w) (P : M → M → Prop)
    (h : DefP (w := w) (fun r => P (r 1) (r 0))) :
    ∃ L, ∀ x i, edge w L x i ↔ P x i := by
  obtain ⟨L,k⟩ := hasOf ca (A := fun z => ∃ x i, z = pairN w x i ∧ P x i) (by
    apply dex
    apply dex
    exact ((dv 2).eq ((dv 1).pair (dv 0))).and h)
  refine ⟨L,fun x i => (k _).trans ⟨?_,fun e => ⟨x,i,rfl,e⟩⟩⟩
  rintro ⟨u,v,e,h⟩
  obtain ⟨rfl,rfl⟩ := pInj w e
  exact h

theorem moveSet (ca : CA w) (A B : Nat) :
    ∃ L, ∀ x i, edge w L x i ↔ move A B x i := by
  obtain ⟨J,k⟩ := positionSet ca A B
  apply binarySet ca
  simp only [move,← k,tag,inside,edge,sc,RMKleeneBrouwer.code,child,agreesTo,digit]
  defineRelations

theorem replySet (ca : CA w) (A B : Nat) :
    ∃ C, ∀ x i y, edge w C (pairN w x i) y ↔ reply A B x i y := by
  let P := fun z y : M => ∃ x i, z = pairN w x i ∧ reply A B x i y
  obtain ⟨J,k⟩ := positionSet ca A B
  obtain ⟨C,h⟩ := binarySet ca P (by
    simp only [P,reply,← k,tag,sc,RMKleeneBrouwer.code,child,agreesTo,digit]
    defineRelations)
  refine ⟨C,fun x i y => (h _ _).trans ⟨?_,fun e => ⟨x,i,rfl,e⟩⟩⟩
  rintro ⟨u,v,e,d⟩
  obtain ⟨rfl,rfl⟩ := pInj w e
  exact d

def Field (w : World) (A B F : Nat) := ∀ x, belongs w F x ↔ domain A B x

theorem earlierReply {A B F g} (m : Field w A B F) (k : OrderCode w F g)
    {x i y : M} (h : reply A B x i y) : edge w g y x := by
  obtain ⟨n,s,t,p,rfl,h,u,v,q,rfl,d,l,r,_⟩ := h
  have le : s.len < u.len := by rw [l.1]; exact (w.discrete ..).mp le_rfl
  have z : p.len < q.len := by rw [h.2.2.2.2.1,d.2.2.2.2.1]; simpa using le
  have e := syncPrefix h.2.2 d.2.2 le.le l.2 r.2
  exact (k _).mpr ⟨q,p,rfl,(m _).mpr (.inr ⟨n,u,v,q,rfl,d⟩),
    (m _).mpr (.inr ⟨n,s,t,p,rfl,h⟩),p.len,z,(fun j a => (e j a).symm),.inl rfl⟩

def bitFormula (L C Z : Nat) : Formula :=
  .conj (.equal (v 1) Arithmetic.zero) (.ex 2
    (.conj (pairMem L (v 0) (v 2)) (.all 3
      (.imp (pairMem C (RM.pair (v 0) (v 2)) (v 3))
        (pairMem Z (v 3) Arithmetic.zero)))))

def wins (H : Nat) (x : M) := edge w H x 0
def Equation (w : World) (A B F H : Nat) :=
  ∀ x, belongs w F x → (wins H x ↔ ∃ i, move A B x i ∧ ∀ y, reply A B x i y → wins H y)

theorem bitsExist (W : Full ATR0) {A B F g} (m : Field W.toWorld A B F)
    (k : OrderCode W.toWorld F g) (wo : WO W.toWorld F g) :
    ∃ H, Equation W.toWorld A B F H := by
  obtain ⟨L,l⟩ := moveSet (onePoint W) A B
  obtain ⟨C,c⟩ := replySet (onePoint W) A B
  let Z := max L C + 1
  have ln : L ≠ Z := by unfold Z; omega
  have cn : C ≠ Z := by unfold Z; omega
  obtain ⟨H,h⟩ := recurse W F g wo (fun _ => 0) 0 1 Z (bitFormula L C Z)
    (by decide) (by repeat' constructor)
  refine ⟨H,fun x hx => ?_⟩
  obtain ⟨j,d,e⟩ := h x hx
  apply (e 0).trans
  unfold edge at l c
  simp [bitFormula,satAnd,satEq,satEx,satMem,satAll,satImp,pairMem,ep,ln,cn,l,c]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro r
  exact (d _).trans ⟨And.left,fun b => ⟨b,y,0,rfl,earlierReply m k r⟩⟩

def losing (A B H j : Nat) (n x : M) :=
  ∃ s t p, x = sc p ∧ position A B n s t p ∧ follows j s ∧ ¬ wins H x

def winning (A B H j : Nat) (n x : M) :=
  ∃ s t p, x = sc p ∧ position A B n s t p ∧ follows j t ∧ wins H x

theorem losingSet (ca : CA w) (A B H j : Nat) (n : M) : Has w (losing A B H j n) := by
  obtain ⟨J,k⟩ := positionSet ca A B
  apply hasOf ca
  simp only [losing,← k,tag,sc,RMKleeneBrouwer.code,follows,digit,wins,edge]
  defineRelations

theorem winningSet (ca : CA w) (A B H j : Nat) (n : M) : Has w (winning A B H j n) := by
  obtain ⟨J,k⟩ := positionSet ca A B
  apply hasOf ca
  simp only [winning,← k,tag,sc,RMKleeneBrouwer.code,follows,digit,wins,edge]
  defineRelations

theorem followChild {s u v : Str w} {j} (f : follows j s) (k : follows j u)
    (l : child s v) (a : child s u) (e : digit w v s.len = digit w u s.len) :
    follows j v := by
  intro i hi
  rw [l.1] at hi
  rcases below w hi with g|rfl
  · rw [← l.2 i g]
    exact f i g
  rw [e]
  exact k _ (by rw [a.1]; exact (w.discrete ..).mp le_rfl)

theorem leftStep {A B F H j} (a : Family w A) (b : Family w B)
    (m : Field w A B F) (eq : Equation w A B F H)
    {n : M} (path : Branch A n j) {x : M} (bad : losing A B H j n x) :
    ∃ i y, reply A B x i y ∧ losing A B H j n y := by
  obtain ⟨s,t,p,rfl,h,f,k⟩ := bad
  obtain ⟨u,hu,l,g⟩ := nextAlong path f
  let i := digit w u s.len
  have moveI : move A B (sc p) i := ⟨n,s,t,p,rfl,h,u,hu,l,rfl⟩
  have fail : ¬ ∀ y, reply A B (sc p) i y → wins H y :=
    fun z => k ((eq _ ((m _).mpr (.inr ⟨n,s,t,p,rfl,h⟩))).mpr ⟨i,moveI,z⟩)
  obtain ⟨y,r,d⟩ := not_forall.mp fail |>.imp fun y hy => not_imp.mp hy
  refine ⟨i,y,r,?_⟩
  obtain ⟨n',s',t',p',e,h',v,z,q,rfl,c,o,_,digitEq⟩ := r
  obtain ⟨rfl,rfl,rfl⟩ := syncUnique a b h h' e
  exact ⟨v,z,q,rfl,c,followChild f g o l digitEq,d⟩

theorem rightStep (ca : CA w) {A B F H j} (a : Family w A) (b : Family w B)
    (m : Field w A B F) (eq : Equation w A B F H)
    {n : M} (path : Branch B n j) {x : M} (bad : winning A B H j n x) :
    ∃ i y, reply A B x i y ∧ winning A B H j n y := by
  obtain ⟨s,t,p,rfl,h,f,k⟩ := bad
  obtain ⟨v,hv,r,g⟩ := nextAlong path f
  obtain ⟨i,moveI,d⟩ := (eq _ ((m _).mpr (.inr ⟨n,s,t,p,rfl,h⟩))).mp k
  obtain ⟨n',s',t',p',e,h',u,hu,l,di⟩ := moveI
  obtain ⟨rfl,rfl,rfl⟩ := syncUnique a b h h' e
  have len : u.len = v.len := by rw [l.1,r.1,h.2.2.2.1]
  obtain ⟨q,c⟩ := makeSync ca n u v len
  have pos : position A B n u v q := ⟨hu,hv,c⟩
  have rep : reply A B (sc p) i (sc q) := ⟨n,s,t,p,rfl,h,u,v,q,rfl,pos,l,r,di⟩
  exact ⟨i,sc q,rep,u,v,q,rfl,pos,g,d _ rep⟩

def chosen (A B H : Nat) (n : M) :=
  ∃ p, position A B n (empty w) (empty w) p ∧ wins H (sc p)

theorem chosenSet (ca : CA w) (A B H : Nat) : Has w (chosen A B H) := by
  obtain ⟨J,k⟩ := positionSet ca A B
  apply hasOf ca
  simp only [chosen,← k,tag,sc,RMKleeneBrouwer.code,empty,wins,edge]
  defineRelations

theorem separateTrees (W : Full ATR0) {A B} (a : Family W.toWorld A) (b : Family W.toWorld B)
    (disj : ∀ n : W.toWorld.Num, (∃ j, Branch A n j) → ¬ ∃ j, Branch B n j) :
    ∃ U, ∀ n : W.toWorld.Num, ((∃ j, Branch A n j) → belongs W.toWorld U n) ∧
      ((∃ j, Branch B n j) → ¬ belongs W.toWorld U n) := by
  have ca := onePoint W
  obtain ⟨F,m⟩ := domainSet ca A B
  have no (j) : ¬ Path W.toWorld F j := by
    intro h
    obtain ⟨n,u,v,l,r⟩ := splitPath ca m h
    exact disj n ⟨u,l⟩ ⟨v,r⟩
  obtain ⟨g,k,wo⟩ := wellFoundedKB W (treeDomain ca a b m) no
  obtain ⟨H,e⟩ := bitsExist W m k wo
  obtain ⟨U,h⟩ := chosenSet ca A B H
  refine ⟨U,fun n => ?_⟩
  rw [h]
  have followsRoot (j) : follows j (empty W.toWorld) :=
    fun i hi => ((W.toWorld.nn i).not_gt hi).elim
  constructor
  · rintro ⟨j,p⟩
    obtain ⟨q,d⟩ := makeSync ca n (empty _) (empty _) rfl
    have z : position A B n (empty _) (empty _) q := ⟨a.root n,b.root n,d⟩
    refine ⟨q,z,?_⟩
    by_contra bad
    refine noSearch W wo (losingSet ca A B H j n) ?_ ?_
      ⟨sc q,_,_,q,rfl,z,followsRoot j,bad⟩
    · rintro x ⟨s,t,u,rfl,h',_⟩
      exact (m _).mpr (.inr ⟨n,s,t,u,rfl,h'⟩)
    intro x hx
    obtain ⟨i,y,r,hy⟩ := leftStep a b m e p hx
    exact ⟨y,hy,earlierReply m k r⟩
  rintro ⟨j,p⟩ ⟨q,z,bad⟩
  refine noSearch W wo (winningSet ca A B H j n) ?_ ?_
    ⟨sc q,_,_,q,rfl,z,followsRoot j,bad⟩
  · rintro x ⟨s,t,u,rfl,h',_⟩
    exact (m _).mpr (.inr ⟨n,s,t,u,rfl,h'⟩)
  intro x hx
  obtain ⟨i,y,r,hy⟩ := rightStep ca a b m e p hx
  exact ⟨y,hy,earlierReply m k r⟩

theorem separationFromATR : Expected.separationFromATR := by
  rintro _ ⟨x,u,p,q,hp,hq,up,uq,rfl⟩
  unfold separationInstance
  apply viaFull Set.subset_union_left
  intro W r
  obtain ⟨A,a,l⟩ := represent W r x p hp
  obtain ⟨B,b,k⟩ := represent W r x q hq
  rw [sImp]
  intro disj
  simp only [sAll,sImp,sNeg,l,k] at disj
  obtain ⟨U,h⟩ := separateTrees W a b disj
  rw [← satFixed (τ := id) _ (fun _ _ => rfl),existsSat W]
  refine ⟨U,?_⟩
  rw [satAll]
  intro n
  have fix (θ : Formula) (e : u ∉ θ.fs) :
      Sat W.toWorld θ (update id u U) (update r x n) ↔ S W.toWorld (update r x n) θ :=
    satFixed _ (fun i hi => update_of_ne (fun (eq : i = u) => e (eq ▸ hi)) _ _)
  have var : E W.toWorld (update r x n) (.var x) = n := (ev ..).trans (update_self ..)
  simp only [satAnd,satImp,satNot,satMem,fix p up,fix q uq,var,update_self,l,k]
  exact h n

end
end PC2D1.FND05.RMATRtoSep
