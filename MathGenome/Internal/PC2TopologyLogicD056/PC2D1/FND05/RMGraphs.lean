import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMGraphs
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMRecords

namespace PC2D1.FND05.RMGraphs
open PC2D1.FND04 TwoSort RM RMRecords Henkin Function RMLogic.Derivation
open Arithmetic (zero succ)
local notation "D" => Derives RCA0
noncomputable section
variable (w : World)
abbrev Env (w : World) := Nat → w.Num
def rep (x : w.Num) := (w.onto x).choose
@[simp] theorem vr (x : w.Num) : w.val (rep w x) = x := (w.onto x).choose_spec
def S (ρ : Env w) (a : Formula) := w.Sat (rep w ∘ ρ) a

theorem idle (a : Formula) (i : Nat) (hi : i ∉ a.fv) (σ : Nat → Tm) (t : Tm) :
    w.Sat (update σ i t) a ↔ w.Sat σ a :=
  w.alpha (substCongr _ _ _ _ _ _ rfl
    (fun j hj => update_of_ne (fun (e : j = i) => hi (e ▸ hj)) _ _) (by intros; rfl))

theorem changeOne (a : Formula) (i : Nat) (σ : Nat → Tm) (s t : Tm)
    (e : w.val s = w.val t) : w.Sat (update σ i s) a → w.Sat (update σ i t) a := by
  let j := fresh (insert i a.fv)
  let k := j+1
  have big (x) (hx : x ∈ insert i a.fv) : x < j := Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  have bi := big i (by simp)
  have hj : j ∉ a.fv := fun h => lt_irrefl _ (big j (by simp [h]))
  have hk : k ∉ a.fv := fun h => Nat.not_succ_lt_self (big k (by simp [h]))
  have d : D (.imp (.equal (v j) (v k)) (.imp (a.inst i (v j)) (a.inst i (v k)))) :=
    ⟨.replace i a _ _ _ _ rfl rfl⟩
  have h := w.satProof (update (update σ j s) k t) d
  have ik : i ≠ k := by unfold k; omega
  have ij := bi.ne
  have jk : j ≠ k := Nat.ne_of_lt (Nat.lt_succ_self _)
  simp only [w.satImp,w.satEq,w.eV,w.satInst,show ∀ f : Nat → Tm, ∀ x, (v x).subst f = f x from
    fun _ _ => rfl,update_of_ne jk,update_self,update_comm ik.symm,update_comm ij.symm,
    idle w a k hk,idle w a j hj] at h
  exact h e

theorem congSat (a : Formula) (σ τ : Nat → Tm) (h : ∀ i ∈ a.fv, w.val (σ i) = w.val (τ i)) :
    w.Sat σ a ↔ w.Sat τ a := by
  suffices ∀ l : Finset Nat, ∀ f : Nat → Tm, (∀ i ∈ a.fv, w.val (f i) = w.val (τ i)) →
      (∀ i ∈ a.fv, i ∉ l → f i = τ i) → (w.Sat f a ↔ w.Sat τ a) from
    this a.fv σ h (by tauto)
  intro l
  induction l using Finset.induction_on with
  | empty =>
    intro f _ g
    exact w.alpha (substCongr _ _ _ _ _ _ rfl (fun i hi => g i hi (by simp)) (by intros; rfl))
  | @insert i l _ ih =>
    intro f e g
    by_cases hi : i ∈ a.fv
    · have r := ih (update f i (τ i)) (by
        intro j hj
        by_cases z : j = i <;> simp [z,e j hj]) (by
        intro j hj k
        by_cases z : j = i
        · simp [z]
        rw [update_of_ne z,g j hj (by simp [z,k])])
      have u := changeOne w a i f _ _ (e i hi)
      have v' := changeOne w a i f _ _ (e i hi).symm
      rw [update_eq_self] at u v'
      exact Iff.trans ⟨u,v'⟩ r
    · exact ih f e (fun j hj k => g j hj (by simp [k]; rintro rfl; contradiction))

variable (ρ : Env w)
theorem sAll (i : Nat) (a : Formula) :
    S w ρ (.all i a) ↔ ∀ x, S w (update ρ i x) a := by
  unfold S
  rw [w.satAll,w.onto.forall]
  apply forall_congr'
  intro t
  apply congSat
  intro j _
  by_cases e : j = i <;> simp [e]

theorem sEx (i : Nat) (a : Formula) :
    S w ρ (.ex i a) ↔ ∃ x, S w (update ρ i x) a := by
  have neg (r : Env w) (b : Formula) : S w r b.neg ↔ ¬ S w r b := w.satNeg ..
  simp [Formula.ex,neg,sAll]

theorem prove (a : Formula) (h : ∀ w ρ, S w ρ a) : D a := by
  apply complete
  intro W
  rw [← W.satId,← congSat W a (rep W ∘ (W.val ∘ v)) v (by simp)]
  exact h W _


theorem sIdle {a : Formula} {i : Nat} (h : i ∉ a.fv) (x : w.Num) :
    S w (update ρ i x) a ↔ S w ρ a := by
  apply congSat
  intro j hj
  simp [show j ≠ i from fun e => h (e ▸ hj)]

theorem sImp (a b : Formula) : S w ρ (.imp a b) ↔ (S w ρ a → S w ρ b) := w.satImp ..
theorem sNeg (a : Formula) : S w ρ a.neg ↔ ¬ S w ρ a := w.satNeg ..
theorem sAnd (a b : Formula) : S w ρ (.conj a b) ↔ S w ρ a ∧ S w ρ b := w.satConj ..
theorem sOr (a b : Formula) : S w ρ (.disj a b) ↔ S w ρ a ∨ S w ρ b := w.disj ..
theorem sIff (a b : Formula) : S w ρ (.iff a b) ↔ (S w ρ a ↔ S w ρ b) := by
  simp only [Formula.iff,sAnd,sImp,iff_iff_implies_and_implies]
def E (t : Tm) := w.E (rep w ∘ ρ) t
theorem sEq (t u : Tm) : S w ρ (.equal t u) ↔ E w ρ t = E w ρ u := w.satEq ..
theorem sLt (t u : Tm) : S w ρ (lt t u) ↔ E w ρ t < E w ρ u := w.satLt ..
theorem sLe (t u : Tm) : S w ρ (le t u) ↔ E w ρ t ≤ E w ρ u := w.satLe ..
@[simp] theorem ev (i) : E w ρ (v i) = ρ i := vr ..
@[simp] theorem ez : E w ρ zero = 0 := w.eZero _
@[simp] theorem eo : E w ρ one = 1 := w.eOne _
@[simp] theorem es (t) : E w ρ (succ t) = E w ρ t + 1 := w.eSucc ..
theorem sLoop (i j : Nat) (a : Formula) (h : i ≠ j) :
    S w ρ (boundedAll true i (v j) a) ↔ ∀ x, x < ρ j → S w (update ρ i x) a := by
  change S w ρ (.all i (.imp (lt (v i) (v j)) a)) ↔ _
  simp [sAll,sImp,sLt,h.symm]

theorem inductionS (i : Nat) (a : Formula) (ha : Sigma1 a) (P : w.Num → Prop)
    (r : ∀ x, S w (update ρ i x) a ↔ P x)
    (base : P 0) (step : ∀ x, P x → P (x+1)) (n : w.Num) : P n := by
  refine w.satInd (rep w ∘ ρ) i a ha P (fun t => Iff.trans ?_ (r (w.val t))) base step n
  apply congSat
  intro j _
  by_cases e : j = i <;> simp [e]

theorem sd {a} (h : Delta0 a) : Sigma1 a := ⟨[],a,h,rfl⟩
theorem sx (i) {a} (h : Sigma1 a) : Sigma1 (.ex i a) := by
  obtain ⟨l,b,d,rfl⟩ := h
  exact ⟨i::l,b,d,rfl⟩
theorem dc {a b} (h : Delta0 a) (k : Delta0 b) : Delta0 (.conj a b) :=
  .neg (.imp h (.neg k))
theorem dl {i j : Nat} (h : i ≠ j) {a} (d : Delta0 a) :
    Delta0 (boundedAll true i (v j) a) :=
  .all true _ _ (by simp [v,FirstOrder.Language.Term.varFinset,h]) d

theorem sigma : Expected.sigma := by
  rintro _ ⟨l,a,d,rfl⟩
  induction l with
  | nil => exact .basic d
  | cons i l ih => exact .ex i ih

def Approx (a b : Formula) (k : Nat) : Prop :=
  Delta0 b ∧ ∀ w ρ, (S w ρ a ↔ ∃ x, S w (update ρ k x) b) ∧
    Monotone (fun x => S w (update ρ k x) b)

theorem freshGt (s : Finset Nat) (i : Nat) (h : i ∈ s) : i < fresh s :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) h)


theorem below {x n : w.Num} (h : x < n+1) : x < n ∨ x = n := by
  have l := (w.discrete ..).mpr h
  exact (le_of_add_le_add_right l).lt_or_eq

theorem collect {i j k : Nat} {b : Formula} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (d : Delta0 b)
    (mo : ∀ r : Env w, Monotone fun x => S w (update r k x) b)
    (g : ∀ x, x < ρ j → ∃ y, S w (update (update ρ i x) k y) b) :
    ∃ y, ∀ x, x < ρ j → S w (update (update ρ i x) k y) b := by
  let l := insert i (insert j (insert k b.fv))
  let m := fresh l
  have mi : i ≠ m := (freshGt l i (by simp [l])).ne
  have mj : j ≠ m := (freshGt l j (by simp [l])).ne
  have mk : k ≠ m := (freshGt l k (by simp [l])).ne
  have mb : m ∉ b.fv := fun h => lt_irrefl m (freshGt l m (by simp [l,h]))
  let P := fun n : w.Num => ∃ y, n ≤ ρ j →
    ∀ x, x < n → S w (update (update ρ i x) k y) b
  let a := Formula.ex k (.imp (le (v m) (v j)) (boundedAll true i (v m) b))
  have da : Sigma1 a := sx _ (sd (.imp (.cmp false ..) (dl mi d)))
  have r (n) : S w (update ρ m n) a ↔ P n := by
    simp only [a,P,sEx,sImp,sLe,ev,sLoop _ _ _ _ _ mi,update_of_ne mk.symm,
      update_of_ne kj.symm,update_of_ne mj,update_self,update_comm mk.symm,
      update_comm mi.symm,update_comm ki,sIdle _ _ mb]
  have base : P 0 := ⟨0,fun _ x h => False.elim ((w.nn x).not_gt h)⟩
  have st (n) : P n → P (n+1) := by
    rintro ⟨y,hy⟩
    by_cases h : n+1 ≤ ρ j
    · have hn := (w.discrete ..).mp h
      obtain ⟨z,hz⟩ := g n hn
      refine ⟨max y z,fun _ x hx => ?_⟩
      rcases below w hx with hx|rfl
      · exact mo _ (le_max_left ..) (hy hn.le x hx)
      · exact mo _ (le_max_right ..) hz
    · exact ⟨0,fun e => (h e).elim⟩
  obtain ⟨y,e⟩ := inductionS w ρ m a da P r base st (ρ j)
  exact ⟨y,e le_rfl⟩

theorem approx {a : Formula} (h : Pos a) :
    ∃ l : Finset Nat, ∀ k ∉ l, ∃ b, Approx a b k := by
  induction h with
  | @basic a d =>
    refine ⟨a.fv,fun k hk => ⟨a,d,fun w r => ?_⟩⟩
    simp only [sIdle w _ hk]
    exact ⟨⟨fun e => ⟨0,e⟩,fun ⟨_,e⟩ => e⟩,monotone_const⟩
  | @ex i a _ ih =>
    obtain ⟨l,g⟩ := ih
    refine ⟨insert i l,fun k hk => ?_⟩
    simp only [Finset.mem_insert,not_or] at hk
    obtain ⟨b,d,r⟩ := g k hk.2
    refine ⟨boundedEx false i (v k) b,.ex false _ _
      (by simp [v,FirstOrder.Language.Term.varFinset,Ne.symm hk.1]) d,fun w ρ => ?_⟩
    change _ ∧ Monotone (fun y => S w (update ρ k y) (.ex i (.conj (le (v i) (v k)) b)))
    unfold boundedEx
    change (S w ρ (.ex i a) ↔ ∃ y, S w (update ρ k y) (.ex i (.conj (le (v i) (v k)) b))) ∧ _
    simp only [sEx,sAnd,sLe,ev,update_self,update_of_ne (Ne.symm hk.1),update_comm hk.1]
    constructor
    · constructor
      · rintro ⟨x,e⟩
        obtain ⟨y,f⟩ := (r w _).1.mp e
        exact ⟨max x y,x,le_max_left ..,(r w _).2 (le_max_right ..) f⟩
      · rintro ⟨y,x,_,e⟩
        exact ⟨x,(r w _).1.mpr ⟨y,e⟩⟩
    · rintro x y e ⟨z,hz,f⟩
      exact ⟨z,hz.trans e,(r w _).2 e f⟩
  | both _ _ ha hb =>
    obtain ⟨l,g⟩ := ha
    obtain ⟨m,f⟩ := hb
    refine ⟨l ∪ m,fun k hk => ?_⟩
    simp only [Finset.mem_union,not_or] at hk
    obtain ⟨a,d,r⟩ := g k hk.1
    obtain ⟨b,e,s⟩ := f k hk.2
    refine ⟨.conj a b,dc d e,fun w ρ => ?_⟩
    simp only [sAnd,(r w ρ).1,(s w ρ).1]
    refine ⟨⟨?_,?_⟩,fun _ _ h u => ⟨(r w ρ).2 h u.1,(s w ρ).2 h u.2⟩⟩
    · rintro ⟨⟨x,p⟩,y,q⟩
      exact ⟨max x y,(r w ρ).2 (le_max_left ..) p,(s w ρ).2 (le_max_right ..) q⟩
    · rintro ⟨x,p,q⟩
      exact ⟨⟨x,p⟩,x,q⟩
  | either _ _ ha hb =>
    obtain ⟨l,g⟩ := ha
    obtain ⟨m,f⟩ := hb
    refine ⟨l ∪ m,fun k hk => ?_⟩
    simp only [Finset.mem_union,not_or] at hk
    obtain ⟨a,d,r⟩ := g k hk.1
    obtain ⟨b,e,s⟩ := f k hk.2
    refine ⟨.disj a b,.imp (.neg d) e,fun w ρ => ?_⟩
    simp only [sOr,(r w ρ).1,(s w ρ).1,exists_or]
    exact ⟨trivial,fun _ _ h => Or.imp ((r w ρ).2 h) ((s w ρ).2 h)⟩
  | loop i j ij _ ih =>
    obtain ⟨l,g⟩ := ih
    refine ⟨insert i (insert j l),fun k hk => ?_⟩
    simp only [Finset.mem_insert,not_or] at hk
    obtain ⟨b,d,r⟩ := g k hk.2.2
    refine ⟨boundedAll true i (v j) b,dl ij d,fun w ρ => ?_⟩
    simp only [sLoop _ _ _ _ _ ij,update_of_ne (Ne.symm hk.2.1),update_comm hk.1]
    refine ⟨⟨fun u => collect w ρ ij hk.1 hk.2.1 d (fun t => (r w t).2)
      (fun x h => (r w _).1.mp (u x h)),?_⟩,fun _ _ h u x hx => (r w _).2 h (u x hx)⟩
    rintro ⟨y,f⟩ x hx
    exact (r w _).1.mpr ⟨y,f x hx⟩

theorem normal : Expected.normal := by
  intro a h
  obtain ⟨l,g⟩ := approx h
  obtain ⟨b,d,r⟩ := g (fresh l) (fun e => lt_irrefl _ (freshGt l _ e))
  refine ⟨.ex (fresh l) b,sx _ (sd d),prove _ (fun w ρ => ?_)⟩
  rw [sIff,sEx]
  exact (r w ρ).1


theorem sound {a} (d : D a) : S w ρ a := w.satProof _ d
theorem normS {a p} (d : D (.iff a p)) : S w ρ p ↔ S w ρ a :=
  ((sIff ..).mp (sound w ρ d)).symm

def Un (P : w.Num → Prop) := ∀ x, P x → ∀ y, P y → y = x
def Tot (P : w.Num → Prop) := (∃ x, P x) ∧ Un w P

theorem sUnique (i : Nat) (a : Formula) (hi : i ≠ 4) (ha : 4 ∉ a.fv) :
    S w ρ (unique i a) ↔ Un w (fun x => S w (update ρ i x) a) := by
  simp [unique,sAll,sImp,sEx,sAnd,sEq,hi,hi.symm,update_comm hi.symm,sIdle w _ ha,Un]

theorem sTotal (i : Nat) (a : Formula) (hi : i ≠ 4) (ha : 4 ∉ a.fv) :
    S w ρ (total i a) ↔ Tot w (fun x => S w (update ρ i x) a) := by
  rw [total,sAnd,sEx,sUnique _ _ _ _ hi ha]
  rfl

def pairN (x y : w.Num) := (x+y)*(x+y)+x+1
theorem ep (x y) : E w ρ (pair x y) = pairN w (E w ρ x) (E w ρ y) := by
  simp only [E,pair,w.eSucc,w.eAdd,w.eMul,pairN]

theorem pBound (x y : w.Num) : x ≤ pairN w x y ∧ y ≤ pairN w x y := by
  have h := sound w (update (update (fun _ => 0) 0 x) 1 y) (pairBound (v 0) (v 1))
  simpa [sAnd,sLe,ep] using h

theorem pInj {x y u z : w.Num} (h : pairN w x y = pairN w u z) : x = u ∧ y = z := by
  have f := sound w (update (update (update (update (fun _ => 0) 0 x) 1 y) 2 u) 3 z)
    (pairInjective (v 0) (v 1) (v 2) (v 3))
  simpa [sImp,sAnd,sEq,ep,h] using f

def rangeTest (d : Bool) :=
  let t := if d then pair (v 0) (v 7) else v 0
  let b := boundedEx false 3 (v 9) (.equal (v 9) (pair t (v 3)))
  boundedEx false 0 (v 9) (if d then boundedEx false 7 (v 9) b else b)

def other (a : Formula) :=
  Formula.ex 4 (.conj (.equal (v 3) (v 4))
    (.ex 3 (.conj a (Formula.equal (v 3) (v 4)).neg)))

theorem codeP (d) {a} (h : Pos a) : Pos (code d a) := by
  cases d
  · exact .ex 0 (.ex 3 (.both (.basic (.equal ..)) h))
  · exact .ex 0 (.ex 7 (.ex 3 (.both (.basic (.equal ..)) h)))

theorem rangeD (d) : Delta0 (rangeTest d) := by
  cases d
  · exact .ex false 0 (v 9) (by decide) (.ex false 3 (v 9) (by decide) (.equal ..))
  · exact .ex false 0 (v 9) (by decide) (.ex false 7 (v 9) (by decide)
      (.ex false 3 (v 9) (by decide) (.equal ..)))

theorem sOther (a : Formula) (h : 4 ∉ a.fv) (y : w.Num) :
    S w (update ρ 3 y) (other a) ↔ ∃ z, S w (update ρ 3 z) a ∧ z ≠ y := by
  simp [other,sEx,sAnd,sEq,sNeg,update_comm (show (4:Nat) ≠ 3 by decide),sIdle w _ h]

theorem decPair {α : Type} (f : α → w.Num) (inj : Injective f) (P : α → w.Num → Prop) (h : ∀ x, Tot w (P x)) (n : w.Num) :
    (∃ x y, n = pairN w (f x) y ∧ P x y) ↔
      ¬ ((¬ ∃ x y, n = pairN w (f x) y) ∨
        ∃ x y, n = pairN w (f x) y ∧ ∃ z, P x z ∧ z ≠ y) := by
  constructor
  · rintro ⟨x,y,rfl,f⟩ (g|⟨u,t,e,z,k,l⟩)
    · exact g ⟨x,y,rfl⟩
    obtain ⟨ef,rfl⟩ := pInj w e
    obtain rfl := inj ef
    exact l ((h x).2 _ f _ k)
  · intro g
    rw [not_or,not_not] at g
    obtain ⟨x,y,e⟩ := g.1
    obtain ⟨z,hz⟩ := (h x).1
    exact ⟨x,y,e,(show z = y from Classical.byContradiction fun l => g.2 ⟨x,y,e,z,hz,l⟩) ▸ hz⟩


theorem sBound (i j : Nat) (a : Formula) (h : i ≠ j) :
    S w ρ (boundedEx false i (v j) a) ↔ ∃ x, x ≤ ρ j ∧ S w (update ρ i x) a := by
  change S w ρ (.ex i (.conj (le (v i) (v j)) a)) ↔ _
  simp [sEx,sAnd,sLe,h.symm]

theorem range1 : S w ρ (rangeTest false) ↔ ∃ x y, ρ 9 = pairN w x y := by
  simp only [rangeTest,Bool.false_eq_true,ite_false,sBound _ _ 0 9 _ (by decide),
    sBound _ _ 3 9 _ (by decide),sEq,ep,ev]
  simp
  constructor
  · rintro ⟨x,_,y,_,e⟩
    exact ⟨x,y,e⟩
  · rintro ⟨x,y,e⟩
    rw [e]
    exact ⟨x,(pBound w x y).1,y,(pBound w x y).2,rfl⟩

theorem range2 : S w ρ (rangeTest true) ↔ ∃ x n y, ρ 9 = pairN w (pairN w x n) y := by
  simp [rangeTest,sBound _ _ 0 9 _ (by decide),sBound _ _ 7 9 _ (by decide),
    sBound _ _ 3 9 _ (by decide),sEq,ep]
  constructor
  · rintro ⟨x,_,n,_,y,_,e⟩
    exact ⟨x,n,y,e⟩
  · rintro ⟨x,n,y,e⟩
    rw [e]
    obtain ⟨l,r⟩ := pBound w (pairN w x n) y
    exact ⟨x,(pBound w x n).1.trans l,n,(pBound w x n).2.trans l,y,r,rfl⟩

def negative (d) (a) := Formula.disj (rangeTest d).neg (code d (other a))

theorem complement (d : Bool) (a : Formula) (h4 : 4 ∉ a.fv) (h9 : 9 ∉ a.fv)
    (h : S w ρ (function d a)) (z : w.Num) :
    S w (update ρ 9 z) (code d a) ↔ ¬ S w (update ρ 9 z) (negative d a) := by
  cases d
  · simp [function,inputs,sAll,sTotal _ _ 3 a (by decide) h4] at h
    simp only [negative,sOr,sNeg,range1,code,Bool.false_eq_true,ite_false,sEx,sAnd,sEq,ep,ev,
      sOther _ _ a h4]
    simp [update_comm (show (9:Nat) ≠ 0 by decide),update_comm (show (9:Nat) ≠ 3 by decide),
      sIdle w _ h9]
    simpa using decPair w id injective_id (fun x y => S w (update (update ρ 0 x) 3 y) a) h z
  · simp [function,inputs,sAll,sTotal _ _ 3 a (by decide) h4] at h
    simp only [negative,sOr,sNeg,range2,code,ite_true,sEx,sAnd,sEq,ep,ev,sOther _ _ a h4]
    simp [update_comm (show (9:Nat) ≠ 0 by decide),update_comm (show (9:Nat) ≠ 7 by decide),
      update_comm (show (9:Nat) ≠ 3 by decide),sIdle w _ h9]
    have inj : Injective (fun p : w.Num × w.Num => pairN w p.1 p.2) := by
      intro p q e
      exact Prod.ext (pInj w e).1 (pInj w e).2
    simpa [Prod.exists] using decPair w _ inj
      (fun p y => S w (update (update (update ρ 0 p.1) 7 p.2) 3 y) a) (fun p => h p.1 p.2) z

theorem makeGraph {d a h} (ha : Pos a) (h4 : 4 ∉ a.fv) (h9 : 9 ∉ a.fv)
    (f : D (.imp h (function d a))) : graph d h a := by
  have hn : Pos (negative d a) := .either (.basic (.neg (rangeD _)))
    (codeP _ (.ex 4 (.both (.basic (.equal ..))
      (.ex 3 (.both ha (.basic (.neg (.equal ..))))))))
  obtain ⟨p,hp,dp⟩ := normal _ (codeP d ha)
  obtain ⟨q,hq,dq⟩ := normal _ hn
  let l := p.fs ∪ q.fs ∪ a.fs
  let u := fresh l
  have hu : u ∉ p.fs ∪ q.fs ∪ a.fs := fun e => lt_irrefl _ (freshGt l u e)
  simp only [Finset.mem_union,not_or] at hu
  have c : D (.imp h (.all 9 (.iff p q.neg))) := by
    apply prove
    intro W r
    simp only [sImp,sAll,sIff,sNeg,normS _ _ dp,normS _ _ dq]
    exact fun e => complement W r d a h4 h9 ((sImp ..).mp (sound W r f) e)
  have mem : deltaInstance 9 u p q ∈ RCA0 :=
    Or.inr ⟨9,u,p,q,hp,hq,hu.1.1,hu.1.2,rfl⟩
  refine ⟨normal _ ha,f,p,q,u,hp,hq,hu.1.1,hu.1.2,hu.2,dp,c,?_⟩
  exact applyD (liftD h (RMLogic.specializeClosure ⟨.premise _ mem⟩)) c

theorem graphs : Expected.graphs := fun _ _ ha h =>
  makeGraph ha (h _ (by simp)) (h _ (by simp)) (assumeD _)


theorem composition : Expected.composition := by
  intro a b pa pb ha hb
  have a3 := ha 3 (by simp)
  have a4 := ha 4 (by simp)
  have a9 := ha 9 (by simp)
  have b4 := hb 4 (by simp)
  have b9 := hb 9 (by simp)
  have freshC (i) (u : i ∉ a.fv) (t : i ∉ b.fv) : i ∉ (compose a b).fv := by
    simp [compose,Formula.ex,Formula.conj,Formula.fv,u,t]
  refine makeGraph (.ex 2 (.both pa pb)) (freshC 4 a4 b4) (freshC 9 a9 b9) (prove _ ?_)
  intro W r
  simp only [sImp,sAll,sAnd,sTotal _ _ 2 a (by decide) a4,sTotal _ _ 3 b (by decide) b4,
    function,inputs,Bool.false_eq_true,ite_false,sTotal _ _ 3 _ (by decide) (freshC 4 a4 b4)]
  intro h x
  simp only [compose,sEx,sAnd,update_comm (show (3:Nat) ≠ 2 by decide),sIdle W _ a3]
  obtain ⟨⟨⟨z,hz⟩,u⟩,f⟩ := h x
  obtain ⟨y,hy⟩ := (f z).1
  refine ⟨⟨y,z,hz,hy⟩,?_⟩
  rintro y₁ ⟨z₁,g₁,l⟩ y₂ ⟨z₂,g₂,k⟩
  obtain rfl := u z₁ g₁ z₂ g₂
  exact (f _).2 _ l _ k

theorem parallelP {a b} (ha : Pos a) (hb : Pos b) : Pos (parallel a b) :=
  .either (.both ha (.basic (.equal ..))) (.both hb (.basic (.equal ..)))

theorem parFresh {a b : Formula} {i : Nat} (hi : i ≠ 3) (ha : i ∉ a.fv) (hb : i ∉ b.fv) :
    i ∉ (parallel a b).fv := by
  have o : i ∉ (one : Tm).varFinset := by
    have h : (one : Tm).varFinset = ∅ := by decide
    simp [h]
  have z : i ∉ (zero : Tm).varFinset := by
    have h : (zero : Tm).varFinset = ∅ := by decide
    simp [h]
  have t : i ∉ (v 3).varFinset := by simp [v,FirstOrder.Language.Term.varFinset,hi]
  simp [parallel,Formula.conj,Formula.disj,Formula.fv,t,o,z,ha,hb]

theorem parTot {p q : Formula} (p3 : 3 ∉ p.fv) (q3 : 3 ∉ q.fv)
    (p4 : 4 ∉ p.fv) (q4 : 4 ∉ q.fv) (e : S w ρ p ↔ ¬ S w ρ q) :
    S w ρ (total 3 (parallel p q)) := by
  rw [sTotal _ _ _ _ (by decide) (parFresh (by decide) p4 q4)]
  by_cases h : S w ρ q
  · simp [Tot,Un,parallel,sOr,sAnd,sEq,sIdle w _ p3,sIdle w _ q3,e,h]
  · simp [Tot,Un,parallel,sOr,sAnd,sEq,sIdle w _ p3,sIdle w _ q3,e,h]

theorem decisions : Expected.decisions := by
  intro p q hp hq f g
  refine makeGraph (parallelP hp hq) (parFresh (by decide) (f 4 (by simp)) (g 4 (by simp)))
    (parFresh (by decide) (f 9 (by simp)) (g 9 (by simp))) (prove _ ?_)
  intro W r
  simp only [function,inputs,Bool.false_eq_true,ite_false,sImp,sAll,sIff,sNeg]
  exact fun h x => parTot W _ (f 3 (by simp)) (g 3 (by simp)) (f 4 (by simp)) (g 4 (by simp)) (h x)

theorem primitives : Expected.primitives := by
  constructor
  · intro t h3 h4 h9
    have f (i) (hi : i ≠ 3) (ht : i ∉ t.varFinset) :
        i ∉ (Formula.equal (v 3) t).fv := by
      simp [Formula.fv,v,FirstOrder.Language.Term.varFinset,hi,ht]
    refine ⟨.equal ..,makeGraph (.basic (.equal ..)) (f 4 (by decide) h4) (f 9 (by decide) h9)
      (prove _ ?_)⟩
    intro W r
    rw [sImp]
    intro _
    change S W r (.all 0 _)
    rw [sAll]
    intro x
    simp only [Bool.false_eq_true,ite_false]
    rw [sTotal _ _ 3 _ (by decide) (f 4 (by decide) h4)]
    have et (s : Env W) (y) : E W (update s 3 y) t = E W s t := by
      unfold E
      rw [show rep W ∘ update s 3 y = update (rep W ∘ s) 3 (rep W y) by
        funext j; by_cases e : j = 3 <;> simp [e]]
      exact W.eUpd _ _ _ _ h3
    simp [Tot,Un,sEq,et]
  · intro u
    have d := Delta0.mem (v 0) u
    have b : Delta0 (parallel (.mem (v 0) u) (Formula.mem (v 0) u).neg) :=
      .imp (.neg (dc d (.equal ..))) (dc (.neg d) (.equal ..))
    refine ⟨b,makeGraph (.basic b) (by apply parFresh <;> simp [Formula.fv,v,FirstOrder.Language.Term.varFinset]) (by apply parFresh <;> simp [Formula.fv,v,FirstOrder.Language.Term.varFinset]) (prove _ ?_)⟩
    intro W r
    simp only [sImp,function,inputs,Bool.false_eq_true,ite_false,sAll]
    intro _ x
    apply parTot <;> simp [Formula.fv,v,FirstOrder.Language.Term.varFinset,sNeg]

theorem historyP {a b} (ha : Pos a) (hb : Pos b) : Pos (history a b) :=
  .ex 5 (.ex 6 (.both (.ex 3 (.both (.basic (readD ..)) ha))
    (.both (.loop 1 7 (by decide) (.ex 2 (.ex 3 (.both (.basic (readD ..))
      (.both (.basic (readD ..)) hb))))) (.basic (readD ..)))))

theorem searchP {a b c} (ha : Pos a) (hb : Pos b) (hc : Pos c) : Pos (search a b c) :=
  .ex 7 (.both (historyP ha hb) (.ex 1 (.ex 2 (.both (.basic (.equal ..))
    (.both (.basic (.equal ..)) hc)))))

theorem runs : Expected.runs := fun _ _ _ a b c => normal _ (searchP a b c)


def entry (b d i : w.Num) := (w.divRem b _ (w.mdPos i d)).choose
theorem remEntry (b d i : w.Num) : w.Rem b (w.md i d) (entry w b d i) :=
  (w.divRem b _ (w.mdPos i d)).choose_spec

theorem entryIff (b d i x : w.Num) : w.Rem b (w.md i d) x ↔ x = entry w b d i := by
  have h := remEntry w b d i
  exact ⟨fun e => (e.cong.symm.trans h.cong).small e.lt h.lt,fun e => e.symm ▸ h⟩

theorem sRead (b d i x : Tm) :
    S w ρ (read b d i x) ↔ E w ρ x = entry w (E w ρ b) (E w ρ d) (E w ρ i) := by
  unfold S E RMRecords.read
  rw [w.satRem,w.eMod,entryIff]

theorem push (b d l x : w.Num) : ∃ B D', (∀ i, i < l →
    entry w B D' i = entry w b d i) ∧ entry w B D' l = x := by
  let r : Env w := update (update (update (update (fun _ => 0) 0 l) 1 b) 2 d) 3 x
  have ap := sound w r RMRecords.append
  have ag (s : Env w) :
      S w s (agrees (v 0) (v 1) (v 2) (v 6) (v 4)) ↔
      ∀ i, i < s 0 → ∀ y, y ≤ s 1 → w.Rem (s 1) (w.md i (s 2)) y →
        w.Rem (s 6) (w.md i (s 4)) y := by
    simp [S,w.satAgrees]
  simp [sEx,sAnd,ag,sRead,r] at ap
  obtain ⟨D',B,_,g,k⟩ := ap
  exact ⟨B,D',fun i hi => ((entryIff ..).mp
    (g i hi _ (remEntry w b d i).le (remEntry w b d i))).symm,k.symm⟩

def Init (a : Formula) (y : w.Num) := S w (update ρ 3 y) a
def Step (b : Formula) (i x y : w.Num) := S w (update (update (update ρ 1 i) 2 x) 3 y) b
def Stop (c : Formula) (i x : w.Num) := S w (update (update ρ 1 i) 2 x) c

variable (A : w.Num → Prop) (B : w.Num → w.Num → w.Num → Prop)
def Trace (n b d : w.Num) :=
  A (entry w b d 0) ∧ ∀ i, i < n → B i (entry w b d i) (entry w b d (i+1))
def Run (n y : w.Num) := ∃ b d, Trace w A B n b d ∧ y = entry w b d n

theorem sHistory {a b : Formula} (h : compatible a b) (n y : w.Num) :
    S w (update (update ρ 7 n) 3 y) (history a b) ↔
      Run w (Init w ρ a) (Step w ρ b) n y := by
  simp only [history,sEx,sAnd,sRead,sLoop _ _ 1 7 _ (by decide),ev,ez,es]
  simp [update_comm (show (5:Nat) ≠ 3 by decide),update_comm (show (6:Nat) ≠ 3 by decide),
    update_comm (show (5:Nat) ≠ 1 by decide),update_comm (show (6:Nat) ≠ 1 by decide),
    update_comm (show (5:Nat) ≠ 2 by decide),update_comm (show (6:Nat) ≠ 2 by decide),
    update_comm (show (7:Nat) ≠ 3 by decide),update_comm (show (7:Nat) ≠ 1 by decide),
    update_comm (show (7:Nat) ≠ 2 by decide),update_comm (show (3:Nat) ≠ 1 by decide),
    update_comm (show (3:Nat) ≠ 2 by decide),
    sIdle w _ (h.1 5 (by simp)),sIdle w _ (h.1 6 (by simp)),sIdle w _ (h.1 7 (by simp)),
    sIdle w _ (h.2 5 (by simp)),sIdle w _ (h.2 6 (by simp)),sIdle w _ (h.2 7 (by simp)),
    Run,Trace,Init,Step,and_assoc]

theorem histFresh {a b : Formula} (h : compatible a b) (i : Nat) (hi : i = 4 ∨ i = 9) :
    i ∉ (history a b).fv := by
  have ha := h.1 i (by rcases hi with rfl|rfl <;> simp)
  have hb := h.2 i (by rcases hi with rfl|rfl <;> simp)
  have f : i ∉ (read (v 5) (v 6) zero (v 3)).fv := by rcases hi with rfl|rfl <;> decide
  have g : i ∉ (read (v 5) (v 6) (v 1) (v 2)).fv := by rcases hi with rfl|rfl <;> decide
  have k : i ∉ (read (v 5) (v 6) (succ (v 1)) (v 3)).fv := by rcases hi with rfl|rfl <;> decide
  have l : i ∉ (read (v 5) (v 6) (v 7) (v 3)).fv := by rcases hi with rfl|rfl <;> decide
  have m : i ∉ (comparison true (v 1) (v 7)).fv := by rcases hi with rfl|rfl <;> decide
  change i ∉ (comparison true (.var 1) (v 7)).fv at m
  simp [history,boundedAll,Formula.ex,Formula.conj,Formula.fv,ha,hb,f,g,k,l,m]


theorem startRun (h : ∃ x, A x) : ∃ y, Run w A B 0 y := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨b,d,_,g⟩ := push w 0 0 0 x
  exact ⟨x,b,d,⟨g.symm ▸ hx,fun i hi => ((w.nn i).not_gt hi).elim⟩,g.symm⟩

theorem nextRun (h : ∀ i x, ∃ y, B i x y) (n) (f : ∃ y, Run w A B n y) :
    ∃ y, Run w A B (n+1) y := by
  obtain ⟨_,b,d,⟨p,q⟩,rfl⟩ := f
  obtain ⟨y,g⟩ := h n (entry w b d n)
  obtain ⟨u,t,k,l⟩ := push w b d (n+1) y
  have hn := (w.discrete n (n+1)).mp le_rfl
  refine ⟨y,u,t,⟨?_,?_⟩,l.symm⟩
  · rw [k 0 (lt_of_le_of_lt (w.nn _) hn)]
    exact p
  · intro i hi
    rw [k i hi]
    rcases below w hi with e|rfl
    · rw [k (i+1) (add_lt_add_left e _)]
      exact q i e
    · rw [l]
      exact g

def agreeAt :=
  Formula.imp (le (v 4) (v 5)) (boundedEx false 6 (v 0)
    (.conj (read (v 0) (v 1) (v 4) (v 6)) (read (v 2) (v 3) (v 4) (v 6))))

theorem agreeD : Delta0 agreeAt :=
  .imp (.cmp false ..) (.ex false 6 (v 0) (by decide) (dc (readD ..) (readD ..)))

theorem agreeInd (b d u t n : w.Num) (h : entry w b d 0 = entry w u t 0)
    (step : ∀ i, i < n → entry w b d i = entry w u t i →
      entry w b d (i+1) = entry w u t (i+1)) : entry w b d n = entry w u t n := by
  let r : Env w := update (update (update (update (update (fun _ => 0) 0 b) 1 d) 2 u) 3 t) 5 n
  let P := fun i => i ≤ n → entry w b d i = entry w u t i
  have repP (i) : S w (update r 4 i) agreeAt ↔ P i := by
    simp [agreeAt,sImp,sLe,sBound _ _ 6 0 _ (by decide),sAnd,sRead,r,P]
    exact ⟨fun g l => (g l).2.symm,fun g l => ⟨g l ▸ (remEntry w b d i).le,(g l).symm⟩⟩
  refine inductionS w r 4 agreeAt (sd agreeD) P repP (fun _ => h) ?_ n le_rfl
  intro i ih hi
  have e := (w.discrete ..).mp hi
  exact step i e (ih e.le)

theorem agreeTrace (h : Un w A) (g : ∀ i x, Un w (B i x)) {n m b d u t}
    (a : Trace w A B n b d) (c : Trace w A B m u t) (l : n ≤ m) :
    entry w b d n = entry w u t n := by
  refine agreeInd w b d u t n (h _ c.1 _ a.1) ?_
  intro i hi e
  have k := a.2 i hi
  rw [e] at k
  exact g i _ _ (c.2 i (hi.trans_le l)) _ k

theorem runTot {a b : Formula} (ha : Pos a) (hb : Pos b) (h : compatible a b)
    (f : Tot w (Init w ρ a)) (g : ∀ i x, Tot w (Step w ρ b i x)) (n : w.Num) :
    Tot w (Run w (Init w ρ a) (Step w ρ b) n) := by
  constructor
  · obtain ⟨p,hp,e⟩ := normal _ (.ex 3 (historyP ha hb))
    refine inductionS w ρ 7 p hp (fun i => ∃ y, Run w (Init w ρ a) (Step w ρ b) i y)
      ?_ (startRun w _ _ f.1) (nextRun w _ _ (fun i x => (g i x).1)) n
    intro i
    simp only [normS _ _ e,sEx,sHistory _ _ h]
  · rintro _ ⟨u,t,k,rfl⟩ _ ⟨b',d,l,rfl⟩
    exact agreeTrace w _ _ f.2 (fun i x => (g i x).2) l k le_rfl

theorem recursion : Expected.recursion := by
  intro a b ha hb h
  have f4 := histFresh h 4 (Or.inl rfl)
  refine makeGraph (historyP ha hb) f4 (histFresh h 9 (Or.inr rfl)) (prove _ ?_)
  intro W r
  simp only [sImp,recursionHyp,function,inputs,ite_true,sAll,sAnd,
    sTotal _ _ 3 a (by decide) (h.1 4 (by simp)),sTotal _ _ 3 b (by decide) (h.2 4 (by simp)),
    sTotal _ _ 3 _ (by decide) f4,sHistory _ _ h]
  intro g x n
  exact runTot W (update r 0 x) ha hb h (g x).1 (g x).2 n


theorem searchFresh {a b c : Formula} (h : compatible a b) (k : omits c [3,4,5,6,7,9])
    (i : Nat) (hi : i = 4 ∨ i = 9) : i ∉ (search a b c).fv := by
  have hc := k i (by rcases hi with rfl|rfl <;> simp)
  have hh := histFresh h i hi
  have e : i ∉ (Formula.equal (v 1) (v 7)).fv := by rcases hi with rfl|rfl <;> decide
  have f : i ∉ (Formula.equal (v 2) (v 3)).fv := by rcases hi with rfl|rfl <;> decide
  simp only [search,terminal,Formula.ex,Formula.conj,Formula.fv,Finset.mem_erase,
    Finset.mem_union] at e f ⊢
  tauto

theorem sTerminal {c : Formula} (k : omits c [3,4,5,6,7,9]) (n y : w.Num) :
    S w (update (update ρ 7 n) 3 y) (terminal c) ↔ Stop w ρ c n y := by
  simp [terminal,sEx,sAnd,sEq,Stop,update_comm (show (3:Nat) ≠ 1 by decide),
    update_comm (show (3:Nat) ≠ 2 by decide),update_comm (show (7:Nat) ≠ 1 by decide),
    update_comm (show (7:Nat) ≠ 2 by decide),sIdle w _ (k 3 (by simp)),sIdle w _ (k 7 (by simp))]

theorem sSearch {a b c : Formula} (h : compatible a b) (k : omits c [3,4,5,6,7,9])
    (y : w.Num) : S w (update ρ 3 y) (search a b c) ↔
      ∃ n, Run w (Init w ρ a) (Step w ρ b) n y ∧ Stop w ρ c n y := by
  simp only [search,sEx,sAnd,update_comm (show (3:Nat) ≠ 7 by decide),
    sHistory _ _ h,sTerminal _ _ k]

theorem stopFirst (C : w.Num → w.Num → Prop) (h : Un w A)
    (g : ∀ i x, Un w (B i x) ∧ (C i x → ¬ ∃ y, B i x y))
    {n m x y} (r : Run w A B n x) (s : Run w A B m y) (c : C n x)
    (l : n ≤ m) : x = y := by
  obtain ⟨b,d,p,rfl⟩ := r
  obtain ⟨u,t,q,rfl⟩ := s
  have e := agreeTrace w A B h (fun i z => (g i z).1) p q l
  rcases l.lt_or_eq with f|rfl
  · rw [e] at c
    exact ((g _ _).2 c ⟨_,q.2 n f⟩).elim
  · exact e

theorem searches : Expected.searches := by
  intro a b c ha hb hc h k
  have f4 := searchFresh h k 4 (Or.inl rfl)
  refine makeGraph (searchP ha hb hc) f4 (searchFresh h k 9 (Or.inr rfl)) (prove _ ?_)
  intro W r
  simp only [searchHyp,function,inputs,Bool.false_eq_true,ite_false,sImp,sAll,sAnd,sNeg,sEx,
    sUnique _ _ 3 a (by decide) (h.1 4 (by simp)),sUnique _ _ 3 b (by decide) (h.2 4 (by simp)),
    sTotal _ _ 3 _ (by decide) f4,sSearch _ _ h k]
  intro g x
  obtain ⟨u,t,e⟩ := g x
  refine ⟨e,?_⟩
  rintro y ⟨n,p,f⟩ z ⟨m,q,l⟩
  rcases le_total n m with r'|r'
  · exact (stopFirst W _ _ (Stop W (update r 0 x) c) u t p q f r').symm
  · exact stopFirst W _ _ (Stop W (update r 0 x) c) u t q p l r'

end
end PC2D1.FND05.RMGraphs

