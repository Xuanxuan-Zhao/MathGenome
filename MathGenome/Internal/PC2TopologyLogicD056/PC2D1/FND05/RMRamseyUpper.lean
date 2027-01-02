import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMRamseyUpper
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMProjection
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMAcaBridge

namespace PC2D1.FND05.Ramsey
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMProjection Function
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable (w : World)
local notation "N" => World.Num w
local notation "P" => pairN w
local notation "E₂" => edge w

def Unbounded (p : N → Prop) := ∀ b, ∃ y, b < y ∧ p y
def Coded (p : N → N → Prop) := ∃ j, ∀ x y, E₂ j x y ↔ p x y

theorem ind (p : N → Prop) (h : Has w p) (b : p 0)
    (s : ∀ i, p i → p (i+1)) : ∀ i, p i := by
  obtain ⟨j,hj⟩ := h
  exact inductionS w (fun _ => 0) 0 (.mem (v 0) j) (sd (.mem ..)) p
    (by simp [sMem,hj]) b s

variable (ca : Closed w Formula.IsArithmetic)
include ca
theorem code (p : N → N → Prop) (a : Formula) (d : a.IsArithmetic)
    (e : ∀ ρ, S w ρ a ↔ p (ρ 0) (ρ 1)) : Coded w p := by
  let f := Formula.ex 0 (.ex 1 (.conj (.equal (v 2) (pair (v 0) (v 1))) a))
  obtain ⟨j,h⟩ := ca f (And.intro trivial d) 2 (fun _ => 0)
  refine ⟨j,fun x y => (h _).trans ?_⟩
  simp [f,sEx,sAnd,sEq,ep,e]
  constructor
  · rintro ⟨u,t,he,hp⟩
    obtain ⟨rfl,rfl⟩ := pInj w he
    exact hp
  · exact fun hp => ⟨x,y,rfl,hp⟩

theorem byFormula (p : N → Prop) (a : Formula) (d : a.IsArithmetic) (ρ : Env w)
    (e : ∀ i, S w (update ρ 0 i) a ↔ p i) : Has w p :=
  moveHas w (ca a d 0 ρ) e

omit ca in
theorem ltAr (x y : Tm) : (lt x y).IsArithmetic :=
  RMAcaBridge.deltaArithmetic (.cmp true ..)

/-- A point y represents the vector of answers to the first n binary
queries. At index i the canonical answer is yes exactly when unboundedly
many points agree up to i and answer yes at i. -/
def Same (j : Nat) (n y z : N) := ∀ i, i < n → (E₂ j i y ↔ E₂ j i z)
def Yes (j : Nat) (i y : N) :=
  Unbounded w (fun z => Same w j i y z ∧ E₂ j i z)
def Good (j : Nat) (n y : N) := ∀ i, i < n → (E₂ j i y ↔ Yes w j i y)

theorem goodCode (j : Nat) : Coded w (Good w j) := by
  let a := Formula.all 2 (.imp (lt (v 2) (v 0))
    (.iff (graphAt j (v 2) (v 1))
      (.all 3 (.ex 4 (.conj (lt (v 3) (v 4))
        (.conj (.all 5 (.imp (lt (v 5) (v 2))
          (.iff (graphAt j (v 5) (v 1)) (graphAt j (v 5) (v 4)))))
          (graphAt j (v 2) (v 4))))))))
  apply code w ca _ a
  · simp only [a,Formula.iff,Formula.ex,Formula.conj,Formula.IsArithmetic,ltAr,
      graphAt,pairMem,and_true]
  · intro ρ
    simp only [a,sAll,sImp,sIff,sEx,sAnd,sLt,graphAt,pairMem,sMem,ep,ev,
      Good,Yes,Same,Unbounded,edge]
    simp

omit ca in
theorem yesCongr {j : Nat} {i y z : N} (h : Same w j i y z) :
    Yes w j i y ↔ Yes w j i z := by
  have e : Same w j i y = Same w j i z := by
    funext t
    exact propext (forall_congr' fun l => imp_congr_right fun hl =>
      iff_congr (h l hl) Iff.rfl)
  unfold Yes
  rw [e]

theorem coherent {j : Nat} {n y z : N} (gy : Good w j n y) (gz : Good w j n z) :
    Same w j n y z := by
  have aux : ∀ l, l ≤ n → Same w j l y z := by
    apply ind w
    · let r := update (update (update (fun _ => (0 : N)) 1 n) 2 y) 3 z
      apply byFormula w ca _ (.imp (le (v 0) (v 1)) (.all 4
        (.imp (lt (v 4) (v 0)) (.iff (graphAt j (v 4) (v 2)) (graphAt j (v 4) (v 3))))))
        ⟨RMAcaBridge.deltaArithmetic (.cmp false ..),ltAr ..,⟨trivial,trivial⟩,trivial,trivial⟩ r
      intro i
      simp [r,Same,sImp,sAll,sIff,sLe,sLt,graphAt,pairMem,sMem,ep,edge]
    · exact fun _ i hi => ((w.nn i).not_gt hi).elim
    intro i hI hi l hl
    have il := (w.discrete ..).mp hi
    have s := hI il.le
    rcases below w hl with m|rfl
    · exact s l m
    · exact (gy l il).trans ((yesCongr w s).trans (gz l il).symm)
  exact aux n le_rfl


/-- Internal induction over the length of the vector. If no yes extension
is unbounded, coherence forces the no extension to be unbounded. -/
theorem reservoirs (j : Nat) : ∀ n, Unbounded w (Good w j n) := by
  obtain ⟨g,hg⟩ := goodCode w ca j
  apply ind w
  · apply byFormula w ca _ (.all 1 (.ex 2 (.conj (lt (v 1) (v 2))
      (graphAt g (v 0) (v 2))))) (And.intro (ltAr ..) trivial) (fun _ => 0)
    intro i
    simp [Unbounded,sAll,sEx,sAnd,sLt,graphAt,pairMem,sMem,ep,← hg,edge]
  · exact fun b => ⟨b+1,(w.discrete ..).mp le_rfl,fun i hi => ((w.nn i).not_gt hi).elim⟩
  intro n ih
  by_cases h : ∃ y, Good w j n y ∧ Yes w j n y
  · obtain ⟨y,hy,uy⟩ := h
    intro b
    obtain ⟨z,hz,s,t⟩ := uy b
    refine ⟨z,hz,fun i hi => ?_⟩
    rcases below w hi with l|rfl
    · exact (s i l).symm.trans ((hy i l).trans (yesCongr w (i := i)
        (fun m hm => s m (hm.trans l))))
    · exact iff_of_true t ((yesCongr w s).mp uy)
  intro b
  obtain ⟨y,hy,gy⟩ := ih b
  by_cases u : Unbounded w (fun z => Good w j n z ∧ ¬ E₂ j n z)
  · obtain ⟨z,hz,gz,t⟩ := u b
    refine ⟨z,hz,fun i hi => ?_⟩
    rcases below w hi with l|rfl
    · exact gz i l
    · exact iff_of_false t fun e => h ⟨z,gz,e⟩
  unfold Unbounded at u
  push Not at u
  obtain ⟨a,ha⟩ := u
  exfalso
  apply h
  refine ⟨y,gy,fun d => ?_⟩
  obtain ⟨z,hz,gz⟩ := ih (max d a)
  refine ⟨z,lt_of_le_of_lt (le_max_left ..) hz,?_,by
    by_contra bad
    exact bad (ha z (lt_of_le_of_lt (le_max_right ..) hz) gz)⟩
  exact coherent w ca gy gz

/-- Iterate the least successor, using internally coded finite traces. -/
theorem iterateGraph (j : Nat) (tot : ∀ x, ∃ y, E₂ j x y) :
    ∃ f : N → N, Coded w (fun i x => x = f i) ∧ ∀ i, E₂ j (f i) (f (i+1)) := by
  obtain ⟨g,hg⟩ := code w ca (first w j)
    (.conj (graphAt j (v 0) (v 1)) (.all 2 (.imp (lt (v 2) (v 1))
      (Formula.neg (graphAt j (v 0) (v 2)))))) ⟨trivial,ltAr ..,trivial⟩
    (by intro ρ; simp [first,edge,sAnd,sAll,sImp,sLt,sNeg,graphAt,pairMem,sMem,ep])
  let A := fun x : N => x = 0
  let B := fun (_ : N) => E₂ g
  have bt (i x) : Tot w (B i x) := by
    simp only [Tot,Un,B,hg]
    refine ⟨minimum w j x (tot x),?_⟩
    intro y hy z hz
    exact le_antisymm (le_of_not_gt fun l => hz.2 _ l hy.1)
      (le_of_not_gt fun l => hy.2 _ l hz.1)
  have rc : Coded w (Run w A B) := by
    let a := Formula.ex 2 (.ex 3 (.conj (.conj
      (read (v 2) (v 3) Arithmetic.zero Arithmetic.zero)
      (.all 4 (.imp (lt (v 4) (v 0)) (.ex 5 (.ex 6
        (.conj (read (v 2) (v 3) (v 4) (v 5))
          (.conj (read (v 2) (v 3) (Arithmetic.succ (v 4)) (v 6))
            (graphAt g (v 5) (v 6)))))))))
      (read (v 2) (v 3) (v 0) (v 1))))
    apply code w ca _ a
    · have ar (x y z u) := RMAcaBridge.deltaArithmetic (readD x y z u)
      simp only [a,Formula.ex,Formula.conj,Formula.IsArithmetic,ar,ltAr,graphAt,pairMem,and_true]
    · intro ρ
      simp [a,sEx,sAnd,sRead,sAll,sImp,sLt,graphAt,pairMem,sMem,ep,Run,Trace,A,B,edge,eq_comm]
  obtain ⟨u,hu⟩ := rc
  have rt : ∀ i, ∃ y, Run w A B i y := by
    apply ind w
    · apply byFormula w ca _ (.ex 1 (graphAt u (v 0) (v 1))) trivial (fun _ => 0)
      intro i
      simp [← hu,edge,sEx,graphAt,pairMem,sMem,ep]
    · exact startRun w A B ⟨0,rfl⟩
    · exact nextRun w A B (fun i x => (bt i x).1)
  choose f hf using rt
  have unique (i y) (h : Run w A B i y) : y = f i := by
    obtain ⟨b,d,k,e⟩ := hf i
    obtain ⟨b',d',l,rfl⟩ := h
    exact (agreeTrace w A B (fun _ h₁ _ h₂ => h₂.trans h₁.symm)
      (fun i x => (bt i x).2) l k le_rfl).trans e.symm
  refine ⟨f,⟨u,fun i y => (hu i y).trans ⟨unique i y,by rintro rfl; exact hf i⟩⟩,?_⟩
  intro i
  obtain ⟨b,d,⟨k,l⟩,e⟩ := hf (i+1)
  have hi := (w.discrete i (i+1)).mp le_rfl
  have eq := unique i _ ⟨b,d,⟨k,fun a ha => l a (ha.trans hi)⟩,rfl⟩
  rw [← eq,e]
  exact ((hg ..).mp (l i hi)).1

theorem increasing (f : N → N) (hf : Coded w (fun i x => x = f i))
    (h : ∀ i, f i < f (i+1)) : ∀ n, n ≤ f n ∧ ∀ i, i < n → f i < f n := by
  obtain ⟨j,hj⟩ := hf
  apply ind w
  · let a := Formula.ex 1 (.conj (graphAt j (v 0) (v 1))
      (.conj (le (v 0) (v 1)) (.all 2 (.imp (lt (v 2) (v 0))
        (.ex 3 (.conj (graphAt j (v 2) (v 3)) (lt (v 3) (v 1))))))))
    apply byFormula w ca _ a
      ⟨trivial,RMAcaBridge.deltaArithmetic (.cmp false (v 0) (v 1)),ltAr (v 2) (v 0),trivial,ltAr (v 3) (v 1)⟩ (fun _ => 0)
    intro i
    unfold edge at hj
    simp [a,sEx,sAnd,sLe,sAll,sImp,sLt,graphAt,pairMem,sMem,ep,hj]
  · exact ⟨w.nn _,fun i hi => ((w.nn i).not_gt hi).elim⟩
  intro n ih
  refine ⟨(w.discrete ..).mpr (lt_of_le_of_lt ih.1 (h n)),fun i hi => ?_⟩
  rcases below w hi with l|rfl
  · exact (ih.2 i l).trans (h n)
  · exact h i


omit ca
open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub

theorem subAll (i : Nat) (a : Formula) (τ : Nat → Nat) :
    (Formula.all i a).subst v τ = Formula.all i (a.subst v τ) := by
  have h : Formula.binder i ((a.fv.erase i).biUnion fun j => (v j).varFinset) = i := by
    simp [Formula.binder,v,FirstOrder.Language.Term.varFinset]
  rw [Formula.subst,h,show update v i (FirstOrder.Language.Term.var i) = v from update_eq_self i v]

theorem subEq (x y : Tm) (τ : Nat → Nat) :
    (Formula.equal x y).subst v τ = Formula.equal x y := by
  exact congrArg₂ Formula.equal (tid x) (tid y)

theorem subMem (x : Tm) (i : Nat) (τ : Nat → Nat) :
    (Formula.mem x i).subst v τ = Formula.mem x (τ i) := by
  exact congrArg (fun t => Formula.mem t (τ i)) (tid x)

theorem subNeg (x : Formula) (τ : Nat → Nat) : x.neg.subst v τ = (x.subst v τ).neg := rfl
theorem subImp (x y : Formula) (τ : Nat → Nat) : (x.imp y).subst v τ = (x.subst v τ).imp (y.subst v τ) := rfl
theorem subLt (x y : Tm) (τ : Nat → Nat) : (lt x y).subst v τ = lt x y := by
  let z := ((Arithmetic.succ x).varFinset ∪ y.varFinset).sup id + 1
  change (Formula.ex z (.equal (Arithmetic.add (v z) (Arithmetic.succ x)) y)).subst v τ =
    Formula.ex z (.equal (Arithmetic.add (v z) (Arithmetic.succ x)) y)
  simp only [Formula.ex,subAll,subEq,subNeg]

theorem subTuple (r i h : Nat) (b : Bool) (τ : Nat → Nat) :
    (tuple (some h) r i b).subst v τ = tuple (some (τ h)) r i b := by
  induction r generalizing i b with
  | zero => exact subEq ..
  | succ r ih =>
    cases b <;> simp only [tuple,Formula.ex,Formula.conj,subAll,subLt,subMem,subEq,
      ih,subNeg,subImp,ite_true,Bool.false_eq_true,ite_false]

theorem subHom (r k c h j : Nat) (ne : c ≠ h) :
    (homogeneous r k c h).instSet h j = homogeneous r k c j := by
  change (homogeneous r k c h).subst v (update id h j) = _
  simp only [homogeneous,Formula.ex,Formula.conj,graphAt,pairMem,subAll,subLt,subMem,
    subTuple,subNeg,subImp,update_self,update_of_ne ne,id_eq]

def Tu (H : N → Prop) : Nat → N → Option N → Prop
  | 0,t,_ => t = 0
  | r+1,t,b => ∃ y u, t = P u y ∧ (∀ z ∈ b, y < z) ∧ H y ∧ Tu H r u (some y)

def Any := fun _ : N => True

theorem tuSat (H : Option Nat) (r i : Nat) (b : Bool) (ρ : Env w) :
    S w ρ (tuple H r i b) ↔
      Tu w (fun x => ∀ j ∈ H, belongs w j x) r (ρ i) (if b then some (ρ (i-1)) else none) := by
  induction r generalizing i b ρ with
  | zero => simp [tuple,sEq,Tu]
  | succ r ih =>
    have h : i-1 ≠ i+1 := by omega
    have g : i-1 ≠ i+2 := by omega
    cases b <;> cases H <;>
      simp [tuple,sEx,sAnd,sEq,ep,sLt,sMem,ih,Tu,h,g,
        show i+2-1 = i+1 by omega]

theorem numEval (ρ : Env w) (k : Nat) : E w ρ (Arithmetic.numeral k) = (k : N) := by
  induction k with
  | zero => simp [Arithmetic.numeral]
  | succ k ih => simp [Arithmetic.numeral,ih]

def Colors (r k c : Nat) :=
  ∀ t, Tu w (Any w) r t none → ∃ d, d < (k : N) ∧ E₂ c t d ∧ ∀ e, E₂ c t e → e = d

def Hom (r k c h : Nat) :=
  Unbounded w (belongs w h) ∧ ∃ d, d < (k : N) ∧
    ∀ t, Tu w (belongs w h) r t none → E₂ c t d

theorem colorSat (ρ : Env w) (r k c : Nat) :
    S w ρ (coloring r k c) ↔ Colors w r k c := by
  simp [coloring,sAll,sImp,tuSat,sEx,sAnd,sLt,numEval,graphAt,pairMem,sMem,ep,sEq,
    Colors,edge]
  rfl

theorem homSat (ρ : Env w) (r k c h : Nat) :
    S w ρ (homogeneous r k c h) ↔ Hom w r k c h := by
  simp [homogeneous,sAll,sImp,tuSat,sEx,sAnd,sLt,numEval,graphAt,pairMem,sMem,ep,
    Hom,edge,Unbounded]

theorem assertSat (W : Full ACA0) (ρ : Env W.toWorld) (r k c h : Nat) (ne : c ≠ h) :
    S W.toWorld ρ (assertion r k c h) ↔
      (Colors W.toWorld r k c → ∃ j, Hom W.toWorld r k c j) := by
  simp only [assertion,sImp,colorSat,sExistsSet W,subHom _ _ _ _ _ ne,homSat]


def Lift (f : N → N) : Nat → N → N → Prop
  | 0,t,u => t = 0 ∧ u = 0
  | r+1,t,u => ∃ i a b, t = P a i ∧ u = P b (f i) ∧ Lift f r a b

include ca in
theorem liftCode (f : N → N) (hf : Coded w (fun i x => x = f i)) (r : Nat) :
    Coded w (Lift w f r) := by
  obtain ⟨j,hj⟩ := hf
  unfold edge at hj
  induction r with
  | zero =>
    exact code w ca _ (.conj (.equal (v 0) Arithmetic.zero) (.equal (v 1) Arithmetic.zero))
      ⟨trivial,trivial⟩ (by intro ρ; simp [Lift,sAnd,sEq])
  | succ r ih =>
    obtain ⟨g,hg⟩ := ih
    unfold edge at hg
    let a := Formula.ex 2 (.ex 3 (.ex 4 (.conj (.equal (v 0) (pair (v 3) (v 2)))
      (.conj (.ex 5 (.conj (graphAt j (v 2) (v 5)) (.equal (v 1) (pair (v 4) (v 5)))))
        (graphAt g (v 3) (v 4))))))
    apply code w ca _ a ⟨trivial,⟨trivial,trivial⟩,trivial⟩
    intro ρ
    simp [a,sEx,sAnd,sEq,ep,graphAt,pairMem,sMem,hj,hg,Lift]

theorem liftUnique {f : N → N} {r : Nat} {t u z : N}
    (h : Lift w f r t u) (e : Lift w f r t z) : u = z := by
  induction r generalizing t u z with
  | zero => exact h.2.trans e.2.symm
  | succ r ih =>
    obtain ⟨i,a,b,rfl,rfl,hb⟩ := h
    obtain ⟨j,c,d,hc,rfl,hd⟩ := e
    obtain ⟨rfl,rfl⟩ := pInj w hc
    rw [ih hb hd]

theorem forward {f : N → N} (hf : StrictMono f) {r : Nat} {t : N} {b : Option N}
    (h : Tu w (Any w) r t b) :
    ∃ u, Lift w f r t u ∧ Tu w (Any w) r u (b.map f) := by
  induction r generalizing t b with
  | zero => exact ⟨0,⟨h,rfl⟩,rfl⟩
  | succ r ih =>
    obtain ⟨i,a,rfl,l,_,ha⟩ := h
    obtain ⟨u,hu,gu⟩ := ih ha
    refine ⟨P u (f i),⟨i,a,u,rfl,rfl,hu⟩,f i,u,rfl,?_,trivial,gu⟩
    cases b with
    | none => simp
    | some z => simpa using hf (l z rfl)

def ImageOf (f : N → N) (H : N → Prop) (x : N) := ∃ i, H i ∧ x = f i

theorem backward {f : N → N} (hf : StrictMono f) {H : N → Prop}
    {r : Nat} {t : N} (b : Option N) (h : Tu w (ImageOf w f H) r t (b.map f)) :
    ∃ u, Lift w f r u t ∧ Tu w H r u b := by
  induction r generalizing t b with
  | zero => exact ⟨0,⟨rfl,h⟩,rfl⟩
  | succ r ih =>
    obtain ⟨x,a,rfl,l,⟨i,hi,rfl⟩,ha⟩ := h
    obtain ⟨u,hu,gu⟩ := ih (some i) ha
    refine ⟨P u i,⟨i,u,a,rfl,rfl,hu⟩,i,u,rfl,?_,hi,gu⟩
    cases b with
    | none => simp
    | some z => simpa using hf.lt_iff_lt.mp (l (f z) rfl)

theorem relax {H G : N → Prop} (h : ∀ x, H x → G x) {r : Nat} {t : N}
    {b : Option N} (e : Tu w H r t b) : Tu w G r t none := by
  have allB : ∀ (r : Nat) (t : N) (b : Option N), Tu w H r t b → Tu w G r t b := by
    intro n
    induction n with
    | zero => exact fun _ _ g => g
    | succ n ih =>
      rintro _ _ ⟨x,a,rfl,l,hx,ha⟩
      exact ⟨x,a,rfl,l,h x hx,ih _ _ ha⟩
  cases r with
  | zero => exact e
  | succ r =>
    obtain ⟨x,a,rfl,_,hx,ha⟩ := e
    exact ⟨x,a,rfl,by simp,h x hx,allB _ _ _ ha⟩

theorem boundedTuple {r : Nat} {t y : N} (h : Tu w (Any w) r t none) (l : t < y) :
    Tu w (Any w) r t (some y) := by
  cases r with
  | zero => exact h
  | succ r =>
    obtain ⟨x,a,rfl,_,hx,ha⟩ := h
    exact ⟨x,a,rfl,by simpa using lt_of_le_of_lt (pBound w a x).2 l,hx,ha⟩

def cap : Nat → N → N
  | 0,_ => 0
  | r+1,x => P (cap r x) x

def capTerm : Nat → Tm → Tm
  | 0,_ => Arithmetic.zero
  | r+1,x => pair (capTerm r x) x

theorem capEval (r : Nat) (ρ : Env w) (x : Tm) :
    E w ρ (capTerm r x) = cap w r (E w ρ x) := by
  induction r <;> simp [capTerm,cap,ep, *]

theorem pairMono {a b c d : N} (ha : a ≤ c) (hb : b ≤ d) : P a b ≤ P c d := by
  have h := add_le_add ha hb
  exact add_le_add (add_le_add (mul_le_mul h h (w.nn _) (w.nn _)) ha) le_rfl

theorem capBound {H : N → Prop} {r : Nat} {t y : N}
    (h : Tu w H r t (some y)) : t ≤ cap w r y := by
  induction r generalizing t y with
  | zero => exact le_of_eq h
  | succ r ih =>
    obtain ⟨x,a,rfl,l,_,ha⟩ := h
    have m := (l y rfl).le
    have mono (n) : cap w n x ≤ cap w n y := by
      induction n with
      | zero => exact le_rfl
      | succ n k => exact pairMono w k m
    exact pairMono w ((ih ha).trans (mono r)) m


include ca
theorem queries (c : Nat) : ∃ j, ∀ t d y, E₂ j (P t d) y ↔ E₂ c (P t y) d := by
  obtain ⟨j,hj⟩ := code w ca
    (fun i y => ∃ t d, i = P t d ∧ E₂ c (P t y) d)
    (.ex 2 (.ex 3 (.conj (.equal (v 0) (pair (v 2) (v 3)))
      (graphAt c (pair (v 2) (v 1)) (v 3))))) ⟨trivial,trivial⟩
    (by intro ρ; simp [sEx,sAnd,sEq,ep,graphAt,pairMem,sMem,edge])
  refine ⟨j,fun t d y => (hj ..).trans ?_⟩
  constructor
  · rintro ⟨a,b,e,h⟩
    obtain ⟨rfl,rfl⟩ := pInj w e
    exact h
  · exact fun h => ⟨t,d,rfl,h⟩

/-- The query indexed by (t,d) asks whether appending y to t gives
color d. The cutoff includes all k queries about t. -/
def Stable (j c k : Nat) (t d : N) :=
  d < (k : N) ∧ ∃ y, Good w j (P t k + 1) y ∧ E₂ c (P t y) d

theorem stableCode (j c k : Nat) : Coded w (Stable w j c k) := by
  obtain ⟨g,hg⟩ := goodCode w ca j
  unfold edge at hg
  let K : Tm := Arithmetic.numeral k
  apply code w ca _ (.conj (lt (v 1) K) (.ex 2
    (.conj (graphAt g (Arithmetic.succ (pair (v 0) K)) (v 2))
      (graphAt c (pair (v 0) (v 2)) (v 1))))) ⟨ltAr (v 1) K,trivial,trivial⟩
  intro ρ
  simp [K,Stable,sAnd,sLt,numEval,sEx,graphAt,pairMem,sMem,ep,hg,edge]

theorem agrees {c j k : Nat} (q : ∀ t d y, E₂ j (P t d) y ↔ E₂ c (P t y) d)
    {t d y : N} (s : Stable w j c k t d) (g : Good w j (P t k + 1) y) :
    E₂ c (P t y) d := by
  obtain ⟨l,z,hz,e⟩ := s
  have ltq := (w.discrete ..).mp (add_le_add (pairMono w (le_refl t) l.le) (le_refl 1))
  exact (q ..).mp ((coherent w ca hz g _ ltq).mp ((q ..).mpr e))

theorem stableTotal {r c j k : Nat} (q : ∀ t d y, E₂ j (P t d) y ↔ E₂ c (P t y) d)
    (hc : Colors w (r+1) k c) {t : N} (ht : Tu w (Any w) r t none) :
    ∃ d, d < (k : N) ∧ Stable w j c k t d ∧ ∀ e, Stable w j c k t e → e = d := by
  obtain ⟨y,l,g⟩ := reservoirs w ca j (P t k + 1) t
  obtain ⟨d,hd,e,u⟩ := hc (P t y) ⟨y,t,rfl,by simp,trivial,boundedTuple w ht l⟩
  exact ⟨d,hd,⟨hd,y,g,e⟩,fun a ha => u a (agrees w ca q ha g)⟩

/-- At each step require agreement on every query for every prefix
drawn from points up to and including the current one. -/
theorem thin (j r k : Nat) :
    ∃ f : N → N, Coded w (fun i x => x = f i) ∧ StrictMono f ∧
      (∀ n, n ≤ f n) ∧ ∀ i, Good w j (P (cap w r (f i + 1)) k + 1) (f (i+1)) := by
  obtain ⟨g,hg⟩ := goodCode w ca j
  unfold edge at hg
  let a := Formula.conj (lt (v 0) (v 1))
    (graphAt g (Arithmetic.succ (pair (capTerm r (Arithmetic.succ (v 0)))
      (Arithmetic.numeral k))) (v 1))
  obtain ⟨u,hu⟩ := code w ca (fun x y => x < y ∧ Good w j (P (cap w r (x+1)) k + 1) y)
    a ⟨ltAr (v 0) (v 1),trivial⟩
    (by intro ρ; simp [a,sAnd,sLt,graphAt,pairMem,sMem,ep,capEval,numEval,hg])
  obtain ⟨f,hf,s⟩ := iterateGraph w ca u (by
    intro x
    simp only [hu]
    exact reservoirs w ca j _ x)
  have st (i) := (hu ..).mp (s i)
  have inc := increasing w ca f hf (fun i => (st i).1)
  exact ⟨f,hf,fun _ b h => (inc b).2 _ h,fun i => (inc i).1,fun i => (st i).2⟩

theorem pull (r k c j : Nat) (f : N → N) (hf : Coded w (fun i x => x = f i)) :
    ∃ a, ∀ t d, E₂ a t d ↔ ∃ u, Lift w f r t u ∧ Stable w j c k u d := by
  obtain ⟨l,hl⟩ := liftCode w ca f hf r
  obtain ⟨s,hs⟩ := stableCode w ca j c k
  unfold edge at hl hs
  exact code w ca _ (.ex 2 (.conj (graphAt l (v 0) (v 2)) (graphAt s (v 2) (v 1))))
    ⟨trivial,trivial⟩ (by intro ρ; simp [sEx,sAnd,graphAt,pairMem,sMem,ep,hl,hs])

theorem imageSet (f : N → N) (hf : Coded w (fun i x => x = f i)) (h : Nat) :
    Has w (ImageOf w f (belongs w h)) := by
  obtain ⟨j,hj⟩ := hf
  unfold edge at hj
  apply byFormula w ca _ (.ex 1 (.conj (.mem (v 1) h) (graphAt j (v 1) (v 0))))
    ⟨trivial,trivial⟩ (fun _ => 0)
  intro x
  simp [ImageOf,sEx,sAnd,sMem,graphAt,pairMem,ep,hj]


omit ca in
theorem previous {f : N → N} (hf : StrictMono f) {H : N → Prop}
    {r : Nat} (hr : 1 ≤ r) {t i : N} (ht : Tu w (ImageOf w f H) r t (some (f i))) :
    ∃ m, i = m+1 ∧ t ≤ cap w r (f m+1) := by
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨x,a,rfl,l,⟨u,hu,rfl⟩,ha⟩ := ht
    have ui := hf.lt_iff_lt.mp (l (f i) rfl)
    obtain ⟨m,hm⟩ := w.diff ((w.discrete ..).mpr (lt_of_le_of_lt (w.nn _) ui))
    rw [zero_add,add_comm] at hm
    subst i
    have um := le_of_add_le_add_right ((w.discrete ..).mpr ui)
    have b := (w.discrete (f m) (f m+1)).mp le_rfl
    refine ⟨m,rfl,capBound w (H := ImageOf w f H) (r := r+1) ?_⟩
    exact ⟨f u,a,rfl,by simpa using lt_of_le_of_lt (hf.monotone um) b,⟨u,hu,rfl⟩,ha⟩

/-- Pull the stable coloring back along the enumeration. For a tuple
from the image, its penultimate point is at most the point immediately
preceding the last in the full enumeration. -/
theorem upper {r k : Nat} (hr : 1 ≤ r)
    (ih : ∀ a, Colors w r k a → ∃ h, Hom w r k a h)
    (c : Nat) (hc : Colors w (r+1) k c) : ∃ h, Hom w (r+1) k c h := by
  obtain ⟨j,q⟩ := queries w ca c
  obtain ⟨f,hf,inc,large,good⟩ := thin w ca j r k
  obtain ⟨a,ha⟩ := pull w ca r k c j f hf
  have colors : Colors w r k a := by
    intro t ht
    obtain ⟨u,lu,tu⟩ := forward w inc ht
    obtain ⟨d,hd,sd,unique⟩ := stableTotal w ca q hc tu
    refine ⟨d,hd,(ha ..).mpr ⟨u,lu,sd⟩,?_⟩
    intro e he
    obtain ⟨z,lz,sz⟩ := (ha ..).mp he
    rw [← liftUnique w lu lz] at sz
    exact unique e sz
  obtain ⟨h,ub,d,hd,hom⟩ := ih a colors
  obtain ⟨b,hb⟩ := imageSet w ca f hf h
  refine ⟨b,?_,d,hd,?_⟩
  · intro n
    obtain ⟨i,l,hi⟩ := ub n
    exact ⟨f i,l.trans_le (large i),(hb _).mpr ⟨i,hi,rfl⟩⟩
  intro t ht
  have eq : belongs w b = ImageOf w f (belongs w h) := funext fun x => propext (hb x)
  rw [eq] at ht
  obtain ⟨y,u,rfl,_,⟨i,hi,rfl⟩,tu⟩ := ht
  obtain ⟨s,ls,ts⟩ := backward w inc (some i) tu
  obtain ⟨z,lz,sz⟩ := (ha ..).mp (hom s (relax w (fun _ h' => h') ts))
  rw [← liftUnique w ls lz] at sz
  apply agrees w ca q sz
  obtain ⟨m,rfl,l⟩ := previous w inc hr tu
  intro x hx
  exact good m x (hx.trans_le (add_le_add (pairMono w l (le_refl (k : N))) le_rfl))

omit ca
theorem step : Expected.step := by
  intro r k hr _ ih c h ne
  apply fullComplete (T := ACA0) Set.subset_union_left
  intro W
  let V := W.toWorld
  rw [← V.satId,← congSat V _ (rep V ∘ (V.val ∘ v)) v (by simp)]
  apply (assertSat W (V.val ∘ v) _ _ _ _ ne).mpr
  apply upper V (ofScheme W (C := Formula.IsArithmetic) Set.subset_union_right) hr
  intro a
  have na : a ≠ a+1 := by omega
  apply (assertSat W (V.val ∘ v) r k a (a+1) na).mp
  apply W.valid
  exact RMLogic.parameters _ _ (ih a _ na)

end
end PC2D1.FND05.Ramsey

