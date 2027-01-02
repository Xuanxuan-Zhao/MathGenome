import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PARecCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_01

namespace PC2D1.FND04.PARecCodes
open Arithmetic HilbertSyntax PABase PACollect PARecordExist Graph FiniteRecords Function
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
attribute [local simp] ez es ev eqn impn alln exn conjn len ltn
noncomputable section
variable {n : Nat} {N : Model}

abbrev Fn (n : Nat) := (M : Model) → (Fin n → M) → M
def BuildsFn (u : Fn n) := ∀ (x : Fin n → T) (y : T),
  Rep fun M ρ => y.realize ρ = u M (vals x ρ)
def Describes (a : F) (u : Fn n) := ∀ (M : Model) (ρ : Nat → M),
  sat ρ a ↔ ρ 0 = u M (fun i => ρ (i.val+1))

theorem useSat {a : F} {u : Fn n} (h : Describes a u) (M : Model) (ρ : Nat → M)
    (x : Fin n → T) (y : T) :
    sat ρ (useAt a x y) ↔ y.realize ρ = u M (vals x ρ) := by
  rw [useAt,subSat,h M]
  simp [slots]
  rfl

theorem coded {u : Fn n} (b : BuildsFn u) {f : (Fin n → Nat) → Nat}
    (pr : Primrec f) (e : ∀ x, u std x = f x) : ∃ a, Coded a f ∧ Describes a u := by
  obtain ⟨a,ha,hv,h⟩ := normalRep (s := Finset.range (n+1)) (by
    intro M ρ i hi w
    simp only [Finset.mem_range] at hi
    have k : vals (inputs n) (update ρ i w) = vals (inputs n) ρ := by
      funext j
      exact update_of_ne (by omega : j.val+1 ≠ i) _ _
    simp only [k,ev,update_of_ne (by omega : 0 ≠ i)]) (b (inputs n) (v 0))
  have d : Describes a u := h
  refine ⟨a,⟨pr,ha,fun _ hi => Nat.le_of_lt_succ (Finset.mem_range.mp (hv hi)),
    fun ρ => (d std ρ).trans (iff_of_eq (congrArg (fun y : Nat => ρ 0 = y) (e (fun i => ρ (i.val+1))))),?_⟩,d⟩
  apply validOf
  intro M ρ
  let x := fun i : Fin n => ρ (i.val+1)
  rw [exn]
  refine ⟨u M x,?_⟩
  rw [conjn,d M,alln]
  constructor
  · simp [update,x]
  intro w
  rw [impn,useSat d M,eqn,ev,ev,update_self,update_of_ne (by omega : 0 ≠ n+1),update_self]
  have k : vals (inputs n) (update (update ρ 0 (u M x)) (n+1) w) = x := by
    funext i
    simp [vals,inputs,update,x,Nat.ne_of_lt i.isLt]
  rw [k]
  exact id

abbrev push (r y : N) := recordOp pushM r y
abbrev get (r i : N) := recordOp getM r i

theorem pushRep : Rep fun M ρ => ρ 0 = push (N := M) (ρ 1) (ρ 2) :=
  ⟨_,fieldsPos pushPos,fun M ρ => by simp [fieldsSat,pushSat,fill,push,recordOp]⟩

/-- Copy an argument to a fresh slot before rebinding the graph variables. -/
theorem wire {P : (M : Model) → (Nat → M) → M → Prop} (s : Finset Nat) (t : T)
    (hs : ∀ (M : Model) ρ i, i ∉ s → ∀ w, P M (update ρ i w) w ↔ P M ρ w)
    (h : ∀ i, i ∉ s → Rep fun M ρ => P M ρ (ρ i)) :
    Rep fun M ρ => P M ρ (t.realize ρ) := by
  obtain ⟨i,hi⟩ := fresh (s ∪ t.varFinset)
  simp only [Finset.mem_union,not_or] at hi
  obtain ⟨a,ha,k⟩ := h i hi.1
  exact ⟨_,.ex i (.conj (.bounded (.equal (v i) t)) ha),fun M ρ => by
    simp only [exn,conjn,eqn,ev,update_self,k M,termFresh _ _ hi.2,hs M ρ i hi.1]
    simp⟩

theorem pushTerms (r y z : T) :
    Rep fun M ρ => z.realize ρ = push (N := M) (r.realize ρ) (y.realize ρ) := by
  refine wire (P := fun M ρ w => w = push (N := M) (r.realize ρ) (y.realize ρ))
    (r.varFinset ∪ y.varFinset ∪ {0,1,2}) z ?_ ?_
  · intro M ρ i hi w
    simp only [Finset.mem_union,not_or] at hi
    rw [termFresh _ _ hi.1.1,termFresh _ _ hi.1.2]
  intro i hi
  refine wire (P := fun M ρ w => ρ i = push (N := M) w (y.realize ρ))
    (y.varFinset ∪ {i,0,1,2}) r ?_ ?_
  · intro M ρ j hj w
    simp only [Finset.mem_union,Finset.mem_insert,not_or] at hj
    rw [termFresh _ _ hj.1,update_of_ne (Ne.symm hj.2.1)]
  intro j hj
  refine wire (P := fun M ρ w => ρ i = push (N := M) (ρ j) w)
    {i,j,0,1,2} y ?_ ?_
  · intro M ρ k hk w
    simp only [Finset.mem_insert,not_or] at hk
    rw [update_of_ne (Ne.symm hk.1),update_of_ne (Ne.symm hk.2.1)]
  intro k hk
  obtain ⟨a,ha,e⟩ := pushRep
  refine ⟨_,.ex 0 (.ex 1 (.ex 2 (.conj (.bounded (.equal (v 0) (v i)))
    (.conj (.bounded (.equal (v 1) (v j))) (.conj (.bounded (.equal (v 2) (v k))) ha))))),?_⟩
  intro M ρ
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or] at hi hj hk
  simp [e M,update,hi.2.1,hi.2.2.1,hi.2.2.2,hj.2.2.1,hj.2.2.2.1,hj.2.2.2.2,
    hk.2.2.1,hk.2.2.2.1,hk.2.2.2.2]

/-- A beta record records the successive *codes* of the history lists. -/
def run (u : Fn (n+2)) (x : Fin n → N) (j y : N) :=
  Runs (N := N) (fun r => r = mk Z Z Z)
    (fun i r w => w = push r (u N (Fin.snoc (Fin.snoc x i) r))) j y

theorem runRep {u : Fn (n+2)} (b : BuildsFn u) (x : Fin n → T) (j y : T) :
    Rep fun M ρ => run (N := M) u (vals x ρ) (j.realize ρ) (y.realize ρ) := by
  have transition (i r w : T) : Rep fun M ρ =>
      w.realize ρ = push (N := M) (r.realize ρ)
        (u M (Fin.snoc (Fin.snoc (vals x ρ) (i.realize ρ)) (r.realize ρ))) := by
    let z : Fin (n+2) → T := Fin.snoc (Fin.snoc x i) r
    suffices Rep fun M ρ => ∃ a, a = u M (vals z ρ) ∧
        w.realize ρ = push (N := M) (r.realize ρ) a from
      this.iff fun M ρ => by simp [z]
    refine bindEx (supp z ∪ w.varFinset ∪ r.varFinset) ?_
      (fun a => (b z a).and (pushTerms r a w))
    intro M ρ k hk v' a
    simp only [Finset.mem_union,not_or] at hk
    simp only [valsFresh _ _ hk.1.1,termFresh _ _ hk.1.2,termFresh _ _ hk.2]
  unfold run Runs
  refine bindEx (supp x ∪ j.varFinset ∪ y.varFinset) ?_ ?_
  · intro M ρ k hk v' a
    simp only [Finset.mem_union,not_or] at hk
    simp only [valsFresh _ _ hk.1.1,termFresh _ _ hk.1.2,termFresh _ _ hk.2]
  intro c
  refine bindEx (supp x ∪ j.varFinset ∪ y.varFinset ∪ c.varFinset) ?_ ?_
  · intro M ρ k hk v' a
    simp only [Finset.mem_union,not_or] at hk
    simp only [valsFresh _ _ hk.1.1.1,termFresh _ _ hk.1.1.2,termFresh _ _ hk.1.2,termFresh _ _ hk.2]
  intro d
  refine Rep.and ?_ (Rep.and ?_ (repRead c d j y))
  · exact (repRead c d zero (code zero zero zero)).iff fun M ρ => by simp
  refine bindLt j (supp x ∪ c.varFinset ∪ d.varFinset) ?_ ?_
  · intro M ρ k hk v' a
    simp only [Finset.mem_union,not_or] at hk
    simp only [valsFresh _ _ hk.1.1,termFresh _ _ hk.1.2,termFresh _ _ hk.2]
  intro i
  refine bindEx (supp x ∪ c.varFinset ∪ d.varFinset ∪ i.varFinset) ?_ ?_
  · intro M ρ k hk v' a
    simp only [Finset.mem_union,not_or] at hk
    simp only [valsFresh _ _ hk.1.1.1,termFresh _ _ hk.1.1.2,termFresh _ _ hk.1.2,termFresh _ _ hk.2]
  intro r
  refine bindEx (supp x ∪ c.varFinset ∪ d.varFinset ∪ i.varFinset ∪ r.varFinset) ?_ ?_
  · intro M ρ k hk v' a
    simp only [Finset.mem_union,not_or] at hk
    simp only [valsFresh _ _ hk.1.1.1.1,termFresh _ _ hk.1.1.1.2,termFresh _ _ hk.1.1.2,
      termFresh _ _ hk.1.2,termFresh _ _ hk.2]
  intro w
  exact (repRead c d i r).and ((repRead c d (succ i) w).and (transition i r w))

structure Update (n : Nat) where
  fn : Fn (n+2)
  build : BuildsFn fn
  f : (Fin (n+2) → Nat) → Nat
  pr : Primrec f
  correct : ∀ x, fn std x = f x

namespace Update
variable (u : Update n)
def params (n : Nat) := fun i : Fin n => v (i.val+4)
def env (x : Fin n → N) (a b : N) := fun i : Nat =>
  if i = 2 then a else if i = 3 then b else if h : i-4 < n then x ⟨i-4,h⟩ else Z

theorem uniqueRun (x : Fin n → N) : ∀ j, ∃! y, run u.fn x j y := by
  obtain ⟨a,_,ha⟩ := runRep u.build (params n) (v 0) (v 1)
  obtain ⟨b,_,hb⟩ := runRep u.build (params n) (v 0) (v 2)
  refine ind (.ex 1 (a.conj (.all 2 (b.imp (.equal (v 2) (v 1)))))) 0 (env x Z Z)
    (fun j => ∃! y, run u.fn x j y) ?_ ?_ ?_
  · intro j
    have k (r : N) : vals (params n) (update (update (env x Z Z) 0 j) 1 r) = x := by
      funext i
      simp [params,vals,env,update,i.isLt]
    have l (r s : N) : vals (params n) (update (update (update (env x Z Z) 0 j) 1 r) 2 s) = x := by
      funext i
      simp [params,vals,env,update,i.isLt]
    simp [ha N,hb N,k,l,ExistsUnique]
  · simp [run,runZero,ExistsUnique]
  · intro j ih
    obtain ⟨r,hr,kr⟩ := ih
    refine ⟨push r (u.fn N (Fin.snoc (Fin.snoc x j) r)),runSucc.mpr ⟨r,hr,rfl⟩,?_⟩
    intro y hy
    obtain ⟨s,hs,he⟩ := runSucc.mp hy
    rw [kr s hs] at he
    exact he

def hist (x : Fin n → N) (j : N) := (u.uniqueRun x j).choose

theorem runs (x : Fin n → N) (j y : N) : run u.fn x j y ↔ y = u.hist x j :=
  ⟨fun h => (u.uniqueRun x j).unique h (u.uniqueRun x j).choose_spec.1,
    by rintro rfl; exact (u.uniqueRun x j).choose_spec.1⟩

theorem initial (x : Fin n → N) : u.hist x Z = FiniteRecords.mk Z Z Z :=
  by simpa only [run,runZero] using (u.runs x Z _).mpr rfl

theorem advance (x : Fin n → N) (j : N) : u.hist x (S j) =
    push (u.hist x j) (u.fn N (Fin.snoc (Fin.snoc x j) (u.hist x j))) :=
  ((u.runs x (S j) _).mp (runSucc.mpr ⟨_,(u.runs x j _).mpr rfl,rfl⟩)).symm

theorem buildsHist (x : Fin n → T) (j y : T) :
    Rep fun M ρ => y.realize ρ = u.hist (N := M) (vals x ρ) (j.realize ρ) :=
  (runRep u.build x j y).iff fun _ _ => u.runs _ _ _

open private snocPR tuplePR from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PR

theorem histPR {α : Type} [Primcodable α] {x : α → Fin n → Nat} {j : α → Nat}
    (hx : Primrec x) (hj : Primrec j) : Primrec fun a => history u.f (x a) (j a) := by
  let step := fun (a : α) (q : Nat × Nat) =>
    Records.extend q.2 (u.f (Fin.snoc (Fin.snoc (x a) q.1) q.2))
  have h : Primrec₂ step :=
    (Records.operationsPR.2.2.2.2.2.2.comp (Primrec.snd.comp .snd)
      (u.pr.comp (snocPR (snocPR (hx.comp .fst) (Primrec.fst.comp .snd))
        (Primrec.snd.comp .snd)))).to₂
  refine (Primrec.nat_rec' hj (.const Records.empty) h).of_eq ?_
  intro a
  induction j a with
  | zero => rfl
  | succ k ih => simp only [ih,step,history]

theorem histStd (x : Fin n → Nat) (j : Nat) : u.hist (N := std) x j = history u.f x j := by
  induction j with
  | zero =>
    refine (u.initial (N := std) x).trans ?_
    change 2 = history u.f x 0
    rfl
  | succ j ih =>
    change u.hist (N := std) x (S (M := std) j) = _
    refine (u.advance (N := std) x j).trans ?_
    refine (pushStd _ _).trans ?_
    rw [history]
    exact congrArg₂ Records.extend ih ((u.correct _).trans
      (congrArg (fun r : Nat => u.f (Fin.snoc (Fin.snoc x j) r)) ih))

def result : Fn (n+1) := fun M x => u.hist (N := M) (Fin.init x) (x (Fin.last n))

theorem resultGraph : ∃ t, Coded t (table u.f) ∧ Describes t u.result := by
  apply coded (u := u.result)
  · intro x y
    have h := u.buildsHist (Fin.init x) (x (Fin.last n)) y
    exact h.iff fun M ρ => by
      have k : Fin.init (vals x ρ) = vals (Fin.init x) ρ := rfl
      rw [result,k]
      rfl
  · exact u.histPR (tuplePR fun i => Primrec.fin_app.comp .id (.const i.castSucc))
      (Primrec.fin_app.comp .id (.const (Fin.last n)))
  · intro x
    exact u.histStd _ _

theorem tabSat {t : F} (h : Describes t u.result) (M : Model) (ρ : Nat → M)
    (x : Fin n → T) (j r : T) :
    sat ρ (tab t x j r) ↔ r.realize ρ = u.hist (N := M) (vals x ρ) (j.realize ρ) := by
  rw [tab,useSat h M,snocVals,result,Fin.init_snoc,Fin.snoc_last]

/-- PA induction on a property of the stage and its computed history. Slots
0 and 1 hold these two values, with slots 2 and 3 reserved for extra parameters. -/
theorem histInd {t : F} (h : Describes t u.result) (x : Fin n → N) (a b : N)
    (d : F) (P : N → N → Prop)
    (e : ∀ j r, sat (update (update (env x a b) 0 j) 1 r) d ↔ P j r)
    (init : P Z (u.hist x Z))
    (step : ∀ j, P j (u.hist x j) → P (S j) (u.hist x (S j))) :
    ∀ j, P j (u.hist x j) := by
  refine ind (.all 1 ((tab t (params n) (v 0) (v 1)).imp d)) 0 (env x a b)
    (fun j => P j (u.hist x j)) ?_ init step
  intro j
  have k (r : N) : vals (params n) (update (update (env x a b) 0 j) 1 r) = x := by
    funext i
    simp [params,vals,env,update,i.isLt]
  simp [u.tabSat h N,k,e]

theorem size {t l : F} (h : Describes t u.result) (hl : U (@fst) l)
    (x : Fin n → N) : ∀ j, fst (u.hist x j) = j := by
  refine u.histInd h x Z Z (at1 l (v 1) (v 0)) (fun j r => fst r = j) ?_ ?_ ?_
  · intro j r
    rw [hl N]
    simp [eq_comm]
  · simp [initial,FiniteRecords.mk]
  · intro j ih
    rw [advance]
    exact (pushLaw _ _ _ _ Z).1.symm.trans (congrArg S ih)

/-- On passing the requested index, the new value is at the end. All
subsequent extensions preserve it by the old-entry clause of pushLaw. -/
theorem entry {t l g : F} (h : Describes t u.result) (hl : U (@fst) l)
    (hg : V (fun _ => recordOp getM) g) (x : Fin n → N) (i : N) :
    ∀ j, R i j → get (u.hist x j) i = u.fn N (Fin.snoc (Fin.snoc x i) (u.hist x i)) := by
  let y := u.fn N (Fin.snoc (Fin.snoc x i) (u.hist x i))
  refine u.histInd h x i y ((Arithmetic.lt (v 2) (v 0)).imp (at2 g (v 1) (v 2) (v 3)))
    (fun j r => R i j → get r i = y) ?_ (fun hi => (excl hi (botD _)).elim) ?_
  · intro j r
    unfold V at hg
    simp [hg N,env,get,eq_comm]
  intro j ih hi
  have sz := u.size h hl x j
  rw [advance]
  have law := pushLaw (fst (u.hist x j)) (numerator (u.hist x j)) (increment (u.hist x j))
    (u.fn N (Fin.snoc (Fin.snoc x j) (u.hist x j))) i
  rcases splitD (succD.mp hi) with lt|rfl
  · exact (law.2.2 (sz.symm ▸ lt)).symm.trans (ih lt)
  · exact (congrArg (get (push (u.hist x i) y)) sz.symm).trans law.2.1.symm

structure Lists (l g p : F) : Prop where
  size : U (@fst) l
  access : V (fun _ => recordOp getM) g
  append : V (fun _ => recordOp pushM) p

variable {l g p a t : F}

theorem historyLaws (L : Lists l g p) (ca : Coded a u.f) (da : Describes a u.fn)
    (ct : Coded t (table u.f)) (dt : Describes t u.result) :
    History l g p u.f a t := by
  have hl := L.size
  have hg := L.access
  have hp := L.append
  unfold U at hl
  unfold V at hg hp
  refine ⟨ca,ct,?_,?_,?_,?_,?_⟩
  · intro x
    apply validOf
    intro M ρ
    simp [u.tabSat dt M,initial]
  · intro x j r
    apply validOf
    intro M ρ
    rw [impn,u.tabSat dt M,hl M]
    intro hr
    rw [hr,u.size dt hl]
  · intro x j r y s
    apply validOf
    intro M ρ
    simp only [impn,u.tabSat dt M,upd,equivalent,conjn,hp M,es]
    simp only [tab,useSat da M,snocVals]
    intro hr hy
    rw [hy,hr,advance]
    exact ⟨id,id⟩
  · intro x j k r s y
    apply validOf
    intro M ρ
    simp only [impn,ltn,u.tabSat dt M,upd,equivalent,conjn,hg M]
    intro hj hr hs
    have e := u.entry dt hl hg (vals x ρ) _ _ hj
    unfold get at e
    simp only [tab,useSat da M,snocVals,hr,hs,e]
    exact ⟨id,id⟩
  · intro x i j k r s y
    apply validOf
    intro M ρ
    simp only [impn,ltn,len,u.tabSat dt M,hg M]
    intro hi hj hr hs hy
    rw [hy,hr,hs]
    exact (u.entry dt hl hg _ _ _ hi).trans (u.entry dt hl hg _ _ _ (shift hi hj)).symm

def schemeUpdate (s : PRScheme (n+2)) : Update n where
  fn M := meaning M s
  build x y := (builds s x y).iff fun M _ => relMeaning M s _ _
  f := s.eval
  pr := PRScheme.evalPR s
  correct x := ((relMeaning std s _ _).mp (standardRel s x)).symm

def lineUpdate (s : PRScheme (n+3)) : Update (n+2) where
  fn M x := meaning M s (Fin.init x)
  build x y := (builds s (Fin.init x) y).iff fun M _ => relMeaning M s _ _
  f := along s
  pr := (PRScheme.evalPR s).comp (tuplePR fun i => Primrec.fin_app.comp .id (.const i.castSucc))
  correct x := ((relMeaning std s _ _).mp (standardRel s (Fin.init x))).symm

theorem lineGraph {G : Family} (c : Correct G) (L : Lists l g p) (s : PRScheme (n+3)) :
    ∃ t, Line G l g p s t ∧ Describes t (lineUpdate s).result := by
  let w := lineUpdate s
  obtain ⟨a,ca,da⟩ := coded w.build w.pr w.correct
  obtain ⟨t,ct,dt⟩ := w.resultGraph
  refine ⟨t,⟨a,w.historyLaws L ca da ct dt,?_⟩,dt⟩
  intro x i r y
  apply validOf
  intro M ρ
  simp only [equivalent,conjn,impn,upd,tab,useSat da M,appSat c M,relMeaning,snocVals]
  simp [w,lineUpdate]

def stage (x : Fin (n+2) → N) := Fin.init x (Fin.last n)

theorem packStd (x y : Nat) : pk (N := std) x y = Pack.pack x y := by
  change (x+y)*(x+y)+x+1 = _
  rw [Pack.pack,pow_two]

def combine (r c : Update (n+2)) : Fn (n+2) := fun _ x =>
  pk (r.hist x (S (stage x))) (c.hist x (stage x))

theorem buildsCombine (r c : Update (n+2)) : BuildsFn (combine r c) := by
  intro x y
  let j := x (Fin.last n).castSucc
  suffices Rep fun M ρ => ∃ a b : M, a = r.hist (vals x ρ) (S (j.realize ρ)) ∧
      b = c.hist (vals x ρ) (j.realize ρ) ∧ y.realize ρ = pk a b from
    this.iff fun M ρ => by simp; rfl
  refine bindEx (supp x ∪ j.varFinset ∪ y.varFinset) ?_ ?_
  · intro M ρ i hi w a
    simp only [Finset.mem_union,not_or] at hi
    simp only [valsFresh _ _ hi.1.1,termFresh _ _ hi.1.2,termFresh _ _ hi.2]
  intro a
  refine bindEx (supp x ∪ j.varFinset ∪ y.varFinset ∪ a.varFinset) ?_ ?_
  · intro M ρ i hi w b
    simp only [Finset.mem_union,not_or] at hi
    simp only [valsFresh _ _ hi.1.1.1,termFresh _ _ hi.1.1.2,termFresh _ _ hi.1.2,termFresh _ _ hi.2]
  intro b
  exact (r.buildsHist x (succ j) a).and ((c.buildsHist x j b).and
    ⟨_,.bounded (.equal y (pair a b)),fun M ρ => by simp⟩)

def squareUpdate (f h : PRScheme (n+3)) : Update n where
  fn := combine (lineUpdate f) (lineUpdate h)
  build := buildsCombine _ _
  f := border f h
  pr := by
    have hj : Primrec fun x : Fin (n+2) → Nat => Fin.init x (Fin.last n) :=
      Primrec.fin_app.comp .id (.const (Fin.last n).castSucc)
    exact Pack.packPR.comp ((lineUpdate f).histPR .id (Primrec.succ.comp hj))
      ((lineUpdate h).histPR .id hj)
  correct x := (packStd _ _).trans (congrArg₂ Pack.pack
    ((lineUpdate f).histStd x (Nat.succ (Fin.init x (Fin.last n))))
    ((lineUpdate h).histStd x (Fin.init x (Fin.last n))))

theorem squareGraph {G : Family} (c : Correct G) (L : Lists l g p) (f h : PRScheme (n+3)) :
    Square G l g p f h := by
  obtain ⟨r,lr,dr⟩ := lineGraph c L f
  obtain ⟨s,ls,ds⟩ := lineGraph c L h
  let w := squareUpdate f h
  obtain ⟨a,ca,da⟩ := coded w.build w.pr w.correct
  obtain ⟨t,ct,dt⟩ := w.resultGraph
  refine ⟨r,s,a,t,lr,ls,w.historyLaws L ca da ct dt,?_⟩
  intro x j z b d
  apply validOf
  intro M ρ
  rw [impn,(lineUpdate f).tabSat dr M,impn,(lineUpdate h).tabSat ds M,upd,tab,useSat da M,pairSat]
  intro hb hd
  rw [hb,hd]
  simp only [w,squareUpdate,combine,stage,snocVals,Fin.init_snoc,Fin.snoc_last,es]

end Update

open Update

/-- Keep the semantic witnesses for the record graphs, so that the same
read and append operations occur in both the recursion and its PA laws. -/
theorem listGraphs : ∃ l b c d g cut p,
    unary l Pack.left ∧ unary b Pack.right ∧ binary g Records.read ∧ binary p Records.extend ∧
    Laws l b l c d g cut p ∧ Lists l g p := by
  have field (i : Nat) : Rep fun M ρ => ρ 0 = fill (N := M) ρ i := by
    exact ⟨_,fieldsPos (.bounded (.equal (v 0) (v i))),fun M ρ => by
      simp only [fieldsSat,eqn,ev]
      simp [fill]⟩
  obtain ⟨l,ul,hl⟩ := unaryGraph (@fst) Pack.left (fun x => (decodeStd x).1)
    ((field 3).iff fun M ρ => by simp [fill])
  obtain ⟨b,ub,hb⟩ := unaryGraph (@snd) Pack.right (fun x => (decodeStd x).2)
    ((field 4).iff fun M ρ => by simp [fill])
  obtain ⟨c,_,hc⟩ := unaryGraph (@numerator) Records.num
    (fun x => by unfold numerator; rw [(decodeStd x).2]; exact (decodeStd _).1)
    ((field 5).iff fun M ρ => by simp [fill,numerator])
  obtain ⟨d,_,hd⟩ := unaryGraph (@increment) Records.step
    (fun x => by unfold increment; rw [(decodeStd x).2]; exact (decodeStd _).2)
    ((field 6).iff fun M ρ => by simp [fill,increment])
  have readPos : Positive getF := .bounded (both
    (.imp (.cmp true _ _) (rdDelta _ _ _ _ (by decide))) (.imp (.cmp false _ _) (.equal _ _)))
  have restrictPos : Positive cutF := .bounded (both
    (.imp (.cmp false _ _) (.equal _ _)) (.imp (.cmp false _ _) (.equal _ _)))
  obtain ⟨g,ug,hg⟩ := binaryGraph (fun _ => recordOp getM) Records.read getStd
    ⟨_,fieldsPos readPos,fun M ρ => by simp [fieldsSat,getSat,fill,recordOp]⟩
  obtain ⟨cut,_,hk⟩ := binaryGraph (fun _ => recordOp cutM) Records.restrict cutStd
    ⟨_,fieldsPos restrictPos,fun M ρ => by simp [fieldsSat,cutSat,fill,recordOp]⟩
  obtain ⟨p,up',hp⟩ := binaryGraph (fun _ => recordOp pushM) Records.extend pushStd pushRep
  exact ⟨l,b,c,d,g,cut,p,ul,ub,ug,up',FiniteRecords.laws hl hb hc hd hg hk hp,hl,hg,hp⟩

theorem representation : expected := by
  obtain ⟨G,hG,hf⟩ := familyExists
  have cg {m} (s : PRScheme m) : Coded (G s) s.eval :=
    ⟨PRScheme.evalPR s,(hf s).1,(hf s).2,standardCorrect hG s,functional hG s⟩
  obtain ⟨l,b,c,d,g,k,p,ul,ub,ug,hp,laws,L⟩ := listGraphs
  refine ⟨G,l,b,l,c,d,g,k,p,fun s => cg s,equations hG,eliminates hG,ul,ub,ul,ug,hp,
    laws,?_,fun f h => squareGraph hG L f h⟩
  intro m s
  let u := schemeUpdate s
  obtain ⟨t,ct,dt⟩ := u.resultGraph
  have da : Describes (G s) u.fn := fun M ρ => (hG s M ρ).trans (relMeaning M s _ _)
  exact ⟨t,u.historyLaws L (cg s) da ct dt⟩

end
end PC2D1.FND04.PARecCodes
