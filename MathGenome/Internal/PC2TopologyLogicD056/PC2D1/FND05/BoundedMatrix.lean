import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BoundedMatrix
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Hierarchy
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_01

namespace PC2D1.FND05.BoundedMatrix
open FND04 Arithmetic Pair PairData Hierarchy OracleBlocks Function
noncomputable section

open scoped Classical
def flag (p : Prop) : ℕ := if p then 1 else 0

def Test (P : Set ℕ → ℕ → Prop) :=
  Generated (fun X x => Part.some (flag (P X x)))

variable {P Q : Set ℕ → ℕ → Prop}

theorem Test.congr (h : Test P) (e : ∀ X x, P X x ↔ Q X x) : Test Q :=
  (show P = Q from funext fun X => funext fun x => propext (e X x)) ▸ h

theorem Test.pre (h : Test P) {f : ℕ → ℕ} (hf : Primrec f) :
    Test fun X x => P X (f x) := by
  unfold Test at *
  simpa only [Part.bind_some] using (Generated.pr f hf).bind h

theorem Test.pr {p : ℕ → Prop} [DecidablePred p] (hp : PrimrecPred p) :
    Test fun _ x => p x := by
  apply Generated.pr
  exact (Primrec.ite hp (.const 1) (.const 0)).of_eq fun x => by simp [flag]

theorem Test.neg (h : Test P) : Test fun X x => ¬ P X x := by
  have e (p : Prop) : flag (¬p) = 1 - flag p := by by_cases hp : p <;> simp [flag,hp]
  unfold Test at *
  simpa only [Part.bind_some,e] using h.bind
    (.pr (fun n => 1 - n) (Primrec.nat_sub.comp (.const 1) .id))

theorem left (x y : ℕ) : fstT (pairT x y) = x := (projections x y).1
theorem right (x y : ℕ) : sndT (pairT x y) = y := (projections x y).2
attribute [local simp] left right

theorem Test.and (h : Test P) (g : Test Q) : Test fun X x => P X x ∧ Q X x := by
  have e (p q : Prop) : flag (p ∧ q) = flag p * flag q := by
    by_cases hp : p <;> simp [flag,hp]
  unfold Test at *
  simpa only [Part.bind_some, Part.map_some, left, right, e] using
    (h.pair g).bind (.pr (fun n => fstT n * sndT n) (Primrec.nat_mul.comp fstT_pr sndT_pr))

theorem Test.imp (h : Test P) (g : Test Q) : Test fun X x => P X x → Q X x :=
  (h.and g.neg).neg.congr fun _ _ => by tauto

theorem Test.allLt (h : Test P) {f : ℕ → ℕ} (hf : Primrec f) :
    Test fun X x => ∀ j < f x, P X (pairT x j) := by
  let step : Family := fun X z =>
    Part.some (sndT (sndT z) * flag (P X (pairT (fstT z) (fstT (sndT z)))))
  have hs : Generated step := by
    have hp := h.pre (pairT_pr.comp fstT_pr (fstT_pr.comp sndT_pr))
    unfold Test at hp
    simpa only [Part.bind_some, Part.map_some, left, right, step] using
      ((Generated.pr _ (sndT_pr.comp sndT_pr)).pair hp).bind
        (.pr (fun n => fstT n * sndT n) (Primrec.nat_mul.comp fstT_pr sndT_pr))
  let init : Family := fun _ _ => Part.some 1
  have hi : Generated init := .pr _ (.const 1)
  have eq (X x n) : iteration init step X x n =
      Part.some (flag (∀ j < n, P X (pairT x j))) := by
    induction n with
    | zero => simp [iteration,init,flag]
    | succ n ih =>
      rw [iteration,ih,Part.bind_some]
      rw [Nat.forall_lt_succ_right]
      simp only [step,left,right,flag,Part.some_inj]
      split_ifs <;> simp_all
  simpa only [Test, id_eq, Part.bind_some,left,right,eq] using
    (Generated.pr _ (pairT_pr.comp Primrec.id hf)).bind (generatedIteration _ _ hi hs)

theorem Test.decides (h : Test P) (X : Set ℕ) : Oracle.turingLE {x | P X x} X := by
  obtain ⟨e,he⟩ := Generated.uniform h
  refine ⟨e,fun x => ?_⟩
  rw [he]
  by_cases hp : P X x <;> simp [Oracle.characteristic,Oracle.bit,flag,hp]

abbrev Env := ℕ → ℕ
def sat (a : Fm [1]) (X : Set ℕ) (ρ : Env) : Prop :=
  letI := expansion X
  a.toFOL.Realize ρ
def val (t : Tm [1]) (ρ : Env) : ℕ :=
  letI := expansion ∅
  t.realize ρ

def Effective (ρ : ℕ → Env) := ∀ i, Primrec fun z => ρ z i
theorem valEq (X : Set ℕ) (ρ : Env) (t : Tm [1]) :
    letI := expansion X
    t.realize ρ = val t ρ := by
  induction t with
  | var => rfl
  | func f ts ih =>
    change natOp f _ = natOp f _
    exact congrArg (natOp f) (funext ih)

theorem satEq (s t : Tm [1]) (X ρ) :
    sat (.equal s t) X ρ ↔ val s ρ = val t ρ := by
  letI := expansion X
  change s.realize ρ = t.realize ρ ↔ _
  rw [valEq X, valEq X]


theorem termPR (t : Tm [1]) {ρ} (h : Effective ρ) : Primrec fun z => val t (ρ z) := by
  induction t with
  | var i => exact h i
  | func f ts ih =>
    change Op _ at f
    cases f with
    | zero => exact Primrec.const 0
    | succ => exact Primrec.succ.comp (ih 0)
    | add => exact Primrec.nat_add.comp (ih 0) (ih 1)
    | mul => exact Primrec.nat_mul.comp (ih 0) (ih 1)

theorem satEx (a : Fm [1]) (i X ρ) :
    sat (.ex i a) X ρ ↔ ∃ j, sat a X (update ρ i j) := by
  change (¬ ∀ j, ¬ sat a X (update ρ i j)) ↔ _
  simp

theorem satLe (s t : Tm [1]) (X ρ) :
    sat (Arithmetic.le s t) X ρ ↔ val s ρ ≤ val t ρ := by
  let i := (s.varFinset ∪ t.varFinset).sup id + 1
  have e (u : Tm [1]) (hu : u.varFinset ⊆ s.varFinset ∪ t.varFinset) (m : ℕ) :
      val u (update ρ i m) = val u ρ := by
    letI := expansion ∅
    apply FOL.SubProof.termDep
    intro j hj
    exact update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (hu hj)))) _ _
  rw [Arithmetic.le,satEx]
  simp only [satEq]
  change (∃ j, update ρ i j i + val s (update ρ i j) = val t (update ρ i j)) ↔ _
  simp only [update_self,e s Finset.subset_union_left,e t Finset.subset_union_right]
  constructor
  · rintro ⟨j,hj⟩
    omega
  · intro h
    exact ⟨val t ρ - val s ρ, by omega⟩

def limit (b : Bool) (n : ℕ) := if b then n else n+1

theorem satCmp (b : Bool) (s t : Tm [1]) (X ρ) :
    sat (comparison b s t) X ρ ↔ val s ρ < limit b (val t ρ) := by
  cases b
  · exact (satLe s t X ρ).trans Nat.lt_succ_iff.symm
  · exact satLe (succ s) t X ρ

theorem limitPR (b : Bool) (t : Tm [1]) {ρ} (h : Effective ρ) :
    Primrec fun z => limit b (val t (ρ z)) := by
  cases b
  · exact Primrec.succ.comp (termPR t h)
  · exact termPR t h

def extend (ρ : ℕ → Env) (i : ℕ) (z : ℕ) := update (ρ (fstT z)) i (sndT z)
theorem Effective.extendAt {ρ} (h : Effective ρ) (i : ℕ) : Effective (extend ρ i) := by
  intro j
  by_cases e : j = i
  · subst j
    simpa [extend] using sndT_pr
  · simpa [extend,e] using (h j).comp fstT_pr

theorem boundCmp (b : Bool) (i : ℕ) (t : Tm [1]) (ht : i ∉ t.varFinset) (X ρ j) :
    sat (comparison b (.var i) t) X (update ρ i j) ↔ j < limit b (val t ρ) := by
  rw [satCmp]
  have e : val t (update ρ i j) = val t ρ := by
    letI := expansion ∅
    apply FOL.SubProof.termDep
    exact fun x hx => update_of_ne (by rintro rfl; contradiction) _ _
  rw [e]
  change update ρ i j i < _ ↔ _
  rw [update_self]

theorem boundedTest {a} (ha : Bounded a) {ρ} (h : Effective ρ) :
    Test fun X z => sat a X (ρ z) := by
  induction ha generalizing ρ with
  | equal s t =>
    exact (Test.pr (Primrec.eq.comp (termPR s h) (termPR t h))).congr
      fun X z => (satEq s t X (ρ z)).symm
  | oracle t =>
    have he : Test fun X z => z ∈ X := by
      have e : (fun X z => Part.some (flag (z ∈ X))) =
          (fun X z => Part.some (Oracle.characteristic X z)) := by
        funext X z
        by_cases hz : z ∈ X <;> simp [flag,Oracle.characteristic,Oracle.bit,hz]
      unfold Test
      rw [e]
      exact .ask
    exact (he.pre (termPR t h)).congr fun X z => by
      rw [← valEq X]
      exact (realize_oracle X t (ρ z)).symm
  | cmp b s t =>
    exact (Test.pr (Primrec.nat_lt.comp (termPR s h) (limitPR b t h))).congr
      fun X z => (satCmp b s t X (ρ z)).symm
  | neg _ ih => exact (ih h).neg
  | imp _ _ ih jh => exact (ih h).imp (jh h)
  | @all b i t a ht _ ih =>
    apply ((ih (h.extendAt i)).allLt (limitPR b t h)).congr
    intro X z
    change _ ↔ ∀ j, sat (comparison b (.var i) t) X (update (ρ z) i j) →
      sat a X (update (ρ z) i j)
    simp only [extend,left,right,boundCmp b i t ht]
  | @ex b i t a ht _ ih =>
    apply ((ih (h.extendAt i)).neg.allLt (limitPR b t h)).neg.congr
    intro X z
    rw [boundedEx,satEx]
    have ec (u v : Fm [1]) (r : Env) : sat (u.conj v) X r ↔ sat u X r ∧ sat v X r := by
      change (¬ (sat u X r → ¬ sat v X r)) ↔ _
      tauto
    simp [ec,extend,boundCmp b i t ht]
  | @alpha a b _ hab ih =>
    apply (ih h).congr
    intro X z
    letI := expansion X
    unfold sat
    rw [← (Hilbert.truth a.toFOL (ρ z)).1, Hilbert.alpha a b hab, (Hilbert.truth _ _).1]

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | 1, z => [z]
  | n+2, z => fstT z :: unpack (n+1) (sndT z)

theorem unpackPR : ∀ n, Primrec (unpack n)
  | 0 => Primrec.const []
  | 1 => Primrec.list_cons.comp .id (.const [])
  | n+2 => Primrec.list_cons.comp fstT_pr ((unpackPR (n+1)).comp sndT_pr)

theorem unpackTuple (xs : List ℕ) : unpack xs.length (tupleT xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.length_cons, tupleT, unpack, left, right]
      exact congrArg (List.cons x) ih

def inputs (p : Env) (xs : List ℕ) : Env := fun i => xs.getD i (p i)
def ListEffective (r : List ℕ → Env) := ∀ i, Primrec fun xs => r xs i

theorem inputsPR (p : Env) : ListEffective (inputs p) :=
  fun i => (Primrec.list_getD (p i)).comp .id (.const i)

theorem inputsOfFn {k} (x : Fin k → ℕ) (p : Env) :
    inputs p (List.ofFn x) = fun i => if h : i < k then x ⟨i,h⟩ else p i := by
  funext i
  by_cases h : i < k <;> simp [inputs,List.getD,List.getElem?_ofFn,h]

theorem matrix {a} (ha : Bounded a) (l : ℕ) (X : Set ℕ) {r} (hr : ListEffective r) :
    ∃ D, Oracle.turingLE D X ∧ ∀ xs : List ℕ, xs.length = l →
      (sat a X (r xs) ↔ tupleT xs ∈ D) := by
  refine ⟨_, (boundedTest ha (ρ := fun z => r (unpack l z))
    (fun i => (hr i).comp (unpackPR l))).decides X, ?_⟩
  rintro xs rfl
  change _ ↔ sat a X (r (unpack xs.length (tupleT xs)))
  rw [unpackTuple]

theorem boundedDecision : Expected.boundedDecision := by
  rintro X k A a ha ⟨p,hp⟩
  obtain ⟨D,hD,e⟩ := matrix ha k X (inputsPR p)
  refine ⟨D,hD,fun x => ?_⟩
  rw [← e _ (List.length_ofFn), inputsOfFn]
  exact hp x

def assign : List ℕ → Env → ℕ → Env
  | [], r, _ => r
  | i :: is, r, u => assign is (update r i (fstT u)) (sndT u)

theorem assignPR (is : List ℕ) {r} (hr : ListEffective r) {f : List ℕ → ℕ} (hf : Primrec f) :
    ListEffective fun xs => assign is (r xs) (f xs) := by
  induction is generalizing r f with
  | nil => exact hr
  | cons i is ih =>
    apply ih (r := fun xs => update (r xs) i (fstT (f xs))) _ (sndT_pr.comp hf)
    intro j
    by_cases e : j = i
    · subst j
      simpa using fstT_pr.comp hf
    · simpa [e] using hr j

theorem blockEx (is : List ℕ) (a : Fm [1]) (X r) :
    sat (exBlock is a) X r ↔ ∃ u, sat a X (assign is r u) := by
  induction is generalizing r with
  | nil => simp [exBlock,assign]
  | cons i is ih =>
    change sat (.ex i (exBlock is a)) X r ↔ _
    simp only [satEx,ih,assign]
    exact ⟨fun ⟨x,y,h⟩ => ⟨pairT x y,by simpa using h⟩,
      fun ⟨u,h⟩ => ⟨_,_,h⟩⟩

theorem blockAll (is : List ℕ) (a : Fm [1]) (X r) :
    sat (allBlock is a) X r ↔ ∀ u, sat a X (assign is r u) := by
  induction is generalizing r with
  | nil => simp [allBlock,assign]
  | cons i is ih =>
    change (∀ j, sat (allBlock is a) X (update r i j)) ↔ _
    simp only [ih,assign]
    exact ⟨fun h u => h _ _, fun h x y => by simpa using h (pairT x y)⟩

def move (r : List ℕ → Env) (l : ℕ) (is : List ℕ) (xs : List ℕ) :=
  assign is (r (xs.take l)) (xs.getD l 0)

theorem movePR {r} (hr : ListEffective r) (l is) : ListEffective (move r l is) :=
  assignPR is (r := fun xs => r (xs.take l))
    (fun i => (hr i).comp (Primrec.list_take.comp (.const l) .id))
    ((Primrec.list_getD 0).comp .id (.const l))

theorem moveEq (r l is) (xs : List ℕ) (e : xs.length = l) (u : ℕ) :
    move r l is (xs ++ [u]) = assign is (r xs) u := by
  subst l
  simp [move,List.getD,List.getElem?_append_right]

theorem prefixDecision {n b a} (h : hasPrefix n b a) (l : ℕ) (X : Set ℕ)
    {r} (hr : ListEffective r) :
    ∃ D, Oracle.turingLE D X ∧ ∀ xs : List ℕ, xs.length = l →
      (sat a X (r xs) ↔ Hierarchy.search D n b xs) := by
  induction n generalizing b a l r with
  | zero =>
    rw [hasPrefix] at h
    simpa only [Hierarchy.search] using matrix h l X hr
  | succ n ih =>
    cases b <;> rw [hasPrefix] at h <;> obtain ⟨i,is,c,hc,rfl⟩ := h <;>
      obtain ⟨D,hD,e⟩ := ih hc (l+1) (movePR hr l (i::is)) <;>
      refine ⟨D,hD,fun xs hx => ?_⟩
    · rw [blockAll,Hierarchy.search]
      exact forall_congr' fun u => by rw [← e _ (by simp [hx]),moveEq _ _ _ _ hx]
    · rw [blockEx,Hierarchy.search]
      exact exists_congr fun u => by rw [← e _ (by simp [hx]),moveEq _ _ _ _ hx]

theorem ofArithmetic {b n X k} {A : Set (Fin k → ℕ)} :
    arithmetic b n X A → alternating b n X A := by
  rintro ⟨hn,a,h,p,hp⟩
  obtain ⟨D,hD,e⟩ := prefixDecision h k X (inputsPR p)
  refine ⟨hn,D,hD,fun x => ?_⟩
  rw [← e _ List.length_ofFn,inputsOfFn]
  exact hp x

def liftTerm : Tm [] → Tm [1]
  | .var i => .var i
  | .func f ts => .func f fun i => liftTerm (ts i)

@[simp] theorem liftVars (t : Tm []) : (liftTerm t).varFinset = t.varFinset := by
  induction t <;> simp [liftTerm, FirstOrder.Language.Term.varFinset, *]

attribute [local instance] standard

@[simp] theorem liftVal (t : Tm []) (ρ : Env) : val (liftTerm t) ρ = t.realize ρ := by
  induction t with
  | var => rfl
  | func f ts ih =>
    rw [liftTerm]
    exact congrArg (natOp f) (funext ih)

theorem liftCmp (b : Bool) (s t : Tm []) (X ρ) :
    sat (comparison b (liftTerm s) (liftTerm t)) X ρ ↔
      PABase.sat ρ (comparison b s t) := by
  rw [satCmp,liftVal,liftVal]
  cases b
  · exact Nat.lt_succ_iff.trans ((show (∃ d : ℕ, d + s.realize ρ = t.realize ρ) ↔
      s.realize ρ ≤ t.realize ρ from by
        constructor
        · rintro ⟨d,h⟩; omega
        · intro h; exact ⟨_, Nat.sub_add_cancel h⟩).symm.trans (PABase.len ρ s t).symm)
  · apply Iff.trans _ (PABase.ltn ρ s t).symm
    change s.realize ρ < t.realize ρ ↔ ∃ d : ℕ, d + (s.realize ρ + 1) = t.realize ρ
    constructor
    · intro h; exact ⟨_, Nat.sub_add_cancel h⟩
    · rintro ⟨d,h⟩; omega

theorem satConj (a b : Fm [1]) (X ρ) :
    sat (a.conj b) X ρ ↔ sat a X ρ ∧ sat b X ρ := by
  change (¬ (sat a X ρ → ¬ sat b X ρ)) ↔ _
  tauto

theorem liftBounded {a : Fm []} (h : Delta0 a) :
    ∃ d, Bounded d ∧ ∀ X ρ, sat d X ρ ↔ PABase.sat ρ a := by
  induction h with
  | equal s t =>
    exact ⟨_,.equal (liftTerm s) (liftTerm t),fun X ρ => by rw [satEq,liftVal,liftVal]; rfl⟩
  | cmp b s t => exact ⟨_,.cmp b _ _,liftCmp b s t⟩
  | neg _ ih =>
    obtain ⟨d,hd,e⟩ := ih
    exact ⟨_,.neg hd,fun X ρ => not_congr (e X ρ)⟩
  | imp _ _ ih jh =>
    obtain ⟨d,hd,e⟩ := ih
    obtain ⟨c,hc,f⟩ := jh
    exact ⟨_,.imp hd hc,fun X ρ => imp_congr (e X ρ) (f X ρ)⟩
  | @all b i t a ht _ ih =>
    obtain ⟨d,hd,e⟩ := ih
    refine ⟨_,.all b i (liftTerm t) (by simpa using ht) hd,fun X ρ => ?_⟩
    exact forall_congr' fun j => imp_congr (liftCmp b (.var i) t X (update ρ i j)) (e X _)
  | @ex b i t a ht _ ih =>
    obtain ⟨d,hd,e⟩ := ih
    refine ⟨_,.ex b i (liftTerm t) (by simpa using ht) hd,fun X ρ => ?_⟩
    rw [boundedEx,satEx,boundedEx,PABase.exn]
    apply exists_congr
    intro j
    rw [satConj,PABase.conjn]
    exact and_congr (liftCmp b (.var i) t X _) (e X _)
  | @alpha a b _ hab ih =>
    obtain ⟨d,hd,e⟩ := ih
    refine ⟨d,hd,fun X ρ => (e X ρ).trans ?_⟩
    unfold PABase.sat
    rw [← (Hilbert.truth a.toFOL ρ).1, Hilbert.alpha a b hab, (Hilbert.truth _ _).1]

theorem prMatrix {n : ℕ} {f : (Fin n → ℕ) → ℕ} (hf : Primrec f) (l : ℕ) :
    ∃ i d, l < i ∧ Bounded d ∧ ∀ X ρ,
      (∃ w, sat d X (update ρ i w)) ↔ 0 = f (fun j => ρ j.val) := by
  obtain ⟨s,rfl⟩ := (PRScheme.tuple_iff f).mpr hf
  obtain ⟨a,ha,ea⟩ := Graph.builds s (fun j => .var j.val) zero
  obtain ⟨xs,c,hc,_,ec⟩ := PACollect.present ha
  letI : Fact (Hilbert.Models PA ℕ) := ⟨PABase.standardPA⟩
  obtain ⟨i,hi⟩ := PACollect.fresh (c.fv ∪ xs.toFinset ∪ Finset.range (l+1))
  simp only [Finset.mem_union,List.mem_toFinset,Finset.mem_range,not_or,not_lt] at hi
  obtain ⟨d,hd,ed⟩ := liftBounded (PACollect.blockDelta hc xs i hi.1.2)
  refine ⟨i,d,hi.2,hd,fun X ρ => ?_⟩
  have e : (∃ w, sat d X (update ρ i w)) ↔ PABase.sat ρ (exBlock xs c) := by
    simp only [ed,PACollect.blockSat c xs i hi.1.1 hi.1.2]
    exact ⟨fun ⟨_,h⟩ => PACollect.forget h,PACollect.bound⟩
  rw [e,← ec ℕ ρ]
  apply (ea Graph.std ρ).trans
  exact ⟨fun h => (Graph.unique (N := Graph.std) s _).unique h (Graph.standardRel s _),
    fun h => by
      change Graph.Rel Graph.std s (fun j => ρ j.val) (0 : ℕ)
      rw [h]
      exact Graph.standardRel s _⟩

open Records
def entry (u : ℕ) : ℕ × Bool := (u / 2, u % 2 == 1)
def table (l b d : ℕ) : Oracle.Log :=
  (List.range l).map fun i => entry (beta b d i)

theorem tableSurj (qs : Oracle.Log) : ∃ l b d, table l b d = qs := by
  obtain ⟨r,hr,he⟩ := Records.represent (qs.map fun q => 2*q.1 + q.2.toNat)
  rw [List.length_map] at hr
  refine ⟨qs.length,num r,Records.step r,?_⟩
  apply List.ext_getElem
  · simp [table]
  intro i hi hj
  have h := he i
  simp [Records.read,hr,hj,List.getD] at h
  simp only [table,List.getElem_map,List.getElem_range,h]
  generalize qs[i] = q
  rcases q with ⟨a,b⟩
  cases b <;> simp [entry] <;> omega

theorem tablePR : Primrec (fun z : ℕ × ℕ × ℕ => table z.1 z.2.1 z.2.2) := by
  have he : Primrec entry :=
    (Primrec.nat_div.comp .id (.const 2)).pair
      (Primrec.beq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 1))
  exact Primrec.list_map (Primrec.list_range.comp .fst)
    (he.comp (Records.arithmeticPR.1.comp (.pair (Primrec.fst.comp (Primrec.snd.comp .fst))
      (.pair (Primrec.snd.comp (Primrec.snd.comp .fst)) .snd)))).to₂

def matchesBit (X : Set ℕ) (b m q w : ℕ) :=
  (2*q < m → w*m + 2*q = b → q ∉ X) ∧
  (2*q+1 < m → w*m + (2*q+1) = b → q ∈ X)

theorem matchesIff (X : Set ℕ) (b m : ℕ) (hm : 0 < m) :
    (∀ q ≤ b, ∀ w ≤ b, matchesBit X b m q w) ↔
      Oracle.full X (entry (b%m)).1 = some (entry (b%m)).2 := by
  have eq (q : ℕ) (v : Bool) : Oracle.full X q = some v ↔ (q ∈ X ↔ v = true) := by
    cases v <;> simp [Oracle.full,Oracle.bit]
  rw [eq]
  simp only [entry,beq_iff_eq]
  constructor
  · intro h
    have ht := Nat.mod_lt b hm
    have hb := Nat.mod_le b m
    have hd := Nat.div_add_mod b m
    have hh := h (b%m/2) (by omega) (b/m) (Nat.div_le_self _ _)
    rw [Nat.mul_comm] at hd
    constructor
    · intro hx
      by_contra he
      exact hh.1 (by omega) (by omega) hx
    · intro he
      exact hh.2 (by omega) (by omega)
  · intro h q _ w _
    have e (u : ℕ) (hu : u < m) (hw : w*m + u = b) : b%m = u := by
      rw [← hw,Nat.mul_comm w,Nat.mul_add_mod,Nat.mod_eq_of_lt hu]
    constructor
    · intro hu hw
      rw [e _ hu hw,show (2*q)/2 = q by omega] at h
      exact fun hx => by have := h.mp hx; omega
    · intro hu hw
      rw [e _ hu hw,show (2*q+1)/2 = q by omega] at h
      exact h.mpr (by omega)

theorem agreesIff (X : Set ℕ) (l b d : ℕ) :
    Oracle.agrees (Oracle.full X) (table l b d) ↔
      ∀ i < l, ∀ q ≤ b, ∀ w ≤ b, matchesBit X b (modulus d i) q w := by
  simp only [Oracle.agrees,table,List.forall_mem_map,List.mem_range]
  exact forall_congr' fun i => forall_congr' fun _ =>
    (matchesIff X b _ (by unfold modulus; omega)).symm

abbrev V (i : ℕ) : Tm [1] := .var i
def one : Tm [1] := succ zero
def testBit (b m q w : Tm [1]) : Fm [1] :=
  let u := mul (succ one) q
  let test (v : Tm [1]) (a : Fm [1]) :=
    (comparison true v m).imp ((HilbertSyntax.Formula.equal (add (mul w m) v) b).imp a)
  (test u (Arithmetic.X q).neg).conj (test (succ u) (Arithmetic.X q))

theorem testBitBounded (b m q w) : Bounded (testBit b m q w) :=
  .neg (.imp (.imp (.cmp ..) (.imp (.equal ..) (.neg (.oracle _))))
    (.neg (.imp (.cmp ..) (.imp (.equal ..) (.oracle _)))))

theorem testBitSat (b m q w X ρ) : sat (testBit b m q w) X ρ ↔
    matchesBit X (val b ρ) (val m ρ) (val q ρ) (val w ρ) := by
  have hi (a c : Fm [1]) : sat (a.imp c) X ρ ↔ (sat a X ρ → sat c X ρ) := Iff.rfl
  have hn (a : Fm [1]) : sat a.neg X ρ ↔ ¬ sat a X ρ := Iff.rfl
  have ho : sat (Arithmetic.X q) X ρ ↔ val q ρ ∈ X := by
    rw [← valEq X]
    exact realize_oracle X q ρ
  simp only [testBit,satConj,hi,hn,ho,satCmp,satEq]
  rfl

def inspectTable (n : ℕ) :=
  boundedAll true (n+4) (V (n+1)) <|
    boundedAll false (n+5) (V (n+2)) <|
      boundedAll false (n+6) (V (n+2)) <|
        testBit (V (n+2)) (add one (mul (succ (V (n+4))) (V (n+3)))) (V (n+5)) (V (n+6))

theorem inspectBounded (n) : Bounded (inspectTable n) :=
  .all _ _ _ (by simp [V]) (.all _ _ _ (by simp [V]) (.all _ _ _ (by simp [V])
    (testBitBounded ..)))

theorem satLoop (b : Bool) (i j : ℕ) (a : Fm [1]) (X ρ) (h : i ≠ j) :
    sat (boundedAll b i (V j) a) X ρ ↔
    ∀ u < limit b (ρ j), sat a X (update ρ i u) :=
  forall_congr' fun u => imp_congr (boundCmp b i (V j) (by simp [V,h]) X ρ u) Iff.rfl

theorem inspectSat (n X ρ) : sat (inspectTable n) X ρ ↔
    Oracle.agrees (Oracle.full X) (table (ρ (n+1)) (ρ (n+2)) (ρ (n+3))) := by
  have e (i r) : val (V i) r = r i := rfl
  have a (s t r) : val (add s t) r = val s r + val t r := rfl
  have m (s t r) : val (mul s t) r = val s r * val t r := rfl
  have u (s r) : val (succ s) r = val s r + 1 := rfl
  have z (r) : val zero r = 0 := rfl
  simp [inspectTable,satLoop _ (n+4) (n+1) _ _ _ (by omega),
    satLoop _ (n+5) (n+2) _ _ _ (by omega),satLoop _ (n+6) (n+2) _ _ _ (by omega),
    testBitSat,one,e,a,m,u,z,agreesIff,modulus,limit]

def vec (n : ℕ) (ρ : Env) (j : Fin n) := ρ j.val

theorem vecUpdate (n ρ i w) (h : n ≤ i) : vec n (update ρ i w) = vec n ρ := by
  funext j
  exact update_of_ne (by omega : j.val ≠ i) _ _

set_option maxHeartbeats 1200000
theorem runForm {n} {e x y : (Fin n → ℕ) → ℕ} (he : Primrec e) (hx : Primrec x)
    (hy : Primrec y) :
    ∃ is a, Bounded a ∧ ∀ X ρ, sat (exBlock is a) X ρ ↔
      y (vec n ρ) ∈ Oracle.phi (e (vec n ρ)) X (x (vec n ρ)) := by
  let cut (v : Fin (n+4) → ℕ) := fun j : Fin n => v ⟨j.val,by omega⟩
  have hc : Primrec cut := Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr
    (fun j : Fin n => Primrec.fin_app.comp (Primrec.id (α := Fin (n+4) → ℕ)) (.const (⟨j.val,by omega⟩ : Fin (n+4))))).swap
  let f (v : Fin (n+4) → ℕ) :=
    if Oracle.verify (e (cut v)) (x (cut v)) (v ⟨n,by omega⟩)
        (table (v ⟨n+1,by omega⟩) (v ⟨n+2,by omega⟩) (v ⟨n+3,by omega⟩))
        (y (cut v)) = true then 0 else (1 : ℕ)
  have hf : Primrec f := by
    have g (i : Fin (n+4)) : Primrec (fun v : Fin (n+4) → ℕ => v i) :=
      Primrec.fin_app.comp .id (.const i)
    have ht := tablePR.comp ((g ⟨n+1,by omega⟩).pair
      ((g ⟨n+2,by omega⟩).pair (g ⟨n+3,by omega⟩)))
    have hv := Oracle.primitive.2.2.2.comp ((he.comp hc).pair ((hx.comp hc).pair
      ((g ⟨n,by omega⟩).pair (ht.pair (hy.comp hc)))))
    exact Primrec.ite (Primrec.eq.comp hv (.const true)) (.const 0) (.const 1)
  obtain ⟨i,d,hi,hd,ed⟩ := prMatrix hf (n+3)
  have aux (X ρ) : sat (.ex i (d.conj (inspectTable n))) X ρ ↔
      Oracle.verify (e (vec n ρ)) (x (vec n ρ)) (ρ n)
        (table (ρ (n+1)) (ρ (n+2)) (ρ (n+3))) (y (vec n ρ)) = true ∧
      Oracle.agrees (Oracle.full X) (table (ρ (n+1)) (ρ (n+2)) (ρ (n+3))) := by
    simp only [satEx,satConj,inspectSat,update_of_ne (show n+1 ≠ i by omega),
      update_of_ne (show n+2 ≠ i by omega),update_of_ne (show n+3 ≠ i by omega),
      exists_and_right,ed]
    simp [f,cut]
    intro; rfl
  refine ⟨[n,n+1,n+2,n+3,i],_,.neg (.imp hd (.neg (inspectBounded n))),fun X ρ => ?_⟩
  change sat (.ex n (.ex (n+1) (.ex (n+2) (.ex (n+3) (.ex i (d.conj (inspectTable n))))))) X ρ ↔ _
  simp [aux,satEx _ n,satEx _ (n+1),satEx _ (n+2),satEx _ (n+3),vecUpdate n _ n _ le_rfl,vecUpdate n _ (n+1) _ (by omega),
    vecUpdate n _ (n+2) _ (by omega),vecUpdate n _ (n+3) _ (by omega),Oracle.phi,
    Oracle.exactness.2.2]
  constructor
  · rintro ⟨s,l,b,u,h⟩
    exact ⟨s,table l b u,h⟩
  · rintro ⟨s,qs,h⟩
    obtain ⟨l,b,u,rfl⟩ := tableSurj qs
    exact ⟨s,l,b,u,h⟩

theorem vecInput {k} (x : Fin k → ℕ) (p : Env) :
    vec k (fun i => if h : i < k then x ⟨i,h⟩ else p i) = x := by
  funext j
  simp [vec]

theorem computation : Expected.computation := by
  intro X
  have pr (i : Fin 3) : Primrec (fun v : Fin 3 → ℕ => v i) :=
    Primrec.fin_app.comp .id (.const i)
  obtain ⟨is,a,ha,e⟩ := runForm (pr 0) (pr 1) (pr 2)
  refine ⟨by decide,exBlock (3::is) a,?_,fun _ => 0,fun x => ?_⟩
  · rw [hasPrefix]
    exact ⟨3,is,a,ha,rfl⟩
  · let ρ : Env := fun i => if h : i < 3 then x ⟨i,h⟩ else 0
    change _ ↔ sat (.ex 3 (exBlock is a)) X ρ
    have eq : vec 3 ρ = x := vecInput x (fun _ => 0)
    simp only [satEx,e,vecUpdate 3 _ 3 _ le_rfl,eq,exists_const]
    rfl

theorem vecStep (k ρ u) :
    List.ofFn (vec (k+1) (update ρ k u)) = List.ofFn (vec k ρ) ++ [u] := by
  rw [List.ofFn_succ',List.concat_eq_append]
  have h : (fun i : Fin k => vec (k+1) (update ρ k u) i.castSucc) = vec k ρ := by
    funext i
    exact update_of_ne (Nat.ne_of_lt i.isLt) _ _
  rw [h]
  simp [vec]

theorem deciderForm {D X} (h : Oracle.turingLE D X) (k : ℕ) (b : Bool) :
    ∃ is a, Bounded a ∧ ∀ ρ, sat (exBlock is a) X ρ ↔
      Oracle.bit D (tupleT (List.ofFn (vec k ρ))) = b := by
  obtain ⟨e,he⟩ := h
  have ht : Primrec (fun v : Fin k → ℕ => tupleT (List.ofFn v)) :=
    Pair.primitive.2.2.2.2.2.1.comp (Primrec.list_ofFn (f := fun i (v : Fin k → ℕ) => v i)
      fun i => Primrec.fin_app.comp .id (.const i))
  obtain ⟨is,a,ha,ea⟩ := runForm (.const e) ht (.const b.toNat)
  refine ⟨is,a,ha,fun ρ => (ea X ρ).trans ?_⟩
  generalize tupleT (List.ofFn (vec k ρ)) = z
  constructor
  · intro hz
    have hb := Part.mem_unique (he z) hz
    unfold Oracle.characteristic at hb
    cases b <;> cases h' : Oracle.bit D z <;> simp_all
  · intro hz
    have g := he z
    unfold Oracle.characteristic at g
    rwa [hz] at g

theorem searchForm {D X} (h : Oracle.turingLE D X) (m k : ℕ) (b : Bool) :
    ∃ a, hasPrefix (m+1) b a ∧ ∀ ρ, sat a X ρ ↔
      Hierarchy.search D (m+1) b (List.ofFn (vec k ρ)) := by
  induction m generalizing k b with
  | zero =>
    obtain ⟨is,a,ha,e⟩ := deciderForm h (k+1) b
    cases b
    · refine ⟨allBlock (k::is) a.neg,?_,fun ρ => ?_⟩
      · rw [hasPrefix]
        exact ⟨k,is,a.neg,Bounded.neg ha,rfl⟩
      change (∀ u, sat (allBlock is a.neg) X (update ρ k u)) ↔ _
      rw [Hierarchy.search]
      apply forall_congr'
      intro u
      have hneg (r) : sat (allBlock is a.neg) X r ↔ ¬ sat (exBlock is a) X r := by
        rw [blockAll,blockEx,not_exists]
        rfl
      rw [hneg,e,vecStep,Hierarchy.search]
      simp [Oracle.bit]
    · refine ⟨exBlock (k::is) a,?_,fun ρ => ?_⟩
      · rw [hasPrefix]
        exact ⟨k,is,a,ha,rfl⟩
      change sat (.ex k (exBlock is a)) X ρ ↔ _
      simp only [satEx,e,vecStep,Hierarchy.search]
      simp [Oracle.bit]
  | succ m ih =>
    obtain ⟨a,ha,e⟩ := ih (k+1) (!b)
    cases b
    · refine ⟨.all k a,?_,fun ρ => ?_⟩
      · rw [hasPrefix]
        exact ⟨k,[],a,ha,rfl⟩
      change (∀ u, sat a X (update ρ k u)) ↔ _
      rw [Hierarchy.search]
      exact forall_congr' fun u => by rw [e,vecStep]; rfl
    · refine ⟨.ex k a,?_,fun ρ => ?_⟩
      · rw [hasPrefix]
        exact ⟨k,[],a,ha,rfl⟩
      rw [satEx,Hierarchy.search]
      exact exists_congr fun u => by rw [e,vecStep]; rfl

theorem agreement : Expected.agreement := by
  intro b n X k A
  refine ⟨?_,ofArithmetic⟩
  rintro ⟨hn,D,hD,h⟩
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨a,ha,e⟩ := searchForm hD m k b
    refine ⟨hn,a,ha,fun _ => 0,fun x => ?_⟩
    have he := e (fun i => if hi : i < k then x ⟨i,hi⟩ else (fun _ : ℕ => 0) i)
    rw [vecInput x (fun _ => 0)] at he
    exact (h x).trans he.symm

/-- Semantic prenex form. Pairing an input with each successive move
keeps the two subformulas of a connective independent. -/
def quant (b : Bool) (p : ℕ → Prop) := if b then ∃ j, p j else ∀ j, p j

def Game : ℕ → Bool → (Set ℕ → ℕ → Prop) → Prop
  | 0, _, p => Test p
  | n+1, b, p => ∃ q, Game n (!b) q ∧
      ∀ X z, p X z ↔ quant b (fun j => q X (pairT z j))

variable {n : ℕ} {b : Bool}

theorem Game.congr (h : Game n b P) (e : ∀ X z, P X z ↔ Q X z) : Game n b Q :=
  (show P = Q from funext fun X => funext fun z => propext (e X z)) ▸ h

theorem Game.pre (h : Game n b P) {f : ℕ → ℕ} (hf : Primrec f) :
    Game n b fun X z => P X (f z) := by
  induction n generalizing b P f with
  | zero => exact Test.pre h hf
  | succ n ih =>
    rw [Game] at h ⊢
    obtain ⟨q,hq,e⟩ := h
    refine ⟨_,ih hq (pairT_pr.comp (hf.comp fstT_pr) sndT_pr),fun X z => ?_⟩
    simp only [e,left,right]

theorem Game.neg (h : Game n b P) : Game n (!b) fun X z => ¬ P X z := by
  induction n generalizing b P with
  | zero => exact Test.neg h
  | succ n ih =>
    rw [Game] at h ⊢
    obtain ⟨q,hq,e⟩ := h
    refine ⟨_,ih hq,fun X z => ?_⟩
    cases b <;> simp [quant,e]

theorem Game.and (h : Game n b P) (g : Game n b Q) :
    Game n b fun X z => P X z ∧ Q X z := by
  induction n generalizing b P Q with
  | zero => exact Test.and h g
  | succ n ih =>
    rw [Game] at h g ⊢
    obtain ⟨p,hp,ep⟩ := h
    obtain ⟨q,hq,eq⟩ := g
    refine ⟨_,ih (hp.pre (pairT_pr.comp fstT_pr (fstT_pr.comp sndT_pr)))
      (hq.pre (pairT_pr.comp fstT_pr (sndT_pr.comp sndT_pr))),fun X z => ?_⟩
    rw [ep,eq]
    cases b <;> simp only [quant,Bool.false_eq_true,ite_false,ite_true,left,right]
    · exact ⟨fun ⟨a,c⟩ j => ⟨a _,c _⟩,fun t =>
        ⟨fun j => by simpa using (t (pairT j 0)).1,
         fun j => by simpa using (t (pairT 0 j)).2⟩⟩
    · exact ⟨fun ⟨⟨i,a⟩,⟨j,c⟩⟩ => ⟨pairT i j,by simpa using And.intro a c⟩,
        fun ⟨u,a,c⟩ => ⟨⟨_,a⟩,⟨_,c⟩⟩⟩

theorem Game.dummy (h : Game n (!b) P) : Game (n+1) b P := by
  rw [Game]
  exact ⟨_,h.pre fstT_pr,fun X z => by cases b <;> simp [quant]⟩

def FiniteForm (p : Set ℕ → ℕ → Prop) := ∃ l : ℕ, ∀ n ≥ l, ∀ b, Game n b p

theorem Test.finite (h : Test P) : FiniteForm P := by
  refine ⟨0,fun n _ b => ?_⟩
  induction n generalizing b with
  | zero => exact h
  | succ n ih => exact Game.dummy (ih (Nat.zero_le n) _)

theorem FiniteForm.neg (h : FiniteForm P) : FiniteForm fun X z => ¬ P X z := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l,fun n hn b => by simpa using (hl n hn (!b)).neg⟩

theorem FiniteForm.imp (h : FiniteForm P) (g : FiniteForm Q) :
    FiniteForm fun X z => P X z → Q X z := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨m,hm⟩ := g.neg
  refine ⟨max l m,fun n hn b => ?_⟩
  have hh := ((hl n (by omega) (!b)).and (hm n (by omega) (!b))).neg
  rw [Bool.not_not] at hh
  exact hh.congr fun X z => by tauto

theorem FiniteForm.all (h : FiniteForm P) :
    FiniteForm fun X z => ∀ j, P X (pairT z j) := by
  obtain ⟨l,hl⟩ := h
  have e (m) (hm : l ≤ m) : Game (m+1) false (fun X z => ∀ j, P X (pairT z j)) := by
    rw [Game]
    exact ⟨P,hl m hm true,fun _ _ => Iff.rfl⟩
  refine ⟨l+2,fun n hn b => ?_⟩
  match n with
  | 0 | 1 => omega
  | m+2 =>
    cases b
    · exact e (m+1) (by omega)
    · exact Game.dummy (e m (by omega))

theorem formulaFinite (a : Fm [1]) {ρ} (h : Effective ρ) :
    FiniteForm fun X z => sat a X (ρ z) := by
  induction a generalizing ρ with
  | equal s t => exact (boundedTest (.equal s t) h).finite
  | @atom m r ts =>
    change Letter [1] m at r
    obtain ⟨i,hi⟩ := r
    have ei : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst i
    change 1 = m at hi
    subst m
    have e : ts = fun _ => ts 0 := funext fun j => congrArg ts (Subsingleton.elim j 0)
    rw [e]
    exact (boundedTest (.oracle (ts 0)) h).finite
  | neg _ ih => exact (ih h).neg
  | imp _ _ ih jh => exact (ih h).imp (jh h)
  | all i a ih =>
    have he := (ih (h.extendAt i)).all
    simp only [extend,left,right] at he
    exact he

theorem Game.toSearch (h : Game n b P) (X : Set ℕ) (l : ℕ)
    {f : List ℕ → ℕ} (hf : Primrec f) :
    ∃ D, Oracle.turingLE D X ∧ ∀ xs : List ℕ, xs.length = l →
      (P X (f xs) ↔ Hierarchy.search D n b xs) := by
  induction n generalizing b P l f with
  | zero =>
    refine ⟨_,(Test.pre h (hf.comp (unpackPR l))).decides X,?_⟩
    rintro xs rfl
    rw [Hierarchy.search]
    change _ ↔ P X (f (unpack xs.length (tupleT xs)))
    rw [unpackTuple]
  | succ n ih =>
    rw [Game] at h
    obtain ⟨q,hq,e⟩ := h
    let g (xs : List ℕ) := pairT (f (xs.take l)) (xs.getD l 0)
    have hg : Primrec g := pairT_pr.comp (hf.comp (Primrec.list_take.comp (.const l) .id))
      ((Primrec.list_getD 0).comp .id (.const l))
    obtain ⟨D,hD,ed⟩ := ih hq (l+1) hg
    refine ⟨D,hD,fun xs hx => ?_⟩
    have eq (u : ℕ) : q X (pairT (f xs) u) ↔
        Hierarchy.search D n (!b) (xs ++ [u]) := by
      rw [← ed _ (by simp [hx])]
      subst l
      simp [g,List.getD]
    rw [e]
    cases b
    · rw [Hierarchy.search]
      exact forall_congr' eq
    · rw [Hierarchy.search]
      exact exists_congr eq

theorem finiteLevels : Expected.finiteLevels := by
  intro X k A
  constructor
  · rintro ⟨a,p,hp⟩
    let r := fun z => inputs p (unpack k z)
    have hr : Effective r := fun i => (inputsPR p i).comp (unpackPR k)
    obtain ⟨l,hl⟩ := formulaFinite a hr
    obtain ⟨D,hD,e⟩ := (hl (l+1) (by omega) true).toSearch X k Pair.primitive.2.2.2.2.2.1
    refine ⟨l+1,Or.inl ⟨by omega,D,hD,fun x => ?_⟩⟩
    rw [← e _ List.length_ofFn]
    have eq : unpack k (tupleT (List.ofFn x)) = List.ofFn x := by
      simpa only [List.length_ofFn] using unpackTuple (List.ofFn x)
    unfold r
    rw [eq,inputsOfFn]
    exact hp x
  · have aux (b n) (h : alternating b n X A) : ∃ a, defines X a A := by
      obtain ⟨_,a,_,ha⟩ := (agreement b n X A).mp h
      exact ⟨a,ha⟩
    rintro ⟨n,h|h⟩
    · exact aux true n h
    · exact aux false n h

end
end PC2D1.FND05.BoundedMatrix
