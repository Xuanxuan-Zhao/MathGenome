import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentHullSkolem
import Batteries.Tactic.OpenPrivate
/-!
The witness operation is a set of S. We build it by Separation over a
finite tower of relative power sets of R. The fourth level bounds both
the satisfaction keys and the entries of the operation. Two more levels
allow transfer of a well-ordering of R and Separation with parameters.

The machine need not live in the tower. Countable closure puts its unary
tables in R. These tables define the satisfaction step over the tower,
while the induction on coded depth is performed in the ambient model.
-/

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes

universe u
namespace PC2D1.FND06.DescentHullSkolem
open InternalIteration InternalCuts InternalDescentDiagram DescentHullSizes
variable {M : Type u} [Nonempty M] {E : M → M → Prop}
  {o S R H φ F a U : M} {I : Machine E o} {p : Programs}

local notation "Z₀" => I.ops.zero
local notation "Z₁" => I.ops.succ I.ops.zero

/-- Bundle two assignments as the first two values of a countable sequence. -/
theorem bundle (C : Context I p) {s t : M} (hs : E s H) (ht : E t H) :
    ∃ f, Into E f o H ∧ graphValue E f (Z₀).val s ∧ graphValue E f (Z₁).val t := by
  let b : Form (Option (Option (Fin 3))) :=
    (Core.eq (some none) (some (some 0)) ⊓ Core.eq none (some (some 1))) ⊔
    ((Core.eq (some none) (some (some 0))).not ⊓ Core.eq none (some (some 2)))
  have spec (x y : M) : instanceRel E b ![(Z₀).val,s,t] x y ↔
      (x = (Z₀).val ∧ y = s) ∨ (x ≠ (Z₀).val ∧ y = t) := by
    simp only [instanceRel,b,sat_or,sat_inf,sat_not,sat_eq,Option.elim]
    rfl
  have tot (x) (_ : E x o) : ∃! y, instanceRel E b ![(Z₀).val,s,t] x y := by
    by_cases h : x = (Z₀).val
    · simp only [spec,Ne,h,true_and,not_true,false_and,or_false]
      exact ⟨s,rfl,fun _ e => e⟩
    · simp only [spec,Ne,h,false_and,not_false_eq_true,true_and,false_or]
      exact ⟨t,rfl,fun _ e => e⟩
  obtain ⟨f,⟨g,v⟩,_⟩ := exactGraph E C.H b ![(Z₀).val,s,t] o tot
  have ne : (Z₁).val ≠ (Z₀).val := by
    intro eq
    exact C.Lw.empty _ (eq ▸ (C.Lw.next Z₀ (Z₀).val).mpr (.inr rfl))
  refine ⟨f,⟨g,?_⟩,(v _ _).mpr ⟨(Z₀).property,(spec _ _).mpr (.inl ⟨rfl,rfl⟩)⟩,
    (v _ _).mpr ⟨(Z₁).property,(spec _ _).mpr (.inr ⟨ne,rfl⟩)⟩⟩
  intro x y h
  rcases (spec x y).mp ((v x y).mp h).2 with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact hs
  · exact ht

/-- The index pairs a matrix and stack length. The second assignment
is padded to omega so that countable closure suffices to bundle it. -/
def Demand (D : Machine E o) (R U i f v : M) :=
  ∃ x n : Num E o, (D.ops.pair x n).val = i ∧
    ∃ s t h, graphValue E f D.ops.zero.val s ∧
      graphValue E f (D.ops.succ D.ops.zero).val t ∧
      finiteSeq E R o s ∧ finiteSeq E R o t ∧ isRestriction E t n.val h ∧
      ∃ g, appended E h n.val v g ∧ ¬ Holds E U x.val s g

def Selects (D : Machine E o) (R U F : M) :=
  ∀ i f, E i o → Into E f o R → (∃ v, E v R ∧ Demand D R U i f v) →
    ∀ z, Pair E F i f z → Demand D R U i f z

theorem witnesses (C : Context I p) (graph : Graph I false R a R U)
    (op : Operation E o S R F) (sel : Selects I R U F)
    (sub : setIncl E H R) (ne : ¬ voidSet E H)
    (cl : Closed E o H) (st : Stable E o F H) : Hull.Witnesses I H U := by
  intro n x y code hc s h hs hh fail
  have sr := Hull.liftSeq sub hs
  have hr := Hull.liftSeq sub hh
  obtain ⟨v,bad⟩ := not_forall.mp (mt (Hull.nodeAll C graph hc sr hr).mpr fail)
  obtain ⟨hv,w⟩ := not_imp.mp bad
  obtain ⟨g,⟨hg,_⟩,_⟩ :=
    (((finiteSequences E C.H o C.ho R).2 _ n.property).2 h hr).2.2 v hv _ (C.Lw.next n)
  obtain ⟨t,ht,rt⟩ := padTuple C ne n h hh
  obtain ⟨f,hf,fs,ft⟩ := bundle C (cl s hs) (cl t ht)
  have fr : Into E f o R := Hull.liftSeq sub hf
  have i := (I.ops.pair x n).property
  obtain ⟨z,hz,_⟩ := op.2 _ _ i fr
  have req : Demand I R U (I.ops.pair x n).val f v :=
    ⟨x,n,rfl,s,t,h,fs,ft,sr,Hull.liftSeq sub ht,rt,g,hg,fun k => w ⟨g,hg,k⟩⟩
  obtain ⟨x',n',eq,s',t',h',fs',ft',_,_,rt',good⟩ := sel _ _ i fr ⟨v,hv,req⟩ z hz
  have eq' : I.ops.pair x' n' = I.ops.pair x n := Subtype.ext eq
  have ex : x' = x := by simpa only [C.Lw.fst] using congrArg I.ops.left eq'
  have en : n' = n := by simpa only [C.Lw.snd] using congrArg I.ops.right eq'
  subst x' n'
  have es := (hf.1.1.2 _ (Z₀).property).unique fs' fs
  have et := (hf.1.1.2 _ (Z₁).property).unique ft' ft
  subst s' t'
  have eh := (existsRestriction E C.H t n.val).unique rt' rt
  subst h'
  exact ⟨z,st _ _ _ i hf hz,good⟩

theorem elementary (C : Context I p) (mem : Membership E R a)
    (graph : Graph I false R a R U) (op : Operation E o S R F)
    (sel : Selects I R U F) (sub : setIncl E H R) (inh : E φ H)
    (cl : Closed E o H) (st : Stable E o F H) :
    Hull.Elementary I p H R a := by
  have ne : ¬ voidSet E H := fun h => h φ inh
  exact (Hull.criterion C mem.1 graph ne sub).mpr (witnesses C graph op sel sub ne cl st)

open FirstOrder FirstOrder.Language Reflection

abbrev El (E : M → M → Prop) (B : M) := {x // E x B}
abbrev rel (E : M → M → Prop) (B : M) (x y : El E B) := E x.val y.val

/-- An ambient power set satisfies Separation with all quantifiers
restricted to that power set, even if its base is not transitive. -/
theorem powerSep (Z : modelsZF E) {A B : M}
    (pow : ∀ x, E x B ↔ setIncl E x A) [Nonempty (El E B)]
    {n : ℕ} (q : Form (Option (Fin n))) :
    Core.satisfies (rel E B) (Core.separation q) default := by
  apply (separationSemantics _ q).mpr
  intro a v
  let r := Core.translate (Core.mem none (some none)) some q
  let j : Option (Option (Fin n)) → Option (Option (Fin n))
    | none => some none
    | some none => none
    | some (some i) => some (some i)
  let w : Option (Fin n) → M := fun i => i.elim B (Subtype.val ∘ v)
  let Q := fun x => Core.truth E r (fun i => i.elim B (fun l => l.elim x (Subtype.val ∘ v)))
  have hd : D E (fun s : Unit → M => E (s ()) B ∧ Q (s ())) := by
    refine D.and ⟨Bool,inferInstance,Core.mem true false,
      fun b => if b then .inl () else .inr B,fun _ => Iff.rfl⟩ ?_
    refine ⟨_,inferInstance,r,fun i => (j i).elim (.inl ()) (Sum.inr ∘ w),fun s => ?_⟩
    apply iff_of_eq
    unfold Q Core.truth JointFoundations.FND02.satisfies Core.satisfies
    congr 1
    funext i
    rcases i with _|(_|i) <;> rfl
  obtain ⟨_,b,t,ht⟩ := Reflection.one (P := fun x => E x B ∧ Q x) hd
  obtain ⟨y,hy,_⟩ := exactSubset E Z b t a.val
  have yB := (pow y).mpr fun x hx => (pow a.val).mp a.property x ((hy x).mp hx).1
  refine ⟨⟨y,yB⟩,fun x => ?_⟩
  change E x.val y ↔ E x.val a.val ∧ _
  rw [hy,ht,and_iff_right x.property]
  apply and_congr_right'
  have eq : (fun l : Option (Fin n) => l.elim x.val (Subtype.val ∘ v)) =
      Subtype.val ∘ (fun i : Option (Fin n) => i.elim x v) := by
    funext i
    cases i <;> rfl
  unfold Q
  rw [eq]
  exact (setInterpretation E B q (fun i => i.elim x v)).symm

theorem localSep (Z : modelsZF E) (L : LocalTheory E S) {A B : M}
    (sa : E A S) (sb : E B S) (pow : ∀ x, E x B ↔ E x S ∧ setIncl E x A)
    (ab : E A B) [Nonempty (El E B)] {n : ℕ} (q : Form (Option (Fin n))) :
    Core.satisfies (rel E B) (Core.separation q) default := by
  let θ : TupleForm 1 := Formula.relabel Empty.elim (Core.separation q)
  have transfer (C : M) [Nonempty (El E C)] (x : El E C) :
      Core.truth (rel E C) θ (fun _ => x) ↔
        Core.satisfies (rel E C) (Core.separation q) default := by
    let _ := Core.interpret (rel E C)
    refine Formula.realize_relabel.trans ?_
    rw [Subsingleton.elim ((fun _ : Fin 1 => x) ∘ (Empty.elim : Empty → Fin 1))
      (default : Empty → El E C)]
    rfl
  have all : Local E (fun _ => True) 1 θ := by
    intro X Y _ _ h xy
    obtain ⟨T,_,ht,w⟩ := h
    change T = X at ht
    subst T
    let : Nonempty (El E Y) := ⟨⟨X,xy⟩⟩
    exact (transfer Y ⟨X,xy⟩).mpr
      (powerSep Z (A := X) (fun x => (w x).trans (and_iff_right trivial)) q)
  exact (transfer B ⟨A,ab⟩).mp (L.2 1 θ all A B sa sb ⟨A,sa,rfl,pow⟩ ab)

open Codes.Grid

/-- Internal depth induction. The property being inducted on uses actual
membership in B and the original formula for the satisfaction table. -/
theorem tablesInside (C : Context I p) {B : M} (ob : E o B)
    (step : ∀ (d : Num E o) r, E r B →
      ∃ u, E u B ∧ ExactRows I false R a R (below I d) u r) :
    ∀ d, ∃ r, E r B ∧ Table I false R a R d r := by
  refine indN (base C) (fun i => ∃ r, E r B ∧ Table I false R a R i r)
    (Core.bex (some 0) (table p false (some (some 1)) (some (some 2))
      (some (some 3)) (some (some 4)) (some (some 3)) (some none) none))
    ![B,o,(Z₀).val,R,a] ?_ ?_ ?_
  · intro d
    refine (sat_bex ..).trans (exists_congr fun r => and_congr_right' ?_)
    exact tableSpec C false _ _ _ _ _ _ _ _ d rfl rfl rfl
  · obtain ⟨r,rb,hr⟩ := step Z₀ o ob
    refine ⟨r,rb,fun k => (hr k).trans ?_⟩
    unfold Rows
    refine exists_congr fun n => exists_congr fun c => and_congr_right' (and_congr_right fun hc =>
      exists_congr fun s => exists_congr fun h => and_congr_right' (and_congr_right'
        (and_congr_right' (stepCongr C (reflAgree I c s) ?_))))
    exact fun x hx => (C.Lw.empty _ (small C hx hc)).elim
  · rintro d ⟨r,rb,hr⟩
    obtain ⟨u,ub,hu⟩ := step (I.ops.succ d) r rb
    exact ⟨u,ub,extendTable C hr hu⟩

/-- It suffices to collect the tables available inside B. -/
theorem graphOfTables (C : Context I p) {B : M}
    (t : ∀ d, ∃ r, E r B ∧ Table I false R a R d r)
    (h : ∀ k, E k U ↔ ∃ d r, E r B ∧ Table I false R a R d r ∧ E k r) :
    Graph I false R a R U := by
  apply unionIsGraph C
  intro k
  rw [h]
  constructor
  · rintro ⟨d,r,_,tr,hk⟩
    exact ⟨d,r,tr,hk⟩
  rintro ⟨d,r,tr,hk⟩
  obtain ⟨u,ub,tu⟩ := t d
  obtain ⟨n,x,hx,l,s,g,key,hs,hg,w⟩ := (tr k).mp hk
  refine ⟨d,u,ub,tu,(tu k).mpr ⟨n,x,hx,l,s,g,key,hs,hg,?_⟩⟩
  exact (stepCongr C (reflAgree I x s)
    (compareRows C (F := below I d) (G := below I d) tr tu hs hs _
      (fun _ j => ⟨belowTrans C l ((base C).asymm j),
        belowTrans C l ((base C).asymm j)⟩))).mp w

variable {B : M}

structure Room (E : M → M → Prop) (B : M) : Prop where
  tr : Core.transSet E B
  sep : ∀ [Nonempty (El E B)] {n : ℕ} (q : Form (Option (Fin n))),
    Core.satisfies (rel E B) (Core.separation q) default

omit [Nonempty M] in
theorem Room.cut (T : Room E B) [Nonempty (El E B)] (b : El E B) (P : M → Prop)
    (hd : D (rel E B) (fun s : Unit → El E B => P (s ()).val)) :
    ∃ y, E y B ∧ ∀ z, E z y ↔ E z b.val ∧ P z := by
  obtain ⟨_,q,v,hq⟩ := Reflection.one (P := fun x : El E B => P x.val) hd
  obtain ⟨y,hy⟩ := (separationSemantics _ q).mp (T.sep q) b v
  have eq (x : El E B) : E x.val y.val ↔ E x.val b.val ∧ P x.val :=
    (hy x).trans (and_congr_right' (hq x))
  exact ⟨y.val,y.property,fun z =>
    ⟨fun hz => (eq ⟨z,T.tr _ y.property _ hz⟩).mp hz,
      fun hz => (eq ⟨z,T.tr _ b.property _ hz.1⟩).mpr hz⟩⟩

/-- A bound for all keys and a presentation of the row relation over B. -/
structure RowDomain (I : Machine E o) (R a B K : M) [Nonempty (El E B)] : Prop where
  room : Room E B
  omega : E o B
  keys : E K B
  bound : ∀ d r k, E r B → Rows I false R a R (below I d) r k → E k K
  rows : ∀ {α : Type} (i r k : α),
    D (rel E B) (fun s => ∃ hi : E (s i).val o,
      Rows I false R a R (below I ⟨(s i).val,hi⟩) (s r).val (s k).val)

namespace RowDomain
variable [Nonempty (El E B)] {K : M} (J : RowDomain I R a B K)
include J
omit [Nonempty M] in
theorem step (d : Num E o) (r : M) (hr : E r B) :
    ∃ u, E u B ∧ ExactRows I false R a R (below I d) u r := by
  have db := J.room.tr _ J.omega _ d.property
  have hd : D (rel E B) (fun s : Unit → El E B =>
      Rows I false R a R (below I d) r (s ()).val) := by
    refine ((J.rows (0 : Fin 3) 1 2).sub
      ![.inr ⟨d.val,db⟩,.inr ⟨r,hr⟩,.inl ()]).cong ?_
    exact fun _ => ⟨fun ⟨_,h⟩ => h,fun h => ⟨d.property,h⟩⟩
  obtain ⟨u,ub,h⟩ := J.room.cut ⟨K,J.keys⟩ _ hd
  exact ⟨u,ub,fun k => (h k).trans (and_iff_right_of_imp (J.bound d r k hr))⟩

omit [Nonempty M] in
theorem tableD {α : Type} (i r : α) :
    D (rel E B) (fun s => ∃ hi : E (s i).val o,
      Table I false R a R ⟨(s i).val,hi⟩ (s r).val) := by
  have mem := D.mem (rel E B) none (some r)
  have row := J.rows (some i) (some r) none
  have guard := (D.mem (rel E B) true false).sub
    (fun b => if b then .inl i else .inr ⟨o,J.omega⟩)
  refine (guard.and (D.all (R := fun s k =>
    (rel E B k (s r) → ∃ hi : E (s i).val o,
      Rows I false R a R (below I ⟨(s i).val,hi⟩) (s r).val k.val) ∧
    ((∃ hi : E (s i).val o,
      Rows I false R a R (below I ⟨(s i).val,hi⟩) (s r).val k.val) → rel E B k (s r)))
      ((mem.imp row).and (row.imp mem)))).cong ?_
  intro s
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun k => ⟨fun hk => ?_,fun hk => ?_⟩⟩
    · exact ((h ⟨k,J.room.tr _ (s r).property _ hk⟩).1 hk).choose_spec
    · exact (h ⟨k,J.room.tr _ J.keys _ (J.bound _ _ _ (s r).property hk)⟩).2 ⟨hi,hk⟩
  · rintro ⟨hi,h⟩
    exact ⟨hi,fun k => ⟨fun hk => ⟨hi,(h k.val).mp hk⟩,fun ⟨_,q⟩ => (h k.val).mpr q⟩⟩

theorem graph (C : Context I p) : ∃ u, E u B ∧ Graph I false R a R u := by
  have tables := tablesInside C J.omega J.step
  let P := fun k => ∃ d r, E r B ∧ Table I false R a R d r ∧ E k r
  have hd : D (rel E B) (fun s : Unit → El E B => P (s ()).val) := by
    let Q := fun (i r k : El E B) => (∃ hi : E i.val o,
      Table I false R a R ⟨i.val,hi⟩ r.val) ∧ E k.val r.val
    refine (D.ex (R := fun s i => ∃ r, Q i r (s ()))
      (D.ex (R := fun s r => Q (s none) r (s (some ())))
        ((J.tableD (some none) none).and (D.mem _ (some (some ())) none)))).cong ?_
    intro s
    constructor
    · rintro ⟨i,r,⟨hi,h⟩,hk⟩
      exact ⟨⟨_,hi⟩,r.val,r.property,h,hk⟩
    · rintro ⟨d,r,hr,h,hk⟩
      exact ⟨⟨d.val,J.room.tr _ J.omega _ d.property⟩,⟨r,hr⟩,⟨d.property,h⟩,hk⟩
  obtain ⟨u,ub,h⟩ := J.room.cut ⟨K,J.keys⟩ P hd
  refine ⟨u,ub,graphOfTables C tables (fun k => (h k).trans (and_iff_right_of_imp ?_))⟩
  rintro ⟨d,r,hr,tr,hk⟩
  exact J.bound d r k hr ((tr k).mp hk)
end RowDomain

namespace Presentation
open Core.Absolute
variable {α β : Type} [Nonempty (El E B)]
section
omit [Nonempty M]

structure Term (E : M → M → Prop) (B : M) [Nonempty (El E B)]
    (x : (α → El E B) → M) : Prop where
  inside : ∀ s, E (x s) B
  formula : D (rel E B) (fun s : Option α → El E B => (s none).val = x (s ∘ some))

variable {x y z w : (α → El E B) → M}

theorem Term.lift (h : Term E B x) (f : α → β) :
    Term E B (fun s => x (s ∘ f)) := by
  refine ⟨fun _ => h.inside _,(h.formula.sub (Sum.inl ∘ Option.map f)).cong ?_⟩
  intro s
  exact Iff.rfl

theorem Term.bind (h : Term E B x) {P : (α → El E B) → M → Prop}
    (p : D (rel E B) (fun s : Option α → (El E B) => P (s ∘ some) (s none).val)) :
    D (rel E B) (fun s => P s (x s)) := by
  refine (D.ex (R := fun s y => y.val = x s ∧ P s y.val) (h.formula.and p)).cong ?_
  exact fun s => ⟨fun ⟨_,e,t⟩ => e ▸ t,fun t => ⟨⟨x s,h.inside s⟩,rfl,t⟩⟩

theorem slot (i : α) : Term E B (fun s => (s i).val) := by
  refine ⟨fun s => (s i).property,⟨Bool,inferInstance,Core.eq true false,
    fun b => if b then .inl none else .inl (some i),fun s => ?_⟩⟩
  exact (sat_eq ..).trans Subtype.val_inj.symm

theorem param {a : M} (ha : E a B) : Term E B (fun _ : (α → El E B) => a) := by
  refine ⟨fun _ => ha,⟨Bool,inferInstance,Core.eq true false,
    fun b => if b then .inl none else .inr ⟨a,ha⟩,fun s => ?_⟩⟩
  exact (sat_eq ..).trans Subtype.val_inj.symm

theorem Term.eq (h : Term E B x) (k : Term E B y) :
    D (rel E B) (fun s => x s = y s) :=
  h.bind (P := fun s a => a = y s) k.formula

theorem Term.mem (h : Term E B x) (k : Term E B y) :
    D (rel E B) (fun s => E (x s) (y s)) :=
  h.bind (P := fun s a => E a (y s))
    ((k.lift some).bind (P := fun s b => E (s none).val b) (D.mem (rel E B) (some none) none))

theorem disj {P Q : (α → El E B) → Prop} (h : D (rel E B) P) (k : D (rel E B) Q) :
    D (rel E B) (fun s => P s ∨ Q s) :=
  (h.neg.imp k).cong fun _ => by tauto

theorem iffD {P Q : (α → El E B) → Prop} (h : D (rel E B) P) (k : D (rel E B) Q) :
    D (rel E B) (fun s => P s ↔ Q s) :=
  ((h.imp k).and (k.imp h)).cong fun _ => iff_iff_implies_and_implies.symm

theorem ternary {P : M → M → M → Prop} (h : Term E B x) (k : Term E B y)
    (l : Term E B z) (q : TupleForm 3)
    (spec : ∀ a b c : (El E B), Core.satisfies (rel E B) q ![a,b,c] ↔ P a.val b.val c.val) :
    D (rel E B) (fun s => P (x s) (y s) (z s)) := by
  refine h.bind (P := fun s a => P a (y s) (z s)) ?_
  refine (k.lift some).bind (P := fun s b => P (s none).val b (z (s ∘ some))) ?_
  refine (l.lift (some ∘ some)).bind (P := fun s c => P (s (some none)).val (s none).val c) ?_
  refine ⟨_,inferInstance,q,![.inl (some (some none)),.inl (some none),.inl none],fun s => ?_⟩
  refine Iff.trans ?_ (spec (s (some (some none))) (s (some none)) (s none))
  apply iff_of_eq
  change Core.satisfies _ _ _ = _
  congr 1
  funext i
  fin_cases i <;> rfl

omit [Nonempty (El E B)] in
theorem Room.down (T : Room E B) : Down E {x | E x B} :=
  fun x y h hy => T.tr y hy x h

theorem pairD (T : Room E B) (h : Term E B x) (k : Term E B y) (l : Term E B z) :
    D (rel E B) (fun s => kuratowski E (x s) (y s) (z s)) :=
  ternary h k l (Core.pair 0 1 2) fun a b c =>
    (sat_pair ..).trans ⟨fun p => pairUp (Room.down T) (i := a) (j := b) (z := c) p,
      fun p => pairDown (Room.down T) p⟩

theorem evalD (T : Room E B) (h : Term E B x) (k : Term E B y) (l : Term E B z) :
    D (rel E B) (fun s => graphValue E (x s) (y s) (z s)) :=
  ternary h k l (Core.eval 0 1 2) fun a b c =>
    (sat_eval ..).trans (valueIff (Room.down T) a b c)

end
variable {x y z w : (α → El E B) → M}
theorem seqD (Z : modelsZF E) (T : Room E B) (h : Term E B x) (k : Term E B y)
    (l : Term E B z) : D (rel E B) (fun s => finiteSeq E (x s) (y s) (z s)) := by
  refine ternary h k l (mapEntry 1 0 2) fun a b c => ?_
  refine (graphFormulas (rel E B) ![a,b,c] 1 0 2).2.2.2.2.2.2.2.2.trans ?_
  refine Iff.trans ?_ (finiteIff (Room.down T) a b c)
  change (graphOn (rel E B) c b ∧ _) ↔ _
  constructor
  · rintro ⟨g,t⟩
    refine ⟨g,?_⟩
    rintro i y ⟨u,hu,p⟩
    obtain ⟨j,_,v,hv,q⟩ := t u hu
    have e := (pairEquality E Z _ _ _ _ _ _ (pairUp (Room.down T) p)
      (pairUp (Room.down T) q)).mp rfl
    exact (show y = v from Subtype.ext e.2).symm ▸ hv
  · rintro ⟨g,t⟩
    refine ⟨g,fun u hu => ?_⟩
    obtain ⟨i,hi,y,p⟩ := g.2 u hu
    exact ⟨i,hi,y,t i y ⟨u,hu,p⟩,p⟩

variable {n m c : (α → El E B) → Num E o}
abbrev NT (B : M) [Nonempty (El E B)] (n : (α → El E B) → Num E o) :=
  Term E B (fun s => (n s).val)

noncomputable def number (D : Machine E o) (a : M) : Num E o := by
  classical
  exact if h : E a o then ⟨a,h⟩ else D.ops.zero

omit [Nonempty M] in
theorem number_eq (I : Machine E o) {a : M} (h : E a o) :
    number I a = ⟨a,h⟩ := by simp [number,h]

omit [Nonempty M] in
theorem numSlot (T : Room E B) (ob : E o B) (I : Machine E o) (i : α) :
    NT B (fun s => number I (s i).val) := by
  refine ⟨fun s => T.tr _ ob _ (number I (s i).val).property,?_⟩
  have g := (slot (some i)).mem (param ob)
  refine (disj (g.and ((slot none).eq (slot (some i))))
    (g.neg.and ((slot none).eq (param (T.tr _ ob _ I.ops.zero.property))))).cong ?_
  intro s
  by_cases h : E (s (some i)).val o <;> simp [number,h]

omit [Nonempty M] in
theorem numEx (T : Room E B) (ob : E o B) (I : Machine E o)
    {P : (α → El E B) → Num E o → Prop}
    (h : D (rel E B) (fun s : Option α → El E B => P (s ∘ some) (number I (s none).val))) :
    D (rel E B) (fun s => ∃ i, P s i) := by
  refine (D.ex (R := fun s i => P s (number I i.val)) h).cong ?_
  intro s
  refine ⟨fun ⟨_,q⟩ => ⟨_,q⟩,fun ⟨i,q⟩ => ⟨⟨_,T.tr _ ob _ i.property⟩,?_⟩⟩
  simpa only [number_eq I i.property] using q

omit [Nonempty M] in
theorem numEq (h : NT B n) (k : NT B m) : D (rel E B) (fun s => n s = m s) :=
  (Term.eq h k).cong fun _ => Subtype.val_inj

structure SyntaxRoom (I : Machine E o) (p : Programs) (B R : M) : Prop where
  C : Context I p
  T : Room E B
  rb : E R B
  ow : E o R
  tr : Core.transSet E R
  cl : Closed E o R

namespace SyntaxRoom
variable (A : SyntaxRoom I p B R)
include A
omit [Nonempty (El E B)] in
theorem ob : E o B := A.T.tr _ A.rb _ A.ow

theorem constN (i : Num E o) : NT B (fun _ : α → El E B => i) :=
  param (A.T.tr _ A.ob _ i.property)

/-- Store a unary machine instruction as a countable sequence in R. -/
theorem unary (b : Instr) (h : NT B n) :
    NT B (fun s => I.exec b I.ops.zero I.ops.zero (n s)) := by
  let f : Fin 5 → Option (Option (Fin 2)) :=
    ![some (some 0),some (some 1),some (some 1),some none,none]
  let q := Formula.relabel f (p b)
  let v := ![o,I.ops.zero.val]
  have spec (i : Num E o) (y : M) : instanceRel E q v i.val y ↔
      y = (I.exec b I.ops.zero I.ops.zero i).val := by
    let _ := Core.interpret E
    refine Formula.realize_relabel.trans (Iff.trans ?_ (A.C.R b I.ops.zero I.ops.zero i y))
    apply iff_of_eq
    unfold Core.satisfies
    congr 1
    funext j
    fin_cases j <;> rfl
  obtain ⟨g,⟨gg,gv⟩,_⟩ := exactGraph E A.C.H q v o (fun i hi =>
    ⟨_,(spec ⟨i,hi⟩ _).mpr rfl,fun y hy => (spec ⟨i,hi⟩ y).mp hy⟩)
  have gr : E g R := by
    apply A.cl
    refine ⟨gg,fun i y hy => ?_⟩
    obtain ⟨hi,hw⟩ := (gv i y).mp hy
    rw [(spec ⟨i,hi⟩ y).mp hw]
    exact A.tr _ A.ow _ (I.exec b I.ops.zero I.ops.zero ⟨i,hi⟩).property
  refine ⟨fun s => A.T.tr _ A.ob _ (I.exec b I.ops.zero I.ops.zero (n s)).property,?_⟩
  refine (evalD A.T (param (A.T.tr _ A.rb _ gr)) (Term.lift h some) (slot none)).cong ?_
  intro s
  exact (gv _ _).trans ((and_iff_right (n (s ∘ some)).property).trans (spec _ _))

theorem pair (hn : NT B n) (hm : NT B m) (hc : NT B c) :
    D (rel E B) (fun s => I.ops.pair (n s) (m s) = c s) := by
  refine ((numEq (A.unary .left hc) hn).and (numEq (A.unary .right hc) hm)).cong ?_
  intro s
  change (I.ops.left (c s) = n s ∧ I.ops.right (c s) = m s) ↔ _
  constructor
  · rintro ⟨h,k⟩
    rw [← h,← k,A.C.Lw.rebuild]
  · intro h
    rw [← h,A.C.Lw.fst,A.C.Lw.snd]
    exact ⟨rfl,rfl⟩

theorem accepts (hn : NT B n) (hc : NT B c) :
    D (rel E B) (fun s => I.accepts false (n s) (c s)) := by
  refine ((numEq (A.unary (.test .malformed) hc) (A.constN I.ops.zero)).and
    ((Term.mem hn (A.unary (.test .levels) hc)).neg.and
      (numEq (A.unary (.test .usesUnary) hc) (A.constN I.ops.zero)))).cong ?_
  intro s
  simp only [Machine.accepts,Machine.exec,Bool.false_eq_true,false_or]

theorem belowD (hn : NT B n) (hc : NT B c) :
    D (rel E B) (fun s => below I (n s) (c s)) :=
  (Term.mem hn (A.unary (.test .depth) hc)).neg

theorem byTest {f : (α → El E B) → Num E o}
    (h : D (rel E B) (fun s : Option α → El E B =>
      f (s ∘ some) = number I (s none).val)) : NT B f := by
  refine ⟨fun s => A.T.tr _ A.ob _ (f s).property,?_⟩
  refine (((slot none).mem (param A.ob)).and h).cong ?_
  intro s
  constructor
  · rintro ⟨hi,e⟩
    rw [e,number_eq I hi]
  intro e
  have hi : E (s none).val o := e.symm ▸ (f (s ∘ some)).property
  exact ⟨hi,by rw [number_eq I hi]; exact Subtype.ext e.symm⟩

theorem paired (hn : NT B n) (hm : NT B m) :
    NT B (fun s => I.ops.pair (n s) (m s)) :=
  A.byTest (A.pair (n := n ∘ (· ∘ some)) (m := m ∘ (· ∘ some))
    (Term.lift hn some) (Term.lift hm some) (numSlot A.T A.ob I none))

theorem succ (hn : NT B n) : NT B (fun s => I.ops.succ (n s)) := by
  apply A.byTest
  have k := numSlot A.T A.ob I (α := Option α) none
  let r := fun s : Option α → El E B => number I (s none).val
  refine (D.all (R := fun s a => E a.val (r s).val ↔
      E a.val (n (s ∘ some)).val ∨ a.val = (n (s ∘ some)).val)
    (iffD ((slot none).mem (Term.lift k some))
      (disj ((slot none).mem (Term.lift hn (some ∘ some)))
        ((slot none).eq (Term.lift hn (some ∘ some)))))).cong ?_
  intro s
  let j := n (s ∘ some)
  change (∀ a : El E B, E a.val (r s).val ↔ E a.val j.val ∨ a.val = j.val) ↔
    I.ops.succ j = r s
  constructor
  · intro h
    apply Eq.symm
    apply (nextSpec A.C j (r s)).mp
    intro t
    constructor
    · intro ht
      exact (h ⟨t,A.T.tr _ (k.inside s) _ ht⟩).mp ht
    · rintro (ht|rfl)
      · exact (h ⟨t,A.T.tr _ (hn.inside _) _ ht⟩).mpr (.inl ht)
      · exact (h ⟨_,hn.inside _⟩).mpr (.inr rfl)
  · intro eq a
    rw [← eq]
    exact A.C.Lw.next j _

theorem read (hs : Term E B x) (hh : Term E B y) (hc : NT B c) (hv : Term E B z) :
    D (rel E B) (fun s => readVar I (x s) (y s) (c s) (z s)) := by
  unfold readVar
  apply numEx A.T A.ob I
  have i := numSlot A.T A.ob I (α := Option α) none
  have j : NT B (fun s => c (s ∘ some)) := Term.lift hc some
  exact disj ((A.pair (A.constN I.ops.zero) i j).and
    (evalD A.T (hs.lift some) i (hv.lift some)))
    ((A.pair (A.succ i) (A.constN I.ops.zero) j).and
    (evalD A.T (hh.lift some) i (hv.lift some)))

theorem key (hc : NT B c) (hs : Term E B x) (hh : Term E B y) (hk : Term E B z) :
    D (rel E B) (fun s => Key E (c s).val (x s) (y s) (z s)) := by
  refine (D.ex (R := fun s t => kuratowski E (x s) (y s) t.val ∧
      kuratowski E (c s).val t.val (z s))
    ((pairD A.T (hs.lift some) (hh.lift some) (slot none)).and
      (pairD A.T (Term.lift hc some) (slot none) (hk.lift some)))).cong ?_
  exact fun s => ⟨fun ⟨t,h,l⟩ => ⟨t.val,h,l⟩,
    fun ⟨t,h,l⟩ => ⟨⟨t,(components (Room.down A.T) (hk.inside s) l).2⟩,h,l⟩⟩

theorem holdsD (hr : Term E B w) (hc : NT B c) (hs : Term E B x) (hh : Term E B y) :
    D (rel E B) (fun s => Holds E (w s) (c s).val (x s) (y s)) := by
  refine (D.ex (R := fun s t => E t.val (w s) ∧ Key E (c s).val (x s) (y s) t.val)
    (((slot none).mem (hr.lift some)).and (A.key (c := fun s => c (s ∘ some))
      (Term.lift hc some) (hs.lift some) (hh.lift some) (slot none)))).cong ?_
  exact fun s => ⟨fun ⟨t,h,l⟩ => ⟨t.val,h,l⟩,
    fun ⟨t,h,l⟩ => ⟨⟨t,A.T.tr _ (hr.inside s) _ h⟩,h,l⟩⟩

theorem appendD (hh : Term E B x) (hn : NT B n) (hv : Term E B y) (hg : Term E B z) :
    D (rel E B) (fun s => appended E (x s) (n s).val (y s) (z s)) := by
  refine ((D.ex (R := fun s t => E t.val (z s) ∧ kuratowski E (n s).val (y s) t.val)
    (((slot none).mem (hg.lift some)).and
      (pairD A.T (Term.lift hn some) (hv.lift some) (slot none)))).and
    (D.all (R := fun s t => E t.val (z s) ↔ E t.val (x s) ∨ kuratowski E (n s).val (y s) t.val)
      (iffD ((slot none).mem (hg.lift some)) (disj ((slot none).mem (hh.lift some))
        (pairD A.T (Term.lift hn some) (hv.lift some) (slot none)))))).cong ?_
  intro s
  constructor
  · rintro ⟨⟨t,ht,kt⟩,h⟩ u
    constructor
    · exact fun hu => (h ⟨u,A.T.tr _ (hg.inside s) _ hu⟩).mp hu
    · rintro (hu|ku)
      · exact (h ⟨u,A.T.tr _ (hh.inside s) _ hu⟩).mpr (.inl hu)
      · rw [(pairExists E A.C.H _ _).unique ku kt]
        exact ht
  · intro h
    obtain ⟨u,ku,_⟩ := pairExists E A.C.H (n s).val (y s)
    have hu := (h u).mpr (.inr ku)
    exact ⟨⟨⟨u,A.T.tr _ (hg.inside s) _ hu⟩,hu,ku⟩,fun t => h t.val⟩

omit [Nonempty (El E B)] in
theorem readIn {s h v : M} {i : Num E o} (hs : E s B) (hh : E h B)
    (r : readVar I s h i v) : E v B := by
  obtain ⟨j,⟨_,q⟩|⟨_,q⟩⟩ := r
  · exact (valueMem (Room.down A.T) (f := ⟨s,hs⟩) q).2
  · exact (valueMem (Room.down A.T) (f := ⟨h,hh⟩) q).2

variable {t i j : (α → El E B) → Num E o}

theorem branch (ha : E a B) (hr : Term E B w) (hn : NT B n)
    (hs : Term E B x) (hh : Term E B y) (ht : NT B t) (hi : NT B i) (hj : NT B j) :
    D (rel E B) (fun s => Branch I R a R (w s) (n s) (x s) (y s) (t s) (i s) (j s)) := by
  let b := fun (s : α → El E B) (v u : El E B) =>
    readVar I (x s) (y s) (i s) v.val ∧ readVar I (x s) (y s) (j s) u.val ∧
    ((t s = I.ops.num 0 ∧ v.val = u.val) ∨ (t s = I.ops.num 1 ∧ graphValue E a v.val u.val))
  have atom : D (rel E B) (fun s => ∃ v u, b s v u) := by
    apply D.ex
    apply D.ex
    let f : α → Option (Option α) := some ∘ some
    have kt : NT B (fun s => t (s ∘ f)) := Term.lift ht f
    have ki : NT B (fun s => i (s ∘ f)) := Term.lift hi f
    have kj : NT B (fun s => j (s ∘ f)) := Term.lift hj f
    exact (A.read (hs.lift f) (hh.lift f) ki (slot (some none))).and
      ((A.read (hs.lift f) (hh.lift f) kj (slot none)).and
        (disj ((numEq kt (A.constN _)).and
          ((slot (some none)).eq (slot none)))
        ((numEq kt (A.constN _)).and (evalD A.T (param ha) (slot (some none)) (slot none)))))
  have unaryD : D (rel E B) (fun s => ∃ v : El E B, E v.val R ∧ readVar I (x s) (y s) (i s) v.val) := by
    apply D.ex
    exact ((slot none).mem (param A.rb)).and (A.read (hs.lift some)
      (hh.lift some) (c := fun s => i (s ∘ some)) (Term.lift hi some) (slot none))
  have allD : D (rel E B) (fun s => ∀ v : El E B, E v.val R →
      ∃ g : El E B, appended E (y s) (n s).val v.val g.val ∧
        Holds E (w s) (i s).val (x s) g.val) := by
    apply D.all
    apply D.imp ((slot none).mem (param A.rb))
    apply D.ex
    let f : α → Option (Option α) := some ∘ some
    exact (A.appendD (hh.lift f) (n := fun s => n (s ∘ f)) (Term.lift hn f)
      (slot (some none)) (slot none)).and
      (A.holdsD (hr.lift f) (c := fun s => i (s ∘ f)) (Term.lift hi f) (hs.lift f) (slot none))
  refine (disj atom (disj ((numEq ht (A.constN (I.ops.num 2))).and unaryD)
    (disj ((numEq ht (A.constN (I.ops.num 3))).and
      ((A.holdsD hr hi hs hh).imp (A.holdsD hr hj hs hh)))
      ((numEq ht (A.constN (I.ops.num 4))).and allD)))).cong ?_
  intro s
  unfold Branch
  refine or_congr ?_ (or_congr (and_congr_right' ?_) (or_congr Iff.rfl (and_congr_right' ?_)))
  · unfold b
    constructor
    · rintro ⟨v,u,h⟩
      exact ⟨v.val,u.val,h⟩
    · rintro ⟨v,u,h,k,l⟩
      exact ⟨⟨v,A.readIn (hs.inside s) (hh.inside s) h⟩,
        ⟨u,A.readIn (hs.inside s) (hh.inside s) k⟩,h,k,l⟩
  · exact ⟨fun ⟨v,h⟩ => ⟨v.val,h⟩,fun ⟨v,h,k⟩ => ⟨⟨v,A.T.tr _ A.rb _ h⟩,h,k⟩⟩
  · constructor
    · intro q v hv
      obtain ⟨g,h⟩ := q ⟨v,A.T.tr _ A.rb _ hv⟩ hv
      exact ⟨g.val,h⟩
    · intro q v hv
      obtain ⟨g,h,k⟩ := q v.val hv
      exact ⟨⟨g,heldMem (S := {x | E x B}) (Room.down A.T) (r := ⟨_,hr.inside s⟩) k⟩,h,k⟩

theorem stepD (ha : E a B) (hr : Term E B w) (hn : NT B n)
    (hc : NT B c) (hs : Term E B x) (hh : Term E B y) :
    D (rel E B) (fun s => Step I R a R (w s) (n s) (c s) (x s) (y s)) := by
  unfold Core.Truth.Step
  apply numEx A.T A.ob I
  apply numEx A.T A.ob I
  apply numEx A.T A.ob I
  let f : α → Option (Option (Option α)) := some ∘ some ∘ some
  have t' := numSlot A.T A.ob I (α := Option (Option (Option α))) (some (some none))
  have i' := numSlot A.T A.ob I (α := Option (Option (Option α))) (some none)
  have j' := numSlot A.T A.ob I (α := Option (Option (Option α))) none
  have n' : NT B (fun s => n (s ∘ f)) := Term.lift hn f
  have c' : NT B (fun s => c (s ∘ f)) := Term.lift hc f
  exact (numEq (A.succ (A.paired t' (A.paired i' j'))) c').and
    (A.branch ha (hr.lift f) n' (hs.lift f) (hh.lift f) t' i' j')

theorem rowBody (ha : E a B) (hr : Term E B w) (hn : NT B n)
    (hc : NT B c) (hk : Term E B z) :
    D (rel E B) (fun s => ∃ u v, Key E (c s).val u v (z s) ∧
      finiteSeq E R o u ∧ finiteSeq E R (n s).val v ∧
      Step I R a R (w s) (n s) (c s) u v) := by
  have h : D (rel E B) (fun s => ∃ u v : El E B, Key E (c s).val u.val v.val (z s) ∧
      finiteSeq E R o u.val ∧ finiteSeq E R (n s).val v.val ∧
      Step I R a R (w s) (n s) (c s) u.val v.val) := by
    apply D.ex
    apply D.ex
    let f : α → Option (Option α) := some ∘ some
    have n' : NT B (fun s => n (s ∘ f)) := Term.lift hn f
    have c' : NT B (fun s => c (s ∘ f)) := Term.lift hc f
    exact (A.key c' (slot (some none)) (slot none) (hk.lift f)).and
      ((seqD A.C.H A.T (param A.rb) (param A.ob) (slot (some none))).and
        ((seqD A.C.H A.T (param A.rb) n' (slot none)).and
          (A.stepD ha (hr.lift f) n' c' (slot (some none)) (slot none))))
  refine h.cong fun s => ⟨fun ⟨u,v,q⟩ => ⟨u.val,v.val,q⟩,?_⟩
  rintro ⟨u,v,⟨p,k,l⟩,q⟩
  have d := Room.down A.T
  have e := components d (components d (hk.inside s) l).2 k
  exact ⟨⟨u,e.1⟩,⟨v,e.2⟩,⟨p,k,l⟩,q⟩

theorem rowsD (ha : E a B) (d r k : α) :
    D (rel E B) (fun s => ∃ hd : E (s d).val o,
      Rows I false R a R (below I ⟨(s d).val,hd⟩) (s r).val (s k).val) := by
  have h : D (rel E B) (fun s => Rows I false R a R
      (below I (number I (s d).val)) (s r).val (s k).val) := by
    unfold Rows
    apply numEx A.T A.ob I
    apply numEx A.T A.ob I
    have n' := numSlot A.T A.ob I (α := Option (Option α)) (some none)
    have c' := numSlot A.T A.ob I (α := Option (Option α)) none
    exact (A.accepts n' c').and
      ((A.belowD (numSlot A.T A.ob I (some (some d))) c').and
        (A.rowBody ha (slot (some (some r))) n' c' (slot (some (some k)))))
  refine (((slot d).mem (param A.ob)).and h).cong fun s => ?_
  exact ⟨fun ⟨hd,t⟩ => ⟨hd,by rwa [number_eq I hd] at t⟩,
    fun ⟨hd,t⟩ => ⟨hd,by rwa [number_eq I hd]⟩⟩
end SyntaxRoom
end Presentation

open Core.Absolute
open private Hartogs.rwOrder from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private Enumeration.wellIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice

def orderForm : TupleForm 1 :=
  Core.univ ((Core.ball none (Core.ball (some none)
    (Core.bex (some (some (some 0))) (Core.pair (some (some none)) (some none) none)))).imp
      (Core.exist (Core.strictWellOrder (some none) none)))

theorem orderReal (A : M) :
    Core.truth E orderForm (fun _ => A) ↔
    ∀ R, (∀ x, E x R → ∀ y, E y R → ∃ z, E z A ∧ kuratowski E x y z) →
      ∃ w, wellOrdersSet E R w := by
  let _ := Core.interpret E
  simp only [Core.truth,orderForm,Core.ball,Core.bex,univClause,existClause,
    Formula.realize_imp,Formula.realize_inf,Hartogs.rwOrder,Option.elim]
  exact forall_congr' fun R => imp_congr (forall_congr' fun x => imp_congr Iff.rfl
    (forall_congr' fun y => imp_congr Iff.rfl (exists_congr fun z =>
      and_congr_right' (sat_pair ..)))) Iff.rfl

theorem orderLocal (Z : modelsZF E) (ac : Core.satisfies E Core.choiceAx default) :
    Local E (fun _ => True) 2 orderForm := by
  intro A B _ _ tow ab
  obtain ⟨C,_,⟨T,_,ht,p⟩,q⟩ := tow
  change T = A at ht
  subst T
  have trA : Core.transSet E A := fun x hx => ((p x).mp (((q A).mp ab).2 x hx)).2
  have trC : Core.transSet E C := fun x hx y hy => (p y).mpr
    ⟨trivial,trA y (((p x).mp hx).2 y hy)⟩
  have trB : Core.transSet E B := fun x hx y hy => (q y).mpr
    ⟨trivial,trC y (((q x).mp hx).2 y hy)⟩
  have d : Down E {x | E x B} := fun x y h hy => trB y hy x h
  let : Nonempty (El E B) := ⟨⟨A,ab⟩⟩
  apply (orderReal (E := rel E B) ⟨A,ab⟩).mpr
  intro R pairs
  obtain ⟨w,wo⟩ := Enumeration.wellIff.mp (choiceWellOrdering E Z ac) R.val
  have wb : E w B := by
    apply (q w).mpr
    refine ⟨trivial,fun z hz => ?_⟩
    obtain ⟨x,hx,y,hy,k⟩ := wo.1 z hz
    obtain ⟨t,ht,l⟩ := pairs ⟨x,trB _ R.property _ hx⟩ hx ⟨y,trB _ R.property _ hy⟩ hy
    rw [(pairExists E Z _ _).unique k (pairUp d l)]
    exact ((q A).mp ab).2 _ ht
  let W : El E B := ⟨w,wb⟩
  refine ⟨W,?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,k⟩ := wo.1 z.val hz
    exact ⟨⟨x,trB _ R.property _ hx⟩,hx,⟨y,trB _ R.property _ hy⟩,hy,pairDown d k⟩
  · rintro b sub ⟨x,hx⟩
    obtain ⟨v,hv,minimal⟩ := wo.2.1 b.val
      (fun t ht => sub ⟨t,trB _ b.property _ ht⟩ ht) ⟨x.val,hx⟩
    exact ⟨⟨v,trB _ b.property _ hv⟩,hv,fun y hy e =>
      minimal y.val hy ((valueIff d W y ⟨v,trB _ b.property _ hv⟩).mp e)⟩
  · exact fun x hx h => wo.2.2.1 _ hx ((valueIff d W x x).mp h)
  · intro x hx y hy
    exact (wo.2.2.2.1 _ hx _ hy).imp Subtype.ext
      (Or.imp (valueIff d W x y).mpr (valueIff d W y x).mpr)
  · intro x hx y hy z hz h k
    exact (valueIff d W x z).mpr (wo.2.2.2.2 _ hx _ hy _ hz
      ((valueIff d W x y).mp h) ((valueIff d W y z).mp k))

def Power (E : M → M → Prop) (S A P : M) :=
  ∀ x, E x P ↔ E x S ∧ setIncl E x A

omit [Nonempty M] in
theorem Power.up {A P : M} (pow : Power E S A P) (ts : Core.transSet E S)
    (sa : E A S) (ta : Core.transSet E A) :
    Core.transSet E P ∧ setIncl E A P ∧ E A P := by
  have sub : setIncl E A P := fun x hx => (pow x).mpr ⟨ts _ sa _ hx,ta _ hx⟩
  exact ⟨fun x hx y hy => sub _ (((pow x).mp hx).2 _ hy),sub,
    (pow A).mpr ⟨sa,fun _ h => h⟩⟩

omit [Nonempty M] in
theorem pairBound (L : LocalTheory E S) {A P Q x y : M}
    (ts : Core.transSet E S) (sa : E A S) (p : Power E S A P) (q : Power E S P Q)
    (hx : E x A) (hy : E y A) : ∃ z, E z Q ∧ kuratowski E x y z := by
  have two {i j : M} (hi : E i A) (hj : E j A) : ∃ z, E z S ∧ E z P ∧ twoSet E i j z := by
    obtain ⟨z,hz,t⟩ := L.1.1 i j (ts _ sa _ hi) (ts _ sa _ hj)
    exact ⟨z,hz,(p z).mpr ⟨hz,fun a ha => ((t a).mp ha).elim
      (fun e => e.symm ▸ hi) (fun e => e.symm ▸ hj)⟩,t⟩
  obtain ⟨v,vs,vp,k⟩ := two hx hx
  obtain ⟨w,ws,wp,l⟩ := two hx hy
  obtain ⟨z,zs,t⟩ := L.1.1 v w vs ws
  exact ⟨z,(q z).mpr ⟨zs,fun a ha => ((t a).mp ha).elim
    (fun e => e.symm ▸ vp) (fun e => e.symm ▸ wp)⟩,v,k,w,l,t⟩

structure Bounds (E : M → M → Prop) (S R K B : M) : Prop where
  room : Room E B
  bs : E B S
  kb : E K B
  rb : E R B
  pairs : ∀ x y, E x R → E y R → ∃ z, E z K ∧ kuratowski E x y z
  twice : ∀ x y z, E x R → E y R → E z R →
    ∃ t k, kuratowski E x y t ∧ kuratowski E t z k ∧ E k K
  keys : ∀ x y z, E x R → E y R → E z R →
    ∃ k, E k K ∧ Key E x y z k
  order : ∃ w : El E B, ∀ r : El E B, r.val = R → wellOrdersSet (rel E B) r w

theorem bounds (Z : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (L : LocalTheory E S) (ts : Core.transSet E S) (rs : E R S) (tr : Core.transSet E R) :
    ∃ K B, Bounds E S R K B := by
  obtain ⟨P,ps,p⟩ := L.1.2 _ rs
  obtain ⟨Q,qs,q⟩ := L.1.2 _ ps
  obtain ⟨V,vs,v⟩ := L.1.2 _ qs
  obtain ⟨K,ks,k⟩ := L.1.2 _ vs
  obtain ⟨A,as',a⟩ := L.1.2 _ ks
  obtain ⟨B,bs,b⟩ := L.1.2 _ as'
  obtain ⟨tp,rp,rp'⟩ := Power.up p ts rs tr
  obtain ⟨tq,pq,pq'⟩ := Power.up q ts ps tp
  obtain ⟨tv,qv,qv'⟩ := Power.up v ts qs tq
  obtain ⟨tk,vk,vk'⟩ := Power.up k ts vs tv
  obtain ⟨ta,ka,ka'⟩ := Power.up a ts ks tk
  obtain ⟨tb,ab,ab'⟩ := Power.up b ts as' ta
  have kb := ab _ ka'
  have rb := ab _ (ka _ (vk _ (qv _ (pq _ rp'))))
  have rq : setIncl E R Q := fun x h => pq x (rp x h)
  have pairs (x y) (hx : E x R) (hy : E y R) : ∃ z, E z K ∧ kuratowski E x y z :=
    pairBound L ts qs v k (rq _ hx) (rq _ hy)
  refine ⟨K,B,⟨tb,fun {_} {_} f => localSep Z L as' bs b ab' f⟩,bs,kb,rb,pairs,?_,?_,?_⟩
  · intro x y z hx hy hz
    obtain ⟨t,ht,kt⟩ := pairBound L ts rs p q hx hy
    obtain ⟨u,hu,ku⟩ := pairBound L ts qs v k ht (rq _ hz)
    exact ⟨t,u,kt,ku,hu⟩
  · intro x y z hx hy hz
    obtain ⟨t,ht,kt⟩ := pairBound L ts rs p q hy hz
    obtain ⟨u,hu,ku⟩ := pairBound L ts qs v k (rq _ hx) ht
    exact ⟨u,hu,t,kt,ku⟩
  · have h := L.2 2 orderForm (orderLocal Z ac) K B ks bs
      ⟨A,as',⟨K,ks,rfl,a⟩,b⟩ kb
    have : Nonempty (El E B) := ⟨⟨K,kb⟩⟩
    obtain ⟨w,hw⟩ := (orderReal (E := rel E B) ⟨K,kb⟩).mp h ⟨R,rb⟩ (by
      intro x hx y hy
      obtain ⟨z,hz,t⟩ := pairs x.val y.val hx hy
      exact ⟨⟨z,tb _ kb _ hz⟩,hz,pairDown (S := {x | E x B}) (fun x y l g => tb y g x l) t⟩)
    exact ⟨w,fun r e => (show r = ⟨R,rb⟩ from Subtype.ext e).symm ▸ hw⟩

open Presentation
variable {K : M}

theorem membershipInside (Z : modelsZF E) (T : Bounds E S R K B) (ne : ¬ voidSet E R) :
    ∃ a, E a B ∧ Membership E R a := by
  have : Nonempty (El E B) := ⟨⟨R,T.rb⟩⟩
  let P := fun z => ∃ x y : El E B, E x.val R ∧ E y.val R ∧ E x.val y.val ∧
    kuratowski E x.val y.val z
  have hd : D (rel E B) (fun s : Unit → El E B => P (s ()).val) := by
    unfold P
    apply D.ex
    apply D.ex
    exact ((slot (some none)).mem (param T.rb)).and (((slot none).mem (param T.rb)).and
      (((slot (some none)).mem (slot none)).and
        (pairD T.room (slot (some none)) (slot none) (slot (some (some ()))))))
  obtain ⟨a,ha,q⟩ := T.room.cut ⟨K,T.kb⟩ P hd
  refine ⟨a,ha,⟨ne,?_,by simp⟩,?_⟩
  · intro z hz
    obtain ⟨_,x,y,hx,hy,_,k⟩ := (q z).mp hz
    exact ⟨x.val,hx,y.val,hy,k⟩
  · intro x y
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨_,v,w,hv,hw,vw,l⟩ := (q z).mp hz
      obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ k l).mp rfl
      exact ⟨hv,hw,vw⟩
    · rintro ⟨hx,hy,xy⟩
      obtain ⟨z,hz,k⟩ := T.pairs x y hx hy
      exact ⟨z,(q z).mpr ⟨hz,⟨x,T.room.tr _ T.rb _ hx⟩,⟨y,T.room.tr _ T.rb _ hy⟩,
        hx,hy,xy,k⟩,k⟩

namespace Presentation
variable {α : Type} [Nonempty (El E B)]
  {x y z w : (α → El E B) → M} {n m : (α → El E B) → Num E o}

def Entry (E : M → M → Prop) (n z : M) := ∃ i, E i n ∧ ∃ y, kuratowski E i y z

omit [Nonempty M] in
theorem entryD (T : Room E B) (hn : Term E B x) (hz : Term E B z) :
    D (rel E B) (fun s => Entry E (x s) (z s)) := by
  have h : D (rel E B) (fun s => ∃ i : El E B, E i.val (x s) ∧
      ∃ y : El E B, kuratowski E i.val y.val (z s)) := by
    apply D.ex
    apply D.and ((slot none).mem (hn.lift some))
    apply D.ex
    exact pairD T (slot (some none)) (slot none) (hz.lift (some ∘ some))
  refine h.cong fun s => ⟨fun ⟨i,hi,y,k⟩ => ⟨i.val,hi,y.val,k⟩,?_⟩
  rintro ⟨i,hi,y,k⟩
  exact ⟨⟨i,T.tr _ (hn.inside s) _ hi⟩,hi,⟨y,(components (Room.down T) (hz.inside s) k).2⟩,k⟩

omit [Nonempty M] in
theorem restrD (T : Room E B) (ht : Term E B x) (hn : Term E B y) (hh : Term E B z) :
    D (rel E B) (fun s => isRestriction E (x s) (y s) (z s)) := by
  refine (D.all (R := fun s u => E u.val (z s) ↔ E u.val (x s) ∧ Entry E (y s) u.val)
    (iffD ((slot none).mem (hh.lift some)) (((slot none).mem (ht.lift some)).and
      (entryD T (hn.lift some) (slot none))))).cong ?_
  intro s
  exact ⟨fun h u => ⟨fun hu => (h ⟨u,T.tr _ (hh.inside s) _ hu⟩).mp hu,
    fun hu => (h ⟨u,T.tr _ (ht.inside s) _ hu.1⟩).mpr hu⟩,fun h u => h u.val⟩

namespace SyntaxRoom
variable (A : SyntaxRoom I p B R)
include A

theorem finiteIn {d : Num E o} {h : M} (ne : ¬ voidSet E R)
    (hh : finiteSeq E R d.val h) : E h B := by
  obtain ⟨s,hs,rs⟩ := padTuple A.C ne d h hh
  have sb := A.T.tr _ A.rb _ (A.cl _ hs)
  have db := A.T.tr _ A.ob _ d.property
  obtain ⟨t,tb,ht⟩ := A.T.cut ⟨s,sb⟩ (Entry E d.val)
    (entryD A.T (param db) (slot ()))
  have e : t = h := (existsRestriction E A.C.H s d.val).unique ht rs
  exact e ▸ tb

theorem rowDomain (T : Bounds E S R K B) (ts : Core.transSet E S)
    (frag : Fragment E (fun x => E x S) R φ) (ne : ¬ voidSet E R)
    (ha : E a B) : RowDomain I R a B K := by
  refine ⟨A.T,A.ob,T.kb,?_,fun {_} => A.rowsD ha⟩
  rintro d r k _ ⟨n,c,_,_,s,h,key,hs,hh,_⟩
  obtain ⟨t,ht,rt⟩ := padTuple A.C ne n h hh
  have hr := frag.2.1 t h (A.cl _ ht) (ts _ T.bs _ (A.finiteIn (d := n) ne hh))
    (fun u hu => ((rt u).mp hu).1)
  obtain ⟨l,hl,kl⟩ := T.keys _ _ _ (A.tr _ A.ow _ c.property) (A.cl _ hs) hr
  obtain ⟨b,kb,ck⟩ := key
  obtain ⟨v,kv,cv⟩ := kl
  have e := (pairExists E A.C.H _ _).unique kb kv
  subst v
  rwa [(pairExists E A.C.H _ _).unique ck cv]

def Bounded (I : Machine E o) (B R U i f v : M) :=
  ∃ x n : Num E o, (I.ops.pair x n).val = i ∧
    ∃ s t h : El E B, graphValue E f I.ops.zero.val s.val ∧
      graphValue E f (I.ops.succ I.ops.zero).val t.val ∧
      finiteSeq E R o s.val ∧ finiteSeq E R o t.val ∧ isRestriction E t.val n.val h.val ∧
      ∃ g : El E B, appended E h.val n.val v g.val ∧ ¬ Holds E U x.val s.val g.val

theorem boundedIff (ne : ¬ voidSet E R) (i f v : M) (hv : E v R) :
    Bounded I B R U i f v ↔ Demand I R U i f v := by
  constructor
  · rintro ⟨x,n,e,s,t,h,b,c,hs,ht,r,g,j,k⟩
    exact ⟨x,n,e,s.val,t.val,h.val,b,c,hs,ht,r,g.val,j,k⟩
  rintro ⟨x,n,e,s,t,h,b,c,hs,ht,r,g,j,k⟩
  obtain ⟨u,hu,ru⟩ := restrictTuple A.C ht n
  have eq := (existsRestriction E A.C.H _ _).unique ru r
  subst u
  exact ⟨x,n,e,⟨s,A.T.tr _ A.rb _ (A.cl _ hs)⟩,⟨t,A.T.tr _ A.rb _ (A.cl _ ht)⟩,
    ⟨h,A.finiteIn (d := n) ne hu⟩,b,c,hs,ht,r,
    ⟨g,A.finiteIn (d := I.ops.succ n) ne (Hull.appendSeq A.C (n := n) hu hv j)⟩,j,k⟩

theorem boundedD (ub : E U B) (hi : Term E B x) (hf : Term E B y) (hv : Term E B z) :
    D (rel E B) (fun s => Bounded I B R U (x s) (y s) (z s)) := by
  unfold Bounded
  apply numEx A.T A.ob I
  apply numEx A.T A.ob I
  have i := numSlot A.T A.ob I (α := Option (Option α)) (some none)
  have j := numSlot A.T A.ob I (α := Option (Option α)) none
  apply D.and (Term.eq (A.paired i j) (hi.lift (some ∘ some)))
  apply D.ex
  apply D.ex
  apply D.ex
  let f : α → Option (Option (Option (Option (Option α)))) := some ∘ some ∘ some ∘ some ∘ some
  have g := hf.lift f
  apply D.and (evalD A.T g (A.constN I.ops.zero) (slot (some (some none))))
  apply D.and (evalD A.T g (A.constN (I.ops.succ I.ops.zero)) (slot (some none)))
  apply D.and (seqD A.C.H A.T (param A.rb) (param A.ob) (slot (some (some none))))
  apply D.and (seqD A.C.H A.T (param A.rb) (param A.ob) (slot (some none)))
  apply D.and (restrD A.T (slot (some none)) (Term.lift j (some ∘ some ∘ some)) (slot none))
  apply D.ex
  exact (A.appendD (slot (some none)) (numSlot A.T A.ob I (some (some (some (some none)))))
    (hv.lift (some ∘ f)) (slot none)).and
    (A.holdsD (param ub) (numSlot A.T A.ob I (some (some (some (some (some none))))))
      (slot (some (some (some none)))) (slot none)).neg
end SyntaxRoom
end Presentation

namespace Selection
open Presentation.SyntaxRoom
variable {α : Type} [Nonempty (El E B)] {W : M}

def Eligible (I : Machine E o) (B R U i f v : M) :=
  E v R ∧ ((∃ y : El E B, E y.val R ∧ Bounded I B R U i f y.val) → Bounded I B R U i f v)

def Least (I : Machine E o) (B R U W i f v : M) :=
  Eligible I B R U i f v ∧
    ∀ y : El E B, Eligible I B R U i f y.val → ¬ graphValue E W y.val v

variable (A : SyntaxRoom I p B R) (ub : E U B)
  {x y z : (α → El E B) → M}

include A ub in
theorem eligibleD (hi : Term E B x) (hf : Term E B y) (hv : Term E B z) :
    D (rel E B) (fun s => Eligible I B R U (x s) (y s) (z s)) := by
  unfold Eligible
  apply D.and (hv.mem (param A.rb))
  refine D.imp ?_ (A.boundedD ub hi hf hv)
  apply D.ex
  exact ((slot none).mem (param A.rb)).and
    (A.boundedD ub (hi.lift some) (hf.lift some) (slot none))

include A ub in
theorem leastD (wb : E W B) (hi : Term E B x) (hf : Term E B y) (hv : Term E B z) :
    D (rel E B) (fun s => Least I B R U W (x s) (y s) (z s)) := by
  unfold Least
  apply D.and (eligibleD A ub hi hf hv)
  apply D.all
  exact (eligibleD A ub (hi.lift some) (hf.lift some) (slot none)).imp
    (evalD A.T (param wb) (slot none) (hv.lift some)).neg

include A ub in
theorem leastUnique (ne : E φ R) (w : El E B)
    (wo : wellOrdersSet (rel E B) ⟨R,A.rb⟩ w)
    {i f : M} (ib : E i B) (fb : E f B) :
    ∃! v, Least I B R U w.val i f v := by
  obtain ⟨b,hb,cut⟩ := A.T.cut ⟨R,A.rb⟩ (Eligible I B R U i f)
    (eligibleD A ub (param ib) (param fb) (slot ()))
  have eq (v) : E v b ↔ Eligible I B R U i f v :=
    (cut v).trans (and_iff_right_of_imp fun h => h.1)
  have inh : ∃ v : El E B, E v.val b := by
    by_cases h : ∃ v : El E B, E v.val R ∧ Bounded I B R U i f v.val
    · obtain ⟨v,hv,q⟩ := h
      exact ⟨v,(eq _).mpr ⟨hv,fun _ => q⟩⟩
    · exact ⟨⟨φ,A.T.tr _ A.rb _ ne⟩,(eq _).mpr ⟨ne,fun e => (h e).elim⟩⟩
  obtain ⟨v,hv,mv⟩ := wo.2.1 ⟨b,hb⟩ (fun x hx => ((eq x.val).mp hx).1) inh
  have av := (eq v.val).mp hv
  refine ⟨v.val,⟨av,fun y hy e => mv y ((eq _).mpr hy)
    ((valueIff (Presentation.Room.down A.T) w y v).mpr e)⟩,?_⟩
  rintro u ⟨au,mu⟩
  let t : El E B := ⟨u,A.T.tr _ A.rb _ au.1⟩
  rcases wo.2.2.2.1 t au.1 v av.1 with e|e|e
  · exact congrArg Subtype.val e
  · exact (mv t ((eq u).mpr au) e).elim
  · exact (mu v av ((valueIff (Presentation.Room.down A.T) w v t).mp e)).elim

def Record (I : Machine E o) (B R U W k : M) :=
  ∃ i f v t : El E B, kuratowski E i.val f.val t.val ∧ kuratowski E t.val v.val k ∧
    Least I B R U W i.val f.val v.val

include A ub in
theorem recordD (wb : E W B) :
    D (rel E B) (fun s : Unit → El E B => Record I B R U W (s ()).val) := by
  unfold Record
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  exact (pairD A.T (slot (some (some (some none)))) (slot (some (some none))) (slot none)).and
    ((pairD A.T (slot none) (slot (some none)) (slot (some (some (some (some ())))))).and
      (leastD A ub wb (slot (some (some (some none)))) (slot (some (some none)))
        (slot (some none))))

include A ub in
theorem operation (T : Bounds E S R K B) (ts : Core.transSet E S) (ne : E φ R) :
    ∃ F, Operation E o S R F ∧ Selects I R U F := by
  obtain ⟨w,hw⟩ := T.order
  have wo := hw ⟨R,A.rb⟩ rfl
  obtain ⟨F,fb,hF⟩ := A.T.cut ⟨K,T.kb⟩ (Record I B R U w.val) (recordD A ub w.property)
  have sound {i f v} (h : Pair E F i f v) : Least I B R U w.val i f v := by
    obtain ⟨t,kt,k,hk,kk⟩ := h
    obtain ⟨_,i',f',v',t',kt',kk',g⟩ := (hF k).mp hk
    obtain ⟨rfl,rfl⟩ := (pairEquality E A.C.H _ _ _ _ _ _ kk kk').mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality E A.C.H _ _ _ _ _ _ kt kt').mp rfl
    exact g
  refine ⟨F,⟨ts _ T.bs _ fb,?_⟩,?_⟩
  · intro i f hi hf
    have ir := A.tr _ A.ow _ hi
    have fr := A.cl _ hf
    have ib := A.T.tr _ A.rb _ ir
    have fB := A.T.tr _ A.rb _ fr
    obtain ⟨v,hv,un⟩ := leastUnique A ub ne w wo ib fB
    have vr := hv.1.1
    obtain ⟨t,k,kt,kk,hk⟩ := T.twice i f v ir fr vr
    have tb := (components (Presentation.Room.down A.T) (A.T.tr _ T.kb _ hk) kk).1
    exact ⟨v,⟨t,kt,k,(hF k).mpr ⟨hk,⟨i,ib⟩,⟨f,fB⟩,⟨v,A.T.tr _ A.rb _ vr⟩,⟨t,tb⟩,
      kt,kk,hv⟩,kk⟩,vr,fun z hz => un z (sound hz)⟩
  · rintro i f _ _ ⟨v,vr,rq⟩ z hz
    have g := (sound hz).1
    have nr : ¬ voidSet E R := fun h => h φ ne
    exact (A.boundedIff nr i f z g.1).mp
      (g.2 ⟨⟨v,A.T.tr _ A.rb _ vr⟩,vr,(A.boundedIff nr i f v vr).mpr rq⟩)
end Selection

/-- The construction uses no cardinal indexing premise. -/
theorem skolem_conditional : Expected.skolem.{u} := by
  intro M _ E ZFC o ho S φ X δ R ts _ L large _ _ _ level frag tr cl _ pr _ I p laws rep
  have Z : modelsZF E := fun σ h => ZFC σ (Set.mem_insert_of_mem _ h)
  have ac := ZFC Core.choiceAx (Set.mem_insert _ _)
  have nr : ¬ voidSet E R := fun h => h φ pr
  have C : Context I p := ⟨Z,ho,laws,rep⟩
  obtain ⟨K,B,T⟩ := bounds Z ac L ts level.2.1 tr
  let _ : Nonempty (El E B) := ⟨⟨R,T.rb⟩⟩
  have A : SyntaxRoom I p B R := ⟨C,T.room,T.rb,tr _ pr _ large.2.1,tr,cl⟩
  obtain ⟨a,ab,mem⟩ := membershipInside Z T nr
  obtain ⟨U,ub,g⟩ := (A.rowDomain T ts frag nr ab).graph C
  obtain ⟨F,op,sel⟩ := Selection.operation A ub T ts pr
  exact ⟨F,op,fun H _ sub _ ph closed stable =>
    ⟨a,mem,elementary C mem g op sel sub ph closed stable⟩⟩

end PC2D1.FND06.DescentHullSkolem

universe v8_closure_5e5f3967077c5fc5_u0
theorem _root_.«PC2D1».«FND06».«DescentHullSkolem».«skolem» : _root_.«PC2D1».«FND06».«DescentHullSkolem».«Expected».«skolem».{v8_closure_5e5f3967077c5fc5_u0} :=
  @_root_.«PC2D1».«FND06».«DescentHullSkolem».«skolem_conditional».{v8_closure_5e5f3967077c5fc5_u0}
