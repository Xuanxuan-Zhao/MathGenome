import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.AtomicTruth
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
import Mathlib.SetTheory.ZFC.Rank
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02
open Core Core.Atomic Core.Forcing Core.Names
open NameProof ExtensionProof AtomicProof
open private graphUp graphDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private ambient consequence from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
namespace TruthProof
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
  {C : Atomic.Codes} {P R : A}

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

private def useT (T : Test) (P R x y p : α) : Form α :=
  Formula.relabel ![P,R,x,y,p] T

private theorem useReal (T : Test) (P R x y p : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (useT T P R x y p) s ↔
      test E T (s P) (s R) (s x) (s y) (s p) := by
  let _ := interpret E
  unfold useT test Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

private def witnessF (C : Atomic.Codes) (P R x y p : α) : Form α :=
  exist (exist (Core.eval (↑₂ y) v1 v0 ⊓ (Core.eval (↑₂ R) (↑₂ p) v0 ⊓
    useT C.equal (↑₂ P) (↑₂ R) (↑₂ x) v1 (↑₂ p))))

private def witness (E : A → A → Prop) (C : Atomic.Codes) (P R x y p : A) :=
  ∃ t s, graphValue E y t s ∧ stronger E R p s ∧ test E C.equal P R x t p

private theorem witReal (C : Atomic.Codes) (P R x y p : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (witnessF C P R x y p) s ↔
      witness E C (s P) (s R) (s x) (s y) (s p) := by
  let _ := interpret E
  simp only [witnessF, existClause, Formula.realize_inf, realEval, useReal, Option.elim,
    witness, stronger]

private def decideW (C : Atomic.Codes) : Test :=
  witnessF C 0 1 2 3 4 ⊔
    (bex 0 (Core.eval (some 1) v0 (some 4) ⊓
      witnessF C (some 0) (some 1) (some 2) (some 3) v0)).not

private def decideSub (C : Atomic.Codes) : Test :=
  C.inclusion ⊔ exist (exist (Core.eval (↑₂ 2) v1 v0 ⊓
    (Core.eval (↑₂ 1) (↑₂ 4) v0 ⊓ (bex (↑₂ 0)
      (Core.eval (↑₃ 1) v0 (↑₃ 4) ⊓ useT C.member (↑₃ 0) (↑₃ 1) v2 (↑₃ 3) v0)).not)))

private theorem decW (C : Atomic.Codes) (P R x y p : A) :
    test E (decideW C) P R x y p ↔ witness E C P R x y p ∨
      ¬ ∃ q, E q P ∧ stronger E R q p ∧ witness E C P R x y q := by
  let _ := interpret E
  unfold test Core.satisfies
  simp only [decideW, Formula.realize_sup, Formula.realize_not, Core.bex, existClause,
    Formula.realize_inf, memReal, realEval, witReal, Option.elim]
  rfl

private theorem decS (C : Atomic.Codes) (P R x y p : A) :
    test E (decideSub C) P R x y p ↔ test E C.inclusion P R x y p ∨
      ∃ t s, graphValue E x t s ∧ stronger E R p s ∧
        ¬ ∃ q, E q P ∧ stronger E R q p ∧ test E C.member P R t y q := by
  let _ := interpret E
  unfold test Core.satisfies
  simp only [decideSub, Formula.realize_sup, Formula.realize_not, Core.bex, existClause,
    Formula.realize_inf, memReal, realEval, useReal, Option.elim]
  rfl

private def setsF (T : Test) (P R : α) : Form α :=
  univ (univ (exist (univ ((mem v0 v1).iff
    (mem v0 (↑₃ (some P)) ⊓ useT T (↑₃ (some P)) (↑₃ (some R)) v3 v2 v0)))))

-- Universally close the three clauses and the two separation instances.
private def supp (C : Atomic.Codes) : L.Sentence :=
  univ (univ (
    univ (univ (univ ((useT C.member v4 v3 v2 v1 v0).iff
      (ball v4 ((Core.eval v4 v0 v1).imp (bex (some v4)
        (Core.eval (some v4) v0 v1 ⊓ witnessF C (↑₂ v4) (some v4) v4 v3 v0))))))) ⊓
    univ (univ (univ ((useT C.inclusion v4 v3 v2 v1 v0).iff
      (univ (univ ((Core.eval v4 v1 v0).imp (ball (↑₂ v4)
        ((Core.eval (↑₂ v4) v0 v3).imp ((Core.eval (↑₂ v4) v0 v1).imp
          (useT C.member (↑₃ v4) (↑₂ v4) v2 v4 v0)))))))))) ⊓
    univ (univ (ball v3 ((useT C.equal v4 v3 v2 v1 v0).iff
      (useT C.inclusion v4 v3 v2 v1 v0 ⊓ useT C.inclusion v4 v3 v1 v2 v0)))) ⊓
    setsF (decideW C) v1 v0 ⊓ setsF (decideSub C) v1 v0))

private def hasSet (E : A → A → Prop) (T : Test) (P R : A) :=
  ∀ x y, ∃ d, ∀ p, E p d ↔ E p P ∧ test E T P R x y p

private def facts (E : A → A → Prop) (C : Atomic.Codes) (P R : A) :=
  clauses E C P R ∧ hasSet E (decideW C) P R ∧ hasSet E (decideSub C) P R

set_option maxHeartbeats 1000000 in
private theorem suppReal (C : Atomic.Codes) :
    Core.satisfies E (supp C) default ↔ ∀ P R, facts E C P R := by
  let _ := interpret E
  unfold Core.satisfies
  simp only [supp, setsF, Core.ball, Core.bex, univClause, existClause, Formula.realize_inf,
    Formula.realize_iff, Formula.realize_imp, memReal, realEval, useReal, witReal,
    Option.elim, facts, clauses, hasSet, and_assoc]
  rfl

private def orderLaws (E : A → A → Prop) (P R : A) :=
  (∀ p, E p P → stronger E R p p) ∧
  ∀ r q p, E r P → E q P → E p P →
    stronger E R r q → stronger E R q p → stronger E R r p

variable {G : Set A} {x y p q : A}

private theorem monoM (c : clauses E C P R) (o : orderLaws E P R)
    (hp : E p P) (hq : E q P) (hqp : stronger E R q p)
    (h : test E C.member P R x y p) : test E C.member P R x y q :=
  (c.1 _ _ _).mpr fun r hr hrq =>
    (c.1 _ _ _).mp h r hr (o.2 r q p hr hq hp hrq hqp)

private theorem monoS (c : clauses E C P R) (o : orderLaws E P R)
    (hp : E p P) (hq : E q P) (hqp : stronger E R q p)
    (h : test E C.inclusion P R x y p) : test E C.inclusion P R x y q :=
  (c.2.1 _ _ _).mpr fun t s k r hr hrq =>
    (c.2.1 _ _ _).mp h t s k r hr (o.2 r q p hr hq hp hrq hqp)

private theorem meetTest (g : genericOver E P R G) {T : Test} (d : hasSet E T P R)
    (h : ∀ p, E p P → ∃ q, E q P ∧ stronger E R q p ∧ test E T P R x y q) :
    ∃ p ∈ G, test E T P R x y p := by
  obtain ⟨D,H⟩ := d x y
  obtain ⟨p,pg,pd⟩ := g.2 D ⟨fun p hp => ((H p).mp hp).1,fun p hp => by
    obtain ⟨q,hq,k,t⟩ := h p hp
    exact ⟨q,(H q).mpr ⟨hq,t⟩,k⟩⟩
  exact ⟨p,pg,((H p).mp pd).2⟩

private def hit (E : A → A → Prop) (P R : A) (G : Set A) (T : Test) (x y : A) :=
  ∃ p ∈ G, test E T P R x y p

private theorem hitM (f : facts E C P R) (o : orderLaws E P R) (g : genericOver E P R G)
    (x y : A) (valid : ∀ t s, graphValue E y t s → E s P) : hit E P R G C.member x y ↔
    ∃ t s, graphValue E y t s ∧ s ∈ G ∧ hit E P R G C.equal x t
    := by
  constructor
  · rintro ⟨p,pg,h⟩
    obtain ⟨q,qg,hq⟩ := meetTest (x := x) (y := y) g f.2.1 (by
      intro r hr
      by_cases d : ∃ z, E z P ∧ stronger E R z r ∧ witness E C P R x y z
      · obtain ⟨z,hz,k,w⟩ := d
        exact ⟨z,hz,k,(decW _ _ _ _ _ _).mpr (.inl w)⟩
      exact ⟨r,hr,o.1 r hr,(decW _ _ _ _ _ _).mpr (.inr d)⟩)
    obtain ⟨r,rg,rp,rq⟩ := g.1.2.2.2 p pg q qg
    obtain ⟨z,hz,zr,w⟩ := (f.1.1 _ _ _).mp h r (g.1.1 r rg) rp
    obtain ⟨t,s,k,qs,e⟩ := ((decW _ _ _ _ _ _).mp hq).resolve_right
      (fun n => n ⟨z,hz,o.2 z r q hz (g.1.1 r rg) (g.1.1 q qg) zr rq,w⟩)
    exact ⟨t,s,k,g.1.2.2.1 q qg s (valid t s k) qs,q,qg,e⟩
  · rintro ⟨t,s,k,sg,p,pg,h⟩
    obtain ⟨r,rg,rp,rs⟩ := g.1.2.2.2 p pg s sg
    refine ⟨r,rg,(f.1.1 _ _ _).mpr ?_⟩
    intro q hq qr
    have qp := o.2 q r p hq (g.1.1 r rg) (g.1.1 p pg) qr rp
    have e := (f.1.2.2 _ _ _ (g.1.1 p pg)).mp h
    refine ⟨q,hq,o.1 q hq,t,s,k,o.2 q r s hq (g.1.1 r rg) (g.1.1 s sg) qr rs,
      (f.1.2.2 _ _ _ hq).mpr ⟨monoS f.1 o (g.1.1 p pg) hq qp e.1,
        monoS f.1 o (g.1.1 p pg) hq qp e.2⟩⟩

private theorem hitS (f : facts E C P R) (o : orderLaws E P R) (g : genericOver E P R G)
    (x y : A) (valid : ∀ t s, graphValue E x t s → E s P) :
    hit E P R G C.inclusion x y ↔
    ∀ t s, graphValue E x t s → s ∈ G → hit E P R G C.member t y := by
  constructor
  · rintro ⟨p,pg,h⟩ t s k sg
    obtain ⟨r,rg,rp,rs⟩ := g.1.2.2.2 p pg s sg
    exact ⟨r,rg,(f.1.2.1 _ _ _).mp h t s k r (g.1.1 r rg) rp rs⟩
  intro h
  -- If the alternative has no extension below p, membership-forcing
  -- conditions are dense below every common extension of p and s.
  obtain ⟨p,pg,d⟩ := meetTest (x := x) (y := y) g f.2.2 (by
    intro p hp
    by_contra no
    apply no
    refine ⟨p,hp,o.1 p hp,(decS _ _ _ _ _ _).mpr (.inl ((f.1.2.1 _ _ _).mpr ?_))⟩
    intro t s k q hq qp qs
    apply (f.1.1 _ _ _).mpr
    intro r hr rq
    have ex : ∃ z, E z P ∧ stronger E R z r ∧ test E C.member P R t y z := by
      by_contra bad
      exact no ⟨r,hr,o.2 r q p hr hq hp rq qp,(decS _ _ _ _ _ _).mpr
        (.inr ⟨t,s,k,o.2 r q s hr hq (valid t s k) rq qs,bad⟩)⟩
    obtain ⟨z,hz,zr,m⟩ := ex
    obtain ⟨u,hu,uz,w⟩ := (f.1.1 _ _ _).mp m z hz (o.1 z hz)
    exact ⟨u,hu,o.2 u z r hu hz hr uz zr,w⟩)
  refine ⟨p,pg,((decS _ _ _ _ _ _).mp d).resolve_right ?_⟩
  rintro ⟨t,s,k,ps,bad⟩
  obtain ⟨q,qg,m⟩ := h t s k (g.1.2.2.1 p pg s (valid t s k) ps)
  obtain ⟨r,rg,rp,rq⟩ := g.1.2.2.2 p pg q qg
  exact bad ⟨r,g.1.1 r rg,rp,monoM f.1 o (g.1.1 q qg) (g.1.1 r rg) rq m⟩

private theorem hitE (c : clauses E C P R) (o : orderLaws E P R) (g : genericOver E P R G)
    (x y : A) : hit E P R G C.equal x y ↔
    hit E P R G C.inclusion x y ∧ hit E P R G C.inclusion y x := by
  constructor
  · rintro ⟨p,pg,h⟩
    have e := (c.2.2 _ _ _ (g.1.1 p pg)).mp h
    exact ⟨⟨p,pg,e.1⟩,p,pg,e.2⟩
  rintro ⟨⟨p,pg,h⟩,q,qg,k⟩
  obtain ⟨r,rg,rp,rq⟩ := g.1.2.2.2 p pg q qg
  exact ⟨r,rg,(c.2.2 _ _ _ (g.1.1 r rg)).mpr
    ⟨monoS c o (g.1.1 p pg) (g.1.1 r rg) rp h,monoS c o (g.1.1 q qg) (g.1.1 r rg) rq k⟩⟩

section Ground
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
variable {M : ZFSet.{u}} [Nonempty ↥M] {a b : ↥M}
local notation "B" => inner Vmem M

omit [Nonempty ↥M] in
private theorem graphIff (tr : transSet Vmem M) (x y z : ↥M) :
    graphValue B x y z ↔ graphValue Vmem x.val y.val z.val := by
  refine ⟨graphUp tr,fun h => ?_⟩
  obtain ⟨_,_,k⟩ := graphDown tr (x := x) h
  exact k

omit [Nonempty ↥M] in
private theorem transfer (tr : transSet Vmem M) (P R : ↥M) (o G : ZFSet.{u})
    (pos : isForcing Vmem P.val R.val o) (g : isGeneric Vmem M P.val R.val G) :
    orderLaws B P R ∧ genericOver B P R {p | p.val ∈ G} := by
  have down (p q : ↥M) := (graphIff tr R p q).mpr
  have up (p q : ↥M) := (graphIff tr R p q).mp
  have inside (p : ZFSet.{u}) (h : p ∈ G) := tr _ P.property p (g.1.1 p h)
  refine ⟨⟨fun p hp => down p p (pos.1.1.2.2.1 p.val hp),?_⟩,
    ⟨fun p hp => g.1.1 p.val hp,?_,?_,?_⟩,?_⟩
  · intro r q p hr hq hp rq qp
    exact down r p (pos.1.1.2.2.2 _ _ _ hr hq hp (up _ _ rq) (up _ _ qp))
  · obtain ⟨p,hp⟩ := g.1.2.1
    exact ⟨⟨p,inside p hp⟩,hp⟩
  · intro p pg q hq pq
    exact g.1.2.2.1 _ pg _ hq (up p q pq)
  · intro p pg q qg
    obtain ⟨r,rg,rp,rq⟩ := g.1.2.2.2 p.val pg q.val qg
    let z : ↥M := ⟨r,inside r rg⟩
    exact ⟨z,rg,down z p rp,down z q rq⟩
  · intro D d
    have hd : dense Vmem P.val R.val D.val := by
      refine ⟨fun p hp => d.1 ⟨p,tr _ D.property _ hp⟩ hp,?_⟩
      intro p hp
      let z : ↥M := ⟨p,tr _ P.property _ hp⟩
      obtain ⟨q,hq,k⟩ := d.2 z hp
      exact ⟨q.val,hq,up q z k⟩
    obtain ⟨p,pg,pd⟩ := g.2 _ D.property hd
    exact ⟨⟨p,inside p pg⟩,pg,pd⟩

omit [Nonempty ↥M] in
private theorem smaller (tr : transSet Vmem M) {x y s : ↥M}
    (k : graphValue B x y s) : y.val.rank < x.val.rank := by
  obtain ⟨z,hz,i,hi,j,_,h⟩ := (graphIff tr x y s).mp k
  exact (ZFSet.rank_lt_of_mem ((hi y.val).mpr (.inl rfl))).trans
    ((ZFSet.rank_lt_of_mem ((h i).mpr (.inl rfl))).trans (ZFSet.rank_lt_of_mem hz))

private theorem proveGround (tr : transSet Vmem M) (F : ∀ P R, facts B C P R) :
    Specs.JointFoundations.FND02.atomicEquivalence C M := by
  intro N l P R o G pos gen
  obtain ⟨ord,g⟩ := transfer tr P R o G pos gen
  let H : Set ↥M := {p | p.val ∈ G}
  let n := fun x : ↥M => name Vmem N P.val x.val
  have child (x : ↥M) (nx : n x) (t s : ↥M) (k : graphValue B x t s) :
      n t ∧ B s P := by
    obtain ⟨z,hz,h⟩ := (graphIff tr x t s).mp k
    obtain ⟨u,nu,p,hp,kp⟩ := (l.2.1 _ _).mp nx z hz
    obtain ⟨e,d⟩ := (pairEquality Vmem ambient t.val s.val u p z z h kp).mp rfl
    subst u p
    exact ⟨nu,hp⟩
  have vt := l.2.2.2.2.1 G
  let V := fun x : ↥M => (vt.1 x.val).exists.choose
  have hv (x : ↥M) : val Vmem N G x.val (V x) := (vt.1 x.val).exists.choose_spec
  have vm (x : ↥M) (a : ZFSet.{u}) : a ∈ V x ↔
      ∃ t s : ↥M, graphValue B x t s ∧ s ∈ H ∧ a = V t := by
    refine (vt.2 _ _ (hv x) a).trans ?_
    constructor
    · rintro ⟨t,⟨s,sg,k⟩,v⟩
      obtain ⟨tm,sm,h⟩ := graphDown tr (x := x) k
      exact ⟨⟨t,tm⟩,⟨s,sm⟩,h,sg,(vt.1 t).unique v (hv ⟨t,tm⟩)⟩
    · rintro ⟨t,s,k,sg,rfl⟩
      exact ⟨t.val,⟨s.val,sg,(graphIff tr x t s).mp k⟩,hv t⟩
  let eqv := fun x y => V x = V y ↔ hit B P R H C.equal x y
  have memStep (x y : ↥M) (ny : n y)
      (ih : ∀ t s, graphValue B y t s → eqv x t) :
      V x ∈ V y ↔ hit B P R H C.member x y := by
    rw [vm,hitM (F P R) ord g x y (fun t s k => (child y ny t s k).2)]
    exact exists_congr fun t => exists_congr fun s => and_congr_right fun k =>
      and_congr_right' (ih t s k)
  have incStep (x y : ↥M) (nx : n x) (ny : n y)
      (ih : ∀ t s, graphValue B x t s → ∀ u r, graphValue B y u r → eqv t u) :
      V x ⊆ V y ↔ hit B P R H C.inclusion x y := by
    rw [hitS (F P R) ord g x y (fun t s k => (child x nx t s k).2)]
    constructor
    · intro h t s k sg
      exact (memStep t y ny (ih t s k)).mp (h ((vm x _).mpr ⟨t,s,k,sg,rfl⟩))
    · intro h a ha
      obtain ⟨t,s,k,sg,rfl⟩ := (vm x a).mp ha
      exact (memStep t y ny (ih t s k)).mpr (h t s k sg)
  have he := hitE (F P R).1 ord g
  have symm (x y : ↥M) (h : eqv x y) : eqv y x := by
    unfold eqv at *
    rw [eq_comm, h, he, he y x, and_comm]
  -- One inclusion step followed by one membership step descends in both
  -- coordinates. Symmetry puts the first subname back on the left.
  have allEq : ∀ x : ↥M, n x → ∀ y, n y → eqv x y := by
    intro z
    refine (InvImage.wf (fun x : ↥M => x.val.rank) wellFounded_lt).induction (C := fun x => n x → ∀ y, n y → eqv x y) z ?_
    intro x ih nx y ny
    have step (t s : ↥M) (k : graphValue B x t s) (u r : ↥M) (j : graphValue B y u r) :=
      ih t (smaller tr k) (child x nx t s k).1 u (child y ny u r j).1
    unfold eqv
    rw [he, ← incStep x y nx ny step, ← incStep y x ny nx
      (fun u r j t s k => symm t u (step t s k u r j))]
    exact le_antisymm_iff
  intro x y a b nx ny vx vy
  rw [(vt.1 _).unique vx (hv x),(vt.1 _).unique vy (hv y)]
  exact ⟨memStep x y ny (fun t s k => allEq x nx t (child y ny t s k).1),
    incStep x y nx ny (fun t s k u r j =>
      allEq t (child x nx t s k).1 u (child y ny u r j).1),allEq x nx y ny⟩
end Ground
end TruthProof
open TruthProof

theorem atomicTruth : Specs.JointFoundations.FND02.atomicTruth_type.{u} := by
  intro C h
  have hs : Core.entails Core.ZF (supp C) := by
    apply consequence.{u}
    intro A _ E H
    exact (suppReal C).mpr fun P R =>
      ⟨h E H P R,conditionSet H _ P R,conditionSet H _ P R⟩
  obtain ⟨S,sz,ss⟩ := finite_consequence Core.ZF (supp C) hs
  refine ⟨S,sz,?_⟩
  intro M _ tr
  let E := inner (fun x y : ZFSet.{u} => x ∈ y) M
  refine ⟨fun H => proveGround tr fun P R =>
    ⟨h E H P R,conditionSet H _ P R,conditionSet H _ P R⟩,?_⟩
  intro H
  let _ := Core.interpret E
  let _ : ↥M ⊨ (S : L.Theory) := Theory.Model.mk fun σ hσ => H σ hσ
  have sm : Core.satisfies E (supp C) default :=
    entailsAt (S : L.Theory) (supp C) (default : Empty → ↥M) ss
  exact proveGround tr ((suppReal C).mp sm)

-- Specialization to the codes constructed by the atomic recursion.
example : ∃ C : Atomic.Codes, ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ Core.ZF ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet (fun x y => x ∈ y) M →
      (∀ σ ∈ S, Core.satisfies (inner (fun x y => x ∈ y) M) σ default) →
        Specs.JointFoundations.FND02.atomicEquivalence C M := by
  obtain ⟨C,_,_,h⟩ := atomicForcing.{u+1}
  obtain ⟨S,hs,k⟩ := atomicTruth.{u} C (fun E H P R => (h E H P R).2.1)
  exact ⟨C,S,hs,fun M _ tr => (k M tr).2⟩

end JointFoundations.FND02
