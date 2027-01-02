import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ForceAtomic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceData
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Relativize
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Atomic PC2D1.FND06.ForceData
open JointFoundations.FND02.NameProof JointFoundations.FND02.ExtensionProof
open JointFoundations.FND02.AtomicProof JointFoundations.FND02.TruthProof
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private evaluate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private hit hitM hitS hitE facts orderLaws from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth

universe u
namespace PC2D1.FND06.ForceAtomic

theorem programs : Expected.programs.{u} := atomicForcing.{u+1}
theorem evaluations : Expected.evaluations.{u} := evaluate ambient API.nameLaws

theorem recognition : Expected.recognition.{u} := by
  obtain ⟨N,_,h⟩ := JointFoundations.FND02.names.{u+1}
  exact ⟨N, fun E H => ⟨((h E).2 H).1, ((h E).2 H).2.1⟩⟩

theorem groundZF : Expected.groundZF.{u} := by
  intro W _ h
  rcases h with ⟨M,rfl,h⟩ | ⟨c,rfl,h⟩
  · exact ⟨h.2.1,fun σ hs => h.2.2 σ (Set.mem_insert_of_mem _ hs)⟩
  · refine ⟨h.1,?_⟩
    intro σ hs
    apply (Relativize.parameters Vmem c σ default).mp
    have e : Subtype.val ∘ (default : Empty → Core.classSet Vmem c) =
        (Empty.elim : Empty → ZFSet.{u}) := by funext i; cases i
    rw [e]
    exact h.2.2 σ (Set.mem_insert_of_mem _ hs)

private structure Lift {A : Type (u+1)} (E : A → A → Prop) (j : A → ZFSet.{u}) : Prop where
  inj : Function.Injective j
  mem : ∀ x y, E x y ↔ j x ∈ j y
  down : ∀ y z, z ∈ j y → ∃ x, j x = z

variable {A : Type (u+1)} {E : A → A → Prop} {j : A → ZFSet.{u}}
namespace Lift
variable (l : Lift E j)
include l

theorem two (a b z : A) : twoSet E a b z ↔ twoSet Vmem (j a) (j b) (j z) := by
  constructor
  · intro h x
    constructor
    · intro hx
      obtain ⟨t,rfl⟩ := l.down z x hx
      exact ((h t).mp ((l.mem _ _).mpr hx)).imp (congrArg j) (congrArg j)
    · rintro (rfl|rfl)
      · exact (l.mem _ _).mp ((h a).mpr (.inl rfl))
      · exact (l.mem _ _).mp ((h b).mpr (.inr rfl))
  · intro h x
    exact (l.mem _ _).trans ((h (j x)).trans (or_congr l.inj.eq_iff l.inj.eq_iff))

theorem pairDown {a b : ZFSet.{u}} {z : A} (h : kuratowski Vmem a b (j z)) :
    ∃ x y, j x = a ∧ j y = b ∧ kuratowski E x y z := by
  obtain ⟨i,hi,k,hk,hz⟩ := h
  obtain ⟨s,rfl⟩ := l.down z i ((hz i).mpr (.inl rfl))
  obtain ⟨t,rfl⟩ := l.down z k ((hz k).mpr (.inr rfl))
  obtain ⟨x,rfl⟩ := l.down t a ((hk a).mpr (.inl rfl))
  obtain ⟨y,rfl⟩ := l.down t b ((hk b).mpr (.inr rfl))
  exact ⟨x,y,rfl,rfl,s,(l.two ..).mpr hi,t,(l.two ..).mpr hk,(l.two ..).mpr hz⟩

theorem pair (a b z : A) : kuratowski E a b z ↔ kuratowski Vmem (j a) (j b) (j z) := by
  constructor
  · rintro ⟨i,hi,k,hk,hz⟩
    exact ⟨j i,(l.two ..).mp hi,j k,(l.two ..).mp hk,(l.two ..).mp hz⟩
  · intro h
    obtain ⟨x,y,hx,hy,k⟩ := l.pairDown h
    obtain rfl := l.inj hx
    obtain rfl := l.inj hy
    exact k

theorem graphDown {a b : ZFSet.{u}} {z : A} (h : Core.graphValue Vmem (j z) a b) :
    ∃ x y, j x = a ∧ j y = b ∧ Core.graphValue E z x y := by
  obtain ⟨i,hi,k⟩ := h
  obtain ⟨t,rfl⟩ := l.down z i hi
  obtain ⟨x,y,rfl,rfl,h⟩ := l.pairDown k
  exact ⟨x,y,rfl,rfl,t,(l.mem ..).mpr hi,h⟩

theorem graph (z a b : A) : Core.graphValue E z a b ↔ Core.graphValue Vmem (j z) (j a) (j b) := by
  constructor
  · rintro ⟨i,hi,k⟩
    exact ⟨j i,(l.mem ..).mp hi,(l.pair ..).mp k⟩
  · rintro ⟨i,hi,k⟩
    obtain ⟨t,rfl⟩ := l.down z i hi
    exact ⟨t,(l.mem ..).mpr hi,(l.pair ..).mpr k⟩

theorem smaller {x y s : A} (k : Core.graphValue E x y s) : (j y).rank < (j x).rank := by
  obtain ⟨z,hz,i,hi,_,_,h⟩ := (l.graph ..).mp k
  exact (ZFSet.rank_lt_of_mem ((hi (j y)).mpr (.inl rfl))).trans
    ((ZFSet.rank_lt_of_mem ((h i).mpr (.inl rfl))).trans (ZFSet.rank_lt_of_mem hz))
end Lift

private theorem inclLift {W : Set ZFSet.{u}} (tr : Core.transitiveClass Vmem W) :
    Lift (rel W) Subtype.val :=
  ⟨Subtype.val_injective,fun _ _ => Iff.rfl,fun y z h => ⟨⟨z,tr _ _ h y.property⟩,rfl⟩⟩

theorem preorder : Expected.preorder.{u} := by
  intro W P R o h
  let _ : Nonempty W := ⟨P⟩
  have tr := (groundZF W h.1).1
  have L := inclLift tr
  have pos := h.2.2.2.1.1
  obtain ⟨p,hp⟩ := pos.1
  refine ⟨⟨⟨p,tr _ _ hp P.property⟩,hp⟩,?_,fun p hp => (L.graph ..).mpr (pos.2.2.1 _ hp),?_⟩
  · intro z hz
    obtain ⟨q,hq,p,hp,k⟩ := pos.2.1 z.val hz
    exact ⟨⟨q,tr _ _ hq P.property⟩,hq,⟨p,tr _ _ hp P.property⟩,hp,(L.pair ..).mpr k⟩
  · intro r q p hr hq hp rq qp
    exact (L.graph ..).mpr (pos.2.2.2 _ _ _ hr hq hp ((L.graph ..).mp rq) ((L.graph ..).mp qp))

-- Adapt the FND02 AtomicTruth induction to an arbitrary transitive class.
theorem truth : Expected.truth.{u} := by
  intro W _ P R o G h gen C c
  obtain ⟨tr,zf⟩ := groundZF W h.1
  have L := inclLift tr
  have F : facts (rel W) C P R := ⟨c,conditionSet zf _ P R,conditionSet zf _ P R⟩
  have ord : orderLaws (rel W) P R := (preorder W P R o h).2.2
  let H : Set W := {p | p.val ∈ G}
  have inside (p : ZFSet.{u}) (hp : p ∈ G) := tr _ _ (gen.1.1 p hp) P.property
  have g : Core.Forcing.genericOver (rel W) P R H := by
    refine ⟨⟨fun p hp => gen.1.1 p.val hp,?_,?_,?_⟩,?_⟩
    · obtain ⟨p,hp⟩ := gen.1.2.1
      exact ⟨⟨p,inside p hp⟩,hp⟩
    · intro p pg q hq pq
      exact gen.1.2.2.1 _ pg _ hq ((L.graph ..).mp pq)
    · intro p pg q qg
      obtain ⟨r,rg,rp,rq⟩ := gen.1.2.2.2 p.val pg q.val qg
      exact ⟨⟨r,inside r rg⟩,rg,(L.graph ..).mpr rp,(L.graph ..).mpr rq⟩
    · intro D d
      have hd : dense P.val R.val D.val := by
        refine ⟨fun p hp => d.1 ⟨p,tr _ _ hp D.property⟩ hp,?_⟩
        intro p hp
        let z : W := ⟨p,tr _ _ hp P.property⟩
        obtain ⟨q,hq,k⟩ := d.2 z hp
        exact ⟨q.val,hq,(L.graph ..).mp k⟩
      obtain ⟨p,pg,pd⟩ := gen.2 _ D.property hd
      exact ⟨⟨p,inside p pg⟩,pg,pd⟩
  have l : Names.laws Vmem.{u} codes.{u} := API.nameLaws
  let n := fun x : W => Names.name Vmem codes.{u} P.val x.val
  have child (x : W) (nx : n x) (t s : W) (k : Core.graphValue (rel W) x t s) :
      n t ∧ (rel W) s P := by
    obtain ⟨z,hz,h⟩ := (L.graph x t s).mp k
    obtain ⟨u,nu,p,hp,kp⟩ := (l.2.1 _ _).mp nx z hz
    obtain ⟨e,d⟩ := (pairEquality Vmem ambient t.val s.val u p z z h kp).mp rfl
    subst u p
    exact ⟨nu,hp⟩
  have vt := l.2.2.2.2.1 G
  let V := fun x : W => (vt.1 x.val).exists.choose
  have hv (x : W) : Names.val Vmem codes.{u} G x.val (V x) := (vt.1 x.val).exists.choose_spec
  have vm (x : W) (a : ZFSet.{u}) : a ∈ V x ↔
      ∃ t s : W, Core.graphValue (rel W) x t s ∧ s ∈ H ∧ a = V t := by
    refine (vt.2 _ _ (hv x) a).trans ?_
    constructor
    · rintro ⟨t,⟨s,sg,k⟩,v⟩
      obtain ⟨t,s,rfl,rfl,h⟩ := L.graphDown (z := x) k
      exact ⟨t,s,h,sg,(vt.1 t.val).unique v (hv t)⟩
    · rintro ⟨t,s,k,sg,rfl⟩
      exact ⟨t.val,⟨s.val,sg,(L.graph x t s).mp k⟩,hv t⟩
  let eqv := fun x y => V x = V y ↔ hit (rel W) P R H C.equal x y
  have memStep (x y : W) (ny : n y)
      (ih : ∀ t s, Core.graphValue (rel W) y t s → eqv x t) :
      V x ∈ V y ↔ hit (rel W) P R H C.member x y := by
    rw [vm,hitM F ord g x y (fun t s k => (child y ny t s k).2)]
    exact exists_congr fun t => exists_congr fun s => and_congr_right fun k =>
      and_congr_right' (ih t s k)
  have incStep (x y : W) (nx : n x) (ny : n y)
      (ih : ∀ t s, Core.graphValue (rel W) x t s → ∀ u r, Core.graphValue (rel W) y u r → eqv t u) :
      V x ⊆ V y ↔ hit (rel W) P R H C.inclusion x y := by
    rw [hitS F ord g x y (fun t s k => (child x nx t s k).2)]
    constructor
    · intro h t s k sg
      exact (memStep t y ny (ih t s k)).mp (h ((vm x _).mpr ⟨t,s,k,sg,rfl⟩))
    · intro h a ha
      obtain ⟨t,s,k,sg,rfl⟩ := (vm x a).mp ha
      exact (memStep t y ny (ih t s k)).mpr (h t s k sg)
  have he := hitE F.1 ord g
  have symm (x y : W) (h : eqv x y) : eqv y x := by
    unfold eqv at *
    rw [eq_comm, h, he, he y x, and_comm]
  -- One inclusion step followed by one membership step descends in both
  -- coordinates. Symmetry puts the first subname back on the left.
  have allEq : ∀ x : W, n x → ∀ y, n y → eqv x y := by
    intro z
    refine (InvImage.wf (fun x : W => x.val.rank) wellFounded_lt).induction (C := fun x => n x → ∀ y, n y → eqv x y) z ?_
    intro x ih nx y ny
    have step (t s : W) (k : Core.graphValue (rel W) x t s) (u r : W) (j : Core.graphValue (rel W) y u r) :=
      ih t (L.smaller k) (child x nx t s k).1 u (child y ny u r j).1
    unfold eqv
    rw [he, ← incStep x y nx ny step, ← incStep y x ny nx
      (fun u r j t s k => symm t u (step t s k u r j))]
    exact le_antisymm_iff
  intro x y a b nx0 ny0 vx vy
  have nx : n x := (l.1 ..).mpr nx0
  have ny : n y := (l.1 ..).mpr ny0
  rw [(vt.1 _).unique vx (hv x),(vt.1 _).unique vy (hv y)]
  exact ⟨memStep x y ny (fun t s k => allEq x nx t (child y ny t s k).1),
    allEq x nx y ny⟩

theorem atomsAgree : Expected.atomsAgree.{u} := by
  intro A _ E j inj m d C D P R c b
  have l : Lift E j := ⟨inj,m,d⟩
  let agree := fun (T U : Test) (x y : A) => ∀ p, E p P →
    (test E T P R x y p ↔ test Vmem U (j P) (j R) (j x) (j y) (j p))
  let eqv := agree C.equal D.equal
  have memStep (x y : A)
      (ih : ∀ t s, Core.graphValue E y t s → eqv x t) :
      agree C.member D.member x y := by
    intro p _
    rw [c.1,b.1]
    constructor
    · intro h q hq qp
      obtain ⟨q,rfl⟩ := d P q hq
      obtain ⟨r,hr,rq,t,s,k,rs,e⟩ := h q ((m ..).mpr hq) ((l.graph ..).mpr qp)
      exact ⟨j r,(m ..).mp hr,(l.graph ..).mp rq,j t,j s,(l.graph ..).mp k,
        (l.graph ..).mp rs,(ih t s k r hr).mp e⟩
    · intro h q hq qp
      obtain ⟨r,hr,rq,t,s,k,rs,e⟩ := h (j q) ((m ..).mp hq) ((l.graph ..).mp qp)
      obtain ⟨r,rfl⟩ := d P r hr
      obtain ⟨t,s,rfl,rfl,k0⟩ := l.graphDown k
      exact ⟨r,(m ..).mpr hr,(l.graph ..).mpr rq,t,s,k0,(l.graph ..).mpr rs,
        (ih t s k0 r ((m ..).mpr hr)).mpr e⟩
  have incStep (x y : A)
      (ih : ∀ t s, Core.graphValue E x t s → ∀ a r, Core.graphValue E y a r → eqv t a) :
      agree C.inclusion D.inclusion x y := by
    intro p _
    rw [c.2.1,b.2.1]
    constructor
    · intro h t s k q hq qp qs
      obtain ⟨t,s,rfl,rfl,k0⟩ := l.graphDown k
      obtain ⟨q,rfl⟩ := d P q hq
      have hq' := (m ..).mpr hq
      exact (memStep t y (ih t s k0) q hq').mp
        (h t s k0 q hq' ((l.graph ..).mpr qp) ((l.graph ..).mpr qs))
    · intro h t s k q hq qp qs
      exact (memStep t y (ih t s k) q hq).mpr
        (h (j t) (j s) ((l.graph ..).mp k) (j q) ((m ..).mp hq)
          ((l.graph ..).mp qp) ((l.graph ..).mp qs))
  have symm (x y : A) (h : eqv x y) : eqv y x := by
    intro p hp
    have k := h p hp
    rw [c.2.2 _ _ _ hp,b.2.2 _ _ _ ((m ..).mp hp),both,both] at k ⊢
    exact and_comm.trans (k.trans and_comm)
  have allEq : ∀ x y, eqv x y := by
    intro z
    refine (InvImage.wf (fun x => (j x).rank) wellFounded_lt).induction
      (C := fun x => ∀ y, eqv x y) z ?_
    intro x ih y p hp
    rw [c.2.2 _ _ _ hp,b.2.2 _ _ _ ((m ..).mp hp)]
    exact and_congr (incStep x y (fun t _ k a _ _ => ih t (l.smaller k) a) p hp)
      (incStep y x (fun a _ _ t _ k => symm t a (ih t (l.smaller k) a)) p hp)
  intro x y p hp
  exact ⟨memStep x y (fun t _ _ => allEq x t) p hp,
    incStep x y (fun t _ _ a _ _ => allEq t a) p hp,allEq x y p hp⟩

private theorem compareOutputs {F : A → Prop} {G : ZFSet.{u} → Prop}
    (inj : Function.Injective j) (a : ∃! x, F x) (b : ∃! y, G y)
    (h : ∀ x, F x → ∀ y, G y → j x = y) (x : A) : F x ↔ G (j x) := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := b.exists
    rwa [h x hx y hy]
  · intro hx
    obtain ⟨z,hz⟩ := a.exists
    rwa [← inj (h z hz _ hx)]

theorem namesAgree : Expected.namesAgree.{u} := by
  intro A _ E j inj m d H N a
  have l : Lift E j := ⟨inj,m,d⟩
  have b : Names.laws Vmem.{u} codes.{u} := API.nameLaws
  have wf := InvImage.wf (fun x => (j x).rank) wellFounded_lt
  have recog (P x : A) : Names.name E N P x ↔ Names.name Vmem codes.{u} (j P) (j x) := by
    refine wf.induction (C := fun x => Names.name E N P x ↔
      Names.name Vmem codes.{u} (j P) (j x)) x ?_
    intro y ih
    rw [a.2.1,b.2.1]
    constructor
    · intro h z hz
      obtain ⟨z,rfl⟩ := d y z hz
      have k := (m ..).mpr hz
      obtain ⟨s,hs,p,hp,v⟩ := h z k
      exact ⟨j s,(ih s (l.smaller ⟨z,k,v⟩)).mp hs,j p,(m ..).mp hp,(l.pair ..).mp v⟩
    · intro h z hz
      obtain ⟨s,hs,p,hp,v⟩ := h (j z) ((m ..).mp hz)
      obtain ⟨t,q,rfl,rfl,k⟩ := l.pairDown v
      exact ⟨t,(ih t (l.smaller ⟨z,hz,k⟩)).mpr hs,q,(m ..).mpr hp,k⟩
  have imageEq (o x y : A) (z : ZFSet.{u}) (f : A → A) (g : ZFSet.{u} → ZFSet.{u})
      (fg : ∀ i, j (f i) = g (j i))
      (ih : ∀ i, E i x → ∀ s, Names.check E N o i s ↔ checkName (j o) (j i) (j s))
      (hy : ∀ t, E t y ↔ ∃ i, E i x ∧ ∃ s, Names.check E N o i s ∧ kuratowski E s (f i) t)
      (hz : ∀ t, Vmem t z ↔ ∃ i, Vmem i (j x) ∧ ∃ s, checkName (j o) i s ∧
        kuratowski Vmem s (g i) t) : j y = z := by
    apply ZFSet.ext
    intro t
    constructor
    · intro ht
      obtain ⟨t,rfl⟩ := d y t ht
      obtain ⟨i,hi,s,hs,k⟩ := (hy t).mp ((m ..).mpr ht)
      exact (hz _).mpr ⟨j i,(m ..).mp hi,j s,(ih i hi s).mp hs,
        by rw [← fg]; exact (l.pair ..).mp k⟩
    · intro ht
      obtain ⟨i,hi,s,hs,k⟩ := (hz t).mp ht
      obtain ⟨i,rfl⟩ := d x i hi
      have hi' := (m ..).mpr hi
      obtain ⟨v,hv⟩ := ((a.2.2.1 o).1 i).exists
      have e := ((b.2.2.1 (j o)).1 (j i)).unique hs ((ih i hi' v).mp hv)
      subst s
      rw [← fg] at k
      obtain ⟨w,hw⟩ := (pairExists E H v (f i)).exists
      rw [(pairExists Vmem ambient _ _).unique k ((l.pair ..).mp hw)]
      exact (m ..).mp ((hy w).mpr ⟨i,hi',v,hv,hw⟩)
  have chk (o x : A) : ∀ y, Names.check E N o x y ↔ checkName (j o) (j x) (j y) := by
    refine wf.induction (C := fun x => ∀ y, Names.check E N o x y ↔
      checkName (j o) (j x) (j y)) x ?_
    intro t ih
    apply compareOutputs inj ((a.2.2.1 o).1 t) ((b.2.2.1 (j o)).1 (j t))
    intro y hy z hz
    exact imageEq o t y z (fun _ => o) (fun _ => j o) (fun _ => rfl)
      (fun i hi => ih i (ZFSet.rank_lt_of_mem ((m ..).mp hi)))
      ((a.2.2.1 o).2 _ _ hy) ((b.2.2.1 (j o)).2 _ _ hz)
  refine ⟨fun P x => (recog P x).trans (b.1 ..),chk,?_,?_,?_⟩
  · intro o P
    apply compareOutputs inj ((a.2.2.2.1 o).1 P) ((b.2.2.2.1 (j o)).1 (j P))
    intro y hy z hz
    exact imageEq o P y z id id (fun _ => rfl) (fun i _ => chk o i)
      ((a.2.2.2.1 o).2 _ _ hy) ((b.2.2.2.1 (j o)).2 _ _ hz)
  · intro G x
    have av := a.2.2.2.2.1 G
    have bv := b.2.2.2.2.1 (j G)
    refine wf.induction (C := fun x => ∀ y, Names.val E N G x y ↔
      valuation (j G) (j x) (j y)) x ?_
    intro t ih
    apply compareOutputs inj (av.1 t) (bv.1 (j t))
    intro y hy z hz
    apply ZFSet.ext
    intro w
    constructor
    · intro hw
      obtain ⟨w,rfl⟩ := d y w hw
      obtain ⟨s,⟨p,hp,k⟩,v⟩ := (av.2 _ _ hy w).mp ((m ..).mpr hw)
      exact (bv.2 _ _ hz _).mpr ⟨j s,⟨j p,(m ..).mp hp,(l.graph ..).mp k⟩,
        (ih s (l.smaller k) w).mp v⟩
    · intro hw
      obtain ⟨s,⟨p,hp,k⟩,v⟩ := (bv.2 _ _ hz w).mp hw
      obtain ⟨i,q,rfl,rfl,k'⟩ := l.graphDown k
      obtain ⟨r,hr⟩ := (av.1 i).exists
      rw [(bv.1 (j i)).unique v ((ih i (l.smaller k') r).mp hr)]
      exact (m ..).mp ((av.2 _ _ hy r).mpr ⟨i,⟨q,(m ..).mpr hp,k'⟩,hr⟩)
  · intro x
    have ar := a.2.2.2.2.2
    have br := b.2.2.2.2.2
    refine wf.induction (C := fun x => ∀ y, Names.nameRank E N x y ↔
      Names.nameRank Vmem codes.{u} (j x) (j y)) x ?_
    intro t ih
    apply compareOutputs inj (ar.1 t) (br.1 (j t))
    intro y hy z hz
    have ay := (ar.2 _ _ hy).2
    have bz := (br.2 _ _ hz).2
    apply ZFSet.ext
    intro w
    constructor
    · intro hw
      obtain ⟨w,rfl⟩ := d y w hw
      obtain ⟨s,⟨p,k⟩,r,hr,v⟩ := (ay w).mp ((m ..).mpr hw)
      exact (bz _).mpr ⟨j s,⟨j p,(l.graph ..).mp k⟩,j r,(ih s (l.smaller k) r).mp hr,
        v.imp (m ..).mp (congrArg j)⟩
    · intro hw
      obtain ⟨s,⟨p,k⟩,r,hr,v⟩ := (bz w).mp hw
      obtain ⟨i,q,rfl,rfl,k'⟩ := l.graphDown k
      obtain ⟨u,hu⟩ := (ar.1 i).exists
      have e := (br.1 (j i)).unique hr ((ih i (l.smaller k') u).mp hu)
      subst r
      rcases v with v | rfl
      · obtain ⟨w,rfl⟩ := d u w v
        exact (m ..).mp ((ay w).mpr ⟨i,⟨q,k'⟩,u,hu,.inl ((m ..).mpr v)⟩)
      · exact (m ..).mp ((ay u).mpr ⟨i,⟨q,k'⟩,u,hu,.inr rfl⟩)

end PC2D1.FND06.ForceAtomic
