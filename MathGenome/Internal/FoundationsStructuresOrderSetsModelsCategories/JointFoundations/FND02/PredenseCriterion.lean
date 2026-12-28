import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.PredenseCriterion
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02
open Core Core.Names Core.Forcing Core.ForcingSyntax
open FormulaTruth ExtensionProof TruthProof SyntaxProof NameProof HierarchyProof
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private monoS from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private app appReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private topGuard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_02
namespace PredenseProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
variable {A : Type w} {E : A → A → Prop} {P R D q : A} {G : Set A}
def Down (E : A → A → Prop) (R D p : A) := ∃ d, E d D ∧ stronger E R p d

theorem hit (ord : isPreorder E P R) (gen : genericOver E P R G)
    (dec : Decided E P R (Down E R D)) (h : predenseBelow E P R D q) (qg : q ∈ G) :
    ∃ d ∈ G, E d D := by
  obtain ⟨p,pg,k⟩ := meet ord gen dec
  obtain ⟨d,hd,pd⟩ := k.resolve_right (by
    intro no
    obtain ⟨r,rg,rp,rq⟩ := gen.1.2.2.2 p pg q qg
    obtain ⟨d,hd,s,hs,sr,sd⟩ := h.2.2 r (gen.1.1 r rg) rq
    exact no s hs (ord.2.2.2 s r p hs (gen.1.1 r rg) (gen.1.1 p pg) sr rp) ⟨d,hd,sd⟩)
  exact ⟨d,gen.1.2.2.1 p pg d (h.1 d hd) pd,hd⟩

theorem downSupport : Supported.{u} fun M _ => ∀ P R D : ↥M,
    Decided (B M) P R (Down (B M) R D) := by
  let f : Form (Option (Fin 3)) := Core.bex (some 2)
    (Core.eval (some (some 1)) (some none) none)
  apply weaken (decisionSupport.{u} f 0 1)
  intro M _ _ h P R D
  apply h ![P,R,D]
  intro p
  let _ := interpret (B M)
  simp only [Core.satisfies,f,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
  rfl

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "s1" x:max => some x
local notation "s2" x:max => some (some x)
local notation "s3" x:max => some (some (some x))
abbrev I := Fin 7

def posF (P R o : I) : Form I :=
  (exist (Core.mem v0 (s1 P)) ⊓
    Core.ball R (Core.bex (s1 P) (Core.bex (s2 P) (Core.pair v1 v0 v2))) ⊓
    Core.ball P (Core.eval (s1 R) v0 v0) ⊓
    Core.ball P (Core.ball (s1 P) (Core.ball (s2 P)
      ((Core.eval (s3 R) v2 v1).imp ((Core.eval (s3 R) v1 v0).imp (Core.eval (s3 R) v2 v0)))))) ⊓
    (Core.mem o P ⊓ Core.ball P (Core.eval (s1 R) v0 (s1 o)))

variable [Nonempty A]
theorem posReal (P R o : I) (v : I → A) :
    @Formula.Realize L A (interpret E) I (posF P R o) v ↔ isPreorder E (v P) (v R) ∧ greatest E (v P) (v R) (v o) := by
  let _ := interpret E
  simp only [posF, Core.ball, Core.bex, univClause, existClause, Formula.realize_inf,
    Formula.realize_imp, memReal, realEval, pairReal, Option.elim,
    isPreorder,greatest,stronger,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,f,g⟩
    exact ⟨a,b,c,fun r q p hr hq hp => d r hr q hq p hp,f,g⟩
  · rintro ⟨a,b,c,d,f,g⟩
    exact ⟨a,b,c,fun r hr q hq p hp => d r q p hr hq hp,f,g⟩

def predF (P R D q : I) : Form I :=
  Core.ball P ((Core.eval (s1 R) v0 (s1 q)).imp
    (Core.bex (s1 D) (Core.bex (s2 P)
      (Core.eval (s3 R) v0 v2 ⊓ Core.eval (s3 R) v0 v1))))

def Claim (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes) (P R o D q d g : A) :=
  (isPreorder E P R ∧ greatest E P R o) → Omega.incl E D P → E q P →
    check E N o D d → generic E N o P g →
    (predenseBelow E P R D q ↔ meetForcing E C P R d g q)

theorem express (C : Atomic.Codes) (N : Names.Codes) :
    ∃ f : Form I, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) (v : I → A),
      Core.truth E f v ↔ Claim E C N (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  obtain ⟨t,ht⟩ := forcingFormula.{w} C meetTree (β := I) 0 1 4 ⊤
    (fun i => if i then 5 else 6) Fin.elim0
  refine ⟨(posF 0 1 2).imp ((Core.ball 3 (Core.mem v0 (s1 0))).imp
    ((Core.mem 4 0).imp ((app N.checkF (fun _ => 2) 3 5).imp
      ((app N.genericF (fun _ => 2) 0 6).imp ((predF 0 1 3 4).iff t))))),?_⟩
  intro A _ E v
  let _ := interpret E
  have h := ht E v
  rw [show {x | Core.satisfies E (⊤ : Form (Option I)) (fun i => i.elim x v)} =
    Set.univ from topGuard (E := E) v, Subsingleton.elim (v ∘ (Fin.elim0 : Fin 0 → I))
      (Fin.elim0 : Fin 0 → A), show v ∘ (fun i : Bool => if i then (5 : I) else 6) =
        (fun i => if i then v 5 else v 6) by funext i; cases i <;> rfl] at h
  unfold Core.satisfies at h
  simp only [Core.truth,Formula.realize_imp,posReal,Core.ball,univClause,memReal,
    Option.elim,appReal,Formula.realize_iff,h,Claim,check,generic,Omega.incl,meetForcing]
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro sub
  apply imp_congr_right
  intro hp
  simp only [predF,Core.ball,Core.bex,univClause,existClause,Formula.realize_inf,
    Formula.realize_imp,memReal,realEval,Option.elim,predenseBelow,compatible,stronger,
    Omega.incl,and_iff_right sub,hp,true_and,Function.comp_def]

variable {M : ZFSet.{u}} [Nonempty ↥M] {C : Atomic.Codes} {N : Names.Codes}

omit [Nonempty ↥M] in
theorem extHit (tr : transSet Vmem M) (P R o D : ↥M)
    (pos : isPreorder (B M) P R ∧ greatest (B M) P R o) (sub : Omega.incl (B M) D P)
    (dec : Decided (B M) P R (Down (B M) R D))
    (G : ZFSet.{u}) (gen : isGeneric Vmem M P.val R.val G) :
    (∃ x ∈ G, x ∈ D.val) ↔ ∃ q : ↥M, q.val ∈ G ∧ predenseBelow (B M) P R D q := by
  have g := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
  constructor
  · rintro ⟨x,xg,xd⟩
    let a : ↥M := ⟨x,tr _ D.property _ xd⟩
    exact ⟨a,xg,sub,sub a xd,fun r hr ra => ⟨a,xd,r,hr,pos.1.2.2.1 r hr,ra⟩⟩
  rintro ⟨q,qg,h⟩
  obtain ⟨d,dg,hd⟩ := hit pos.1 g dec h qg
  exact ⟨d.val,dg,hd⟩

open Core.Atomic
local notation "J" => inner Vmem M
theorem small (tr : transSet Vmem M) (cla : ∀ P R, clauses J C P R)
    (m : laws J N) (pairs : ∀ a b, ∃ z, kuratowski J a b z)
    (P R o D q d g : ↥M) : Claim J C N P R o D q d g := by
  rintro ⟨ord,top⟩ sub hq hd hg
  have c := cla P R
  have re := ord.2.2.1
  have trans := ord.2.2.2
  have ck := m.2.2.1 o
  have gn := m.2.2.2.1 o
  have inj {a b x y z : ↥M} (h : kuratowski J a b z) (k : kuratowski J x y z) :
      a = x ∧ b = y := by
    have e := ZFSet.pair_inj.mp (((ExternalGround.groundPair M tr a b z).mp h).symm.trans
      ((ExternalGround.groundPair M tr x y z).mp k))
    exact ⟨Subtype.ext e.1,Subtype.ext e.2⟩
  have entry {x X t s : ↥M} (h : check J N o x X) :
      graphValue J X t s ↔ s = o ∧ ∃ a, J a x ∧ check J N o a t := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨a,ha,u,hu,j⟩ := (ck.2 _ _ h z).mp hz
      obtain ⟨rfl,e⟩ := inj k j
      exact ⟨e,a,ha,hu⟩
    rintro ⟨rfl,a,ha,ht⟩
    obtain ⟨z,k⟩ := pairs t s
    exact ⟨z,(ck.2 _ _ h z).mpr ⟨a,ha,t,ht,k⟩,k⟩
  have genericEntry (t s : ↥M) :
      graphValue J g t s ↔ J s P ∧ check J N o s t := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨a,ha,u,hu,j⟩ := (gn.2 _ _ hg z).mp hz
      obtain ⟨rfl,rfl⟩ := inj k j
      exact ⟨ha,hu⟩
    rintro ⟨hs,ht⟩
    obtain ⟨z,k⟩ := pairs t s
    exact ⟨z,(gn.2 _ _ hg z).mpr ⟨s,hs,t,ht,k⟩,k⟩
  let EqF := test J C.equal P R
  have wf := InvImage.wf (fun x : ↥M => x.val.rank) wellFounded_lt
  have self (x : ↥M) : ∀ X, check J N o x X →
      isName J P X ∧ ∀ p, J p P → EqF X X p := by
    induction x using wf.induction with
    | h x ih =>
      intro X hx
      constructor
      · apply (m.1 P X).mp
        apply (m.2.1 P X).mpr
        intro z hz
        obtain ⟨a,ha,t,ht,k⟩ := (ck.2 _ _ hx z).mp hz
        exact ⟨t,(m.1 P t).mpr (ih a (ZFSet.rank_lt_of_mem ha) t ht).1,o,top.1,k⟩
      intro p hp
      apply (c.2.2 X X p hp).mpr
      suffices h : test J C.inclusion P R X X p from ⟨h,h⟩
      apply (c.2.1 X X p).mpr
      intro t s k r hr _ rs
      obtain ⟨_,a,ha,ht⟩ := (entry hx).mp k
      apply (c.1 t X r).mpr
      intro u hu ur
      have hs : J s P := ((entry hx).mp k).1.symm ▸ top.1
      exact ⟨u,hu,re u hu,t,s,k,trans u r s hu hr hs ur rs,
        (ih a (ZFSet.rank_lt_of_mem ha) t ht).2 u hu⟩
  have mono {p r X Y : ↥M} (hp : J p P) (hr : J r P) (rp : stronger J R r p)
      (e : EqF X Y p) : EqF X Y r := by
    have h := (c.2.2 _ _ _ hp).mp e
    exact (c.2.2 _ _ _ hr).mpr ⟨monoS c ord.2.2 hp hr rp h.1,monoS c ord.2.2 hp hr rp h.2⟩
  -- A single name is forced equal to both check names at the same condition.
  let Common := fun x y : ↥M => ∃ X Y Z p, check J N o x X ∧ check J N o y Y ∧
    J p P ∧ EqF Z X p ∧ EqF Z Y p
  -- Follow an element across the two inclusions, strengthening twice.
  have step {x y : ↥M} (h : Common x y) (a : ↥M) (ha : J a x) :
      ∃ b, J b y ∧ Common a b := by
    obtain ⟨X,Y,Z,p,hx,hy,hp,e,f⟩ := h
    obtain ⟨t,ht⟩ := (ck.1 a).exists
    have k := (entry (t := t) hx).mpr ⟨rfl,a,ha,ht⟩
    have i := ((c.2.1 X Z p).mp ((c.2.2 Z X p hp).mp e).2) t o k p hp (re _ hp) (top.2 _ hp)
    obtain ⟨r,hr,rp,u,s,j,rs,h1⟩ := (c.1 t Z p).mp i p hp (re _ hp)
    have l := ((c.2.1 Z Y p).mp ((c.2.2 Z Y p hp).mp f).1) u s j r hr rp rs
    obtain ⟨v,hv,vr,w,b',kw,_,h2⟩ := (c.1 u Y r).mp l r hr (re _ hr)
    obtain ⟨_,b,hb,hw⟩ := (entry hy).mp kw
    have h3 := (c.2.2 t u r hr).mp h1
    exact ⟨b,hb,t,w,u,v,ht,hw,hv,mono hr hv vr ((c.2.2 u t r hr).mpr ⟨h3.2,h3.1⟩),h2⟩
  -- Both coordinates descend, so induction on the first rank covers both directions.
  have same (x : ↥M) : ∀ y, Common x y → x = y := by
    induction x using wf.induction with
    | h x ih =>
      intro y h
      apply Subtype.ext
      apply ZFSet.ext
      intro z
      constructor
      · intro hz
        let a : ↥M := ⟨z,tr _ x.property _ hz⟩
        obtain ⟨b,hb,k⟩ := step h a hz
        change J a y
        exact (ih a (ZFSet.rank_lt_of_mem hz) b k).symm ▸ hb
      intro hz
      let b : ↥M := ⟨z,tr _ y.property _ hz⟩
      obtain ⟨X,Y,Z,p,hx,hy,hp,e,f⟩ := h
      obtain ⟨a,ha,U,T,W,r,hu,ht,hr,i,j⟩ := step (x := y) (y := x)
        ⟨Y,X,Z,p,hy,hx,hp,f,e⟩ b hz
      have eq := ih a (ZFSet.rank_lt_of_mem ha) b ⟨T,U,W,r,ht,hu,hr,j,i⟩
      change J b x
      exact eq ▸ ha
  simp only [meetForcing, meetTree, forces, Sum.elim_inr, Sum.elim_inl, Fin.snoc_zero]
  constructor
  · intro h r hr rq
    obtain ⟨a,ha,p,hp,pr,pa⟩ := h.2.2 r hr rq
    obtain ⟨t,ht⟩ := (ck.1 a).exists
    obtain ⟨nt,et⟩ := self a t ht
    refine ⟨p,hp,pr,t,nt,Set.mem_univ _,(c.1 t d p).mpr ?_,(c.1 t g p).mpr ?_⟩
    · intro v hv _
      exact ⟨v,hv,re _ hv,t,o,(entry hd).mpr ⟨rfl,a,ha,ht⟩,top.2 _ hv,et v hv⟩
    intro v hv vp
    exact ⟨v,hv,re _ hv,t,a,(genericEntry t a).mpr ⟨sub a ha,ht⟩,
      trans _ _ _ hv hp (sub a ha) vp pa,et v hv⟩
  intro h
  refine ⟨sub,hq,?_⟩
  intro r hr rq
  obtain ⟨p,hp,pr,t,_,_,i,j⟩ := h r hr rq
  obtain ⟨v,hv,vp,X,s,k,_,e⟩ := (c.1 t d p).mp i p hp (re _ hp)
  obtain ⟨_,a,ha,hx⟩ := (entry hd).mp k
  obtain ⟨w,hw,wv,Y,b,l,wb,f⟩ := (c.1 t g p).mp j v hv vp
  have eq := same a b ⟨X,Y,t,w,hx,((genericEntry Y b).mp l).2,hw,mono hv hw wv e,f⟩
  exact ⟨b,eq ▸ ha,w,hw,trans _ _ _ hw hp hr (trans _ _ _ hw hv hp wv vp) pr,wb⟩

end PredenseProof

open PredenseProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

theorem predensePreorderCriterion : Specs.JointFoundations.FND02.predensePreorderCriterion_type.{u} := by
  obtain ⟨C,_,_,hc⟩ := atomicForcing.{u+1}
  have cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, Atomic.clauses E C P R := fun E H P R => (hc E H P R).2.1
  obtain ⟨N,s,hn⟩ := names.{u+1}
  have ns := sentence.{u} s (fun E H =>
    (hn E).1.mpr ⟨((hn E).2 H).1,fun x y => (pairExists E H x y).exists⟩)
  have l := ((hn (fun x y : ZFSet.{u} => x ∈ y)).2 ambient).1
  obtain ⟨S,sz,k⟩ := join ns (join (lawSupport C cl) downSupport)
  obtain ⟨f,hf⟩ := express.{u+1} C N
  have test := LocalTest.liftTest.{u} S f (by
    intro M ground v
    let _ := ground.1
    let _ := ground.2.2.1
    have tr := ground.2.1
    obtain ⟨sm,⟨cla,_⟩,dec⟩ := k M tr ground.2.2.2.1
    obtain ⟨m,pairs⟩ := (hn _).1.mp sm
    exact (hf _ v).mpr (small tr cla m pairs _ _ _ _ _ _ _))
  refine ⟨C,N,S,sz,⟨cl _ ambient,l,?_⟩,?_⟩
  · intro P R o D q d g
    let v : I → ZFSet.{u} := ![P,R,o,D,q,d,g]
    have H (σ : L.Sentence) (hs : σ ∈ S) : Core.truth (M := ZFSet.{u}) Vmem σ default := by
      have changeEnv {v : Empty → ZFSet.{u}} (h : Core.satisfies Vmem σ v) :
          Core.truth (M := ZFSet.{u}) Vmem σ default := by
        rw [Subsingleton.elim (default : Empty → ZFSet.{u}) v]
        exact h
      exact changeEnv (ambient.{u} σ (sz hs))
    exact (hf _ v).mp (test.2 H v)
  intro M _ tr H
  obtain ⟨sm,⟨cla,_⟩,dec⟩ := k M tr H
  refine ⟨⟨cla,((hn _).1.mp sm).1,?_⟩,fun P R o D pos sub =>
    extHit tr P R o D pos sub (dec P R D)⟩
  intro P R o D q d g
  let v : I → ↥M := ![P,R,o,D,q,d,g]
  exact (hf _ v).mp (test.1 M tr H v)

theorem predenseCriterion : Specs.JointFoundations.FND02.predenseCriterion_type.{u} := by
  obtain ⟨C,N,S,sz,h,k⟩ := predensePreorderCriterion.{u}
  have restrict {A : Type (u+1)} [Nonempty A] {E : A → A → Prop}
      (a : preorderCriterion E C N) : criterion E C N :=
    ⟨a.1,a.2.1,fun P R o D q d g pos => a.2.2 P R o D q d g ⟨pos.1.1,pos.2⟩⟩
  refine ⟨C,N,S,sz,restrict h,?_⟩
  intro M _ tr H
  obtain ⟨a,b⟩ := k M tr H
  exact ⟨restrict a,fun P R o D pos => b P R o D ⟨pos.1.1,pos.2⟩⟩

end JointFoundations.FND02
