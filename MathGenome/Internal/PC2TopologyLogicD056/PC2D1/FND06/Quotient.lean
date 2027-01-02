import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Quotient
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Collapse
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.QuotientValues
open FirstOrder FirstOrder.Language JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.BorelForcing
open PC2D1.FND06.QuotientValues
open private inclLift from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceAtomic
open private internalGeneric agree pairEq decision extensionSubset from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceTruth
open private internal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Products
open private hull Test witness reflectSentences from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Forcing
open private sepIn prodIn from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Collapse
open private relation from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D03_03
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private two memReal power extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private unfoldName useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private useT useReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth

universe u
namespace PC2D1.FND06.Quotient
set_option maxHeartbeats 1200000
variable {W : Set ZFSet.{u}} [Nonempty W] {P R o τ : W} {B : Data W}
  {H U : ZFSet.{u}} {C : Atomic.Codes} {N : Names.Codes}
local notation "E" => rel W
local notation "V" => graphValue (rel W)
local notation "s₂" x:max => some (some x)
local notation "s₃" x:max => some (some (some x))
local notation "s₄" x:max => some (some (some (some x)))
local notation "s₅" x:max => some (some (some (some (some x))))
local notation "v₀" => none
local notation "v₁" => some none
local notation "v₂" => some (some none)
local notation "v₃" => some (some (some none))

private theorem orderInside (pos : forcing W P.val R.val o.val) :
    Core.Forcing.isForcing E P R o := by
  have L := inclLift (groundZF W pos.1).1
  exact ⟨⟨preorder W P R _ pos,fun p q hp hq a b => Subtype.ext
    (pos.2.2.2.1.2 _ _ hp hq ((L.graph ..).mp a) ((L.graph ..).mp b))⟩,
    pos.2.2.2.2.1,fun _ hp => (L.graph ..).mpr (pos.2.2.2.2.2 _ hp)⟩

private theorem matrix (m : modelsZF E) (P R o τ A : W) (N : Names.Codes) (C : Atomic.Codes) :
    ∃ g, ∀ s b, V g s b ↔ E s P ∧ E b A ∧ InFilter E P R o τ N C s b := by
  obtain ⟨g,_,h⟩ := relation m P A (InFilter E P R o τ N C) (k := 4)
    (Core.exist (useOne N.checkF (s₃ 2) v₁ v₀ ⊓ useT C.member (s₃ 0) (s₃ 1) v₀ (s₃ 3) v₂))
    ![P,R,o,τ] (by
      intro s b
      let _ := Core.interpret E
      simp only [Core.satisfies,existClause,Formula.realize_inf,oneReal,useReal,Option.elim]
      rfl)
  exact ⟨g,h⟩

private theorem readMatrix (pos : forcing W P.val R.val o.val) (gen : generic W P.val R.val H)
    (l : Names.laws E N) (c : Programs.{u} C) (nt : name P.val τ.val) (vt : valuation H τ.val U)
    (b : W) : b.val ∈ U ↔ ∃ s : W, s.val ∈ H ∧ InFilter E P R o τ N C s b := by
  obtain ⟨tr,m⟩ := groundZF W pos.1
  obtain ⟨x,hx,_⟩ := (l.2.2.1 o).1 b
  have ab := (namesAgree E Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
    (fun a z hz => ⟨⟨z,tr _ _ hz a.property⟩,rfl⟩) m N l).2.1
  have chk := (ab ..).mp hx
  have n := (API.nameLaws.1 ..).mp (evaluations.1 _ _ pos.2.2.2.2.1 _ _ chk)
  have v := (evaluations.2.2.1 _ _ _ _ pos.2.2.2 gen.1).1 _ _ chk
  rw [(ForceAtomic.truth W P R _ H pos gen C (c.choose_spec.choose_spec E m P R).2.1
    x τ _ _ n nt v vt).1]
  exact exists_congr fun s => and_congr_right' ⟨fun h => ⟨x,hx,h⟩,by
    rintro ⟨y,hy,k⟩
    rwa [((l.2.2.1 o).1 b).unique hx hy]⟩

private theorem avoidBad (m : modelsZF E) (po : Core.Forcing.isPreorder E P R)
    (g : Core.Forcing.genericOver E P R (Products.traceG W H))
    (D : W → Prop) (d : ForcingSyntax.represented E P D)
    (no : ∀ p : W, p.val ∈ H → ¬ D p) :
    ∃ p : W, p.val ∈ H ∧ ∀ s, E s P → V R s p → ¬ D s := by
  obtain ⟨p,hp,h⟩ := FormulaTruth.meet po g (decision m d)
  exact ⟨p,hp,h.resolve_left (no p hp)⟩

private theorem checkEquality (m : modelsZF E) (l : Names.laws E N)
    (po : Core.Forcing.isForcing E P R o) (cl : Atomic.clauses E C P R) (x : W) :
    ∀ y a b p, Names.check E N o x a → Names.check E N o y b → E p P →
      (Atomic.test E C.equal P R a b p ↔ x = y) := by
  have wf : WellFounded (rel W) :=
    Subrelation.wf (fun h => ZFSet.rank_lt_of_mem h)
      (InvImage.wf (fun x : W => x.val.rank) wellFounded_lt)
  induction x using wf.induction with
  | h x ih =>
    intro y a b p ha hb hp
    have law := (l.2.2.1 o).2
    have refl := po.1.1.2.2.1
    have sub {i j u v} (hi : Names.check E N o i u) (hj : Names.check E N o j v)
        (k : Atomic.test E C.inclusion P R u v p) :
        ∀ z, E z i → ∃ t, E t j ∧ ∃ d e r, Names.check E N o z d ∧
          Names.check E N o t e ∧ E r P ∧ Atomic.test E C.equal P R d e r := by
      intro z hz
      obtain ⟨d,hd,_⟩ := (l.2.2.1 o).1 z
      obtain ⟨w,hw,_⟩ := pairExists E m d o
      have t := (cl.2.1 ..).mp k d o ⟨w,(law _ _ hi w).mpr ⟨z,hz,d,hd,hw⟩,hw⟩
        p hp (refl p hp) (po.2.2 p hp)
      obtain ⟨r,hr,_,e,s,⟨w',hw',he⟩,_,eq⟩ := (cl.1 ..).mp t p hp (refl p hp)
      obtain ⟨t,ht,f,hf,kf⟩ := (law _ _ hj w').mp hw'
      obtain ⟨rfl,_⟩ := (pairEquality E m _ _ _ _ _ _ he kf).mp rfl
      exact ⟨t,ht,d,e,r,hd,hf,hr,eq⟩
    rw [cl.2.2 _ _ _ hp]
    constructor
    · intro h
      apply extSet m
      intro z
      constructor
      · intro hz
        obtain ⟨t,ht,d,e,r,hd,he,hr,k⟩ := sub ha hb h.1 z hz
        rwa [(ih z hz t d e r hd he hr).mp k]
      intro hz
      obtain ⟨t,ht,d,e,r,hd,he,hr,k⟩ := sub hb ha h.2 z hz
      have ke := (cl.2.2 _ _ _ hr).mp k
      have eq := (ih t ht z e d r he hd hr).mp ((cl.2.2 _ _ _ hr).mpr ⟨ke.2,ke.1⟩)
      exact eq ▸ ht
    rintro rfl
    obtain rfl := ((l.2.2.1 o).1 x).unique ha hb
    suffices Atomic.test E C.inclusion P R a a p from ⟨this,this⟩
    apply (cl.2.1 ..).mpr
    rintro d s ⟨w,hw,k⟩ q hq _ _
    obtain ⟨z,hz,e,he,ke⟩ := (law _ _ ha w).mp hw
    obtain ⟨rfl,rfl⟩ := (pairEquality E m _ _ _ _ _ _ k ke).mp rfl
    apply (cl.1 ..).mpr
    intro r hr _
    exact ⟨r,hr,refl _ hr,d,s,⟨w,hw,k⟩,po.2.2 _ hr,(ih z hz z d d r he he hr).mpr rfl⟩

private def Hit (P R g s b : W) := ∃ t, E t P ∧ V R t s ∧ V g t b

private def Bad (B : Data W) (P R g D s : W) :=
  V g s B.zero ∨
  (∃ b d, E b B.B ∧ E d B.B ∧ V B.T b d ∧ V g s b ∧ ¬ Hit P R g s d) ∨
  (∃ b d, E b B.B ∧ E d B.B ∧ V g s b ∧ V g s d ∧
    ¬ ∃ r, E r B.P ∧ V B.T r b ∧ V B.T r d ∧ Hit P R g s r) ∨
  ∃ a, E a D ∧ ¬ ∃ b, E b a ∧ Hit P R g s b

private def hitF {α : Type} (P R g s b : α) : Form α :=
  Core.bex P (Core.eval (some R) v₀ (some s) ⊓ Core.eval (some g) v₀ (some b))

private theorem badSet (m : modelsZF E) (B : Data W) (P R g D : W) :
    ForcingSyntax.represented E P (Bad B P R g D) := by
  apply cut m P _ (k := 8)
    (Core.eval (some 0) v₀ (some 1) ⊔
    (Core.exist (Core.exist (Core.mem v₁ (s₃ 2) ⊓ (Core.mem v₀ (s₃ 2) ⊓
      (Core.eval (s₃ 3) v₁ v₀ ⊓ (Core.eval (s₃ 0) v₂ v₁ ⊓
      (hitF (s₃ 4) (s₃ 5) (s₃ 0) v₂ v₀).not))))) ⊔
    (Core.exist (Core.exist (Core.mem v₁ (s₃ 2) ⊓ (Core.mem v₀ (s₃ 2) ⊓
      (Core.eval (s₃ 0) v₂ v₁ ⊓ (Core.eval (s₃ 0) v₂ v₀ ⊓
      (Core.bex (s₃ 6) (Core.eval (s₄ 3) v₀ v₂ ⊓ (Core.eval (s₄ 3) v₀ v₁ ⊓
        hitF (s₄ 4) (s₄ 5) (s₄ 0) v₃ v₀))).not))))) ⊔
    Core.bex (some 7) (Core.bex v₀ (hitF (s₃ 4) (s₃ 5) (s₃ 0) v₂ v₀)).not)))
    ![g,B.zero,B.B,B.T,P,R,B.P,D]
  intro s
  let _ := Core.interpret E
  simp only [Core.satisfies,hitF,Core.bex,existClause,Formula.realize_inf,
    Formula.realize_sup,Formula.realize_not,memReal,realEval,Option.elim]
  rfl

private theorem denseFamily (m : modelsZF E) (B : Data W) :
    ∃ D, ∀ a, E a D ↔ Core.Forcing.dense E B.P B.R a := by
  obtain ⟨L,hL⟩ := power m B.P
  obtain ⟨D,hD⟩ := cut m L (fun a => ∀ q, E q B.P → ∃ r, E r a ∧ V B.R r q) (k := 2)
    (Core.ball (some 0) (Core.bex v₁ (Core.eval (s₃ 1) v₀ v₁))) ![B.P,B.R] (by
      intro a
      let _ := Core.interpret E
      simp only [Core.satisfies,Core.ball,Core.bex,existClause,univClause,Formula.realize_inf,
        Formula.realize_imp,memReal,realEval,Option.elim]
      rfl)
  exact ⟨D,fun a => (hD a).trans (and_congr_left' (hL a))⟩

private structure Table (P R A g : W) (H U : ZFSet.{u}) : Prop where
  bounded : ∀ s b, V g s b → E s P ∧ E b A
  down : ∀ s t b, V g s b → E t P → V R t s → V g t b
  closed : ∀ s b, E s P → E b A → Atomic.denseAt E P R (fun t => V g t b) s → V g s b
  reads : ∀ b : W, E b A → (b.val ∈ U ↔ ∃ s : W, s.val ∈ H ∧ V g s b)

private theorem tableOf (pos : forcing W P.val R.val o.val) (gen : generic W P.val R.val H)
    (l : Names.laws E N) (c : Programs.{u} C) (nt : name P.val τ.val) (vt : valuation H τ.val U)
    (A : W) : ∃ g, Table P R A g H U := by
  have m := (groundZF W pos.1).2
  obtain ⟨g,h⟩ := matrix m P R o τ A N C
  have reg := ((c.choose_spec.choose_spec E m P R).2.2 (preorder W P R _ pos)).1
  refine ⟨g,fun s b k => ⟨((h ..).mp k).1,((h ..).mp k).2.1⟩,?_,?_,?_⟩
  · intro s t b k ht ts
    obtain ⟨hs,hb,x,hx,a⟩ := (h ..).mp k
    exact (h ..).mpr ⟨ht,hb,x,hx,(reg x τ).2.1 s t hs ht ts a⟩
  · intro s b hs hb d
    obtain ⟨x,hx,_⟩ := (l.2.2.1 o).1 b
    refine (h ..).mpr ⟨hs,hb,x,hx,((reg x τ).2.2 s hs).mp ?_⟩
    intro t ht ts
    obtain ⟨r,hr,rt,k⟩ := d t ht ts
    obtain ⟨_,_,y,hy,a⟩ := (h ..).mp k
    exact ⟨r,hr,rt,((l.2.2.1 o).1 b).unique hy hx ▸ a⟩
  intro b hb
  rw [readMatrix pos gen l c nt vt b]
  exact exists_congr fun s => and_congr_right fun hs =>
    ⟨fun a => (h s b).mpr ⟨gen.1.1 _ hs,hb,a⟩,fun a => ((h s b).mp a).2.2⟩

private theorem nice (m : modelsZF E) (po : Core.Forcing.isForcing E P R o)
    (l : Names.laws E N) (ev : Names.evaluations E N) (c : Programs.{u} C)
    (A g : W) (down : ∀ s t b, V g s b → E t P → V R t s → V g t b)
    (closed : ∀ s b, E s P → E b A → Atomic.denseAt E P R (fun t => V g t b) s → V g s b) :
    ∃ y, Names.isName E P y ∧ (∀ x s, V y x s → ∃ b, Names.check E N o b x) ∧ ∀ s b, E s P →
      (InFilter E P R o y N C s b ↔ E b A ∧ V g s b) := by
  obtain ⟨a,ha,_⟩ := (l.2.2.1 o).1 A
  obtain ⟨d,hd,_⟩ := existsDomain E m a
  obtain ⟨y,hy,k⟩ := relation m d P (fun x s => ∃ b, E b A ∧ Names.check E N o b x ∧ V g s b)
    (k := 3) (Core.bex (s₂ 0) (useOne N.checkF (s₃ 1) v₀ v₂ ⊓ Core.eval (s₃ 2) v₁ v₀))
    ![A,o,g] (by
      intro x s
      let _ := Core.interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,oneReal,realEval,Option.elim]
      rfl)
  refine ⟨y,(unfoldName m P y).mpr ?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,_,s,hs,p⟩ := hy z hz
    obtain ⟨_,_,b,_,hx,_⟩ := (k x s).mp ⟨z,hz,p⟩
    exact ⟨x,(l.1 ..).mp (ev.1 _ _ po.2.1 _ _ hx),s,hs,p⟩
  · intro x s j
    obtain ⟨_,_,b,_,h,_⟩ := (k x s).mp j
    exact ⟨b,h⟩
  intro s b hs
  have cl := (c.choose_spec.choose_spec E m P R).2.1
  have refl := po.1.1.2.2.1
  constructor
  · rintro ⟨x,hx,h⟩
    have aux : Atomic.denseAt E P R (fun t => E b A ∧ V g t b) s := by
      intro q hq qs
      obtain ⟨t,ht,tq,z,r,j,tr,eq⟩ := (cl.1 ..).mp h q hq qs
      obtain ⟨_,_,e,he,hz,gr⟩ := (k ..).mp j
      obtain rfl := (checkEquality m l po cl b e x z t hx hz ht).mp eq
      exact ⟨t,ht,tq,he,down r t b gr ht tr⟩
    obtain ⟨_,_,_,hb,_⟩ := aux s hs (refl s hs)
    refine ⟨hb,closed s b hs hb ?_⟩
    intro t ht ts
    obtain ⟨r,hr,rt,_,gr⟩ := aux t ht ts
    exact ⟨r,hr,rt,gr⟩
  rintro ⟨hb,gs⟩
  obtain ⟨x,hx,_⟩ := (l.2.2.1 o).1 b
  obtain ⟨z,hz,_⟩ := pairExists E m x o
  have xd := (hd x).mpr ⟨o,z,((l.2.2.1 o).2 A a ha z).mpr ⟨b,hb,x,hx,hz⟩,hz⟩
  refine ⟨x,hx,(cl.1 ..).mpr ?_⟩
  intro q hq qs
  exact ⟨q,hq,refl q hq,x,s,(k ..).mpr ⟨xd,hs,b,hb,hx,gs⟩,qs,
    (checkEquality m l po cl b b x x q hx hx hq).mpr rfl⟩

variable {a w : W} {I : GroundCodes.Ideal}

private theorem shrink (pr : Presentation E w a I B)
    (pos : forcing W P.val R.val o.val) (gen : generic W P.val R.val H)
    (gu : generic W B.P.val B.R.val U) {g : W} (tab : Table P R B.B g H U) :
    ∃ p D : W, p.val ∈ H ∧ (∀ d, E d D ↔ Core.Forcing.dense E B.P B.R d) ∧
      ∀ s, E s P → V R s p → ¬ Bad B P R g D s := by
  obtain ⟨tr,m⟩ := groundZF W pos.1
  have G := internalGeneric (P := P) (R := R) pos gen
  have F := internal (P := B.P) (R := B.R) tr gu
  obtain ⟨D,hd⟩ := denseFamily m B
  have bp := pr.2.2.2.1
  have ord := pr.2.2.2.2.1
  have posB (b : W) (h : b.val ∈ U) := (bp b).mp (F.1.1 b h)
  have hit (s b : W) (hs : s.val ∈ H) (hb : b.val ∈ U) : Hit P R g s b := by
    obtain ⟨t,ht,k⟩ := (tab.reads b (posB b hb).1).mp hb
    obtain ⟨r,hr,rs,rt⟩ := G.1.2.2.2 s hs t ht
    exact ⟨r,G.1.1 r hr,rs,tab.down t r b k (G.1.1 r hr) rt⟩
  have no (s : W) (hs : s.val ∈ H) : ¬ Bad B P R g D s := by
    have mem (b) (k : V g s b) : b.val ∈ U :=
      (tab.reads b (tab.bounded s b k).2).mpr ⟨s,hs,k⟩
    rintro (k|⟨b,d,_,hd',le,k,n⟩|⟨b,d,_,_,kb,kd,n⟩|⟨d,h,n⟩)
    · exact (posB _ (mem _ k)).2 rfl
    · have u := mem b k
      have pd : E d B.P := (bp d).mpr ⟨hd',fun eq => (posB b u).2
        (pr.1.1.2 _ _ (posB b u).1 pr.2.1 (eq ▸ le) (pr.2.2.1 b (posB b u).1))⟩
      exact n (hit s d hs (F.1.2.2.1 b u d pd ((ord b d (F.1.1 _ u) pd).mpr le)))
    · obtain ⟨r,hr,rb,rd⟩ := F.1.2.2.2 b (mem b kb) d (mem d kd)
      have rp := F.1.1 r hr
      exact n ⟨r,rp,(ord _ _ rp (F.1.1 _ (mem b kb))).mp rb,
        (ord _ _ rp (F.1.1 _ (mem d kd))).mp rd,hit s r hs hr⟩
    obtain ⟨b,hb,k⟩ := F.2 d ((hd d).mp h)
    exact n ⟨b,k,hit s b hs hb⟩
  obtain ⟨p,hp,h⟩ := avoidBad m (preorder W P R _ pos) G _ (badSet m B P R g D) no
  exact ⟨p,D,hp,hd,h⟩

private theorem liftEdge {S A x y : ZFSet.{u}} (hx : x ∈ A) (hy : y ∈ A)
    (h : stronger S x y) : stronger (restrictOrder S A) x y := by
  obtain ⟨z,hz,k⟩ := h
  exact ⟨z,ZFSet.mem_inter.mpr ⟨hz,ZFSet.mem_prod.mpr ⟨x,hx,y,hy,pairEq k⟩⟩,k⟩

private theorem dropEdge {S A x y : ZFSet.{u}} (h : stronger (restrictOrder S A) x y) :
    stronger S x y := by
  obtain ⟨z,hz,k⟩ := h
  exact ⟨z,(ZFSet.mem_inter.mp hz).1,k⟩

private theorem coneName (pr : Presentation E w a I B)
    (pos : forcing W P.val R.val o.val) (gen : generic W P.val R.val H)
    (gu : generic W B.P.val B.R.val U) {g : W} (tab : Table P R B.B g H U)
    (l : Names.laws E N) (ev : Names.evaluations E N) (c : Programs.{u} C) :
    ∃ p Q S y : W, p.val ∈ H ∧ Q.val = cone P.val R.val p.val ∧
      S.val = restrictOrder R.val Q.val ∧ Names.isName E Q y ∧
      valuation (restrictFilter H Q.val) y.val U ∧ ForcesGeneric E B Q S p y N C := by
  obtain ⟨p,D,hp,hd,no⟩ := shrink pr pos gen gu tab
  obtain ⟨tr,m⟩ := groundZF W pos.1
  have L := inclLift tr
  have G := internalGeneric (P := P) (R := R) pos gen
  have po := preorder W P R _ pos
  have pp := G.1.1 p hp
  have qpos := ForceTruth.cones W _ _ _ p.val pos pp
  let Q : W := ⟨_,qpos.2.1⟩
  let S : W := ⟨_,qpos.2.2.1⟩
  have K := (ForceTruth.coneGeneric W _ _ _ _ p.val pos gen hp).1
  have qi (s : W) : E s Q ↔ E s P ∧ V R s p :=
    by change s.val ∈ ZFSet.sep (fun q => stronger R.val q p.val) P.val ↔ _; rw [ZFSet.mem_sep]; exact and_congr_right' (L.graph R s p).symm
  have up {s t : W} (h : V S t s) : V R t s :=
    (L.graph ..).mpr (dropEdge (S := R.val) (A := Q.val) ((L.graph ..).mp h))
  have dn {s t : W} (hs : E s Q) (ht : E t Q) (h : V R t s) : V S t s :=
    (L.graph ..).mpr (liftEdge ht hs ((L.graph ..).mp h))
  have sub {s t : W} (hs : E s Q) (ht : E t P) (h : V R t s) : E t Q :=
    (qi t).mpr ⟨ht,po.2.2.2 t s p ht ((qi s).mp hs).1 pp h ((qi s).mp hs).2⟩
  have down (s t b) (k : V g s b) (ht : E t Q) (ts : V S t s) :=
    tab.down s t b k ((qi t).mp ht).1 (up ts)
  have closed (s b) (hs : E s Q) (hb : E b B.B)
      (d : Atomic.denseAt E Q S (fun t => V g t b) s) : V g s b := by
    apply tab.closed s b ((qi s).mp hs).1 hb
    intro t ht ts
    have tq := sub hs ht ts
    obtain ⟨r,hr,rt,k⟩ := d t tq (dn hs tq ts)
    exact ⟨r,((qi r).mp hr).1,up rt,k⟩
  obtain ⟨y,ny,entries,hy⟩ := nice m (orderInside (P := Q) (R := S) (o := p) qpos)
    l ev c B.B g down closed
  refine ⟨p,Q,S,y,hp,rfl,rfl,ny,?_,?_⟩
  · obtain ⟨v,hv,_⟩ := (API.nameLaws.2.2.2.2.1 (restrictFilter H Q.val)).1 y.val
    suffices v = U by rwa [← this]
    have read := readMatrix (P := Q) (R := S) (o := p) qpos K l c ((agree pos.1 Q y).mp ny) hv
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨x,⟨s,hs,k⟩,vx⟩ := ((API.nameLaws.2.2.2.2.1 _).2 _ _ hv z).mp hz
      obtain ⟨x,s,rfl,rfl,j⟩ := L.graphDown (z := y) k
      obtain ⟨b,hb⟩ := entries x s j
      have ab := (namesAgree E Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
        (fun a z hz => ⟨⟨z,tr _ _ hz a.property⟩,rfl⟩) m N l).2.1
      have vb := (evaluations.2.2.1 _ _ _ _ qpos.2.2.2 K.1).1 _ _ ((ab ..).mp hb)
      obtain rfl := ((API.nameLaws.2.2.2.2.1 _).1 _).unique vx vb
      obtain ⟨t,ht,f⟩ := (read b).mp hz
      obtain ⟨bb,kb⟩ := (hy t b (K.1.1 _ ht)).mp f
      exact (tab.reads b bb).mpr ⟨t,(ZFSet.mem_inter.mp ht).1,kb⟩
    intro hz
    let b : W := ⟨z,tr _ _ (gu.1.1 _ hz) B.P.property⟩
    have hb := ((pr.2.2.2.1 b).mp (gu.1.1 _ hz)).1
    obtain ⟨s,hs,k⟩ := (tab.reads b hb).mp hz
    obtain ⟨t,ht,ts,tp⟩ := G.1.2.2.2 s hs p hp
    have tq := (qi t).mpr ⟨G.1.1 _ ht,tp⟩
    exact (read b).mpr ⟨t,ZFSet.mem_inter.mpr ⟨ht,tq⟩,
      (hy t b tq).mpr ⟨hb,tab.down s t b k (G.1.1 _ ht) ts⟩⟩
  have ok (s) (hs : E s Q) := no s ((qi s).mp hs).1 ((qi s).mp hs).2
  have posB (b) (hb : E b B.P) := ((pr.2.2.2.1 b).mp hb).1
  refine ⟨fun s hs h => ok s hs (.inl ((hy s _ hs).mp h).2),?_,?_,?_⟩
  · intro s hs b d hb hd' le k
    refine (hy s d hs).mpr ⟨hd',closed s d hs hd' ?_⟩
    intro t ht ts
    have h : Hit P R g t d := by
      by_contra n
      exact ok t ht (.inr (.inl ⟨b,d,hb,hd',le,down s t b ((hy s b hs).mp k).2 ht ts,n⟩))
    obtain ⟨r,hr,rt,a⟩ := h
    exact ⟨r,sub ht hr rt,dn ht (sub ht hr rt) rt,a⟩
  · intro s hs b d hb hd' kb kd t ht ts
    have h : ∃ r, E r B.P ∧ V B.T r b ∧ V B.T r d ∧ Hit P R g t r := by
      by_contra n
      exact ok t ht (.inr (.inr (.inl ⟨b,d,hb,hd',down s t b ((hy s b hs).mp kb).2 ht ts,
        down s t d ((hy s d hs).mp kd).2 ht ts,n⟩)))
    obtain ⟨r,hr,rb,rd,u,hu,ut,k⟩ := h
    have uq := sub ht hu ut
    exact ⟨u,uq,dn ht uq ut,r,hr,rb,rd,(hy u r uq).mpr ⟨posB r hr,k⟩⟩
  intro A ha s _ t ht _
  have h : ∃ b, E b A ∧ Hit P R g t b := by
    by_contra n
    exact ok t ht (.inr (.inr (.inr ⟨A,(hd A).mpr ha,n⟩)))
  obtain ⟨b,hb,u,hu,ut,k⟩ := h
  have uq := sub ht hu ut
  exact ⟨u,uq,dn ht uq ut,b,hb,(hy u b uq).mpr ⟨posB b (ha.1 b hb),k⟩⟩

private def carrier (P f U : ZFSet.{u}) :=
  ZFSet.sep (fun s => ∃ b ∈ U, graphValue Vmem f s b) P

omit [Nonempty W] in
private theorem carrierMem {f s : W} (tr : Core.transitiveClass Vmem W) :
    s.val ∈ carrier P.val f.val U ↔ E s P ∧ ∃ b : W, b.val ∈ U ∧ V f s b := by
  have L := inclLift tr
  rw [carrier,ZFSet.mem_sep]
  refine and_congr_right' ⟨?_,?_⟩
  · rintro ⟨b,hb,k⟩
    obtain ⟨t,d,e,rfl,j⟩ := L.graphDown (z := f) k
    exact ⟨d,hb,Subtype.ext e ▸ j⟩
  rintro ⟨b,hb,k⟩
  exact ⟨_,hb,(L.graph ..).mp k⟩

private theorem inModel {X : Set ZFSet.{u}} (h : SetTheory.transitiveModel Vmem X Core.ZFC)
    {P R f U : ZFSet.{u}} (hp : P ∈ X) (hr : R ∈ X) (hf : f ∈ X) (hu : U ∈ X) :
    carrier P f U ∈ X ∧ restrictOrder R (carrier P f U) ∈ X := by
  let _ : Nonempty X := ⟨⟨P,hp⟩⟩
  have m : modelsZF (rel X) := fun σ hs => h.2.2 σ (Set.mem_insert_of_mem _ hs)
  have tr := h.2.1
  let _ := Core.interpret (rel X)
  have ha : carrier P f U ∈ X := by
    apply sepIn tr m ⟨P,hp⟩ _ (n := 2)
      (Core.bex (some 0) (Core.eval (s₂ 1) v₁ v₀)) ![⟨U,hu⟩,⟨f,hf⟩]
    intro x
    simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
    exact ⟨fun ⟨b,hb,k⟩ => ⟨b.val,hb,((inclLift tr).graph ..).mp k⟩,
      fun ⟨b,hb,k⟩ => ⟨⟨b,tr _ _ hb hu⟩,hb,((inclLift tr).graph ⟨f,hf⟩ x ⟨b,tr _ _ hb hu⟩).mpr k⟩⟩
  have prod := prodIn tr m ⟨_,ha⟩ ⟨_,ha⟩
  refine ⟨ha,?_⟩
  have k := sepIn tr m ⟨R,hr⟩ (fun z => z ∈ ZFSet.prod (carrier P f U) (carrier P f U))
    (n := 1) (Core.mem v₀ (some 0)) ![⟨_,prod⟩] (fun _ => memReal ..)
  convert k using 1
  exact ZFSet.ext fun _ => ZFSet.mem_inter.trans ZFSet.mem_sep.symm

private theorem induced {P R o A H : ZFSet.{u}} (po : Core.Forcing.isForcing Vmem P R o)
    (fil : filter P R H) (ap : A ⊆ P) (ha : H ⊆ A) :
    Core.Forcing.isForcing Vmem A (restrictOrder R A) o ∧ filter A (restrictOrder R A) H := by
  obtain ⟨s,hs⟩ := fil.2.1
  have top := ha (fil.2.2.1 s hs o po.2.1 (po.2.2 s (fil.1 _ hs)))
  refine ⟨⟨⟨⟨⟨o,top⟩,?_,fun x hx => liftEdge hx hx (po.1.1.2.2.1 _ (ap hx)),?_⟩,
    fun x y hx hy a b => po.1.2 x y (ap hx) (ap hy) (dropEdge a) (dropEdge b)⟩,
    top,fun x hx => liftEdge hx top (po.2.2 x (ap hx))⟩,
    fun _ h => ha h,fil.2.1,fun x hx y hy k => fil.2.2.1 x hx y (ap hy) (dropEdge k),?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,e⟩ := ZFSet.mem_prod.mp (ZFSet.mem_inter.mp hz).2
    exact ⟨x,hx,y,hy,(ExternalGround.pairs ..).mpr e⟩
  · intro x y z hx hy hz a b
    exact liftEdge hx hz (po.1.1.2.2.2 _ _ _ (ap hx) (ap hy) (ap hz) (dropEdge a) (dropEdge b))
  intro x hx y hy
  obtain ⟨z,hz,a,b⟩ := fil.2.2.2 x hx y hy
  exact ⟨z,hz,liftEdge (ha hz) (ha hx) a,liftEdge (ha hz) (ha hy) b⟩

-- A witness records an extension r below t which puts a condition c
-- deciding t ∈ D into the first filter. Both tables are ground sets.
private def Witness (R g j r : W) :=
  ∃ t c, V R r t ∧ V g r c ∧ V j c t

private theorem witnessSet (m : modelsZF E) (P R g j : W) :
    ForcingSyntax.represented E P (Witness R g j) := by
  apply cut m P _ (k := 3)
    (Core.exist (Core.exist (Core.eval (s₃ 0) v₂ v₁ ⊓
      (Core.eval (s₃ 1) v₂ v₀ ⊓ Core.eval (s₃ 2) v₀ v₁)))) ![R,g,j]
  intro r
  let _ := Core.interpret E
  simp only [Core.satisfies,existClause,Formula.realize_inf,realEval,Option.elim]
  rfl

private theorem quotientGeneric (pr : Presentation E w a I B)
    (pos : forcing W P.val R.val o.val) (gen : generic W P.val R.val H)
    (bp : forcing W B.P.val B.R.val B.one.val) (gu : generic W B.P.val B.R.val U)
    (l : Names.laws E N) (c : Programs.{u} C) (nt : name P.val τ.val) (vt : valuation H τ.val U)
    {f : W} (v : Values E B P R o τ N C w a f) :
    let A := carrier P.val f.val U
    Core.Forcing.isForcing Vmem A (restrictOrder R.val A) o.val ∧
    generic (extension W B.P.val U) A (restrictOrder R.val A) H := by
  intro A
  obtain ⟨tr,m⟩ := groundZF W pos.1
  have L := inclLift tr
  have G := internal (P := P) (R := R) tr gen
  have F := internal (P := B.P) (R := B.R) tr gu
  have sub : A ⊆ P.val := fun _ hs => (ZFSet.mem_sep.mp hs).1
  have mem (s : W) := carrierMem (P := P) (f := f) (U := U) (s := s) tr
  have ha : H ⊆ A := by
    intro z hz
    let s : W := ⟨z,tr _ _ (gen.1.1 _ hz) P.property⟩
    obtain ⟨b,k⟩ := (v.1.1.1 s).mp (gen.1.1 _ hz)
    exact (mem s).mpr ⟨gen.1.1 _ hz,b,(readMatrix pos gen l c nt vt b).mpr
      ⟨s,hz,(v.2 s b k).2.2.1⟩,k⟩
  obtain ⟨po,fil⟩ := induced pos.2.2.2 gen.1 sub ha
  refine ⟨po,fil,?_⟩
  rintro D ⟨y,hy,ny,vy⟩ hd
  obtain ⟨g,hg⟩ := matrix m P R o τ B.B N C
  obtain ⟨j,hj⟩ := tableOf (τ := ⟨y,hy⟩) (P := B.P) (R := B.R) (o := B.one)
    bp gu l c ny vy P
  by_contra miss
  have no (r : W) (hr : r.val ∈ H) : ¬ Witness R g j r := by
    rintro ⟨t,b,rt,k,h⟩
    have tp := (hj.bounded b t h).2
    have bu := (readMatrix pos gen l c nt vt b).mpr ⟨r,hr,((hg ..).mp k).2.2⟩
    exact miss ⟨t.val,G.1.2.2.1 r hr t tp rt,(hj.reads t tp).mpr ⟨b,bu,h⟩⟩
  obtain ⟨s,hs,ban⟩ := avoidBad m (preorder W P R _ pos) G _ (witnessSet m P R g j) no
  obtain ⟨z,hz,zs⟩ := hd.2 _ (ha hs)
  have za := hd.1 z hz
  let t : W := ⟨z,tr _ _ (sub za) P.property⟩
  obtain ⟨tp,b,bu,k⟩ := (mem t).mp za
  obtain ⟨d,du,h⟩ := (hj.reads t tp).mp hz
  obtain ⟨e,eu,eb,ed⟩ := F.1.2.2.2 b bu d du
  have ep := F.1.1 e eu
  have le := (pr.2.2.2.2.1 e b ep (F.1.1 _ bu)).mp eb
  obtain ⟨r,rp,rt,u⟩ := (v.2 t b k).2.2.2.1 e ep le
  have ts : V R t s := (L.graph ..).mpr (dropEdge zs)
  exact ban r rp ((preorder W P R _ pos).2.2.2 r t s rp tp (G.1.1 _ hs) rt ts)
    ⟨t,e,rt,(hg r e).mpr ⟨rp,((pr.2.2.2.1 e).mp ep).1,u⟩,hj.down d e t h ep ed⟩

-- Reflect a finite list of parameters into a transitive set ground.
-- This also works when X is the extension of a proper class ground.
private theorem localModel {X : Set ZFSet.{u}} (h : SetTheory.transitiveModel Vmem X Core.ZFC)
    (s : ZFSet.{u}) (d : ZFSet.{u}) (hd : d ∈ X) :
    ∃ M : Set ZFSet.{u}, ground M ∧ M ⊆ X ∧ ∀ z ∈ s, z ∈ X → z ∈ M := by
  obtain ⟨D,sub,tr,cl⟩ := hull Test (witness X) (insert d s)
  let M := ZFSet.sep (fun z => z ∈ X) D
  have eq (x) : x ∈ M ↔ x ∈ D ∧ x ∈ X := ZFSet.mem_sep
  refine ⟨M.toSet,.inl ⟨M,rfl,⟨d,(eq d).mpr ⟨sub (by simp),hd⟩⟩,?_,?_⟩,
    fun z hz => ((eq z).mp hz).2,fun z hz hx => (eq z).mpr ⟨sub (by simp [hz]),hx⟩⟩
  · intro x y xy hy
    obtain ⟨yd,yx⟩ := (eq y).mp hy
    exact (eq x).mpr ⟨tr _ yd _ xy,h.2.1 _ _ xy yx⟩
  intro σ hs
  exact (reflectSentences X D cl M eq σ).mpr (h.2.2 σ hs)

private theorem forgetChoice {X : Set ZFSet.{u}} (h : SetTheory.transitiveModel Vmem X Core.ZFC) :
    SetTheory.transitiveModel Vmem X Core.ZF :=
  ⟨h.1,h.2.1,fun σ hs => h.2.2 σ (Set.mem_insert_of_mem _ hs)⟩

omit [Nonempty W] in
private theorem sameExtension {X : Set ZFSet.{u}} {A : ZFSet.{u}}
    (pos : forcing W P.val R.val o.val) (gen : generic W P.val R.val H)
    (h : SetTheory.transitiveModel Vmem X Core.ZFC) (wx : W ⊆ X) (xy : X ⊆ extension W P.val H)
    (ax : A ∈ X) (rx : restrictOrder R.val A ∈ X)
    (po : Core.Forcing.isForcing Vmem A (restrictOrder R.val A) o.val)
    (ga : generic X A (restrictOrder R.val A) H) :
    extension W P.val H = extension X A H := by
  apply Set.Subset.antisymm
  · rintro y ⟨z,hz,n,v⟩
    obtain ⟨M,hm,mx,k⟩ := localModel h {z,P.val,R.val,A} A ax
    let q : M := ⟨P.val,k _ (by simp) (wx P.property)⟩
    let r : M := ⟨R.val,k _ (by simp) (wx R.property)⟩
    let b : M := ⟨A,k _ (by simp) ax⟩
    let _ : Nonempty M := ⟨q⟩
    have L := inclLift (groundZF M hm).1
    have sub : extension M q.val H ⊆ extension M A H := by
      apply extensionSubset hm q b r
      intro s hs
      constructor
      · intro sh
        exact ⟨s,ga.1.1 _ sh,(L.graph ..).mpr (pos.2.2.2.1.1.2.2.1 _ hs),sh⟩
      rintro ⟨t,_,ts,th⟩
      exact gen.1.2.2.1 _ th _ hs ((L.graph ..).mp ts)
    obtain ⟨t,ht,nt,vt⟩ := sub (show y ∈ extension M q.val H from
      ⟨z,k _ (by simp) (wx hz),n,v⟩)
    exact ⟨t,mx ht,nt,vt⟩
  rintro y ⟨z,hz,n,v⟩
  obtain ⟨M,hm,mx,k⟩ := localModel h {z,A,restrictOrder R.val A} A ax
  have f : forcing M A (restrictOrder R.val A) o.val :=
    ⟨hm,k _ (by simp) ax,k _ (by simp) rx,po⟩
  have g : generic M A (restrictOrder R.val A) H :=
    ⟨ga.1,fun d hd => ga.2 d (mx hd)⟩
  obtain ⟨t,_,hh,_⟩ := Forcing.preservation W _ _ _ H pos gen
  exact Forcing.minimality M _ _ _ H f g _ (forgetChoice t) (mx.trans xy) hh
    (show y ∈ extension M A H from ⟨z,k _ (by simp) hz,n,v⟩)

private theorem factorOfName (qv : QuotientValues.Expected.quotientValues.{u})
    (hw : Core.Omega.leastInductive E w) (ha : GroundCodes.Two E a)
    (pr : Presentation E w a I B) (com : Complete E w a B)
    (bp : forcing W B.P.val B.R.val B.one.val) (gu : generic W B.P.val B.R.val U)
    (pos : forcing W P.val R.val o.val) (gen : generic W P.val R.val H)
    (xu : extension W B.P.val U ⊆ extension W P.val H) :
    Factor W w a B P.val R.val H U := by
  obtain ⟨tr,m⟩ := groundZF W pos.1
  obtain ⟨N,hN⟩ := recognition.{u}
  obtain ⟨l,ev⟩ := hN E m
  obtain ⟨C,c⟩ := programs.{u}
  obtain ⟨model,wx,ux,_⟩ := Forcing.preservation _ _ _ _ _ bp gu
  obtain ⟨z,hz,nz,vz⟩ := xu ux
  obtain ⟨g,tab⟩ := tableOf (τ := ⟨z,hz⟩) pos gen l c nz vz B.B
  obtain ⟨p,Q,S,y,hp,eq,es,ny,vy,fg⟩ := coneName pr pos gen gu tab l ev c
  have qp : forcing W Q.val S.val p.val := by
    rw [es,eq]
    exact ForceTruth.cones W _ _ _ _ pos (gen.1.1 _ hp)
  have kg : generic W Q.val S.val (restrictFilter H Q.val) ∧
      extension W Q.val (restrictFilter H Q.val) = extension W P.val H := by
    rw [es,eq]
    exact ForceTruth.coneGeneric W _ _ _ _ _ pos gen hp
  obtain ⟨f,v⟩ := qv W pos.1 w a hw ha I B pr com Q S p y
    (orderInside (P := Q) (R := S) (o := p) qp) ny N C l c fg
  obtain ⟨po,ga⟩ := quotientGeneric (P := Q) (R := S) (o := p) (τ := y)
    pr qp kg.1 bp gu l c ((agree pos.1 Q y).mp ny) vy v
  obtain ⟨ax,rx⟩ := inModel model (wx Q.property) (wx S.property) (wx f.property) ux
  refine ⟨p,Q,S,y,f,hp,eq,es,kg.1,ny,vy,N,C,l,c,fg,v,_,ax,rx,
    fun _ => ZFSet.mem_sep,po,ga,kg.2.symm.trans ?_⟩
  exact sameExtension (P := Q) (R := S) (o := p) qp kg.1 model wx
    (by rw [kg.2]; exact xu) ax rx po ga

open Core.Omega

private def digitCode (i k : ZFSet.{u}) : GroundCodes.Code ZFSet.{u} :=
  ⟨{i},∅,i,∅,{ZFSet.pair i i},{ZFSet.pair i k}⟩

private theorem singleGraph (x y i k : ZFSet.{u}) :
    graphValue Vmem {ZFSet.pair i k} x y ↔ x = i ∧ y = k :=
  (ExternalGround.values ..).trans (ZFSet.mem_singleton.trans ZFSet.pair_inj)

private theorem digitTest {i k o : ZFSet.{u}} (hi : i ∈ o) (hk : k ∈ o) (x : ZFSet.{u}) :
    GroundCodes.Holds Vmem o (digitCode i k) x ↔ graphValue Vmem x i k := by
  have empty (z : ZFSet.{u}) : ¬ Vmem z ∅ := ZFSet.notMem_empty _
  have no (j t : ZFSet.{u}) : ¬ graphValue Vmem ∅ j t := fun ⟨z,h,_⟩ => empty z h
  have root : Vmem i (digitCode i k).nodes := ZFSet.mem_singleton.mpr rfl
  have neg : ¬ Vmem i (digitCode i k).neg := empty _
  constructor
  · rintro ⟨f,⟨gf,h⟩,yes⟩
    obtain ⟨b,p,g,r,y,v,step⟩ := h i root
    have ey := (gf.1.2 i root).unique v yes; subst y
    have hit : GroundCodes.Hit Vmem o (digitCode i k) x i g := by
      rcases step with ⟨a,_⟩|⟨_,e⟩
      · exact a.mpr neg
      exact ((ZFSet.rank_lt_of_mem hi).ne (congrArg ZFSet.rank e.symm)).elim
    rcases hit with ⟨j,z,hz,_⟩|⟨j,_,ij,t,_,it,xt⟩
    · obtain ⟨_,u,hu,_⟩ := (r z).mp hz
      exact (no u i ((p u).mp hu).2).elim
    rw [← ((singleGraph i j i i).mp ij).2,← ((singleGraph i t i k).mp it).2]
    exact xt
  intro h
  let f : ZFSet.{u} := {ZFSet.pair i o}
  have yes : graphValue Vmem f i o := (singleGraph ..).mpr ⟨rfl,rfl⟩
  refine ⟨f,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,yes⟩
  · intro j
    rw [show (digitCode i k).nodes = {i} from rfl]
    exact ⟨fun hj => ⟨o,(singleGraph ..).mpr ⟨ZFSet.mem_singleton.mp hj,rfl⟩⟩,
      fun ⟨t,k'⟩ => ZFSet.mem_singleton.mpr ((singleGraph ..).mp k').1⟩
  · intro j hj
    obtain rfl : j = i := ZFSet.mem_singleton.mp hj
    exact ⟨o,yes,fun _ v => ((singleGraph ..).mp v).2⟩
  · intro z hz
    exact ⟨i,root,o,(ExternalGround.pairs ..).mpr (ZFSet.mem_singleton.mp hz)⟩
  intro j hj
  have ej : j = i := ZFSet.mem_singleton.mp hj; subst j
  refine ⟨∅,fun u => iff_of_false (empty _) (fun k' => no u i k'.2),∅,?_,o,yes,
    .inl ⟨⟨fun _ => neg,fun _ => .inr ⟨i,hi,(singleGraph ..).mpr ⟨rfl,rfl⟩,
      k,hk,(singleGraph ..).mpr ⟨rfl,rfl⟩,h⟩⟩,rfl⟩⟩
  exact fun z => iff_of_false (empty _) (fun ⟨_,t,ht,_⟩ => empty t ht)

private theorem digitGround (h : ground W) {i k : W} (hi : E i w) :
    ∃ c : GroundCodes.Code W, GroundCodes.Valid E w c ∧
      GroundCodes.liftCode c = digitCode i.val k.val := by
  obtain ⟨tr,m⟩ := groundZF W h
  have one (x : W) : ({x.val} : ZFSet) ∈ W := by
    obtain ⟨y,hy⟩ := two m x x
    have e : y.val = {x.val} := ZFSet.ext fun z =>
      (((inclLift tr).two ..).mp hy z).trans (or_self_iff.trans ZFSet.mem_singleton.symm)
    exact e ▸ y.property
  have entry (x : W) : ({ZFSet.pair i.val x.val} : ZFSet) ∈ W := by
    obtain ⟨y,hy,_⟩ := pairExists E m i x
    rw [← pairEq (((inclLift tr).pair ..).mp hy)]
    exact one y
  obtain ⟨z,hz⟩ := (emptySetSemantics E).mp (m _ ((memZF _).mpr (.inr (.inl rfl))))
  have ez : z.val = ∅ := ZFSet.ext fun t =>
    iff_of_false (fun ht => hz ⟨t,tr _ _ ht z.property⟩ ht) (ZFSet.notMem_empty _)
  refine ⟨⟨⟨_,one i⟩,z,i,z,⟨_,entry i⟩,⟨_,entry k⟩⟩,⟨ZFSet.mem_singleton.mpr rfl,?_,?_⟩,?_⟩
  · intro t ht
    exact (show t = i from Subtype.ext (ZFSet.mem_singleton.mp ht)).symm ▸ hi
  · rintro b _ ⟨x,hx⟩
    exact ⟨x,hx,fun _ _ ⟨t,ht,_⟩ => hz t ht⟩
  simp only [GroundCodes.liftCode,ez,digitCode]

private theorem readSubset (h : ground W) (hw : leastInductive E w) (ha : GroundCodes.Two E a)
    (pr : Presentation E w a I B) {x y : ZFSet.{u}} (ax : Avoids I W w a x)
    (rx : Reads W w a B U x) (ry : Reads W w a B U y) : x ⊆ y := by
  obtain ⟨tr,m⟩ := groundZF W h
  obtain ⟨z,hz,b,hb,ha⟩ := ha
  obtain ⟨z',zw,hz'⟩ := hw.1.1
  have e : z = z' := extSet m fun t => iff_of_false (hz t) (hz' t)
  subst z'
  obtain ⟨d,dw,hd⟩ := hw.1.2 z zw
  have e : b = d := extSet m fun t => (hb t).trans (hd t).symm
  subst d
  have sub : incl E a w := by
    intro t ht
    rcases (ha t).mp ht with k|rfl
    · rcases (hb t).mp k with u|rfl
      · exact (hz t u).elim
      exact zw
    exact dw
  intro t ht
  obtain ⟨i,hi,k,p⟩ := ax.1.1.2 t ht
  have g : graphValue Vmem x i k := ⟨t,ht,p⟩
  have ka := ax.1.2 i k g
  let j : W := ⟨i,tr _ _ hi w.property⟩
  let l : W := ⟨k,tr _ _ ka a.property⟩
  obtain ⟨c,hc,eq⟩ := digitGround (w := w) (i := j) (k := l) h hi
  obtain ⟨_,_,_,_,_,_,den,cls,_⟩ := pr
  obtain ⟨s,hs⟩ := den c hc
  obtain ⟨q,hq,_⟩ := (cls s).mp ⟨c,hs⟩
  have same := (rx.1 c q ⟨s,hs,hq⟩).symm.trans (ry.1 c q ⟨s,hs,hq⟩)
  rw [eq,digitTest hi (sub l ka),digitTest hi (sub l ka)] at same
  rw [pairEq p]
  exact (ExternalGround.values ..).mp (same.mp g)

theorem quotient_conditional (qv : QuotientValues.Expected.quotientValues.{u}) :
    Expected.quotient.{u} := by
  intro W _ w a h hw ha I B pr com corr bp P R t H pos gen x hx avoid
  obtain ⟨U,⟨gu,read⟩,_⟩ := corr.1 x avoid
  obtain ⟨_,_,y,⟨ay,ry,hy,minimal⟩,_⟩ := corr.2 U gu
  have eq : x = y := ZFSet.ext fun _ => ⟨fun hz => readSubset h hw ha pr avoid read ry hz,
    fun hz => readSubset h hw ha pr ay ry read hz⟩
  subst y
  obtain ⟨model,sub,_⟩ := Forcing.preservation W _ _ _ _ pos gen
  have xu := minimal _ (forgetChoice model) sub hx
  let p : W := ⟨P,pos.2.1⟩
  let r : W := ⟨R,pos.2.2.1⟩
  let u : W := ⟨t,(groundZF W h).1 _ _ pos.2.2.2.2.1 p.property⟩
  exact ⟨U,gu,read,hy,factorOfName (P := p) (R := r) (o := u)
    qv hw ha pr com bp gu pos gen xu⟩

end PC2D1.FND06.Quotient

universe v8_closure_9706f72c4b41fc56_u0
theorem _root_.«PC2D1».«FND06».«Quotient».«quotient» : _root_.«PC2D1».«FND06».«Quotient».«Expected».«quotient».{v8_closure_9706f72c4b41fc56_u0} :=
  @_root_.«PC2D1».«FND06».«Quotient».«quotient_conditional».{v8_closure_9706f72c4b41fc56_u0} (@_root_.«PC2D1».«FND06».«QuotientValues».«quotientValues».{v8_closure_9706f72c4b41fc56_u0})
