import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MACodes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MADensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.NiceNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SuccessorRegularity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAReduction
import Batteries.Tactic.OpenPrivate

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Iterations JointFoundations.FND02.Core.MACodes
open Specs.JointFoundations.FND02

namespace JointFoundations.FND02.MACodes

theorem localTests : Specs.JointFoundations.FND02.MACodes.local_type.{w} :=
  JointFoundations.FND02.MADensity.localTests.{w}

open NameProof
open private evaluate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

variable {A : Type w} [Nonempty A] {E : A → A → Prop}
  {C : Atomic.Codes} {N : Names.Codes} {o l k a Q S T F i P R B X : A}

theorem literalDense (hd : Specs.JointFoundations.FND02.MADensity.density_type.{w})
    (h : Ground E C N o l k) (it : iteration E C N l a Q S T F)
    (st : stage E F i P R B) :
    ∃ D, (∀ p, E p D ↔ E p P ∧ Core.MADensity.resolved E N T l p) ∧ dense E P R D ∧
      ∀ b, isInitial E b → injectsInto E i b → injectsInto E l b → injectsInto E D b :=
  (hd E h.zf h.ac C h.valid N h.names a Q S T F o l it.1 it.2.1 it.2.2.1
    it.2.2.2.1 h.omega h.first it.2.2.2.2 i P R B st).2

theorem representAt (hd : Specs.JointFoundations.FND02.MADensity.density_type.{w})
    (h : Ground E C N o l k) (it : iteration E C N l a Q S T F)
    (st : stage E F i P R B) (pre : isPreorder E P R)
    (top : ∃ t, greatest E P R t ∧ isRestriction E T i t) :
    represents E C N T l i P R X := by
  obtain ⟨D,hdD,d,_⟩ := literalDense hd h it st
  obtain ⟨s,gs,rs⟩ := top
  intro p τ t y hp nt rt cy inc
  have eq := (existsRestriction E h.zf T i).unique rs rt
  subst s
  obtain ⟨L,n,sol⟩ := NiceProof.solve h.zf h.ac C P R D p τ y
  have basic := NiceProof.basicProof h.zf (evaluate h.zf h.names)
  obtain ⟨nn,he,desc,_,fib⟩ := NiceProof.buildResult basic h.names (pairExists E h.zf)
    (h.valid P R pre).1 ⟨pre,gs⟩ d hp ((h.names.1 P τ).mpr nt) cy inc sol
  refine ⟨n,⟨(h.names.1 P n).mp nn,t,rt,?_,?_⟩,he⟩
  · intro z hz
    obtain ⟨x,hx,b,hb,q,hq,_,pair⟩ := (desc z).mp hz
    have lit := (hdD q).mp (NiceProof.admissible basic sol hq).2.1
    exact ⟨x,b,q,hx,hb,lit.1,lit.2,pair⟩
  intro x b hx hb
  obtain ⟨_,r,_,_,hr,_,_,anti,_⟩ := fib x hx b hb
  exact ⟨r,hr,anti⟩

theorem listed {f n : A} (list : listing E N T l k i P R X f)
    (hn : nice E N T l i P R X n) : ∃ j, E j k ∧ graphValue E f j n := by
  obtain ⟨gf,L,ran,_,all⟩ := list
  obtain ⟨j,hj⟩ := (ran n).mp ((all n).mpr hn)
  exact ⟨j,(gf.1.1 j).mpr ⟨n,hj⟩,hj⟩

open Core.Reduction

/-- Reading a positive antichain commutes with restricting a generic, since
every condition in that antichain is already a padded condition. -/
theorem readDescent {U V D n m t s : A} {G : Set A}
    (zf : modelsZF E) (res : Results E C F Q S T)
    (hi : E i k) (si : stage E F i U V D) (sk : stage E F k P R B)
    (gen : genericOver E P R G) (hn : nice E N T l k P R X n)
    (desc : descent E N T k i X n m) (rt : isRestriction E T k t)
    (rs : isRestriction E T i s) :
    ∃ H, genericOver E U V H ∧
      (∀ q, q ∈ H ↔ ∃ p ∈ G, isRestriction E p i q) ∧
      ∀ x y z, E x X → check E N t x y → check E N s x z →
        ((∃ p ∈ G, graphValue E n y p) ↔ ∃ q ∈ H, graphValue E m z q) := by
  obtain ⟨f,r,proj,emb,restr,_,pres⟩ := res.project i k U V D P R B si sk (.inl hi)
  obtain ⟨hg,backEq⟩ := pres.2.2 G gen
  refine ⟨direct E r G,hg,?_,?_⟩
  · intro q
    exact ⟨fun ⟨p,hp,h⟩ => ⟨p,hp,((restr p q).mp h).2⟩,
      fun ⟨p,hp,h⟩ => ⟨p,hp,(restr p q).mpr ⟨gen.1.1 p hp,h⟩⟩⟩
  obtain ⟨_,t',rt',_,fiber⟩ := hn
  obtain ⟨t'',s',rt'',rs',d⟩ := desc
  obtain rfl := (existsRestriction E zf T k).unique rt' rt
  obtain rfl := (existsRestriction E zf T k).unique rt'' rt'
  obtain rfl := (existsRestriction E zf T i).unique rs' rs
  intro x y z hx hy hz
  obtain ⟨tailPart,vals⟩ := d x y z hx hy hz
  constructor
  · rintro ⟨p,hp,g⟩
    obtain ⟨q,hq,_⟩ := proj.res.1.2 p (gen.1.1 p hp)
    exact ⟨q,⟨p,hp,hq⟩,(vals q).mpr ⟨p,g,((restr p q).mp hq).2⟩⟩
  rintro ⟨q,hq,v⟩
  obtain ⟨p,g,rp⟩ := (vals q).mp v
  obtain ⟨b,hb,ab⟩ := fiber x y hx hy
  have fp := (emb q p).mpr ⟨hg.1.1 q hq,ab.1 p ((hb p).mpr g),rp,tailPart p g⟩
  rw [backEq] at hq
  obtain ⟨p',hp',fp'⟩ := hq
  have eq := (proj.emb.1.2 q ((proj.emb.1.1 q).mpr ⟨p,fp⟩)).unique fp' fp
  exact ⟨p,eq ▸ hp',g⟩

section Actual
open ExtensionProof
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private checkAbs checkFacts graphDown graphUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
variable {M : ZFSet.{u}} [Nonempty ↥M]
local notation "I" => inner Vmem M

theorem readNice {G a : ZFSet.{u}} {T l i P R X n t : ↥M}
    (tr : transSet Vmem M) (zf : modelsZF I)
    (lawsV : laws (M := ZFSet.{u}) Vmem N) (li : laws I N)
    (hn : nice I N T l i P R X n) (rt : isRestriction I T i t)
    (tg : t.val ∈ G) (va : val Vmem N G n.val a) (b : ZFSet.{u}) :
    b ∈ a ↔ ∃ x y p : ↥M, I x X ∧ check I N t x y ∧ p.val ∈ G ∧
      graphValue I n y p ∧ x.val = b := by
  have ev (x y : ↥M) (hy : check I N t x y) : val Vmem N G y.val x.val :=
    (checkFacts ambient lawsV G t.val G tg tg x.val y.val
      ((checkAbs ambient tr lawsV li (fun a b => (pairExists I zf a b).exists) t x y).mp hy)).2
  refine ((lawsV.2.2.2.2.1 G).2 _ _ va b).trans ?_
  constructor
  · rintro ⟨y,⟨p,hp,g⟩,vy⟩
    obtain ⟨ym,pm,z,hz,pair⟩ := graphDown tr (x := n) g
    obtain ⟨_,s,rs,entries,_⟩ := hn
    have eq := (existsRestriction I zf T i).unique rs rt
    subst s
    obtain ⟨x,u,q,hx,hu,_,_,j⟩ := entries z hz
    obtain ⟨rfl,rfl⟩ := (pairEquality I zf _ _ _ _ _ _ pair j).mp rfl
    exact ⟨x,⟨y,ym⟩,⟨p,pm⟩,hx,hu,hp,⟨z,hz,pair⟩,
      ((lawsV.2.2.2.2.1 G).1 y).unique (ev x _ hu) vy⟩
  rintro ⟨x,y,p,_,hy,hp,g,rfl⟩
  exact ⟨y.val,⟨p.val,hp,graphUp tr g⟩,ev x y hy⟩

omit [Nonempty ↥M] in
theorem realizeGeneric {P R : ↥M} {H : Set ↥M} (tr : transSet Vmem M)
    (hg : genericOver I P R H) :
    ∃ G, isGeneric Vmem M P.val R.val G ∧ ∀ p : ↥M, p.val ∈ G ↔ p ∈ H := by
  let s : Set ZFSet.{u} := {x | ∃ p ∈ H, p.val = x}
  have sub : s ⊆ P.val.toSet := by
    rintro _ ⟨p,hp,rfl⟩
    exact hg.1.1 p hp
  obtain ⟨G,subG,e⟩ := (ExternalGround.subsets P.val s).mp sub
  have eq : {p : ↥M | p.val ∈ G} = H := by
    ext p
    change p.val ∈ G.toSet ↔ p ∈ H
    rw [e]
    exact ⟨fun ⟨q,hq,eq⟩ => (Subtype.ext eq : q = p) ▸ hq,fun hp => ⟨p,hp,rfl⟩⟩
  exact ⟨G,(ExternalGround.groundGeneric M tr P R G (fun _ h => subG _ h)).mp
    (eq.symm ▸ hg),fun _ => Set.ext_iff.mp eq _⟩

theorem descentVal {G a : ZFSet.{u}} {T l i k P R X n U V m F Q S B D : ↥M}
    (tr : transSet Vmem M) (zf : modelsZF I)
    (lawsV : laws (M := ZFSet.{u}) Vmem N) (li : laws I N)
    (res : Results I C F Q S T)
    (hi : I i k) (si : stage I F i U V D) (sk : stage I F k P R B)
    (gen : isGeneric Vmem M P.val R.val G)
    (hn : nice I N T l k P R X n) (hm : nice I N T l i U V X m)
    (desc : descent I N T k i X n m) (va : val Vmem N G n.val a) :
    ∃ H, isGeneric Vmem M U.val V.val H ∧
      (∀ q : ↥M, q.val ∈ H ↔ ∃ p : ↥M, p.val ∈ G ∧ isRestriction I p i q) ∧
      val Vmem N H m.val a := by
  obtain ⟨_,t,gt,rt⟩ := res.pre k P R B sk
  obtain ⟨_,s,gs,rs⟩ := res.pre i U V D si
  have g := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
  obtain ⟨K,hK,restr,hit⟩ := readDescent zf res hi si sk g hn desc rt rs
  obtain ⟨H,hH,eq⟩ := realizeGeneric tr hK
  obtain ⟨p,hp⟩ := g.1.2.1
  obtain ⟨q,hq⟩ := hK.1.2.1
  have tg : t.val ∈ G := g.1.2.2.1 p hp t gt.1 (gt.2 p (g.1.1 p hp))
  have sh := (eq s).mpr (hK.1.2.2.1 q hq s gs.1 (gs.2 q (hK.1.1 q hq)))
  obtain ⟨d,vd,_⟩ := (lawsV.2.2.2.2.1 H).1 m.val
  refine ⟨H,hH,fun r => (eq r).trans (restr r),?_⟩
  suffices a = d by rw [this]; exact vd
  apply ZFSet.ext
  intro b
  rw [readNice tr zf lawsV li hn rt tg va,readNice tr zf lawsV li hm rs sh vd]
  constructor
  · rintro ⟨x,y,r,hx,hy,rg,j,rfl⟩
    obtain ⟨z,hz,_⟩ := (li.2.2.1 s).1 x
    obtain ⟨v,hv,mv⟩ := (hit x y z hx hy hz).mp ⟨r,rg,j⟩
    exact ⟨x,z,v,hx,hz,(eq v).mpr hv,mv,rfl⟩
  rintro ⟨x,z,v,hx,hz,vh,j,rfl⟩
  obtain ⟨y,hy,_⟩ := (li.2.2.1 t).1 x
  obtain ⟨r,hr,nr⟩ := (hit x y z hx hy hz).mpr ⟨v,(eq v).mp vh,j⟩
  exact ⟨x,y,r,hx,hy,hr,nr,rfl⟩

open TruthProof AtomicProof
open private facts orderLaws hit hitS hitM hitE smaller from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing

/-- Truth of inclusion for preorders, with no countability requirement on the ground. -/
theorem inclusionTruth {G : ZFSet.{u}} {P R : ↥M}
    (tr : transSet Vmem M) (zf : modelsZF I)
    (lawsV : laws (M := ZFSet.{u}) Vmem N) (li : laws I N)
    (pre : isPreorder I P R) (cl : Atomic.clauses I C P R)
    (gen : isGeneric Vmem M P.val R.val G) :
    ∀ x y : ↥M, isName I P x → isName I P y →
    ∀ a b, val Vmem N G x.val a → val Vmem N G y.val b →
      (a ⊆ b ↔ ∃ p : ↥M, p.val ∈ G ∧ Atomic.test I C.inclusion P R x y p) := by
  let K : Set ↥M := {p | p.val ∈ G}
  have g : genericOver I P R K :=
    (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
  have f : facts I C P R := ⟨cl,conditionSet zf _ P R,conditionSet zf _ P R⟩
  have ord : orderLaws I P R := pre.2.2
  have sub {x t p : ↥M} (nx : isName I P x) (j : graphValue I x t p) :
      isName I P t ∧ I p P := by
    obtain ⟨z,hz,k⟩ := j
    obtain ⟨s,ns,q,hq,e⟩ := (li.2.1 P x).mp ((li.1 P x).mpr nx) z hz
    obtain ⟨rfl,rfl⟩ := (pairEquality I zf _ _ _ _ _ _ k e).mp rfl
    exact ⟨(li.1 P t).mp ns,hq⟩
  let V := val Vmem N G
  let equiv := fun x y : ↥M => ∀ a b, V x.val a → V y.val b →
    (a = b ↔ hit I P R K C.equal x y)
  have vt := lawsV.2.2.2.2.1 G
  have step {x y : ↥M} (nx : isName I P x) (ny : isName I P y)
      (ih : ∀ t p, graphValue I x t p → ∀ s q, graphValue I y s q → equiv t s)
      {a b : ZFSet.{u}} (va : V x.val a) (vb : V y.val b) :
      a ⊆ b ↔ hit I P R K C.inclusion x y := by
    rw [hitS f ord g x y (fun _ _ j => (sub nx j).2)]
    constructor
    · intro incl t p j hp
      obtain ⟨c,vc,_⟩ := vt.1 t.val
      have hc := incl ((vt.2 _ _ va c).mpr ⟨t.val,⟨p.val,hp,graphUp tr j⟩,vc⟩)
      obtain ⟨s,⟨q,hq,e⟩,vs⟩ := (vt.2 _ _ vb c).mp hc
      obtain ⟨sm,qm,k⟩ := graphDown tr (x := y) e
      exact (hitM f ord g t y (fun _ _ h => (sub ny h).2)).mpr
        ⟨⟨s,sm⟩,⟨q,qm⟩,k,hq,(ih t p j _ _ k c c vc vs).mp rfl⟩
    intro h c hc
    obtain ⟨t,⟨p,hp,e⟩,vc⟩ := (vt.2 _ _ va c).mp hc
    obtain ⟨tm,pm,j⟩ := graphDown tr (x := x) e
    obtain ⟨s,q,k,hq,he⟩ := (hitM f ord g _ y (fun _ _ h => (sub ny h).2)).mp (h _ _ j hp)
    obtain ⟨d,vd,_⟩ := vt.1 s.val
    have eq := (ih _ _ j _ _ k c d vc vd).mpr he
    exact (vt.2 _ _ vb c).mpr ⟨s.val,⟨q.val,hq,graphUp tr k⟩,eq.symm ▸ vd⟩
  have both : ∀ x : ↥M, isName I P x → ∀ y, isName I P y → equiv x y := by
    intro x
    refine (InvImage.wf (fun t : ↥M => t.val.rank) wellFounded_lt).induction
      (C := fun t => isName I P t → ∀ y, isName I P y → equiv t y) x ?_
    intro t ih nt y ny a b va vb
    have down (u p) (j : graphValue I t u p) (s q) (k : graphValue I y s q) :=
      ih u (smaller tr j) (sub nt j).1 s (sub ny k).1
    rw [hitE cl ord g,← step nt ny down va vb,← step ny nt _ vb va]
    · exact le_antisymm_iff
    intro s q k u p j d c vd vc
    rw [eq_comm,down u p j s q k c d vc vd,hitE cl ord g,hitE cl ord g s u,and_comm]
  intro x y nx ny a b va vb
  exact step nx ny (fun t _ j s _ k => both t (sub nx j).1 s (sub ny k).1) va vb

theorem niceValue {G a : ZFSet.{u}} {T l i P R X τ : ↥M}
    (tr : transSet Vmem M) (zf : modelsZF I)
    (lawsV : laws (M := ZFSet.{u}) Vmem N) (li : laws I N)
    (pre : isPreorder I P R) (cl : Atomic.clauses I C P R)
    (top : ∃ t, greatest I P R t ∧ isRestriction I T i t)
    (rep : represents I C N T l i P R X)
    (gen : isGeneric Vmem M P.val R.val G)
    (nt : isName I P τ) (va : val Vmem N G τ.val a) (incl : a ⊆ X.val) :
    ∃ n : ↥M, nice I N T l i P R X n ∧ val Vmem N G n.val a := by
  obtain ⟨t,gt,rt⟩ := top
  have g := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
  obtain ⟨q,hq⟩ := g.1.2.1
  have tg : t.val ∈ G := g.1.2.2.1 q hq t gt.1 (gt.2 q (g.1.1 q hq))
  obtain ⟨y,cy,_⟩ := (li.2.2.1 t).1 X
  have vy := (checkFacts ambient lawsV G t.val G tg tg X.val y.val
    ((checkAbs ambient tr lawsV li (fun a b => (pairExists I zf a b).exists) t X y).mp cy)).2
  have ny := (li.1 P y).mp ((evaluate zf li).1 P t gt.1 X y cy)
  have truth := inclusionTruth tr zf lawsV li pre cl gen
  obtain ⟨p,hp,inc⟩ := (truth τ y nt ny a X.val va vy).mp incl
  obtain ⟨n,hn,eq⟩ := rep p τ t y (g.1.1 p hp) nt rt cy inc
  obtain ⟨b,vb,_⟩ := (lawsV.2.2.2.2.1 G).1 n.val
  obtain ⟨ab,ba⟩ := (cl.2.2 τ n p (g.1.1 p hp)).mp eq
  have same : a = b := le_antisymm
    ((truth τ n nt hn.1 a b va vb).mpr ⟨p,hp,ab⟩)
    ((truth n τ hn.1 nt b a vb va).mpr ⟨p,hp,ba⟩)
  exact ⟨n,hn,same.symm ▸ vb⟩
end Actual

/-- The remaining ground-model work for actual extensions is boundedness
and the verification of the iteration projections. -/
theorem actualOfBounded
    (verify : Specs.JointFoundations.FND02.Iterations.verification_type.{u+1})
    (bound : Specs.JointFoundations.FND02.MACodes.bounded_type.{u+1}) :
    Specs.JointFoundations.FND02.MACodes.actual_type.{u} := by
  intro N lawsV M inst tr E C o l k h Q S T F it P R B st cc G gen X τ sm nt a va incl
  have res := verify E h.zf h.ac C h.valid false k Q S T F it.1 it.2.1 it.2.2.1 it.2.2.2.1
  obtain ⟨pre,top⟩ := res.pre k P R B st
  obtain ⟨rep,bd⟩ := bound E C N o l k h Q S T F it P R B X st cc sm
  obtain ⟨n,hn,vn⟩ := niceValue tr h.zf lawsV h.names pre (h.valid P R pre).1 top
    rep gen nt va incl
  obtain ⟨i,U,V,D,m,hi,si,ci,hm,d,_⟩ := bd n hn
  exact ⟨n,hn,vn,i,U,V,D,m,hi,si,ci,hm,d,descentVal tr h.zf lawsV h.names
    res hi si st gen hn hm d vn⟩

open FirstOrder FirstOrder.Language
open private extSet memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

private theorem smallFamily {bnd : A} (h : Ground E C N o l k) (init : isInitial E bnd)
    (inf : setIncl E o bnd) (sm : injectsInto E X bnd)
    (r : A → A → Prop) {d : ℕ} (φ : Form (Option (Option (Fin d)))) (v : Fin d → A)
    (real : ∀ x b, instanceRel E φ v x b ↔ ∀ p, E p b ↔ r x p)
    (fib : ∀ x, E x X → ∃ b, (∀ p, E p b ↔ r x p) ∧ injectsInto E b bnd) :
    ∃ U, (∀ p, E p U ↔ ∃ x, E x X ∧ r x p) ∧ injectsInto E U bnd := by
  obtain ⟨f,⟨gf,ef⟩,_⟩ := exactGraph E h.zf φ v X (by
    intro x hx
    obtain ⟨b,hb,_⟩ := fib x hx
    exact ⟨b,(real x b).mpr hb,fun t ht => extSet h.zf fun p =>
      ((real x t).mp ht p).trans (hb p).symm⟩)
  simp only [real] at ef
  obtain ⟨U,hu,su⟩ := boundedUnion E h.zf h.ac bnd o init h.omega inf X f gf sm (by
      intro x b g
      obtain ⟨hx,hb⟩ := (ef x b).mp g
      obtain ⟨t,ht,st⟩ := fib x hx
      have e : t = b := extSet h.zf fun p => (ht p).trans (hb p).symm
      exact e ▸ st)
  refine ⟨U,fun p => (hu p).trans ?_,su⟩
  constructor
  · rintro ⟨x,b,g,hp⟩
    obtain ⟨hx,hb⟩ := (ef x b).mp g
    exact ⟨x,hx,(hb p).mp hp⟩
  rintro ⟨x,hx,hp⟩
  obtain ⟨b,hb,_⟩ := fib x hx
  exact ⟨x,b,(ef x b).mpr ⟨hx,hb⟩,(hb p).mpr hp⟩

theorem smallConditions {n : A} (h : Ground E C N o l k) (sm : injectsInto E X l)
    (cc : ccc E P R) (hn : nice E N T l i P R X n) :
    ∃ U, (∀ p, E p U ↔ ∃ y, graphValue E n y p) ∧ injectsInto E U l ∧
      setIncl E U P := by
  obtain ⟨_,t,_,entries,fib⟩ := hn
  let r := fun x p => ∃ y, check E N t x y ∧ graphValue E n y p
  let φ : Form (Option (Option (Fin 2))) :=
    univ ((Core.mem v0 v1).iff (exist (useOne N.checkF (↑₄ 0) (some v2) v0 ⊓
      Core.eval (↑₄ 1) v0 v1)))
  obtain ⟨U,hu,su⟩ := smallFamily h h.second.1 (h.second.1.1.1 o h.first.2.2.1) sm r φ ![t,n] (by
    intro x b
    let _ := interpret E
    simp only [φ,instanceRel,Core.satisfies,univClause,Formula.realize_iff,memReal,
      existClause,Formula.realize_inf,oneReal,realEval,Option.elim]
    rfl) (by
      intro x hx
      obtain ⟨y,cy,_⟩ := (h.names.2.2.1 t).1 x
      obtain ⟨b,hb,ab⟩ := fib x y hx cy
      obtain ⟨w,hw,f,gf,into,inj⟩ := cc b ab
      refine ⟨b,fun p => (hb p).trans ?_,f,gf,?_,inj⟩
      · refine ⟨fun g => ⟨y,cy,g⟩,?_⟩
        rintro ⟨z,cz,g⟩
        exact ((h.names.2.2.1 t).1 x).unique cz cy ▸ g
      intro p j e
      exact h.second.1.1.1 o h.first.2.2.1 j (hw.2 o h.omega.1 j (into p j e)))
  refine ⟨U,fun p => (hu p).trans ?_,su,?_⟩
  · constructor
    · rintro ⟨x,_,y,_,e⟩
      exact ⟨y,e⟩
    rintro ⟨y,z,hz,j⟩
    obtain ⟨x,u,q,hx,cu,_,_,e⟩ := entries z hz
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords h.zf j e
    exact ⟨x,hx,y,cu,z,hz,j⟩
  intro p hp
  obtain ⟨x,hx,y,cy,g⟩ := (hu p).mp hp
  obtain ⟨b,hb,ab⟩ := fib x y hx cy
  exact ab.1 p ((hb p).mpr g)

private theorem boundedSmall {S' : A} (h : Ground E C N o l k)
    (subk : setIncl E S' k) (ss : injectsInto E S' l) :
    ∃ i, E i k ∧ setIncl E S' i := by
  have reg := (successorRegularity E h.zf h.ac l k o h.second h.omega
    (h.second.1.1.1 o h.first.2.2.1)).2
  obtain ⟨c,⟨card,_⟩,_⟩ := cardinalExists E h.zf h.ac S'
  have ck := ((successorBounds E h.zf l k h.second).2.2 c).mpr
    ⟨card.1,injectionTrans h.zf (sizeInjections h.zf card.2.1).2 ss⟩
  have bound : ∃ i, E i k ∧ setIncl E S' i := by
    by_contra bad
    apply reg.2 c ck
    refine ⟨S',⟨h.second.2.1.1,subk,?_⟩,card⟩
    intro i hi
    by_contra no
    refine bad ⟨i,hi,fun j hj => ?_⟩
    rcases h.second.2.1.1.2.2.2.1 i hi j (subk j hj) with e | e | e
    · exact (no ⟨j,hj,.inr e⟩).elim
    · exact (no ⟨j,hj,.inl e⟩).elim
    exact e
  exact bound

theorem boundedSupports {n : A} (h : Ground E C N o l k)
    (it : iteration E C N l k Q S T F) (st : stage E F k P R B)
    (sm : injectsInto E X l) (cc : ccc E P R) (hn : nice E N T l k P R X n) :
    ∃ i, E i k ∧ ∀ y p, graphValue E n y p → ∀ j, E j k → ¬ E j i →
      ∀ v, graphValue E p j v ↔ graphValue E T j v := by
  obtain ⟨U,hu,su,sub⟩ := smallConditions h sm cc hn
  have carrier := it.2.2.1.carrier k P R B st
  let r := fun p j => ∃ v, graphValue E p j v ∧ ¬ graphValue E T j v
  let φ : Form (Option (Option (Fin 1))) :=
    univ ((Core.mem v0 v1).iff (exist (Core.eval (some v2) v1 v0 ⊓
      (Core.eval (↑₄ 0) v1 v0).not)))
  obtain ⟨S',hs,ss⟩ := smallFamily h h.second.1 (h.second.1.1.1 o h.first.2.2.1) su r φ ![T] (by
    intro p b
    let _ := interpret E
    simp only [φ,instanceRel,Core.satisfies,univClause,Formula.realize_iff,memReal,
      existClause,Formula.realize_inf,Formula.realize_not,realEval,Option.elim]
    rfl) (by
      intro p hp
      obtain ⟨b,w,d,f,hb,hw,hd,gf,into,inj⟩ := ((carrier p).mp (sub p hp)).2.1
      have dw : E d w := by simpa using hd
      exact ⟨b,hb,f,gf,fun j v g => h.second.1.1.1 o h.first.2.2.1 v
        (h.first.1.1.1 d (hw.2 o h.omega.1 d dw) v (into j v g)),inj⟩)
  have subk : setIncl E S' k := by
    intro j hj
    obtain ⟨p,hp,v,g,_⟩ := (hs j).mp hj
    exact (((carrier p).mp (sub p hp)).1.1.1 j).mpr ⟨v,g⟩
  have bound := boundedSmall h subk ss
  obtain ⟨i,hi,bd⟩ := bound
  refine ⟨i,hi,?_⟩
  intro y p g j hj out v
  have hp := (hu p).mpr ⟨y,g⟩
  have agrees (x) (hx : graphValue E p j x) : graphValue E T j x := by
    by_contra ne
    exact out (bd j ((hs j).mpr ⟨p,hp,x,hx,ne⟩))
  refine ⟨agrees v,fun tv => ?_⟩
  obtain ⟨x,hx,_⟩ := ((carrier p).mp (sub p hp)).1.1.2 j hj
  exact (it.2.1.2.2.1.2 j hj).unique (agrees x hx) tv ▸ hx

open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private smallImage from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAReduction
open private pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

theorem projectionCCC {U V f r : A} (h : Ground E C N o l k)
    (proj : Core.Iterations.Projection E U V P R f r) (cc : ccc E P R) :
    ccc E U V := by
  intro b ab
  obtain ⟨d,hd⟩ := cut h.zf P (fun p => ∃ q, E q b ∧ graphValue E f q p)
    (Core.bex (some (0 : Fin 2)) (Core.eval (some (some 1)) v0 v1)) ![b,f] (by
      intro p
      let _ := interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
      rfl)
  have anti : antichain E P R d := by
    refine ⟨fun p hp => ((hd p).mp hp).1,?_⟩
    rintro p q hp hq ne ⟨z,hz,zp,zq⟩
    obtain ⟨_,a,ha,fa⟩ := (hd p).mp hp
    obtain ⟨_,c,hc,fc⟩ := (hd q).mp hq
    obtain ⟨v,rv,_⟩ := proj.res.1.2 z hz
    have ac : a ≠ c := by
      rintro rfl
      exact ne ((proj.emb.1.2 _ (ab.1 _ ha)).unique fa fc)
    exact ab.2 a c ha hc ac ⟨v,(proj.onto v).mpr ⟨z,rv⟩,
      (proj.adj _ _ _ _ rv fa).mpr zp,(proj.adj _ _ _ _ rv fc).mpr zq⟩
  obtain ⟨w,hw,inj⟩ := cc d anti
  refine ⟨w,hw,injectionTrans h.zf (smallImage h.zf h.ac proj.res ?_) inj⟩
  intro x hx
  obtain ⟨p,g,_⟩ := proj.emb.1.2 x (ab.1 x hx)
  exact ⟨p,(hd p).mpr ⟨proj.into x p g,x,hx,g⟩,proj.retract x p g⟩

private theorem recheck {t s n f U : A} (h : Ground E C N o l k) :
    ∃ m, ∀ w, E w m ↔ ∃ x y z p q, E x X ∧ check E N t x y ∧ check E N s x z ∧
      graphValue E n y p ∧ graphValue E f q p ∧ E q U ∧ kuratowski E z q w := by
  obtain ⟨a,ca,_⟩ := (h.names.2.2.1 s).1 X
  obtain ⟨d,hd,_⟩ := existsDomain E h.zf a
  obtain ⟨b,hb,_⟩ := existsProduct E h.zf d U
  let r := fun w => ∃ x y z p q, E x X ∧ check E N t x y ∧ check E N s x z ∧
      graphValue E n y p ∧ graphValue E f q p ∧ E q U ∧ kuratowski E z q w
  let φ : Form (Option (Fin 6)) := exist (exist (exist (exist (exist (
    let v3 : Option (Option (Option (Option (Option (Option (Fin 6)))))) := some v2
    let v4 : Option (Option (Option (Option (Option (Option (Fin 6)))))) := some (some v2)
    let v5 := some (some (some v2))
    let up := fun j : Fin 6 => some (some (some (some (some (some j)))))
    Core.mem v4 (up 0) ⊓ (useOne N.checkF (up 1) v4 v3 ⊓
    (useOne N.checkF (up 2) v4 v2 ⊓ (Core.eval (up 3) v3 v1 ⊓
    (Core.eval (up 4) v0 v1 ⊓ (Core.mem v0 (up 5) ⊓ Core.pair v2 v0 v5))))))))))
  obtain ⟨m,hm⟩ := cut h.zf b r φ ![X,t,s,n,f,U] (by
    intro w
    let _ := interpret E
    simp only [φ,Core.satisfies,existClause,Formula.realize_inf,memReal,oneReal,
      realEval,pairReal,Option.elim]
    rfl)
  refine ⟨m,fun w => (hm w).trans ⟨And.right,fun hw => ⟨?_,hw⟩⟩⟩
  obtain ⟨x,y,z,p,q,hx,_,cz,_,_,hq,pair⟩ := hw
  obtain ⟨j,kz,_⟩ := pairExists E h.zf z s
  exact (hb w).mpr ⟨z,(hd z).mpr ⟨s,j,((h.names.2.2.1 s).2 X a ca j).mpr
    ⟨x,hx,z,cz,kz⟩,kz⟩,q,hq,pair⟩

open private checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
theorem descendName {U V D n : A} (h : Ground E C N o l k)
    (res : Results E C F Q S T) (hi : E i k)
    (si : stage E F i U V D) (sk : stage E F k P R B)
    (cc : ccc E P R) (hn : nice E N T l k P R X n)
    (tailPart : ∀ y p, graphValue E n y p → ∀ j, E j k → ¬ E j i →
      ∀ v, graphValue E p j v ↔ graphValue E T j v) :
    ccc E U V ∧ ∃ m, nice E N T l i U V X m ∧ descent E N T k i X n m := by
  obtain ⟨f,r,proj,emb,restr,_⟩ := res.project i k U V D P R B si sk (.inl hi)
  obtain ⟨_,s,gs,rs⟩ := res.pre i U V D si
  obtain ⟨_,t,rt,entries,fib⟩ := hn
  obtain ⟨m,hm⟩ := recheck (X := X) (t := t) (s := s) (n := n) (f := f) (U := U) h
  have info {y p} (g : graphValue E n y p) : E p P ∧ Core.MADensity.resolved E N T l p := by
    obtain ⟨w,hw,j⟩ := g
    obtain ⟨_,_,_,_,_,hp,lit,kp⟩ := entries w hw
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords h.zf j kp
    exact ⟨hp,lit⟩
  have read (x y z) (hx : E x X) (cy : check E N t x y) (cz : check E N s x z) (q) :
      graphValue E m z q ↔ ∃ p, graphValue E n y p ∧ graphValue E f q p := by
    constructor
    · rintro ⟨w,hw,j⟩
      obtain ⟨u,v,b,p,a,_,cv,cb,g,e,_,kb⟩ := (hm w).mp hw
      obtain ⟨rfl,rfl⟩ := Arithmetic.coords h.zf j kb
      have vu := (checkFacts h.zf h.names U s U gs.1 gs.1 u z cb).2
      have vx := (checkFacts h.zf h.names U s U gs.1 gs.1 x z cz).2
      have eq := ((h.names.2.2.2.2.1 U).1 z).unique vu vx
      subst u
      have eq := ((h.names.2.2.1 t).1 x).unique cv cy
      subst v
      exact ⟨p,g,e⟩
    rintro ⟨p,g,e⟩
    obtain ⟨w,j,_⟩ := pairExists E h.zf z q
    exact ⟨w,(hm w).mpr ⟨x,y,z,p,q,hx,cy,cz,g,e,((emb q p).mp e).1,j⟩,j⟩
  have basic := NiceProof.basicProof h.zf (evaluate h.zf h.names)
  refine ⟨projectionCCC h proj cc,m,⟨?_,s,rs,?_,?_⟩,t,s,rt,rs,?_⟩
  · apply (h.names.1 U m).mp
    apply (h.names.2.1 U m).mpr
    intro w hw
    obtain ⟨x,_,z,_,q,_,_,cz,_,_,hq,j⟩ := (hm w).mp hw
    exact ⟨z,basic.2.1 U s gs.1 x z cz,q,hq,j⟩
  · intro w hw
    obtain ⟨x,y,z,p,q,hx,_,cz,g,e,hq,j⟩ := (hm w).mp hw
    have rp := ((emb q p).mp e).2.2.1
    refine ⟨x,z,q,hx,cz,hq,?_,j⟩
    rintro a b ⟨w',hw',k'⟩
    exact (info g).2 a b ⟨w',((rp w').mp hw').1,k'⟩
  · intro x z hx cz
    obtain ⟨y,cy,_⟩ := (h.names.2.2.1 t).1 x
    obtain ⟨b,hb,ab⟩ := fib x y hx cy
    obtain ⟨a,ha⟩ := basic.2.2 U m z
    have ae (q) : E q a ↔ graphValue E m z q := by
      refine (ha q).trans ⟨And.right,fun g => ⟨?_,g⟩⟩
      obtain ⟨p,_,e⟩ := (read x y z hx cy cz q).mp g
      exact ((emb q p).mp e).1
    refine ⟨a,ae,fun q hq => ((ha q).mp hq).1,?_⟩
    rintro q q' hq hq' ne ⟨v,hv,vq,vq'⟩
    obtain ⟨p,g,e⟩ := (read x y z hx cy cz q).mp ((ae q).mp hq)
    obtain ⟨p',g',e'⟩ := (read x y z hx cy cz q').mp ((ae q').mp hq')
    obtain ⟨w,fw,_⟩ := proj.emb.1.2 v hv
    have diff : p ≠ p' := by
      rintro rfl
      exact ne ((proj.res.1.2 _ (info g).1).unique (proj.retract _ _ e) (proj.retract _ _ e'))
    exact ab.2 p p' ((hb p).mpr g) ((hb p').mpr g') diff ⟨w,proj.into v w fw,
      (proj.order _ _ _ _ fw e).mp vq,(proj.order _ _ _ _ fw e').mp vq'⟩
  intro x y z hx cy cz
  refine ⟨tailPart y,fun q => (read x y z hx cy cz q).trans ?_⟩
  refine exists_congr fun p => and_congr_right fun g => ?_
  refine ⟨fun e => ((emb q p).mp e).2.2.1,fun rp => ?_⟩
  have hp := (info g).1
  exact (emb q p).mpr ⟨(proj.onto q).mpr ⟨p,(restr p q).mpr ⟨hp,rp⟩⟩,hp,rp,tailPart y p g⟩

theorem boundedOfVerification
    (verify : Specs.JointFoundations.FND02.Iterations.verification_type.{w})
    (hd : Specs.JointFoundations.FND02.MADensity.density_type.{w}) :
    Specs.JointFoundations.FND02.MACodes.bounded_type.{w} := by
  intro A inst E C N o l k h Q S T F it P R B X st cc sm
  have res := verify E h.zf h.ac C h.valid false k Q S T F it.1 it.2.1 it.2.2.1 it.2.2.2.1
  obtain ⟨pre,top⟩ := res.pre k P R B st
  refine ⟨representAt hd h it st pre top,?_⟩
  intro n hn
  obtain ⟨i,hi,tailPart⟩ := boundedSupports h it st sm cc hn
  obtain ⟨U,V,D,si⟩ := it.2.2.1.full i (.inl hi)
  obtain ⟨ci,m,hm,desc⟩ := descendName h res hi si st cc hn tailPart
  exact ⟨i,U,V,D,m,hi,si,ci,hm,desc,fun _ list => listed list hm⟩

theorem actualOfVerification
    (verify : Specs.JointFoundations.FND02.Iterations.verification_type.{u+1})
    (hd : Specs.JointFoundations.FND02.MADensity.density_type.{u+1}) :
    Specs.JointFoundations.FND02.MACodes.actual_type.{u} :=
  actualOfBounded verify (boundedOfVerification verify hd)

open private eqReal power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Arithmetic.chooseInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02

private theorem binarySpace (h : Ground E C N o l k) :
    ∃ W z u, z ≠ u ∧ injectsInto E W k ∧ ∀ f, graphOn E f l →
      (∀ x, E x l → graphValue E f x z ∨ graphValue E f x u) → E f W := by
  let _ := interpret E
  have g := h.gch
  simp only [Core.satisfies,Core.GCH,univClause,Formula.realize_imp,existClause,
    Formula.realize_inf] at g
  specialize g l ((sizeRealize E (fun j : Option Empty => j.elim l default) v0 v0).2.2.2.mpr
    ⟨h.second.1,o,h.omega,h.second.1.1.1 o h.first.2.2.1⟩)
  obtain ⟨b,s,p⟩ := g
  have sb : isSuccessorCardinal E l b := (successorRealize E
    (fun j : Option (Option Empty) => j.elim b (fun i => i.elim l default)) v1 v0).1.mp s
  have eb := successorUnique h.zf sb h.second
  subst b
  simp only [Core.twoPower,Core.cardinalPow,existClause,Formula.realize_inf] at p
  obtain ⟨d,num,⟨_,_⟩,W,funW,card⟩ := p
  have cardW : isCardOf E W k := (sizeRealize E
    (fun j : Option (Option (Option (Option Empty))) =>
      j.elim W (fun i => i.elim d (fun a => a.elim k (fun b => b.elim l default))))
    v0 v2).2.1.mp card
  simp only [Core.numeral,Core.empty,Core.successor,existClause,univClause,Formula.realize_inf,
    Formula.realize_iff,Formula.realize_not,Formula.realize_sup,eqReal,memReal,Option.elim] at num
  obtain ⟨u,⟨z,hz,zu⟩,ud⟩ := num
  have ezu := (zu z).mpr (.inr rfl)
  refine ⟨W,z,u,fun e => hz z (e.symm ▸ ezu),(sizeInjections h.zf cardW.2.1).1,?_⟩
  simp only [Core.functionSet,Core.ball,Core.bex,univClause,Formula.realize_iff,
    Formula.realize_inf,Formula.realize_imp,existClause,realGraph,memReal,realEval,Option.elim] at funW
  intro f gf values
  refine (funW f).mpr ⟨gf,?_⟩
  intro x hx
  rcases values x hx with h0|h1
  · exact ⟨z,(ud z).mpr (.inl ezu),h0⟩
  exact ⟨u,(ud u).mpr (.inr rfl),h1⟩

local notation "↑₂" x:max => some (some x)
private theorem powerBound {L : A} (h : Ground E C N o l k)
    (sm : injectsInto E X l) (sub : ∀ n, E n L → setIncl E n X) :
    injectsInto E L k := by
  obtain ⟨W,z,u,ne,sw,all⟩ := binarySpace h
  obtain ⟨f,gf,into,inj⟩ := sm
  let code := fun n b => ∀ x, E x X → ∀ i, graphValue E f x i →
    (E x n ↔ graphValue E b i u)
  let φ : Form (Option (Option (Fin 3))) :=
    Core.ball (↑₂ 0) (univ ((Core.eval (↑₄ 1) v1 v0).imp
      ((Core.mem v1 (some v2)).iff (Core.eval v2 v0 (↑₄ 2)))))
  refine injectionTrans h.zf (Arithmetic.chooseInj h.zf h.ac L W code φ ![X,f,u] ?_ ?_ ?_) sw
  · intro n b
    let _ := interpret E
    simp only [φ,instanceRel,Core.satisfies,Core.ball,univClause,Formula.realize_imp,
      Formula.realize_iff,memReal,realEval,Option.elim]
    rfl
  · intro n hn
    let pos := fun i => ∃ x, E x n ∧ graphValue E f x i
    let bit := fun i y => (pos i ∧ y = u) ∨ (¬ pos i ∧ y = z)
    let pred : Form (Option (Option (Fin 4))) :=
      Core.bex (↑₂ 0) (Core.eval (↑₃ 1) v0 v2)
    let ψ := (pred ⊓ Core.eq v0 (↑₂ 2)) ⊔ (pred.not ⊓ Core.eq v0 (↑₂ 3))
    have real (i y) : instanceRel E ψ ![n,f,u,z] i y ↔ bit i y := by
      let _ := interpret E
      simp only [ψ,pred,instanceRel,Core.satisfies,Core.bex,existClause,Formula.realize_inf,
        Formula.realize_sup,Formula.realize_not,eqReal,memReal,realEval,Option.elim]
      rfl
    obtain ⟨b,⟨gb,hb⟩,_⟩ := exactGraph E h.zf ψ ![n,f,u,z] l (by
      intro i _
      simp only [real,bit]
      by_cases p : pos i
      · simp [p]
      simp [p])
    simp only [real] at hb
    refine ⟨b,all b gb ?_,?_⟩
    · intro i hi
      by_cases p : pos i
      · exact .inr ((hb i u).mpr ⟨hi,.inl ⟨p,rfl⟩⟩)
      exact .inl ((hb i z).mpr ⟨hi,.inr ⟨p,rfl⟩⟩)
    intro x _ i g
    refine ⟨fun hx => (hb i u).mpr ⟨into x i g,.inl ⟨⟨x,hx,g⟩,rfl⟩⟩,?_⟩
    intro v
    rcases ((hb i u).mp v).2 with ⟨⟨a,ha,j⟩,_⟩|⟨_,eq⟩
    · exact inj a x i j g ▸ ha
    exact (ne eq.symm).elim
  intro a b c ha hb ca cb
  apply extSet h.zf
  intro x
  by_cases hx : E x X
  · obtain ⟨i,g,_⟩ := gf.1.2 x hx
    exact (ca x hx i g).trans (cb x hx i g).symm
  exact iff_of_false (fun t => hx (sub a ha x t)) (fun t => hx (sub b hb x t))

private theorem niceCollection {D t : A} (h : Ground E C N o l k)
    (sm : injectsInto E X l) (rt : isRestriction E T i t) (ht : E t P)
    (hd : ∀ p, E p D ↔ E p P ∧ Core.MADensity.resolved E N T l p) :
    ∃ L Y, (∀ n, E n L ↔ nice E N T l i P R X n) ∧ injectsInto E Y l ∧
      ∀ n, E n L → ∀ w, E w n → ∃ y p, E y Y ∧ E p D ∧ kuratowski E y p w := by
  obtain ⟨a,ca,_⟩ := (h.names.2.2.1 t).1 X
  obtain ⟨Y,hy,_⟩ := existsDomain E h.zf a
  have dom (y) : E y Y ↔ ∃ x, E x X ∧ check E N t x y := by
    refine (hy y).trans ?_
    constructor
    · rintro ⟨p,w,hw,j⟩
      obtain ⟨x,hx,z,cz,kz⟩ := ((h.names.2.2.1 t).2 X a ca w).mp hw
      obtain ⟨rfl,rfl⟩ := Arithmetic.coords h.zf j kz
      exact ⟨x,hx,cz⟩
    rintro ⟨x,hx,cy⟩
    obtain ⟨w,j,_⟩ := pairExists E h.zf y t
    exact ⟨t,w,((h.names.2.2.1 t).2 X a ca w).mpr ⟨x,hx,y,cy,j⟩,j⟩
  have sy : injectsInto E Y l := by
    refine injectionTrans h.zf (Arithmetic.chooseInj h.zf h.ac Y X
      (fun y x => check E N t x y) (useOne N.checkF (↑₂ (0 : Fin 1)) v0 v1)
      (fun _ => t) (fun _ _ => oneReal _ _ _ _ _) (fun y => (dom y).mp) ?_) sm
    exact fun _ _ x _ _ => ((h.names.2.2.1 t).1 x).unique
  obtain ⟨b,hb,_⟩ := existsProduct E h.zf Y D
  obtain ⟨W,hw⟩ := power h.zf b
  obtain ⟨L,hl⟩ := cut h.zf W (NiceProof.independent E P R)
    (NiceProof.indF (some (0 : Fin 2)) (some 1) v0) ![P,R]
    (fun _ => NiceProof.indReal _ _ _ _)
  have entries {n} (hn : E n L) (w) (e : E w n) := (hb w).mp ((hw n).mp ((hl n).mp hn).1 w e)
  refine ⟨L,Y,?_,sy,?_⟩
  · intro n
    constructor
    · intro hn
      have basic := NiceProof.basicProof h.zf (evaluate h.zf h.names)
      have data (w) (e : E w n) : ∃ x y p, E x X ∧ check E N t x y ∧ E p P ∧
          Core.MADensity.resolved E N T l p ∧ kuratowski E y p w := by
        obtain ⟨y,hy,p,hp,j⟩ := entries hn w e
        obtain ⟨x,hx,cy⟩ := (dom y).mp hy
        exact ⟨x,y,p,hx,cy,((hd p).mp hp).1,((hd p).mp hp).2,j⟩
      refine ⟨(h.names.1 P n).mp ((h.names.2.1 P n).mpr ?_),t,rt,data,?_⟩
      · intro w e
        obtain ⟨x,y,p,_,cy,hp,_,j⟩ := data w e
        exact ⟨y,basic.2.1 P t ht x y cy,p,hp,j⟩
      intro x y hx cy
      obtain ⟨c,hc⟩ := basic.2.2 P n y
      refine ⟨c,fun p => (hc p).trans ⟨And.right,fun g => ⟨?_,g⟩⟩,
        fun p e => ((hc p).mp e).1,fun p q ep eq ne co =>
          ne (((hl n).mp hn).2 y p q ((hc p).mp ep).2 ((hc q).mp eq).2 co)⟩
      obtain ⟨w,e,j⟩ := g
      obtain ⟨_,_,_,_,_,hp,_,kp⟩ := data w e
      obtain ⟨rfl,rfl⟩ := Arithmetic.coords h.zf j kp
      exact hp
    rintro ⟨_,s,rs,ent,fib⟩
    have eq := (existsRestriction E h.zf T i).unique rs rt
    subst s
    refine (hl n).mpr ⟨(hw n).mpr ?_,?_⟩
    · intro w e
      obtain ⟨x,y,p,hx,cy,hp,lit,j⟩ := ent w e
      exact (hb w).mpr ⟨y,(dom y).mpr ⟨x,hx,cy⟩,p,(hd p).mpr ⟨hp,lit⟩,j⟩
    rintro y p q ⟨w,e,j⟩ g co
    obtain ⟨x,_,_,hx,cy,_,_,kp⟩ := ent w e
    obtain ⟨rfl,rfl⟩ := Arithmetic.coords h.zf j kp
    obtain ⟨c,hc,ac⟩ := fib x y hx cy
    exact Classical.byContradiction fun ne => ac.2 p q ((hc p).mpr ⟨w,e,j⟩) ((hc q).mpr g) ne co
  intro n hn w e
  obtain ⟨y,hy,p,hp,j⟩ := entries hn w e
  exact ⟨y,p,hy,hp,j⟩

open private smallJoin from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAReduction
open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

private theorem countRows {D Y L f : A} (h : Ground E C N o l k)
    (sy : injectsInto E Y l) (gf : graphOn E f D)
    (inj : ∀ p q j, graphValue E f p j → graphValue E f q j → p = q)
    (entries : ∀ n, E n L → ∀ w, E w n → ∃ y p, E y Y ∧ E p D ∧ kuratowski E y p w)
    (cover : ∀ n, E n L → ∃ j, E j k ∧
      ∀ y p, graphValue E n y p → ∀ b, graphValue E f p b → E b j) :
    injectsInto E L k := by
  let row := fun j n => ∀ y p, graphValue E n y p → ∀ b, graphValue E f p b → E b j
  let rowF := fun {α : Type} (j n g : α) =>
    univ (univ ((Core.eval (↑₂ n) v1 v0).imp
      (univ ((Core.eval (↑₃ g) v1 v0).imp (Core.mem v0 (↑₃ j))))))
  have real {α : Type} (j n g : α) (v : α → A) :
      @Formula.Realize JointFoundations.FND02.L A (interpret E) α (rowF j n g) v ↔
        ∀ y p, graphValue E (v n) y p → ∀ b, graphValue E (v g) p b → E b (v j) := by
    let _ := interpret E
    simp only [rowF,univClause,Formula.realize_imp,memReal,realEval,Option.elim]
  let φ : Form (Option (Option (Fin 2))) :=
    univ ((Core.mem v0 v1).iff (Core.mem v0 (↑₃ 0) ⊓ rowF v2 v0 (↑₃ 1)))
  have ol := h.second.1.1.1 o h.first.2.2.1
  have ok := (successorRegularity E h.zf h.ac l k o h.second h.omega ol).1
  have idk : injectsInto E k k := inclusionInjection h.zf fun _ e => e
  obtain ⟨U,hu,su⟩ := smallFamily h h.second.2.1 ok idk (fun j n => E n L ∧ row j n)
    φ ![L,f] (by
      intro j b
      let _ := interpret E
      simp only [φ,instanceRel,Core.satisfies,univClause,Formula.realize_iff,Formula.realize_inf,
        memReal,real,Option.elim]
      rfl) (by
      intro j hj
      obtain ⟨B,hB⟩ := cut h.zf L (row j) (rowF (some (0 : Fin 2)) v0 (some 1)) ![j,f]
        (fun _ => real _ _ _ _)
      obtain ⟨d,hd⟩ := cut h.zf D (fun p => ∃ b, E b j ∧ graphValue E f p b)
        (Core.bex (some (0 : Fin 2)) (Core.eval (↑₂ 1) v1 v0)) ![j,f] (by
          intro p
          let _ := interpret E
          simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
          rfl)
      have sd : injectsInto E d j := by
        refine Arithmetic.chooseInj h.zf h.ac d j (graphValue E f)
          (Core.eval (↑₂ (0 : Fin 1)) v1 v0) (fun _ => f) (fun _ _ => realEval _ _ _ _)
          (fun p hp => ((hd p).mp hp).2) (fun p q b _ _ => inj p q b)
      have jl := (((successorBounds E h.zf l k h.second).2.2 j).mp hj).2
      obtain ⟨c,hc,sc⟩ := smallJoin h.zf h.ac h.omega h.first sy (injectionTrans h.zf sd jl)
      obtain ⟨a,ha,_⟩ := existsProduct E h.zf c c
      obtain ⟨t,ht,ct⟩ := infiniteSquare E h.zf h.ac l o h.second.1 h.omega ol
      have sa := injectionTrans h.zf (Arithmetic.squareMap h.zf ha ht sc)
        (sizeInjections h.zf ct.2.1).1
      refine ⟨B,hB,powerBound h sa ?_⟩
      intro n hn w hw
      obtain ⟨nl,r⟩ := (hB n).mp hn
      obtain ⟨y,p,hy,hp,pair⟩ := entries n nl w hw
      obtain ⟨b,g,_⟩ := gf.1.2 p hp
      have pd := (hd p).mpr ⟨hp,b,r y p ⟨w,hw,pair⟩ b g,g⟩
      exact (ha w).mpr ⟨y,(hc y).mpr (.inl hy),p,(hc p).mpr (.inr pd),pair⟩)
  refine injectionTrans h.zf (inclusionInjection h.zf ?_) su
  intro n hn
  obtain ⟨j,hj,r⟩ := cover n hn
  exact (hu n).mpr ⟨j,hj,hn,r⟩

open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
private theorem enumerateSet {L : A} (h : Ground E C N o l k)
    (ne : ∃ n, E n L) (sm : injectsInto E L k) :
    ∃ f, graphOn E f k ∧ isRange E f L := by
  obtain ⟨g,gg,into,inj⟩ := sm
  let r := fun j n => ∀ x, graphValue E g x j → x = n
  obtain ⟨f,gf,hf⟩ := Arithmetic.uniform h.zf h.ac k L r
    (univ ((Core.eval (↑₃ (0 : Fin 1)) v0 v2).imp (Core.eq v0 v1))) (fun _ => g) (by
      intro j n
      let _ := interpret E
      simp only [Core.satisfies,instanceRel,univClause,Formula.realize_imp,realEval,eqReal,Option.elim]
      rfl) (by
        intro j _
        by_cases e : ∃ n, graphValue E g n j
        · obtain ⟨n,en⟩ := e
          exact ⟨n,(gg.1.1 n).mpr ⟨j,en⟩,fun x ex => inj x n j ex en⟩
        obtain ⟨n,hn⟩ := ne
        exact ⟨n,hn,fun x ex => (e ⟨x,ex⟩).elim⟩)
  refine ⟨f,gf,fun n => ⟨?_,fun ⟨j,e⟩ => (hf j n e).1⟩⟩
  intro hn
  obtain ⟨j,e,_⟩ := gg.1.2 n hn
  obtain ⟨x,v,_⟩ := gf.1.2 j (into n j e)
  exact ⟨j,(hf j x v).2 n e ▸ v⟩

theorem listAt {D : A} (h : Ground E C N o l k) (cc : ccc E P R)
    (sm : injectsInto E X l) (sd : injectsInto E D k)
    (hd : ∀ p, E p D ↔ E p P ∧ Core.MADensity.resolved E N T l p)
    (top : ∃ t, greatest E P R t ∧ isRestriction E T i t) :
    ∃ f, listing E N T l k i P R X f := by
  obtain ⟨t,gt,rt⟩ := top
  obtain ⟨L,Y,hl,sy,entries⟩ := niceCollection h sm rt gt.1 hd
  obtain ⟨g,gg,into,inj⟩ := sd
  have bound : injectsInto E L k := by
    refine countRows h sy gg inj entries ?_
    intro n hn
    have niceN := (hl n).mp hn
    obtain ⟨U,hu,su,_⟩ := smallConditions h sm cc niceN
    obtain ⟨J,hj⟩ := cut h.zf k (fun j => ∃ p, E p U ∧ graphValue E g p j)
      (Core.bex (some (0 : Fin 2)) (Core.eval (↑₂ 1) v0 v1)) ![U,g] (by
        intro j
        let _ := interpret E
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
        rfl)
    have sj : injectsInto E J U := smallImage h.zf h.ac gg fun j e => ((hj j).mp e).2
    obtain ⟨j,jk,bd⟩ := boundedSmall h (fun b e => ((hj b).mp e).1) (injectionTrans h.zf sj su)
    exact ⟨j,jk,fun y p e b v => bd b ((hj b).mpr ⟨into p b v,p,(hu p).mpr ⟨y,e⟩,v⟩)⟩
  obtain ⟨z,_,vz⟩ := h.omega.1.1
  have nz : nice E N T l i P R X z := by
    refine ⟨(h.names.1 P z).mp ((h.names.2.1 P z).mpr fun w e => (vz w e).elim),
      t,rt,fun w e => (vz w e).elim,?_⟩
    intro x y _ _
    exact ⟨z,fun p => iff_of_false (vz p) (fun ⟨w,e,_⟩ => vz w e),
      fun p e => (vz p e).elim,fun p _ e => (vz p e).elim⟩
  obtain ⟨f,gf,rf⟩ := enumerateSet h ⟨z,(hl z).mpr nz⟩ bound
  exact ⟨f,gf,L,rf,bound,hl⟩

theorem countAt (hd : Specs.JointFoundations.FND02.MADensity.density_type.{w})
    (h : Ground E C N o l k) (it : iteration E C N l a Q S T F)
    (st : stage E F i P R B) (le : setIncl E i k) (cc : ccc E P R)
    (sm : injectsInto E X l) (pre : isPreorder E P R)
    (top : ∃ t, greatest E P R t ∧ isRestriction E T i t) :
    (∃ f, listing E N T l k i P R X f) ∧ represents E C N T l i P R X := by
  obtain ⟨D,hdD,_,size⟩ := literalDense hd h it st
  have sd := size k h.second.2.1 (inclusionInjection h.zf le)
    (inclusionInjection h.zf (h.second.2.1.1.1 l h.second.2.2.1))
  exact ⟨listAt h cc sm sd hdD top,representAt hd h it st pre top⟩

theorem stageOfVerification
    (verify : Specs.JointFoundations.FND02.Iterations.verification_type.{w})
    (hd : Specs.JointFoundations.FND02.MADensity.density_type.{w}) :
    Specs.JointFoundations.FND02.MACodes.stage_type.{w} := by
  intro A inst E C N o l k h a Q S T F it i P R B X st hi cc sm
  have res := verify E h.zf h.ac C h.valid false a Q S T F it.1 it.2.1 it.2.2.1 it.2.2.2.1
  obtain ⟨pre,top⟩ := res.pre i P R B st
  exact countAt hd h it st (h.second.2.1.1.1 i hi) cc sm pre top

theorem realsOfVerification
    (verify : Specs.JointFoundations.FND02.Iterations.verification_type.{w})
    (hd : Specs.JointFoundations.FND02.MADensity.density_type.{w}) :
    Specs.JointFoundations.FND02.MACodes.reals_type.{w} := by
  intro A inst E C N o l k h Q S T F it P R B st cc
  have res := verify E h.zf h.ac C h.valid false k Q S T F it.1 it.2.1 it.2.2.1 it.2.2.2.1
  obtain ⟨pre,top⟩ := res.pre k P R B st
  exact countAt hd h it st (fun _ => id) cc
    (inclusionInjection h.zf (h.second.1.1.1 o h.first.2.2.1)) pre top

theorem stageNames : Specs.JointFoundations.FND02.MACodes.stage_type.{w} :=
  stageOfVerification JointFoundations.FND02.Iterations.verification.{w}
    JointFoundations.FND02.MADensity.density.{w}

theorem combined : Specs.JointFoundations.FND02.MACodes.combined_type.{w} := by
  intro A inst E C N o l k h z u hz hu
  obtain ⟨Y,X,hy,hx,card,codes⟩ :=
    JointFoundations.FND02.Reduction.coding E h.zf h.ac o l z u h.omega h.first hz hu
  have sm := (sizeInjections h.zf card.2.1).1
  refine ⟨Y,X,hy,hx,sm,codes,?_⟩
  intro a Q S T F it i P R B st hi cc
  exact stageNames E C N o l k h a Q S T F it i P R B X st hi cc sm

theorem bounded : Specs.JointFoundations.FND02.MACodes.bounded_type.{w} :=
  boundedOfVerification JointFoundations.FND02.Iterations.verification.{w}
    JointFoundations.FND02.MADensity.density.{w}

theorem reals : Specs.JointFoundations.FND02.MACodes.reals_type.{w} :=
  realsOfVerification JointFoundations.FND02.Iterations.verification.{w}
    JointFoundations.FND02.MADensity.density.{w}

theorem actual : Specs.JointFoundations.FND02.MACodes.actual_type.{u} :=
  actualOfVerification JointFoundations.FND02.Iterations.verification.{u+1}
    JointFoundations.FND02.MADensity.density.{u+1}

end JointFoundations.FND02.MACodes
