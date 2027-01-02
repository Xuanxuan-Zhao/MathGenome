import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Products
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Forcing
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open private inclLift from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceAtomic
open private child extensionSubset treeTruth agree pairEq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceTruth
open private groundModel hull reflectSentences witness Test from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Forcing
open private relation projections recover trim extend minimal firstIn secondIn joinIn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D03_03
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

universe u
namespace PC2D1.FND06.Products
set_option maxHeartbeats 1000000

theorem library : Expected.library.{u} := ⟨D03.product,D03.iteration,TwoStep.ground⟩

variable {W : Set ZFSet.{u}} {P R Q S f : W} {G K : ZFSet.{u}}
local notation "E" => rel W

private theorem internal (tr : Core.transitiveClass Vmem W) (g : generic W P.val R.val G) :
    Core.Forcing.genericOver E P R (traceG W G) := by
  have l := inclLift tr
  have inside (p : ZFSet.{u}) (hp : p ∈ G) : p ∈ W := tr _ _ (g.1.1 _ hp) P.property
  refine ⟨⟨fun p hp => g.1.1 _ hp,?_,?_,?_⟩,?_⟩
  · obtain ⟨p,hp⟩ := g.1.2.1
    exact ⟨⟨p,inside p hp⟩,hp⟩
  · intro p hp q hq k
    exact g.1.2.2.1 _ hp _ hq ((l.graph ..).mp k)
  · intro p hp q hq
    obtain ⟨r,hr,a,b⟩ := g.1.2.2.2 _ hp _ hq
    exact ⟨⟨r,inside r hr⟩,hr,(l.graph ..).mpr a,(l.graph ..).mpr b⟩
  intro D hd
  obtain ⟨p,hp,pd⟩ := g.2 D.val D.property ⟨fun q hq =>
    hd.1 ⟨q,tr _ _ hq D.property⟩ hq,by
      intro q hq
      obtain ⟨r,hr,k⟩ := hd.2 ⟨q,tr _ _ hq P.property⟩ hq
      exact ⟨r.val,hr,(l.graph ..).mp k⟩⟩
  exact ⟨⟨p,inside p hp⟩,hp,pd⟩

private theorem packG (tr : Core.transitiveClass Vmem W) {A : Set W}
    (g : Core.Forcing.genericOver E P R A) :
    ∃ G, generic W P.val R.val G ∧ traceG W G = A := by
  let G := ZFSet.sep (fun x => ∃ p ∈ A, p.val = x) P.val
  have eq (p : W) : p.val ∈ G ↔ p ∈ A := by
    unfold G
    rw [ZFSet.mem_sep]
    exact ⟨fun ⟨_,q,h,e⟩ => Subtype.ext e ▸ h, fun h => ⟨g.1.1 _ h,p,h,rfl⟩⟩
  have get {x} (hx : x ∈ G) : ∃ p ∈ A, p.val = x := (ZFSet.mem_sep.mp hx).2
  have l := inclLift tr
  refine ⟨G,⟨⟨fun _ h => (ZFSet.mem_sep.mp h).1,?_,?_,?_⟩,?_⟩,Set.ext eq⟩
  · obtain ⟨p,h⟩ := g.1.2.1
    exact ⟨p.val,(eq p).mpr h⟩
  · intro x hx y hy a
    obtain ⟨p,h,rfl⟩ := get hx
    let q : W := ⟨y,tr _ _ hy P.property⟩
    exact (eq q).mpr (g.1.2.2.1 _ h _ hy ((l.graph ..).mpr a))
  · intro x hx y hy
    obtain ⟨p,h,rfl⟩ := get hx
    obtain ⟨q,k,rfl⟩ := get hy
    obtain ⟨r,hr,a,b⟩ := g.1.2.2.2 _ h _ k
    exact ⟨r.val,(eq r).mpr hr,(l.graph ..).mp a,(l.graph ..).mp b⟩
  intro D hd d
  obtain ⟨p,h,k⟩ := g.2 ⟨D,hd⟩ ⟨fun _ h => d.1 _ h,by
    intro x hx
    obtain ⟨r,hr,b⟩ := d.2 _ hx
    exact ⟨⟨r,tr _ _ hr hd⟩,hr,(l.graph ..).mpr b⟩⟩
  exact ⟨p.val,(eq p).mpr h,k⟩

variable [Nonempty W]
theorem denseEmbedding : Expected.denseEmbedding.{u} := by
  intro W _ h P R Q S f emb
  obtain ⟨tr,m⟩ := groundZF W h
  obtain ⟨_,_,d⟩ := Dense.ground.{u+1}
  obtain ⟨fw,bw,g,ig,_⟩ := d _ m _ _ _ _ _ emb
  obtain ⟨r,_,rev⟩ := relation m Q P (fun a b => graphValue (rel W) f b a)
    (k := 1) (Core.eval (some (some 0)) none (some none)) ![f] (by
      intro a b
      let _ := Core.interpret (rel W)
      exact realEval ..)
  have same (G K) (u : traceG W K = Dense.upward (rel W) Q S f (traceG W G))
      (v : traceG W G = Reduction.back (rel W) f (traceG W K))
      (k : generic W Q.val S.val K) :
      extension W P.val G = extension W Q.val K := by
    refine Set.Subset.antisymm (extensionSubset h P Q r G K ?_) (extensionSubset h Q P g K G ?_)
    · intro p hp
      change p ∈ traceG W G ↔ _
      rw [v]
      constructor
      · rintro ⟨q,hq,b⟩
        exact ⟨q,k.1.1 _ hq,(rev ..).mpr ⟨emb.dst b,hp,b⟩,hq⟩
      rintro ⟨q,_,a,b⟩
      exact ⟨q,b,((rev ..).mp a).2.2⟩
    intro q hq
    change q ∈ traceG W K ↔ _
    rw [u]
    constructor
    · rintro ⟨_,p,hp,a,x,y⟩
      exact ⟨p,(emb.fn.1.1 p).mpr ⟨_,x⟩,(ig ..).mpr ⟨hq,a,x,y⟩,hp⟩
    rintro ⟨p,_,a,b⟩
    exact ⟨hq,p,b,((ig ..).mp a).2⟩
  constructor
  · intro G g
    obtain ⟨a,b⟩ := fw _ (internal (P := P) (R := R) tr g)
    obtain ⟨K,k,u⟩ := packG tr a
    have v : traceG W G = Reduction.back (rel W) f (traceG W K) := by rw [u,b]
    exact ⟨K,g,k,u,v,same G K u v k⟩
  intro K k
  obtain ⟨a,b⟩ := bw _ (internal (P := Q) (R := S) tr k)
  obtain ⟨G,g,v⟩ := packG tr a
  have u : traceG W K = Dense.upward (rel W) Q S f (traceG W G) := by rw [v,b]
  exact ⟨G,g,k,u,v,same G K u v k⟩

open FirstOrder.Language
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))

private theorem unionGraph (h : ground W) (D U : W) :
    ∃ f, (∀ z, E z f → ∃ a, E a D ∧ ∃ b, E b U ∧ kuratowski E a b z) ∧
      ∀ a b, graphValue E f a b ↔ E a D ∧ E b U ∧
        ∃ x y : W, kuratowski E x y a ∧ b.val = x.val ∪ y.val := by
  obtain ⟨tr,m⟩ := groundZF W h
  apply relation m D U _ (k := 0) (Core.exist (Core.exist (Core.pair v1 v0 v3 ⊓
    Core.exactSet (Core.mem v0 v2 ⊔ Core.mem v0 v1) v2))) Fin.elim0
  intro a b
  let _ := Core.interpret E
  simp only [Core.satisfies,existClause,Formula.realize_inf,pairReal,Core.exactSet,
    univClause,Formula.realize_iff,Formula.realize_sup,memReal,Option.elim]
  refine exists_congr fun x => exists_congr fun y => and_congr_right' ?_
  constructor
  · intro e
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_union]
    constructor
    · exact fun hz => (e ⟨z,tr _ _ hz b.property⟩).mp hz
    · rintro (hz|hz)
      · exact (e ⟨z,tr _ _ hz x.property⟩).mpr (.inl hz)
      exact (e ⟨z,tr _ _ hz y.property⟩).mpr (.inr hz)
  intro e z
  change z.val ∈ b.val ↔ z.val ∈ x.val ∨ z.val ∈ y.val
  rw [e,ZFSet.mem_union]

theorem grouping : Expected.grouping.{u} := by
  intro W _ h idx allowed le A B dis P R Q S D T U V l r all prod pre
  obtain ⟨tr,m⟩ := groundZF W h
  have cross {x y : ZFSet.{u}} (hx : x ∈ P.val) (hy : y ∈ Q.val)
      {i j} (hi : i ∈ x) (hj : j ∈ y) (e : idx i = idx j) : False :=
    Set.disjoint_left.mp dis (((l.1 x).mp hx).2.1 i hi).2
      (e.symm ▸ (((r.1 y).mp hy).2.1 j hj).2)
  have merge {x y : ZFSet.{u}} (hx : x ∈ P.val) (hy : y ∈ Q.val) :
      x ∪ y ∈ U.val := by
    obtain ⟨xf,xa,xi⟩ := (l.1 x).mp hx
    obtain ⟨yf,ya,yi⟩ := (r.1 y).mp hy
    refine (all.1 _).mpr ⟨(xf.union yf).subset (fun _ e => ZFSet.mem_union.mp e),?_,?_⟩
    · intro i hi
      rcases ZFSet.mem_union.mp hi with a|b
      · exact ⟨(xa i a).1,.inl (xa i a).2⟩
      exact ⟨(ya i b).1,.inr (ya i b).2⟩
    intro i hi j hj e
    rcases ZFSet.mem_union.mp hi with a|a <;> rcases ZFSet.mem_union.mp hj with b|b
    · exact xi a b e
    · exact (cross hx hy a b e).elim
    · exact (cross hx hy b a e.symm).elim
    exact yi a b e
  obtain ⟨f,hf,g⟩ := unionGraph h D U
  have info {a x y} (ha : rel W a D) (k : kuratowski (rel W) x y a) :
      rel W x P ∧ rel W y Q := by
    obtain ⟨s,hs,t,ht,j⟩ := (prod.1 a).mp ha
    obtain ⟨rfl,rfl⟩ := (pairEquality _ m _ _ _ _ _ _ k j).mp rfl
    exact ⟨hs,ht⟩
  have total (a) (ha : rel W a D) : ∃! b, graphValue (rel W) f a b := by
    obtain ⟨x,hx,y,hy,k⟩ := (prod.1 a).mp ha
    have hu := merge hx hy
    let b : W := ⟨_,tr _ _ hu U.property⟩
    refine ⟨b,(g ..).mpr ⟨ha,hu,x,y,k,rfl⟩,?_⟩
    intro c hc
    obtain ⟨_,_,s,t,j,e⟩ := (g ..).mp hc
    obtain ⟨rfl,rfl⟩ := (pairEquality _ m _ _ _ _ _ _ k j).mp rfl
    exact Subtype.ext e
  refine ⟨f,⟨prod.2.1,pre,⟨⟨fun a => ⟨fun ha => (total a ha).exists,
    fun ⟨_,e⟩ => ((g ..).mp e).1⟩,total⟩,?_⟩,fun e => ((g ..).mp e).2.1,?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨a,ha,b,_,k⟩ := hf z hz
    exact ⟨a,ha,b,k⟩
  · intro a b c d ab cd
    obtain ⟨ha,hb,x,y,k,e⟩ := (g ..).mp ab
    obtain ⟨hc,hd,z,w,j,t⟩ := (g ..).mp cd
    obtain ⟨hx,hy⟩ := info ha k
    obtain ⟨hz,hw⟩ := info hc j
    change graphValue _ T a c ↔ graphValue _ V b d
    rw [prod.2.2 _ _ _ _ _ _ ha hc k j, l.2 _ _ hx hz, r.2 _ _ hy hw, all.2 _ _ hb hd,e,t]
    constructor
    · rintro ⟨s,u⟩ i hi
      rcases ZFSet.mem_union.mp hi with hi|hi
      · obtain ⟨v,hv,q⟩ := s i hi
        exact ⟨v,ZFSet.mem_union.mpr (.inl hv),q⟩
      obtain ⟨v,hv,q⟩ := u i hi
      exact ⟨v,ZFSet.mem_union.mpr (.inr hv),q⟩
    intro s
    constructor
    · intro i hi
      obtain ⟨v,hv,q,o⟩ := s i (ZFSet.mem_union.mpr (.inl hi))
      exact ⟨v,(ZFSet.mem_union.mp hv).resolve_right (fun b => cross hz hy hi b q.symm),q,o⟩
    intro i hi
    obtain ⟨v,hv,q,o⟩ := s i (ZFSet.mem_union.mpr (.inr hi))
    exact ⟨v,(ZFSet.mem_union.mp hv).resolve_left (fun b => cross hx hw b hi q),q,o⟩
  · intro b hb
    obtain ⟨fin,ok,inj⟩ := (all.1 b.val).mp hb
    let part (C : Set ZFSet.{u}) := ZFSet.sep (fun i => idx i ∈ C) b.val
    have sub (C) : (part C).toSet ⊆ b.val.toSet := fun _ h => (ZFSet.mem_sep.mp h).1
    have hx : part A ∈ P.val := (l.1 _).mpr ⟨fin.subset (sub A),fun i hi =>
      ⟨(ok i (sub A hi)).1,(ZFSet.mem_sep.mp hi).2⟩,inj.mono (sub A)⟩
    have hy : part B ∈ Q.val := (r.1 _).mpr ⟨fin.subset (sub B),fun i hi =>
      ⟨(ok i (sub B hi)).1,(ZFSet.mem_sep.mp hi).2⟩,inj.mono (sub B)⟩
    let x : W := ⟨_,tr _ _ hx P.property⟩
    let y : W := ⟨_,tr _ _ hy Q.property⟩
    obtain ⟨a,k,_⟩ := pairExists _ m x y
    refine ⟨a,b,(g ..).mpr ⟨(prod.1 _).mpr ⟨x,hx,y,hy,k⟩,hb,x,y,k,?_⟩,pre.2.2.1 _ hb⟩
    apply ZFSet.ext
    intro i
    change i ∈ b.val ↔ i ∈ part A ∪ part B
    simp only [part,ZFSet.mem_union,ZFSet.mem_sep,← and_or_left]
    exact ⟨fun hi => ⟨hi,(ok i hi).2⟩,And.left⟩
  intro a b
  rw [g]
  refine ⟨fun e => ⟨e.1,e.2.2⟩,?_⟩
  rintro ⟨ha,x,y,k,e⟩
  obtain ⟨hx,hy⟩ := info ha k
  exact ⟨ha,show b.val ∈ U.val by rw [e]; exact merge hx hy,x,y,k,e⟩

variable {C : Atomic.Codes} {o t B I J : W} {H : ZFSet.{u}}
open Core.TwoStep
local notation "X" => extension W P.val G

private theorem dataFor (h : forcing W P.val R.val o.val) (hc : Programs.{u} C) :
    TwoStep.Data E C P R := by
  have m := (groundZF W h.1).2
  have a := (groundModel W h.1).2 Core.choiceAx (Set.mem_insert ..)
  have p := preorder W P R o.val h
  have l := hc.choose_spec.choose_spec _ m P R
  exact ⟨m,a,p,l.2.1,(l.2.2 p).1,(l.2.2 p).2.2⟩

private theorem viewFor (h : forcing W P.val R.val o.val) (hc : Programs.{u} C)
    (g : generic W P.val R.val G) :
    ∃ v : W → X, (∀ x, Names.isName E P x → ∀ y, valuation G x.val y ↔ (v x).val = y) ∧
      TwoStep.View E C P R (traceG W G) (rel X) v := by
  classical
  obtain ⟨tr,m⟩ := groundZF W h.1
  have L := inclLift tr
  have law := API.nameLaws.2.2.2.2.1 G
  have inside := (Forcing.preservation W _ _ _ G h g).2.2.1
  have ex (x : W) : ∃ y : X, Names.isName E P x → valuation G x.val y.val := by
    by_cases n : Names.isName E P x
    · obtain ⟨y,e,_⟩ := law.1 x.val
      exact ⟨⟨y,x.val,x.property,(agree h.1 P x).mp n,e⟩,fun _ => e⟩
    exact ⟨⟨G,inside⟩,fun e => (n e).elim⟩
  choose v hv using ex
  have ev (x : W) (n : Names.isName E P x) (y) : valuation G x.val y ↔ (v x).val = y :=
    ⟨fun e => (law.1 _).unique (hv x n) e,fun e => e ▸ hv x n⟩
  refine ⟨v,ev,internal (P := P) (R := R) tr g,?_,?_,?_⟩
  · intro y
    obtain ⟨x,hx,n,e⟩ := y.property
    have a := (agree h.1 P ⟨x,hx⟩).mpr n
    exact ⟨_,a,Subtype.ext ((ev _ a _).mp e)⟩
  · intro x n y
    refine (law.2 _ _ (hv x n) y.val).trans ?_
    constructor
    · rintro ⟨z,⟨p,hp,k⟩,e⟩
      obtain ⟨z,p,rfl,rfl,b⟩ := L.graphDown (z := x) k
      exact ⟨p,hp,z,b,Subtype.ext ((ev z (child m n b).1 _).mp e)⟩
    rintro ⟨p,hp,z,b,rfl⟩
    exact ⟨z.val,⟨p.val,hp,(L.graph ..).mp b⟩,hv z (child m n b).1⟩
  intro α n a b ha hb φ
  exact treeTruth (P := P) (R := R) h g hc a (v ∘ a)
    (fun i => ⟨(agree h.1 P _).mp (ha i),hv _ (ha i)⟩) φ b (v ∘ b)
    (fun i => ⟨(agree h.1 P _).mp (hb i),hv _ (hb i)⟩)


omit [Nonempty W] in
private theorem smallGround (w : ground W) (s : ZFSet.{u}) :
    ∃ M : ZFSet.{u}, M.toSet ⊆ W ∧ (∀ x ∈ s, x ∈ W → x ∈ M) ∧
      Core.Omega.transSet Vmem M ∧ ∀ [Nonempty ↥M], modelsZF (rel M.toSet) := by
  obtain ⟨D,sub,tr,cl⟩ := hull Test (witness W) s
  obtain ⟨tw,aw⟩ := groundModel W w
  let M := ZFSet.sep (fun x => x ∈ W) D
  have hm (x) : x ∈ M ↔ x ∈ D ∧ x ∈ W := ZFSet.mem_sep
  refine ⟨M,fun x hx => ((hm x).mp hx).2,fun x hx e => (hm x).mpr ⟨sub hx,e⟩,?_,?_⟩
  · intro a ha x hx
    obtain ⟨b,c⟩ := (hm a).mp ha
    exact (hm _).mpr ⟨tr _ b _ hx,tw _ _ hx c⟩
  intro _ σ hs
  exact (reflectSentences W D cl M hm σ).mpr (aw σ (Set.mem_insert_of_mem _ hs))

omit [Nonempty W] in
private theorem restrictPre {M : ZFSet.{u}} (tr : Core.transitiveClass Vmem W)
    (tm : Core.Omega.transSet Vmem M) (p : P.val ∈ M) (r : R.val ∈ M)
    (pre : Core.Forcing.isPreorder E P R) (top : Core.Forcing.greatest E P R o) :
    let a : ↥M := ⟨P.val,p⟩
    let b : ↥M := ⟨R.val,r⟩
    Core.Forcing.isPreorder (rel M.toSet) a b ∧
    Core.Forcing.greatest (rel M.toSet) a b ⟨o.val,tm _ p _ top.1⟩ := by
  have l := inclLift tr
  have n := inclLift (W := M.toSet) (fun x a hx ha => tm a ha x hx)
  let up (x : ↥M) (h : x.val ∈ P.val) : W := ⟨x.val,tr _ _ h P.property⟩
  refine ⟨⟨⟨⟨o.val,tm _ p _ top.1⟩,top.1⟩,?_,?_,?_⟩,top.1,?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,k⟩ := pre.2.1 ⟨z.val,tr _ _ hz R.property⟩ hz
    exact ⟨⟨x.val,tm _ p _ hx⟩,hx,⟨y.val,tm _ p _ hy⟩,hy,(n.pair ..).mpr ((l.pair ..).mp k)⟩
  · intro x hx
    exact (n.graph ..).mpr ((l.graph ..).mp (pre.2.2.1 (up x hx) hx))
  · intro x y z hx hy hz a b
    exact (n.graph ..).mpr ((l.graph ..).mp (pre.2.2.2 (up x hx) (up y hy) (up z hz)
      hx hy hz ((l.graph ..).mpr ((n.graph ..).mp a)) ((l.graph ..).mpr ((n.graph ..).mp b))))
  intro x hx
  exact (n.graph ..).mpr ((l.graph ..).mp (top.2 (up x hx) hx))

omit [Nonempty W] in
private theorem localExt {M : ZFSet.{u}} [Nonempty ↥M] (tr : Core.transitiveClass Vmem W)
    (tm : Core.Omega.transSet Vmem M) (m : modelsZF (rel M.toSet)) (sub : M.toSet ⊆ W)
    (p : P.val ∈ M) (r : R.val ∈ M) (pre : Core.Forcing.isPreorder E P R)
    (top : Core.Forcing.greatest E P R o) (g : generic W P.val R.val G) :
    ∃ Z : ZFSet.{u}, Preservation.Ext codes.{u} M P.val G Z ∧
      Z.toSet = extension M.toSet P.val G ∧ Core.Omega.transSet Vmem Z ∧
      M ⊆ Z ∧ G ∈ Z ∧ ∀ [Nonempty ↥Z], modelsZF (rel Z.toSet) := by
  obtain ⟨a,b⟩ := restrictPre tr tm p r pre top
  obtain ⟨Z,e,t,s,k,z⟩ := extend API.nameLaws tm m _ _ _ a b
    (G := G) ⟨g.1,fun x hx => g.2 x (sub hx)⟩
  exact ⟨Z,e,Set.ext fun y => (e y).trans (exists_congr fun x =>
    and_congr_right' (and_congr (API.nameLaws.1 _ _) Iff.rfl)),t,s,k,z⟩

private theorem topOf (h : forcing W P.val R.val o.val) : Core.Forcing.greatest E P R o :=
  ⟨h.2.2.2.2.1,fun _ a => ((inclLift (groundZF W h.1).1).graph ..).mpr (h.2.2.2.2.2 _ a)⟩

private theorem monoExt {A B : Set ZFSet.{u}} {p g : ZFSet.{u}} (h : A ⊆ B) :
    extension A p g ⊆ extension B p g :=
  fun _ ⟨x,hx,n,v⟩ => ⟨x,h hx,n,v⟩

-- Each individual name is covered by a set calculation. The three filter
-- identities descend because the hull contains the entire iteration carrier.
private theorem compareLocal (h : forcing W P.val R.val o.val)
    (pre : Core.Forcing.isPreorder E I J) (one : ∃ a, Core.Forcing.greatest E I J a)
    (g : generic W P.val R.val G) (k : generic W I.val J.val K)
    (U T s : X) (po : Core.Forcing.isPreorder (rel X) U T)
    (toU : Core.Forcing.greatest (rel X) U T s) (gh : generic X U.val T.val H)
    (eg : traceG W G = first E P R I (traceG W K))
    (eh : ∀ y, y ∈ H ↔ ∃ a : W, a.val ∈ K ∧ ∃ p x : W,
      kuratowski E p x a ∧ valuation G x.val y)
    (ek : ∀ a : W, a.val ∈ K ↔ E a I ∧ ∃ p x : W, kuratowski E p x a ∧
      p.val ∈ G ∧ ∃ y ∈ H, valuation G x.val y) (z : W) :
    ∃ M : ZFSet.{u}, M.toSet ⊆ W ∧ z.val ∈ M ∧
      extension M.toSet I.val K = extension (extension M.toSet P.val G) U.val H := by
  obtain ⟨u,uw,un,uv⟩ := U.property
  obtain ⟨t,tw,tn,tv⟩ := T.property
  obtain ⟨M,sub,contains,tm,m⟩ := smallGround h.1 {z.val,P.val,R.val,I.val,J.val,u,t}
  have pm := contains P.val (by simp) P.property
  have rm := contains R.val (by simp) R.property
  have im := contains I.val (by simp) I.property
  have jm := contains J.val (by simp) J.property
  let _ : Nonempty ↥M := ⟨⟨P.val,pm⟩⟩
  have tr := (groundZF W h.1).1
  have l := inclLift tr
  have n := inclLift (W := M.toSet) (fun x a hx ha => tm a ha x hx)
  obtain ⟨N,en,eqN,nt,mn,gn,nm⟩ := localExt tr tm m sub pm rm
    (preorder W P R _ h) (topOf (o := o) h) g
  let _ : Nonempty ↥N := ⟨⟨G,gn⟩⟩
  have nx : N.toSet ⊆ X := eqN.symm ▸ monoExt sub
  have un' : U.val ∈ N := show U.val ∈ N.toSet by
    rw [eqN]; exact ⟨u,contains _ (by simp) uw,un,uv⟩
  have tn' : T.val ∈ N := show T.val ∈ N.toSet by
    rw [eqN]; exact ⟨t,contains _ (by simp) tw,tn,tv⟩
  have tx := (Forcing.preservation W _ _ _ _ h g).1.2.1
  let _ : Nonempty X := ⟨U⟩
  obtain ⟨Y,ey,eqY,ty,ny,hy,my⟩ := localExt tx nt nm nx un' tn' po toU gh
  obtain ⟨a,ta⟩ := one
  obtain ⟨Z,ez,eqZ,tz,mz,kz,zf⟩ := localExt tr tm m sub im jm pre ta k
  let _ : Nonempty ↥Y := ⟨⟨H,hy⟩⟩
  let _ : Nonempty ↥Z := ⟨⟨K,kz⟩⟩
  let i : ↥M := ⟨I.val,im⟩
  let j : ↥M := ⟨J.val,jm⟩
  have km : Core.Forcing.isGeneric Vmem M i.val j.val K :=
    ⟨k.1,fun d hd => k.2 d (sub hd)⟩
  let up (x : ↥M) : W := ⟨x.val,sub x.property⟩
  have gz : G ∈ Z := by
    apply firstIn tm tz zf mz (P := ⟨P.val,pm⟩) (R := ⟨R.val,rm⟩)
      (I := i) (J := j) km kz _ (fun _ hx => g.1.1 _ hx)
    ext p
    refine (Set.ext_iff.mp eg (up p)).trans ?_
    constructor
    · rintro ⟨hp,b,hb,bi,q,x,jb,qp⟩
      let b' : ↥M := ⟨b.val,tm _ im _ bi⟩
      obtain ⟨q',x',e,_,bq⟩ := n.pairDown (z := b') ((l.pair ..).mp jb)
      refine ⟨hp,b',hb,bi,q',x',bq,(n.graph ..).mpr ?_⟩
      rw [e]
      exact (l.graph ..).mp qp
    rintro ⟨hp,b,hb,bi,q,x,jb,qp⟩
    exact ⟨hp,up b,hb,bi,up q,up x,(l.pair ..).mpr ((n.pair ..).mp jb),
      (l.graph ..).mpr ((n.graph ..).mp qp)⟩
  have nz := minimal API.nameLaws tz zf en mz gz
  have hz : H ∈ Z := by
    apply secondIn API.nameLaws tm tz zf (I := i) (J := j) km kz gz (nz un')
      (fun _ hx => gh.1.1 _ hx)
    intro y
    refine (eh y).trans ?_
    constructor
    · rintro ⟨b,hb,p,x,jb,v⟩
      let b' : ↥M := ⟨b.val,tm _ im _ (k.1.1 _ hb)⟩
      obtain ⟨p',x',_,e,bq⟩ := n.pairDown (z := b') ((l.pair ..).mp jb)
      exact ⟨b',hb,p',x',bq,e.symm ▸ v⟩
    rintro ⟨b,hb,p,x,jb,v⟩
    exact ⟨up b,hb,up p,up x,(l.pair ..).mpr ((n.pair ..).mp jb),v⟩
  have subY : M ⊆ Y := fun _ hx => ny (mn hx)
  have ky : K ∈ Y := by
    apply joinIn API.nameLaws tm ty my subY (I := i) (J := j) km (ny gn) hy
    intro b
    refine (ek (up b)).trans (and_congr_right' ?_)
    constructor
    · rintro ⟨p,x,jb,hp,y,yh,v⟩
      obtain ⟨p',x',e,d,bq⟩ := n.pairDown (z := b) ((l.pair ..).mp jb)
      exact ⟨p',x',bq,e.symm ▸ hp,y,yh,d.symm ▸ v⟩
    rintro ⟨p,x,jb,hp,y,yh,v⟩
    exact ⟨up p,up x,(l.pair ..).mpr ((n.pair ..).mp jb),hp,y,yh,v⟩
  have e : Z = Y := ZFSet.ext fun _ => ⟨fun a => minimal API.nameLaws ty my ez subY ky a,
    fun a => minimal API.nameLaws tz zf ey nz hz a⟩
  refine ⟨M,sub,contains _ (by simp) z.property,?_⟩
  rw [← eqN,← eqY,← eqZ,e]

omit [Nonempty W] in
private theorem sameTrace (tr : Core.transitiveClass Vmem W) {A B : ZFSet.{u}}
    (a : G ⊆ A) (b : K ⊆ B) (ha : A ∈ W) (hb : B ∈ W)
    (e : traceG W G = traceG W K) : G = K := by
  exact ZFSet.ext fun x => ⟨fun hx => (Set.ext_iff.mp e ⟨x,tr _ _ (a hx) ha⟩).mp hx,
    fun hx => (Set.ext_iff.mp e ⟨x,tr _ _ (b hx) hb⟩).mpr hx⟩

private theorem finishIteration (h : forcing W P.val R.val o.val)
    (d : TwoStep.Data E C P R) (factor : Factor E C P R Q S t)
    (it : Iteration E C P R Q S B I J) (g : generic W P.val R.val G)
    (v : W → X) (ev : ∀ x, Names.isName E P x → ∀ y, valuation G x.val y ↔ (v x).val = y)
    (view : TwoStep.View E C P R (traceG W G) (rel X) v)
    (gh : generic X (v Q).val (v S).val H) (k : generic W I.val J.val K)
    (j : traceG W K = {a | E a I ∧ ∃ p x, kuratowski E p x a ∧ p.val ∈ G ∧ (v x).val ∈ H}) :
    successive W P R Q S I J G H K := by
  let _ : Nonempty X := ⟨v Q⟩
  have mx := (Forcing.preservation W _ _ _ _ h g).1
  have gu := internal (P := v Q) (R := v S) mx.2.1 gh
  obtain ⟨eg,eh⟩ := projections view d factor it gu j
  have eH (y) : y ∈ H ↔ ∃ a : W, a.val ∈ K ∧ ∃ p x : W,
      kuratowski E p x a ∧ valuation G x.val y := by
    constructor
    · intro hy
      let u : X := ⟨y,mx.2.1 _ _ (gh.1.1 _ hy) (v Q).property⟩
      obtain ⟨a,ha,p,x,b,e⟩ := (eh u).mp hy
      exact ⟨a,ha,p,x,b,(ev _ (it.names _ (d.info it (k.1.1 _ ha) b).2.1) _).mpr
        (congrArg Subtype.val e)⟩
    rintro ⟨a,ha,p,x,b,l⟩
    rw [← (ev _ (it.names _ (d.info it (k.1.1 _ ha) b).2.1) _).mp l]
    exact (eh (v x)).mpr ⟨a,ha,p,x,b,rfl⟩
  have eK (a : W) : a.val ∈ K ↔ E a I ∧ ∃ p x : W, kuratowski E p x a ∧
      p.val ∈ G ∧ ∃ y ∈ H, valuation G x.val y := by
    refine (Set.ext_iff.mp j a).trans ?_
    constructor
    · rintro ⟨ha,p,x,b,hp,m⟩
      exact ⟨ha,p,x,b,hp,_,m,(ev _ (it.names _ (d.info it ha b).2.1) _).mpr rfl⟩
    rintro ⟨ha,p,x,b,hp,y,hy,l⟩
    exact ⟨ha,p,x,b,hp,show (v x).val ∈ H by
      rwa [(ev _ (it.names _ (d.info it ha b).2.1) _).mp l]⟩
  obtain ⟨p,hp⟩ := view.gen.1.2.1
  have mt := (view.memIff factor.top factor.carrier).mpr ⟨p,hp,factor.mem _ (view.gen.1.1 _ hp)⟩
  have gt (x) (hx : rel X x (v Q)) : Core.Forcing.stronger (rel X) (v S) x (v t) := by
    obtain ⟨y,ny,rfl⟩ := view.onto x
    obtain ⟨q,hq,m⟩ := (view.memIff ny factor.carrier).mp hx
    exact (view.orderIff factor ny factor.top).mpr ⟨q,hq,factor.greatest q y (view.gen.1.1 _ hq) ny m⟩
  have zf : modelsZF (rel X) := fun σ hs => mx.2.2 σ (Set.mem_insert_of_mem _ hs)
  obtain ⟨T,po,top,gu'⟩ := trim zf mt gt (fun _ => view.reflexive factor)
    (fun _ _ _ => view.transitive d factor) gu
  obtain ⟨H',gh',e⟩ := packG mx.2.1 gu'
  have eq := sameTrace mx.2.1 (fun _ a => gh'.1.1 _ a) (fun _ a => gh.1.1 _ a)
    (v Q).property (v Q).property e
  subst H'
  have cmp := compareLocal (o := o) h it.pre it.one g k _ _ _ po top gh' eg eH eK
  have q := (ev Q factor.carrier _).mpr rfl
  refine ⟨g,k,⟨_,_,q,(ev S factor.order _).mpr rfl,gh⟩,eK,eH,Set.ext fun y => ?_⟩
  constructor
  · rintro ⟨x,hx,n,w⟩
    obtain ⟨M,sub,xm,same⟩ := cmp ⟨x,hx⟩
    exact ⟨_,q,monoExt (monoExt sub) (same ▸ (show y ∈ extension M.toSet I.val K from ⟨x,xm,n,w⟩))⟩
  rintro ⟨U,u,x,⟨z,hz,nz,vz⟩,nx,vx⟩
  obtain rfl := (ev Q factor.carrier U).mp u
  obtain ⟨M,sub,zm,same⟩ := cmp ⟨z,hz⟩
  apply monoExt (p := I.val) (g := K) sub
  rw [same]
  exact ⟨x,⟨z,zm,nz,vz⟩,nx,vx⟩

theorem iteration : Expected.iteration.{u} := by
  intro W _ P R o h C hc Q S t factor B I J it
  have tr := (groundZF W h.1).1
  have d := dataFor (P := P) (R := R) (o := o) h hc
  constructor
  · intro G g
    obtain ⟨v,ev,view⟩ := viewFor (P := P) (R := R) (o := o) h hc g
    let _ : Nonempty (extension W P.val G) := ⟨v Q⟩
    refine ⟨_,_,(ev Q factor.carrier _).mpr rfl,(ev S factor.order _).mpr rfl,?_⟩
    intro H gh
    have gu := internal (P := v Q) (R := v S) (Forcing.preservation W _ _ _ _ h g).1.2.1 gh
    obtain ⟨K,k,j⟩ := packG tr (view.joinGeneric d factor it _ gu)
    exact ⟨K,finishIteration (o := o) h d factor it g v ev view gh k j⟩
  intro K k
  have a := internal (P := I) (R := J) tr k
  obtain ⟨G,g,eg⟩ := packG tr (d.project factor it _ a)
  obtain ⟨v,ev,view⟩ := viewFor (P := P) (R := R) (o := o) h hc g
  let _ : Nonempty (extension W P.val G) := ⟨v Q⟩
  obtain ⟨H,gh,eh⟩ := packG (Forcing.preservation W _ _ _ _ h g).1.2.1
    (view.secondGeneric d factor it a eg)
  refine ⟨G,H,finishIteration (o := o) h d factor it g v ev view gh k ?_⟩
  refine (recover view d factor it a eg).trans ?_
  ext b
  exact and_congr_right' (exists_congr fun p => exists_congr fun x =>
    and_congr_right' (and_congr_right' (Set.ext_iff.mp eh (v x)).symm))

theorem product : Expected.product.{u} := by
  intro W _ P R o Q S t h hq
  obtain ⟨C,hc⟩ := programs.{u}
  have d := dataFor (P := P) (R := R) (o := o) h hc
  obtain ⟨N,a,b,c,B,I,J,D,T,f,law,qa,sb,_,factor,it,prod,ord,emb,graph⟩ :=
    D03.product _ d.H d.ac C P R o Q S t d.ord (topOf h) d.V
      (preorder W Q S t.val hq) (topOf hq)
  have tr := (groundZF W h.1).1
  have l := inclLift tr
  have abs := (namesAgree (rel W) Subtype.val Subtype.val_injective
    (fun _ _ => Iff.rfl) (fun y z hz => ⟨⟨z,tr _ _ hz y.property⟩,rfl⟩) d.H N law).2.1
  have checked {G} (g : generic W P.val R.val G) {x y : W}
      (k : Names.check (rel W) N o x y) : valuation G y.val x.val :=
    (evaluations.2.2.1 _ _ _ _ h.2.2.2 g.1).1 _ _ ((abs ..).mp k)
  have uniq {G x y z : ZFSet.{u}} (v : valuation G x y) (w : valuation G x z) : y = z :=
    ((API.nameLaws.2.2.2.2.1 G).1 _).unique v w
  have iter := iteration W P R o h C hc a b c factor B I J it
  have den := denseEmbedding W h.1 D T I J f emb
  have bridge {G H K L} (s : successive W P R a b I J G H K)
      (u : linked W D T I J f L K) :
      generic (extension W P.val G) Q.val S.val H ∧ L = ZFSet.prod G H ∧
      extension W D.val L = extension (extension W P.val G) Q.val H := by
    obtain ⟨g,k,⟨U,V,vu,vv,gh⟩,ek,_,same⟩ := s
    obtain rfl := uniq vu (checked g qa)
    obtain rfl := uniq vv (checked g sb)
    refine ⟨gh,?_,u.2.2.2.2.trans (same.trans ?_)⟩
    · apply ZFSet.ext
      intro z
      rw [ZFSet.mem_prod]
      constructor
      · intro hz
        let i : W := ⟨z,tr _ _ (u.1.1.1 _ hz) D.property⟩
        obtain ⟨j,hj,e⟩ := (Set.ext_iff.mp u.2.2.2.1 i).mp hz
        obtain ⟨_,p,x,y,pi,xy,pj⟩ := (graph ..).mp e
        obtain ⟨_,q,w,qj,hp,r,hr,v⟩ := (ek j).mp hj
        obtain ⟨rfl,rfl⟩ := (pairEquality _ d.H _ _ _ _ _ _ pj qj).mp rfl
        exact ⟨p.val,hp,x.val,uniq v (checked g xy) ▸ hr,pairEq ((l.pair ..).mp pi)⟩
      rintro ⟨p,hp,x,hx,rfl⟩
      let p' : W := ⟨p,tr _ _ (g.1.1 _ hp) P.property⟩
      let x' : W := ⟨x,tr _ _ (gh.1.1 _ hx) Q.property⟩
      obtain ⟨i,pi,_⟩ := pairExists _ d.H p' x'
      have hi := (prod i).mpr ⟨p',g.1.1 _ hp,x',gh.1.1 _ hx,pi⟩
      obtain ⟨y,xy,_⟩ := (law.2.2.1 o).1 x'
      obtain ⟨j,pj,_⟩ := pairExists _ d.H p' y
      have e := (graph i j).mpr ⟨hi,p',x',y,pi,xy,pj⟩
      have hj := (ek j).mpr ⟨emb.dst e,p',y,pj,hp,x,hx,checked g xy⟩
      have il : i.val ∈ L := (Set.ext_iff.mp u.2.2.2.1 i).mpr ⟨j,hj,e⟩
      exact pairEq ((l.pair ..).mp pi) ▸ il
    apply Set.ext
    intro z
    constructor
    · rintro ⟨U,v,m⟩
      exact uniq v (checked g qa) ▸ m
    exact fun m => ⟨_,checked g qa,m⟩
  refine ⟨D,T,⟨prod,emb.left,ord⟩,?_,?_⟩
  · intro G H g gh
    obtain ⟨U,V,vu,vv,next⟩ := iter.1 G g
    obtain rfl := uniq vu (checked g qa)
    obtain rfl := uniq vv (checked g sb)
    obtain ⟨K,s⟩ := next H gh
    obtain ⟨L,u⟩ := den.2 K s.2.1
    obtain ⟨_,rfl,e⟩ := bridge s u
    exact ⟨u.1,e⟩
  intro L gl
  obtain ⟨K,u⟩ := den.1 L gl
  obtain ⟨G,H,s⟩ := iter.2 K u.2.1
  exact ⟨G,H,s.1,bridge s u⟩


omit [Nonempty W] in
/-- The order and density fields imply both incompatibility requirements,
even when the carriers are only preorders. -/
theorem incompatibility (emb : Dense.Emb E P R Q S f) {p q a b : W}
    (pa : graphValue E f p a) (qb : graphValue E f q b) :
    Core.Forcing.incompatible E P R p q ↔ Core.Forcing.incompatible E Q S a b := by
  apply not_congr
  constructor
  · rintro ⟨r,hr,rp,rq⟩
    obtain ⟨c,rc⟩ := (emb.fn.1.1 r).mp hr
    exact ⟨c,emb.dst rc,(emb.order rc pa).mp rp,(emb.order rc qb).mp rq⟩
  rintro ⟨c,hc,ca,cb⟩
  obtain ⟨r,d,rd,dc⟩ := emb.below hc
  have trans := emb.right.2.2.2
  exact ⟨r,(emb.fn.1.1 r).mpr ⟨d,rd⟩,
    (emb.order rd pa).mpr (trans _ _ _ (emb.dst rd) hc (emb.dst pa) dc ca),
    (emb.order rd qb).mpr (trans _ _ _ (emb.dst rd) hc (emb.dst qb) dc cb)⟩

/-- Repartitioning the same coordinates preserves generic extensions.
Taking the second partition to be B,A commutes the blocks. Either partition
may contain an empty block. -/
theorem regroup (w : ground W) {idx allowed le A B A' B'}
    {P' R' Q' S' D T D' T' U V : W} (ab : Disjoint A B) (ab' : Disjoint A' B')
    (eq : A ∪ B = A' ∪ B')
    (p : finiteProduct W idx allowed le A P R) (q : finiteProduct W idx allowed le B Q S)
    (p' : finiteProduct W idx allowed le A' P' R') (q' : finiteProduct W idx allowed le B' Q' S')
    (u : finiteProduct W idx allowed le (A ∪ B) U V)
    (pre : Core.Forcing.isPreorder E U V)
    (r : rectangle W P R Q S D T) (r' : rectangle W P' R' Q' S' D' T')
    (g : generic W D.val T.val G) :
    ∃ K, generic W D'.val T'.val K ∧ extension W D.val G = extension W D'.val K := by
  obtain ⟨f,e,_⟩ := grouping W w _ _ _ _ _ ab _ _ _ _ _ _ _ _ p q u r pre
  obtain ⟨f',e',_⟩ := grouping W w _ _ _ _ _ ab' _ _ _ _ _ _ _ _ p' q' (eq ▸ u) r' pre
  obtain ⟨L,l⟩ := (denseEmbedding W w _ _ _ _ f e).1 G g
  obtain ⟨K,k⟩ := (denseEmbedding W w _ _ _ _ f' e').2 L l.2.1
  exact ⟨K,k.1,l.2.2.2.2.trans k.2.2.2.2.symm⟩

end PC2D1.FND06.Products
