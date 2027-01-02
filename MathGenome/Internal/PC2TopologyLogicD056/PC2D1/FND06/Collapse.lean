import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Collapse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ChainCondition
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Products
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Antichains
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open private inclLift from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceAtomic
open private relation from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D03_03
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal eqReal power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
universe u
namespace PC2D1.FND06.Collapse
set_option maxHeartbeats 800000
variable {W : Set ZFSet.{u}} [Nonempty W] {k : W}
local notation "E" => rel W

private theorem sepIn (tr : Core.transitiveClass Vmem W) (M : modelsZF E)
    (A : W) (r : ZFSet.{u} → Prop) {n} (φ : Form (Option (Fin n))) (v : Fin n → W)
    (h : ∀ x : W, Core.satisfies E φ (fun i => i.elim x v) ↔ r x.val) :
    ZFSet.sep r A.val ∈ W := by
  obtain ⟨d,hd⟩ := cut M A (fun x => r x.val) φ v h
  suffices d.val = ZFSet.sep r A.val by rw [← this]; exact d.property
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sep]
  exact ⟨fun hz => (hd ⟨z,tr _ _ hz d.property⟩).mp hz,
    fun hz => (hd ⟨z,tr _ _ hz.1 A.property⟩).mpr hz⟩

private theorem orderIn (tr : Core.transitiveClass Vmem W) (M : modelsZF E)
    (A : W) : order A.val ∈ W := by
  let _ := Core.interpret E
  obtain ⟨d,hd,h⟩ := relation M A A (fun x y => y.val ⊆ x.val)
    (Core.subset none (some none)) (Fin.elim0 : Fin 0 → W) (by
      intro x y
      simp only [Core.satisfies,Core.subset,Core.ball,univClause,Formula.realize_imp,
        memReal,Option.elim]
      exact ⟨fun f z hz => f ⟨z,tr _ _ hz y.property⟩ hz, fun f _ hz => f hz⟩)
  suffices d.val = order A.val by rw [← this]; exact d.property
  apply ZFSet.ext
  intro z
  rw [order,ZFSet.mem_pairSep]
  constructor
  · intro hz
    let t : W := ⟨z,tr _ _ hz d.property⟩
    obtain ⟨x,hx,y,hy,j⟩ := hd t hz
    exact ⟨_,hx,_,hy,(ExternalGround.pairs ..).mp (((inclLift tr).pair ..).mp j),
      ((h x y).mp ⟨t,hz,j⟩).2.2⟩
  · rintro ⟨x,hx,y,hy,rfl,s⟩
    exact (ExternalGround.values ..).mp (((inclLift tr).graph ..).mp
      ((h ⟨x,tr _ _ hx A.property⟩ ⟨y,tr _ _ hy A.property⟩).mpr ⟨hx,hy,s⟩))

private theorem prodIn (tr : Core.transitiveClass Vmem W) (M : modelsZF E)
    (A B : W) : ZFSet.prod A.val B.val ∈ W := by
  obtain ⟨d,hd,_⟩ := existsProduct E M A B
  suffices d.val = ZFSet.prod A.val B.val by rw [← this]; exact d.property
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_prod]
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy,j⟩ := (hd ⟨z,tr _ _ hz d.property⟩).mp hz
    exact ⟨_,hx,_,hy,(ExternalGround.pairs ..).mp (((inclLift tr).pair ..).mp j)⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    let a : W := ⟨x,tr _ _ hx A.property⟩
    let b : W := ⟨y,tr _ _ hy B.property⟩
    obtain ⟨z,j,_⟩ := pairExists E M a b
    have e : z.val = ZFSet.pair x y := (ExternalGround.pairs ..).mp (((inclLift tr).pair ..).mp j)
    rw [← e]
    exact (hd z).mpr ⟨a,hx,b,hy,j⟩

private theorem omegaEq (D : ChainCondition.Data W k) : D.o.val = ZFSet.omega :=
  ZFSet.ext fun z => ⟨fun h => D.natUp (n := ⟨z,D.down h⟩) h,fun h => D.omegaSub h⟩

theorem orders : Expected.orders.{u} := by
  intro W κ hc
  let k : W := ⟨κ,hc.2.choose⟩
  let _ : Nonempty W := ⟨k⟩
  obtain ⟨D⟩ := ChainCondition.getData (k := k) hc
  have trans (a : W) (ha : isOrdSet (rel W) a) : a.val.IsTransitive :=
    fun x hx y hy => ha.1 ⟨x,D.down hx⟩ hx ⟨y,D.tr _ _ hy (D.down hx)⟩ hy
  have ord (a : W) (ha : isOrdSet (rel W) a) : a.val.IsOrdinal :=
    ⟨trans a ha,fun {_ _ w} h g l => trans ⟨w,D.down l⟩ (ordMember ha l) _ g h⟩
  constructor
  · let _ := Core.interpret (rel W)
    have t := sepIn D.tr D.zf k (fun x => ZFSet.omega ⊆ x)
      (Core.subset (some 0) none) ![D.o] (by
        intro x
        simp only [Core.satisfies,Core.subset,Core.ball,univClause,Formula.realize_imp,
          memReal,Option.elim]
        rw [← omegaEq D]
        exact ⟨fun f z hz => f ⟨z,D.down hz⟩ hz,fun f _ hz => f hz⟩)
    suffices indices κ = ZFSet.sep (fun x => ZFSet.omega ⊆ x) k.val by rwa [this]
    apply ZFSet.ext
    intro x
    rw [indices,ZFSet.mem_sep,ZFSet.mem_sep]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h =>
      ⟨h.1,ord ⟨x,D.down (a := k) h.1⟩ (ordMember D.init.1 h.1),h.2⟩⟩
  intro I hi sub
  let i : W := ⟨I,hi⟩
  let b : W := ⟨_,prodIn D.tr D.zf D.o k⟩
  let c : W := ⟨_,prodIn D.tr D.zf i b⟩
  obtain ⟨d,hd⟩ := power D.zf c
  have mem : product I ∈ W := by
    apply D.productInGround (I := i) (B := d)
    intro p hp
    have s : p ⊆ c.val := by
      intro z hz
      obtain ⟨ξ,hξ,n,hn,a,ha,rfl⟩ := (mem_product.mp hp).2.1 _ hz
      exact ZFSet.mem_prod.mpr ⟨_,hξ,_,ZFSet.mem_prod.mpr
        ⟨_,D.omegaSub hn,_,trans k D.init.1 _ (ZFSet.mem_sep.mp (sub hξ)).1 ha,rfl⟩,rfl⟩
    exact (hd ⟨p,D.finiteMem (mem_product.mp hp).1 (fun _ hz => D.down (s hz))⟩).mpr
      fun _ hz => s hz
  exact ⟨hc.1,mem,orderIn D.tr D.zf ⟨_,mem⟩,CollapseOrder.API.productOrder I⟩

private def legal (z : ZFSet.{u}) := ∃ ξ, ∃ n ∈ ZFSet.omega, ∃ a ∈ ξ, z = entry ξ n a
private noncomputable def key (z : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : legal z then ZFSet.pair h.choose h.choose_spec.choose else ∅

private theorem keyEq {ξ n a : ZFSet.{u}} (hn : n ∈ ZFSet.omega) (ha : a ∈ ξ) :
    key (entry ξ n a) = ZFSet.pair ξ n := by
  have l : legal (entry ξ n a) := ⟨ξ,n,hn,a,ha,rfl⟩
  rw [key,dite_eq_left l]
  obtain ⟨b,_,e⟩ := l.choose_spec.choose_spec.2
  exact congrArg₂ ZFSet.pair (ZFSet.pair_inj.mp e).1.symm
    (ZFSet.pair_inj.mp (ZFSet.pair_inj.mp e).2).1.symm

private def keys (I : ZFSet.{u}) : Set ZFSet.{u} := {z | ∃ ξ ∈ I, ∃ n, z = ZFSet.pair ξ n}

omit [Nonempty W] in
private theorem finiteRep (tr : Core.transitiveClass Vmem W) (I : ZFSet.{u})
    (P R : W) (e : P.val = product I) (r : R.val = order P.val) :
    Products.finiteProduct W key {z | legal z} Eq (keys I) P R := by
  constructor
  · intro x
    rw [e,mem_product]
    constructor
    · rintro ⟨f,t,v⟩
      refine ⟨f,?_,?_⟩
      · intro i hi
        obtain ⟨ξ,hξ,n,hn,a,ha,rfl⟩ := t _ hi
        exact ⟨⟨ξ,n,hn,a,ha,rfl⟩,ξ,hξ,n,keyEq hn ha⟩
      intro i hi j hj h
      obtain ⟨ξ,_,n,hn,a,ha,rfl⟩ := t _ hi
      obtain ⟨η,_,m,hm,b,hb,rfl⟩ := t _ hj
      rw [keyEq hn ha,keyEq hm hb] at h
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp h
      rw [v _ _ _ _ hi hj]
    rintro ⟨f,t,v⟩
    have typ (i) (hi : i ∈ x) : ∃ ξ ∈ I, ∃ n ∈ ZFSet.omega, ∃ a ∈ ξ, i = entry ξ n a := by
      obtain ⟨⟨ξ,n,hn,a,ha,rfl⟩,η,hη,m,h⟩ := t i hi
      rw [keyEq hn ha] at h
      exact ⟨ξ,(ZFSet.pair_inj.mp h).1.symm ▸ hη,n,hn,a,ha,rfl⟩
    refine ⟨f,typ,?_⟩
    intro ξ n a b ha hb
    have k (c) (hc : entry ξ n c ∈ x) : key (entry ξ n c) = ZFSet.pair ξ n := by
      obtain ⟨η,_,m,hm,d,hd,h⟩ := typ _ hc
      obtain ⟨rfl,h'⟩ := ZFSet.pair_inj.mp h
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp h'
      exact keyEq hm hd
    exact (ZFSet.pair_inj.mp (ZFSet.pair_inj.mp
      (v ha hb ((k _ ha).trans (k _ hb).symm))).2).2
  intro x y hx hy
  rw [(inclLift tr).graph,r]
  exact stronger_iff.trans ⟨fun h j hj => ⟨j,h.2.2 hj,rfl,rfl⟩,fun h =>
    ⟨hx,hy,fun j hj => by obtain ⟨i,hi,_,rfl⟩ := h _ hj; exact hi⟩⟩

theorem factorization : Expected.factorization.{u} := by
  intro W κ G δ hc hd g
  let _ : Nonempty W := ⟨⟨κ,hc.2.choose⟩⟩
  obtain ⟨tr,M⟩ := groundZF W hc.1
  obtain ⟨hi,h⟩ := orders W κ hc
  let i : W := ⟨_,hi⟩
  let d : W := ⟨δ,tr _ _ hd hc.2.choose⟩
  let _ := Core.interpret (rel W)
  have hl : below κ δ ∈ W := by
    have e : below κ δ = ZFSet.sep (fun x => x ∈ δ) i.val :=
      ZFSet.ext fun _ => ZFSet.mem_inter.trans ZFSet.mem_sep.symm
    rw [e]
    exact sepIn tr M i _ (Core.mem none (some 0)) ![d] (fun x => by
      simp only [Core.satisfies,memReal,Option.elim]; rfl)
  have hr : above κ δ ∈ W := sepIn tr M i (fun x => x ∉ δ)
    (Core.mem none (some 0)).not ![d] (fun x => by
      simp only [Core.satisfies,Formula.realize_not,memReal,Option.elim]; rfl)
  have l := h _ hl fun _ hx => (ZFSet.mem_inter.mp hx).1
  have r := h _ hr fun _ hx => (ZFSet.mem_sep.mp hx).1
  have a := h _ hi fun _ hx => hx
  let P : W := ⟨_,l.2.1⟩
  let R : W := ⟨_,l.2.2.1⟩
  let Q : W := ⟨_,r.2.1⟩
  let S : W := ⟨_,r.2.2.1⟩
  let U : W := ⟨_,a.2.1⟩
  let V : W := ⟨_,a.2.2.1⟩
  let o : W := ⟨top,tr _ _ l.2.2.2.2.1 P.property⟩
  obtain ⟨D,T,rect,_,back⟩ := Products.product W P R o Q S o l r
  have dis : Disjoint (keys (below κ δ)) (keys (above κ δ)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨ξ,hξ,n,rfl⟩ ⟨η,hη,m,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    exact (ZFSet.mem_sep.mp hη).2 (ZFSet.mem_inter.mp hξ).2
  have eq : keys (indices κ) = keys (below κ δ) ∪ keys (above κ δ) := by
    ext z
    constructor
    · rintro ⟨ξ,hξ,n,rfl⟩
      by_cases t : ξ ∈ δ
      · exact .inl ⟨ξ,ZFSet.mem_inter.mpr ⟨hξ,t⟩,n,rfl⟩
      exact .inr ⟨ξ,ZFSet.mem_sep.mpr ⟨hξ,t⟩,n,rfl⟩
    rintro (⟨ξ,hξ,n,e⟩|⟨ξ,hξ,n,e⟩)
    · exact ⟨ξ,(ZFSet.mem_inter.mp hξ).1,n,e⟩
    exact ⟨ξ,(ZFSet.mem_sep.mp hξ).1,n,e⟩
  have all := finiteRep tr (indices κ) U V rfl rfl
  rw [eq] at all
  obtain ⟨f,emb,hf⟩ := Products.grouping W hc.1 _ _ _ _ _ dis P R Q S D T U V
    (finiteRep tr _ P R rfl rfl) (finiteRep tr _ Q S rfl rfl) all rect (preorder W U V top a)
  obtain ⟨J,gj,_,_,bj,ej⟩ := (Products.denseEmbedding W hc.1 D T U V f emb).2 G g
  obtain ⟨H,K,gh,gk,jk,ek⟩ := back J gj
  refine ⟨H,K,gh,gk,?_,ej.symm.trans ek⟩
  intro p hp
  let x : W := ⟨_,tr _ _ (project_mem (below κ δ) hp) P.property⟩
  let y : W := ⟨_,tr _ _ (project_mem (above κ δ) hp) Q.property⟩
  obtain ⟨z,hz,_⟩ := pairExists (rel W) M x y
  have zz := (ExternalGround.pairs ..).mp (((inclLift tr).pair ..).mp hz)
  have zd := (rect.1 z).mpr ⟨x,project_mem _ hp,y,project_mem _ hp,hz⟩
  let b : W := ⟨p,tr _ _ hp U.property⟩
  have zb : graphValue (rel W) f z b :=
    (hf z b).mpr ⟨zd,x,y,hz,(CollapseOrder.API.recover κ δ p hp).symm⟩
  have iff : p ∈ G ↔ z.val ∈ J := by
    change p ∈ G ↔ z ∈ Products.traceG W J
    rw [bj]
    refine ⟨fun pg => ⟨b,pg,zb⟩,?_⟩
    rintro ⟨c,cg,zc⟩
    have e := (emb.fn.1.2 z zd).unique zc zb
    subst c
    exact cg
  rw [iff,jk,zz,ZFSet.mem_prod]
  exact ⟨fun ⟨s,hs,t,ht,e⟩ => by
    obtain ⟨e₁,e₂⟩ := ZFSet.pair_inj.mp e
    subst s; subst t; exact ⟨hs,ht⟩,fun h => ⟨_,h.1,_,h.2,rfl⟩⟩

private theorem typed {I p ξ n a : ZFSet.{u}} (h : p ∈ product I) (e : entry ξ n a ∈ p) :
    ξ ∈ I ∧ n ∈ ZFSet.omega ∧ a ∈ ξ := by
  obtain ⟨η,hi,m,hm,b,hb,t⟩ := (mem_product.mp h).2.1 _ e
  obtain ⟨rfl,r⟩ := ZFSet.pair_inj.mp t
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp r
  exact ⟨hi,hm,hb⟩

private theorem add {I p ξ n a : ZFSet.{u}} (h : p ∈ product I)
    (hi : ξ ∈ I) (hn : n ∈ ZFSet.omega) (ha : a ∈ ξ)
    (fresh : ∀ b, entry ξ n b ∉ p) :
    insert (entry ξ n a) p ∈ product I := by
  obtain ⟨f,t,v⟩ := mem_product.mp h
  refine mem_product.mpr ⟨(f.insert _).subset (fun _ h => ZFSet.mem_insert_iff.mp h),?_,?_⟩
  · intro z hz
    rcases ZFSet.mem_insert_iff.mp hz with rfl|hz
    · exact ⟨ξ,hi,n,hn,a,ha,rfl⟩
    exact t _ hz
  intro η m b c hb hc
  rcases ZFSet.mem_insert_iff.mp hb with e|old
  · obtain ⟨rfl,r⟩ := ZFSet.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp r
    exact ((ZFSet.pair_inj.mp (ZFSet.pair_inj.mp
      ((ZFSet.mem_insert_iff.mp hc).resolve_right (fresh _))).2).2).symm
  rcases ZFSet.mem_insert_iff.mp hc with e|hc
  · obtain ⟨rfl,r⟩ := ZFSet.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp r
    exact (fresh _ old).elim
  exact v _ _ _ _ old hc

private theorem freshNat {s : Set ZFSet.{u}} (f : s.Finite) : ∃ n ∈ ZFSet.omega, n ∉ s := by
  by_contra! h
  have t := f.subset (show ZFSet.omega.{u}.toSet ⊆ s from fun _ hn => h _ hn)
  obtain ⟨n,hn,m⟩ := t.toFinset.exists_max_image ZFSet.rank ⟨∅,t.mem_toFinset.mpr ZFSet.omega_zero⟩
  exact (ZFSet.rank_lt_of_mem (ZFSet.mem_insert n n)).not_ge (m _ (t.mem_toFinset.mpr (ZFSet.omega_succ (t.mem_toFinset.mp hn))))

private noncomputable def input (z : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : legal z then h.choose_spec.choose else ∅

private theorem inputEq {ξ n a : ZFSet.{u}} (hn : n ∈ ZFSet.omega) (ha : a ∈ ξ) :
    input (entry ξ n a) = n := by
  have l : legal (entry ξ n a) := ⟨ξ,n,hn,a,ha,rfl⟩
  rw [input,dite_eq_left l]
  obtain ⟨b,_,e⟩ := l.choose_spec.choose_spec.2
  exact (ZFSet.pair_inj.mp (ZFSet.pair_inj.mp e).2).1.symm

private theorem denseHits (D : ChainCondition.Data W k) {I G : ZFSet.{u}}
    (P : W) (ep : P.val = product I) (g : generic W (product I) (order (product I)) G)
    (ξ : W) (hi : ξ.val ∈ I) (inf : ZFSet.omega ⊆ ξ.val) :
    (∀ n ∈ ZFSet.omega, ∃ a, ∃ p ∈ G, entry ξ.val n a ∈ p) ∧
    (∀ a ∈ ξ.val, ∃ n, ∃ p ∈ G, entry ξ.val n a ∈ p) := by
  let _ := Core.interpret E
  have rp {α : Type} (x y z : α) (s : α → W) :
      @Formula.Realize L W (Core.interpret E) α (Core.pair x y z) s ↔
        kuratowski E (s x) (s y) (s z) := (graphFormulas E s x y z).1
  have meet (r : W → Prop) (φ : Form (Option (Fin 3))) (v : Fin 3 → W)
      (h : ∀ x : W, Core.satisfies E φ (fun i => i.elim x v) ↔ r x)
      (d : ∀ p ∈ product I, ∃ q : W, q.val ∈ product I ∧ p ⊆ q.val ∧ r q) :
      ∃ q : W, q.val ∈ G ∧ r q := by
    obtain ⟨A,hA⟩ := cut D.zf P r φ v h
    obtain ⟨q,hq,t⟩ := g.2 A.val A.property ⟨fun x hx => ep ▸
      (show x ∈ P.val from ((hA ⟨x,D.down hx⟩).mp hx).1),by
        intro p hp
        obtain ⟨q,hq,s,t⟩ := d p hp
        exact ⟨_,(hA q).mpr ⟨show q.val ∈ P.val by rwa [ep],t⟩,
          stronger_iff.mpr ⟨hq,hp,s⟩⟩⟩
    exact ⟨⟨q,D.down t⟩,hq,((hA ⟨q,D.down t⟩).mp t).2⟩
  have down {p} (hp : p ∈ product I) : p ∈ W := D.down (a := P) (by rwa [ep])
  constructor
  · intro n hn
    let N : W := ⟨n,D.down (D.omegaSub hn)⟩
    obtain ⟨q,hq,a,_,t⟩ := meet (fun p => ∃ a, E a ξ ∧ ChainCondition.Data.hit p ξ N a)
      (Core.bex (some 0) (ChainCondition.Data.hitF (some none) (some (some 0)) (some (some 1)) none))
      ![ξ,N,ξ] (by
        intro x
        simp only [Core.satisfies,Core.bex,ChainCondition.Data.hitF,ChainCondition.Data.hit,
          existClause,memReal,realEval,rp,Option.elim,Formula.realize_inf]; rfl) (by
        intro p hp
        by_cases b : ∃ a, entry ξ.val n a ∈ p
        · obtain ⟨a,ha⟩ := b
          have ha' := (typed hp ha).2.2
          exact ⟨⟨p,down hp⟩,hp,fun _ hz => hz,⟨a,D.down ha'⟩,ha',(D.hitIff ..).mpr ha⟩
        push Not at b
        have ha := inf ZFSet.omega_zero
        have hq := add hp hi hn ha b
        exact ⟨⟨_,down hq⟩,hq,fun _ h => ZFSet.mem_insert_iff.mpr (.inr h),
          ⟨_,D.down ha⟩,ha,(D.hitIff ..).mpr (ZFSet.mem_insert _ _)⟩)
    exact ⟨a.val,q.val,hq,(D.hitIff q ξ N a).mp t⟩
  intro a ha
  let A : W := ⟨_,D.down ha⟩
  obtain ⟨q,hq,n,_,t⟩ := meet (fun p => ∃ n, E n D.o ∧ ChainCondition.Data.hit p ξ n A)
    (Core.bex (some 2) (ChainCondition.Data.hitF (some none) (some (some 0)) none (some (some 1))))
    ![ξ,A,D.o] (by
      intro x
      simp only [Core.satisfies,Core.bex,ChainCondition.Data.hitF,ChainCondition.Data.hit,
        existClause,memReal,realEval,rp,Option.elim,Formula.realize_inf]; rfl) (by
      intro p hp
      obtain ⟨n,hn,h⟩ := freshNat ((mem_product.mp hp).1.image input)
      have hq := add hp hi hn ha (fun b hb =>
        h ⟨_,hb,inputEq hn (typed hp hb).2.2⟩)
      have hn' := D.omegaSub hn
      exact ⟨⟨_,down hq⟩,hq,fun _ h => ZFSet.mem_insert_iff.mpr (.inr h),
        ⟨_,D.down hn'⟩,hn',(D.hitIff ..).mpr (ZFSet.mem_insert _ _)⟩)
  exact ⟨n.val,q.val,hq,(D.hitIff q ξ n A).mp t⟩

theorem surjections : Expected.surjections.{u} := by
  intro W κ I G hc hi sub g ξ hξ
  let k : W := ⟨κ,hc.2.choose⟩
  let _ : Nonempty W := ⟨k⟩
  obtain ⟨D⟩ := ChainCondition.getData (k := k) hc
  have h := (orders W κ hc).2 _ hi sub
  have hw := D.down (a := ⟨I,hi⟩) hξ
  obtain ⟨tot,onto⟩ := denseHits D ⟨_,h.2.1⟩ rfl g ⟨_,hw⟩ hξ (ZFSet.mem_sep.mp (sub hξ)).2.2
  let U := extension W (product I) G
  obtain ⟨m,w,gU,_⟩ := Forcing.preservation W _ _ _ _ h g
  let _ : Nonempty U := ⟨⟨G,gU⟩⟩
  have M : modelsZF (rel U) := fun σ hs => m.2.2 σ (Set.mem_insert_of_mem _ hs)
  have wi : ZFSet.omega ∈ U := w (omegaEq D ▸ D.o.property)
  let B : U := ⟨_,prodIn m.2.1 M ⟨_,wi⟩ ⟨_,w hw⟩⟩
  let X : U := ⟨_,w hw⟩
  let J : U := ⟨_,gU⟩
  let r := fun z => ∃ p ∈ G, ZFSet.pair ξ z ∈ p
  let f := ZFSet.sep r B.val
  have hf : f ∈ U := by
    apply sepIn m.2.1 M B r (Core.bex (some 0) (Core.eval none (some (some 1)) (some none))) ![J,X]
    intro z
    let _ := Core.interpret (rel U)
    simp only [Core.satisfies,Core.bex,existClause,memReal,Option.elim,realEval,Formula.realize_inf]
    constructor
    · rintro ⟨p,hp,e⟩
      exact ⟨p.val,hp,(ExternalGround.values ..).mp (((inclLift m.2.1).graph p X z).mp e)⟩
    · rintro ⟨p,hp,e⟩
      exact ⟨⟨p,m.2.1 _ _ hp gU⟩,hp,((inclLift m.2.1).graph _ X z).mpr
        ((ExternalGround.values ..).mpr e)⟩
  have eq (n a) : graphValue Vmem f n a ↔ ∃ p ∈ G, entry ξ n a ∈ p := by
    refine (ExternalGround.values f n a).trans ?_
    unfold f
    rw [ZFSet.mem_sep]
    refine ⟨And.right,fun t => ⟨?_,t⟩⟩
    obtain ⟨p,hp,e⟩ := t
    obtain ⟨_,hn,ha⟩ := typed (g.1.1 p hp) e
    exact ZFSet.mem_prod.mpr ⟨_,hn,_,ha,rfl⟩
  have domain (n) : Vmem n ZFSet.omega ↔ ∃ a, graphValue Vmem f n a := by
    simp_rw [eq]
    exact ⟨tot n,fun ⟨a,p,hp,e⟩ => (typed (g.1.1 p hp) e).2.1⟩
  refine ⟨f,hf,⟨⟨domain,?_⟩,?_⟩,?_,eq⟩
  · intro n hn
    obtain ⟨a,ha⟩ := (domain n).mp hn
    refine ⟨a,ha,?_⟩
    intro b hb
    obtain ⟨p,hp,e⟩ := (eq n a).mp ha
    obtain ⟨q,hq,t⟩ := (eq n b).mp hb
    obtain ⟨s,hs,u,v⟩ := g.1.2.2.2 _ hp _ hq
    exact (mem_product.mp (g.1.1 s hs)).2.2 _ _ _ _
      ((stronger_iff.mp v).2.2 t) ((stronger_iff.mp u).2.2 e)
  · intro z hz
    obtain ⟨n,hn,a,_,e⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hz).1
    exact ⟨_,hn,a,(ExternalGround.pairs ..).mpr e⟩
  intro a
  simp_rw [eq]
  exact ⟨onto a,fun ⟨n,p,hp,e⟩ => (typed (g.1.1 p hp) e).2.2⟩

open scoped Classical
open private agree from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceTruth
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "s₂" x:max => some (some x)
local notation "s₅" x:max => some (some (some (some (some x))))

private theorem entrySub {I x y : ZFSet.{u}} (hx : x ∈ product I)
    (f : ∀ ξ n a, entry ξ n a ∈ x → entry ξ n a ∈ y) : x ⊆ y := by
  intro z hz
  obtain ⟨ξ,_,n,_,a,_,rfl⟩ := (mem_product.mp hx).2.1 _ hz
  exact f ξ n a hz

private theorem moved {I x : ZFSet.{u}} (hx : x ∈ product I)
    (σ : Equiv.Perm ZFSet.{u}) (hs : ∀ n ∈ ZFSet.omega, σ n ∈ ZFSet.omega) :
    ∃ y ∈ product I, ∀ ξ n a, entry ξ (σ n) a ∈ y ↔ entry ξ n a ∈ x := by
  have h (z : ↥x) := (mem_product.mp hx).2.1 z.val z.property
  choose i hi n hn a ha e using h
  let F := fun z => entry (i z) (σ (n z)) (a z)
  let y := ZFSet.range F
  have eq (ξ m b) : entry ξ m b ∈ y ↔ entry ξ (σ.symm m) b ∈ x := by
    rw [show y = ZFSet.range F from rfl,ZFSet.mem_range]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨rfl,t⟩ := ZFSet.pair_inj.mp hz
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp t
      rw [σ.symm_apply_apply,← e]
      exact z.property
    intro t
    let z : ↥x := ⟨_,t⟩
    obtain ⟨h₁,h₂⟩ := ZFSet.pair_inj.mp (e z)
    obtain ⟨h₂,h₃⟩ := ZFSet.pair_inj.mp h₂
    exact ⟨z,by unfold F; rw [← h₁,← h₂,← h₃,σ.apply_symm_apply]⟩
  refine ⟨y,mem_product.mpr ⟨?_,?_,?_⟩,fun ξ m b => by rw [eq,σ.symm_apply_apply]⟩
  · let _ : Finite ↥x := (mem_product.mp hx).1
    exact (Set.finite_range F).subset fun _ h => ZFSet.mem_range.mp h
  · intro z hz
    obtain ⟨s,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,hi s,_,hs _ (hn s),_,ha s,rfl⟩
  intro ξ m b c t l
  exact (mem_product.mp hx).2.2 _ _ _ _ ((eq ..).mp t) ((eq ..).mp l)

omit [Nonempty W] in
private theorem parts (tr : Core.transitiveClass Vmem W) {p : W}
    {ξ n a : ZFSet.{u}} (h : entry ξ n a ∈ p.val) : ξ ∈ W ∧ n ∈ W ∧ a ∈ W := by
  have dn {x y : ZFSet.{u}} (t : ZFSet.pair x y ∈ W) : x ∈ W ∧ y ∈ W := by
    obtain ⟨b,c,e,f,_⟩ := (inclLift tr).pairDown (z := ⟨_,t⟩) ((ExternalGround.pairs ..).mpr rfl)
    exact ⟨e ▸ b.property,f ▸ c.property⟩
  have d := dn (tr _ _ h p.property)
  exact ⟨d.1,dn d.2⟩

private theorem hitReal (tr : Core.transitiveClass Vmem W) (M : modelsZF E)
    {α : Type} (p i n a : α) (v : α → W) :
    @Formula.Realize L W (Core.interpret E) α (ChainCondition.Data.hitF p i n a) v ↔
      entry (v i).val (v n).val (v a).val ∈ (v p).val := by
  let _ := Core.interpret E
  have rp {β : Type} (x y z : β) (s : β → W) :
      @Formula.Realize L W (Core.interpret E) β (Core.pair x y z) s ↔
        kuratowski E (s x) (s y) (s z) := (graphFormulas E s x y z).1
  simp only [ChainCondition.Data.hitF,existClause,Formula.realize_inf,rp,realEval,Option.elim]
  have pair (t : W) (h : kuratowski E (v n) (v a) t) :=
    (ExternalGround.pairs ..).mp (((inclLift tr).pair ..).mp h)
  have eq (t : W) := ((inclLift tr).graph (v p) (v i) t).trans (ExternalGround.values ..)
  constructor
  · rintro ⟨t,ht,g⟩
    unfold entry
    rw [← pair t ht]
    exact (eq t).mp g
  intro h
  obtain ⟨t,ht,_⟩ := pairExists E M (v n) (v a)
  exact ⟨t,ht,(eq t).mpr (by rw [pair t ht]; exact h)⟩

private theorem swapAuto {P R : W} {I : ZFSet.{u}} (w : ground W)
    (e : P.val = product I) (r : R.val = order P.val)
    (b c : W) (hb : b.val ∈ ZFSet.omega) (hc : c.val ∈ ZFSet.omega) :
    ∃ π, ForceTruth.Automorphism E P R π ∧ ∀ p : W, E p P → ∀ ξ n a,
      entry ξ n a ∈ (π p).val ↔ entry ξ (Equiv.swap b.val c.val n) a ∈ p.val := by
  obtain ⟨tr,M⟩ := groundZF W w
  let σ := Equiv.swap b.val c.val
  have ss (n) : σ (σ n) = n := σ.symm_apply_apply n
  have hs (n) (hn : n ∈ ZFSet.omega) : σ n ∈ ZFSet.omega := by
    unfold σ
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  have mem (x : W) (hx : E x P) : x.val ∈ product I := e ▸ (show x.val ∈ P.val from hx)
  have move (x : W) : ∃ y : W, E x P → E y P ∧ ∀ ξ n a,
      entry ξ n a ∈ y.val ↔ entry ξ (σ n) a ∈ x.val := by
    by_cases h : E x P
    · obtain ⟨y,hy,f⟩ := moved (mem x h) σ hs
      rw [← e] at hy
      exact ⟨⟨y,tr _ _ hy P.property⟩,fun _ => ⟨hy,fun ξ n a => by
        have t := f ξ (σ n) a
        rwa [ss] at t⟩⟩
    exact ⟨x,fun g => (h g).elim⟩
  choose π hπ using move
  have maps (x) (hx : E x P) := (hπ x hx).1
  have invol (x) (hx : E x P) : π (π x) = x := by
    have t (ξ n a) : entry ξ n a ∈ (π (π x)).val ↔ entry ξ n a ∈ x.val := by
      rw [(hπ _ (maps x hx)).2,(hπ x hx).2,ss]
    exact Subtype.ext (ZFSet.ext fun z =>
      ⟨fun hz => entrySub (mem _ (maps _ (maps x hx))) (fun i m d => (t i m d).mp) hz,
       fun hz => entrySub (mem x hx) (fun i m d => (t i m d).mpr) hz⟩)
  have mono (x y) (hx : E x P) (hy : E y P) (s : x.val ⊆ y.val) :
      (π x).val ⊆ (π y).val := by
    apply entrySub (mem _ (maps x hx))
    intro i n a t
    exact ((hπ y hy).2 ..).mpr (s (((hπ x hx).2 ..).mp t))
  refine ⟨π,⟨⟨fun {x} hx => maps x hx,?_,?_⟩,?_,?_⟩,fun p hp => (hπ p hp).2⟩
  · intro x hx y hy t
    exact (invol x hx).symm.trans ((congrArg π t).trans (invol y hy))
  · intro x hx
    exact ⟨π x,maps x hx,invol x hx⟩
  · intro x y hx hy
    change graphValue E R _ _ ↔ graphValue E R _ _
    rw [(inclLift tr).graph,(inclLift tr).graph,r]
    constructor
    · intro h
      have t := mono _ _ (maps y hy) (maps x hx) (stronger_iff.mp h).2.2
      rw [invol x hx,invol y hy] at t
      exact stronger_iff.mpr ⟨hx,hy,t⟩
    exact fun h => stronger_iff.mpr ⟨maps x hx,maps y hy,mono y x hy hx (stronger_iff.mp h).2.2⟩
  let _ := Core.interpret E
  let H := fun (x y : W) => ∀ i n a : W, entry i.val n.val a.val ∈ y.val ↔
    entry i.val (σ n.val) a.val ∈ x.val
  let φ : Form (Option (Option (Fin 2))) :=
    Core.univ (Core.univ (Core.univ
      ((ChainCondition.Data.hitF v3 v2 v1 v0).iff
       ((Core.eq v1 (s₅ 0) ⊓ ChainCondition.Data.hitF v4 v2 (s₅ 1) v0) ⊔
        (Core.eq v1 (s₅ 1) ⊓ ChainCondition.Data.hitF v4 v2 (s₅ 0) v0) ⊔
        ((Core.eq v1 (s₅ 0)).not ⊓ (Core.eq v1 (s₅ 1)).not ⊓
          ChainCondition.Data.hitF v4 v2 v1 v0)))))
  obtain ⟨f,_,hf⟩ := relation M P P H φ ![b,c] (by
    intro x y
    simp only [Core.satisfies,φ,univClause,Formula.realize_iff,Formula.realize_sup,
      Formula.realize_inf,Formula.realize_not,eqReal,hitReal tr M,Option.elim]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro n
    apply forall_congr'
    intro a
    apply iff_congr Iff.rfl
    change ((n = b ∧ entry i.val c.val a.val ∈ x.val ∨
      n = c ∧ entry i.val b.val a.val ∈ x.val) ∨
      (n ≠ b ∧ n ≠ c) ∧ entry i.val n.val a.val ∈ x.val) ↔ _
    unfold σ
    rw [Equiv.swap_apply_def]
    by_cases t : n = b
    · subst n; by_cases j : b = c <;> simp [j]
    by_cases j : n = c
    · subst n; simp [t,Subtype.val_inj]
    simp [t,j,Subtype.val_inj])
  refine ⟨f,fun x hx y => (hf x y).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,hy,h⟩
    have z (i n a) (hi : i ∈ W) (hn : n ∈ W) (ha : a ∈ W) :
        entry i n a ∈ y.val ↔ entry i n a ∈ (π x).val :=
      (h ⟨_,hi⟩ ⟨_,hn⟩ ⟨_,ha⟩).trans ((hπ x hx).2 i n a).symm
    apply Subtype.ext
    apply ZFSet.ext
    intro t
    constructor
    · refine @entrySub I y.val (π x).val (mem y hy) ?_ t
      intro i n a ht
      obtain ⟨hi,hn,ha⟩ := parts tr ht
      exact (z _ _ _ hi hn ha).mp ht
    · refine @entrySub I (π x).val y.val (mem _ (maps x hx)) ?_ t
      intro i n a ht
      obtain ⟨hi,hn,ha⟩ := parts tr ht
      exact (z _ _ _ hi hn ha).mpr ht
  rintro rfl
  exact ⟨hx,maps x hx,fun i n a => (hπ x hx).2 ..⟩

private theorem compAuto (M : modelsZF E) {P R : W} {π τ : W → W}
    (h : ForceTruth.Automorphism E P R π) (g : ForceTruth.Automorphism E P R τ) :
    ForceTruth.Automorphism E P R (τ ∘ π) := by
  refine ⟨g.1.comp h.1,fun x y hx hy =>
    (g.2.1 _ _ (h.1.mapsTo hx) (h.1.mapsTo hy)).trans (h.2.1 x y hx hy),?_⟩
  obtain ⟨f,hf⟩ := h.2.2
  obtain ⟨l,hl⟩ := g.2.2
  let _ := Core.interpret E
  obtain ⟨d,_,hd⟩ := relation M P P
    (fun x y => ∃ z, graphValue E f x z ∧ graphValue E l z y)
    (Core.exist (Core.eval (some (s₂ 0)) v2 v0 ⊓ Core.eval (some (s₂ 1)) v0 v1))
    ![f,l] (by
      intro x y
      simp only [Core.satisfies,existClause,Formula.realize_inf,realEval,Option.elim]
      rfl)
  refine ⟨d,fun x hx y => (hd ..).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,_,z,t,s⟩
    obtain rfl := (hf x hx z).mp t
    exact (hl _ (h.1.mapsTo hx) _).mp s
  rintro rfl
  exact ⟨hx,g.1.mapsTo (h.1.mapsTo hx),π x,(hf x hx _).mpr rfl,
    (hl _ (h.1.mapsTo hx) _).mpr rfl⟩

theorem homogeneous : Expected.homogeneous.{u} := by
  intro W _ I P R w e r p q hp hq
  obtain ⟨tr,M⟩ := groundZF W w
  have mem (x : W) (hx : rel W x P) : x.val ∈ product I := e ▸ (show x.val ∈ P.val from hx)
  let dom := fun x : W => input '' x.val.toSet
  have fin (x) (hx : rel W x P) : (dom x).Finite := (mem_product.mp (mem x hx)).1.image input
  have used (x) (hx : rel W x P) {ξ n a} (t : entry ξ n a ∈ x.val) : n ∈ dom x :=
    ⟨_,t,inputEq (typed (mem x hx) t).2.1 (typed (mem x hx) t).2.2⟩
  have avoid (s : Set ZFSet.{u}) (hs : s.Finite) :
      ∃ π, ForceTruth.Automorphism (rel W) P R π ∧
        ∀ n ∈ s, ∀ ξ a, entry ξ n a ∉ (π p).val := by
    induction s,hs using Set.Finite.induction_on with
    | empty =>
      refine ⟨id,⟨Set.bijOn_id _,fun _ _ _ _ => Iff.rfl,?_⟩,fun _ h => h.elim⟩
      let _ := Core.interpret (rel W)
      obtain ⟨f,_,hf⟩ := relation M P P (fun x y => y = x)
        (Core.eq v0 v1) (Fin.elim0 : Fin 0 → W) (fun x y => eqReal ..)
      exact ⟨f,fun x hx y => (hf ..).trans
        ⟨fun t => t.2.2,fun t => ⟨hx,t.symm ▸ hx,t⟩⟩⟩
    | @insert n s hn fs ih =>
      obtain ⟨π,h,f⟩ := ih
      by_cases occ : ∃ ξ a, entry ξ n a ∈ (π p).val
      · obtain ⟨ξ,a,ht⟩ := occ
        have hx := h.1.mapsTo hp
        obtain ⟨hi,hn',ha⟩ := typed (mem _ hx) ht
        obtain ⟨m,hm,t⟩ := freshNat (((fin _ hx).union fs).insert n)
        have topP : top ∈ product I := (CollapseOrder.API.productOrder I).2.1
        have single := add topP hi hm ha (fun _ => ZFSet.notMem_empty _)
        rw [← e] at single
        have mw := (parts tr (p := ⟨_,tr _ _ single P.property⟩)
          (ξ := ξ) (n := m) (a := a) (ZFSet.mem_insert _ _)).2.1
        obtain ⟨τ,g,k⟩ := swapAuto w e r ⟨_,(parts tr ht).2.1⟩ ⟨_,mw⟩ hn' hm
        refine ⟨_,compAuto M h g,?_⟩
        intro l hl i b u
        have v : entry i (Equiv.swap n m l) b ∈ (π p).val := (k _ hx i l b).mp u
        rcases Set.mem_insert_iff.mp hl with rfl|hl
        · rw [Equiv.swap_apply_left] at v
          exact t (Set.mem_insert_of_mem _ (.inl (used _ hx v)))
        rw [Equiv.swap_apply_of_ne_of_ne (fun j : l = n => hn (j ▸ hl))
          (fun j : l = m => t (Set.mem_insert_of_mem _ (.inr (j ▸ hl))))] at v
        exact f _ hl i b v
      refine ⟨π,h,?_⟩
      intro l hl i b u
      rcases Set.mem_insert_iff.mp hl with rfl|hl
      · exact occ ⟨i,b,u⟩
      exact f _ hl i b u
  obtain ⟨π,h,f⟩ := avoid _ (fin q hq)
  refine ⟨π,h,?_⟩
  have t : ForceData.compatible (product I) (order (product I)) (π p).val q.val := by
    by_contra bad
    obtain ⟨ξ,n,a,b,u,v,_⟩ := ChainCondition.Data.conflict (mem _ (h.1.mapsTo hp)) (mem q hq) bad
    exact f n (used _ hq v) ξ a u
  rw [← e,← r] at t
  obtain ⟨z,hz,u,v⟩ := t
  exact ⟨⟨z,tr _ _ hz P.property⟩,hz,((inclLift tr).graph ..).mpr u,((inclLift tr).graph ..).mpr v⟩

theorem decision : Expected.decision.{u} := by
  intro W _ I P R o w e r t C c α φ x v h
  have pos : forcing W P.val R.val o.val :=
    ⟨w,P.property,R.property,by rw [r,e,t]; exact CollapseOrder.API.productOrder I⟩
  have ho : rel W o P := pos.2.2.2.2.1
  have nv (i) : Names.isName (rel W) P (v i) :=
    (agree w P _).mpr ((ForceData.API.nameLaws.1 ..).mp
      (evaluations.1 P.val o.val ho (x i).val (v i).val (h i)))
  have law := (ForceTruth.laws (rel W) (groundZF W w).2 C c P R (preorder W P R _ pos)
    v (ForcingSyntax.parse φ) Fin.elim0).1
  let F := FormulaTruth.F C (rel W) P R v (ForcingSyntax.parse φ) Fin.elim0
  by_cases a : ∃ p, rel W p P ∧ F p
  · obtain ⟨p,hp,fp⟩ := a
    left
    apply (law.2.1 o ho).mp
    intro q hq _
    obtain ⟨π,hπ,z,hz,u,s⟩ := homogeneous W I P R w e r p q hp hq
    obtain ⟨T,_,_,fix,k⟩ := ForceTruth.symmetry W P R o pos π hπ
    have y := (k C c φ v nv p hp).mpr fp
    rw [show T ∘ v = v from funext fun i => fix _ _ (h i)] at y
    exact ⟨z,hz,s,law.1 _ _ (hπ.1.mapsTo hp) hz u y⟩
  exact .inr fun p hp _ fp => a ⟨p,hp,fp⟩

local notation "s₃" x:max => some (some (some x))
local notation "s₄" x:max => some (some (some (some x)))

private def reaches (p i : W) :=
  ∃ t s, graphValue E p t s ∧ (i = t ∨ E i t)

private def reachesF {α : Type} (p i : α) : Form α :=
  Core.exist (Core.exist (Core.eval (s₂ p) v1 v0 ⊓
    (Core.eq (s₂ i) v1 ⊔ Core.mem (s₂ i) v1)))

private theorem boundSmall (D : ChainCondition.Data W k) (A : W)
    (s : ChainCondition.Sm k A) (sub : A.val ⊆ full k.val) :
    ∃ δ ∈ k.val, A.val ⊆ initial k.val δ := by
  let _ := Core.interpret E
  have gap : ∃ i : W, E i k ∧ ∀ p, E p A → ¬ reaches p i := by
    by_contra! all
    suffices ChainCondition.Sm k k by
      obtain ⟨l,c,hl⟩ := this
      exact D.init.2 _ hl c.2.1
    apply D.cover s reaches (n := 1)
      (Core.exactSet (Core.mem v0 (s₃ 0) ⊓ reachesF v2 v0) v0) ![k]
    · intro p a
      simp only [instanceRel,Core.satisfies,Core.exactSet,reachesF,reaches,univClause,
        existClause,Formula.realize_inf,Formula.realize_iff,Formula.realize_sup,
        memReal,realEval,eqReal,Option.elim]
      rfl
    · intro p
      apply cut D.zf k (reaches p) (reachesF (some 0) v0) ![p]
      intro x
      simp only [Core.satisfies,reachesF,reaches,existClause,Formula.realize_inf,
        Formula.realize_sup,memReal,realEval,eqReal,Option.elim]
      rfl
    · exact all
    intro p a hp h
    have ht := sub hp
    obtain ⟨δ,hd,b⟩ := D.supportBound (I := indices k.val) (fun _ x => x) ht
    apply D.mono (D.belowSmall hd)
    intro z hz
    let i : W := ⟨z,D.down hz⟩
    obtain ⟨_,t,u,g,j⟩ := (h i).mp hz
    have l := (ExternalGround.values ..).mp (((inclLift D.tr).graph ..).mp g)
    obtain ⟨ξ,_,n,_,v,_,e⟩ := (mem_product.mp ht).2.1 _ l
    have td : E t δ := by
      change t.val ∈ δ.val
      rw [(ZFSet.pair_inj.mp e).1]
      exact b ξ n v (e ▸ l)
    exact show E i δ from j.elim (fun eq => eq.symm ▸ td) ((ordMember D.init.1 hd).1 t td i)
  obtain ⟨δ,hd,h⟩ := gap
  refine ⟨δ.val,hd,?_⟩
  intro p hp
  let x : W := ⟨_,D.down hp⟩
  obtain ⟨fin,t,u⟩ := mem_product.mp (sub hp)
  refine mem_product.mpr ⟨fin,?_,u⟩
  intro z hz
  obtain ⟨ξ,hi,n,hn,a,ha,rfl⟩ := t _ hz
  have hk := (ZFSet.mem_sep.mp hi).1
  let i : W := ⟨ξ,D.down hk⟩
  have hw := (parts D.tr (p := x) hz).2
  obtain ⟨y,hy,_⟩ := pairExists E D.zf ⟨n,hw.1⟩ ⟨a,hw.2⟩
  have g : graphValue E x i y := by
    apply ((inclLift D.tr).graph ..).mpr
    apply (ExternalGround.values ..).mpr
    rw [(D.pairIff _ _ _).mp hy]
    exact hz
  have l : E i δ := by
    rcases D.init.1.2.2.2.1 δ hd i hk with j|j|j
    · exact (h x hp ⟨i,y,g,.inl j⟩).elim
    · exact (h x hp ⟨i,y,g,.inr j⟩).elim
    exact j
  exact ⟨ξ,ZFSet.mem_inter.mpr ⟨hi,l⟩,n,hn,a,ha,rfl⟩

private theorem boundCode (D : ChainCondition.Data W k) (P R L' : W)
    (e : P.val = full k.val) (r : R.val = order P.val)
    (anti : ∀ i, E i D.o → ∀ p q, E p P → E q P → graphValue E L' i p →
      graphValue E L' i q → Core.Forcing.compatible E P R p q → p = q) :
    ∃ δ ∈ k.val, ∀ i, E i D.o → ∀ p, E p P → graphValue E L' i p →
      p.val ∈ initial k.val δ := by
  let _ := Core.interpret E
  obtain ⟨A,hA⟩ := cut D.zf P (fun p => ∃ i, E i D.o ∧ graphValue E L' i p)
    (Core.bex (some 0) (Core.eval (s₂ 1) v0 v1)) ![D.o,L'] (by
      intro p
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,
        realEval,Option.elim]
      rfl)
  have sub : A.val ⊆ full k.val := by
    rw [← e]
    exact fun p hp => ((hA ⟨p,D.down hp⟩).mp hp).1
  have small : ChainCondition.Sm k A := by
    apply D.cover (D.belowSmall D.ok) (graphValue E L') (n := 2)
      (Core.exactSet (Core.mem v0 (s₃ 0) ⊓ Core.eval (s₃ 1) v2 v0) v0) ![A,L']
    · intro i a
      simp only [instanceRel,Core.satisfies,Core.exactSet,univClause,
        Formula.realize_inf,Formula.realize_iff,memReal,realEval,Option.elim]
      rfl
    · intro i
      exact cut D.zf A _ (Core.eval (some 0) (some 1) v0) ![L',i]
        (fun _ => realEval _ _ _ _)
    · exact fun p hp => ((hA p).mp hp).2
    intro i a hi h
    have sa : a.val ⊆ P.val := fun p hp =>
      ((hA _).mp (((h ⟨p,D.down hp⟩).mp hp).1)).1
    apply D.chainSmall (I := indices k.val) (fun _ x => x)
    change Core.Forcing.antichain Vmem (full k.val) (order (full k.val)) a.val
    rw [← e,← r]
    refine ⟨fun _ hx => sa hx,?_⟩
    intro p q hp hq ne c
    let x : W := ⟨p,D.down hp⟩
    let y : W := ⟨q,D.down hq⟩
    obtain ⟨z,hz,t,u⟩ := c
    exact ne (congrArg Subtype.val (anti i hi x y (sa hp) (sa hq)
      ((h x).mp hp).2 ((h y).mp hq).2
      ⟨⟨z,D.down hz⟩,hz,((inclLift D.tr).graph ..).mpr t,((inclLift D.tr).graph ..).mpr u⟩))
  obtain ⟨δ,hd,b⟩ := boundSmall D A small sub
  exact ⟨δ,hd,fun i hi p hp g => b ((hA p).mpr ⟨hp,i,hi,g⟩)⟩

open private useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private monoM from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private internal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Products

/-- Pull the positive slices of a deciding family back to the actual digits.
The name need only evaluate to a real at the given generic. -/
private theorem digitCode (D : ChainCondition.Data W k) (P R o τ : W)
    (G x : ZFSet.{u}) (pos : forcing W P.val R.val o.val) (g : generic W P.val R.val G)
    (nt : name P.val τ.val) (vx : valuation G τ.val x) :
    ∃ L' : W, (∀ i, E i D.o → ∀ p q, E p P → E q P → graphValue E L' i p →
        graphValue E L' i q → Core.Forcing.compatible E P R p q → p = q) ∧
      ∀ i, E i D.o → (i.val ∈ x ↔ ∃ p : W, p.val ∈ G ∧ graphValue E L' i p) := by
  obtain ⟨C,N,prog,groundLaw⟩ := Antichains.groundResults.{u}
  obtain ⟨law,ev,_⟩ := groundLaw W pos.1
  obtain ⟨_,_,code⟩ := prog
  have c := (code E D.zf P R).2.1
  have pre := preorder W P R o.val pos
  have topG : Core.Forcing.greatest E P R o :=
    ⟨pos.2.2.2.2.1,fun p hp => ((inclLift D.tr).graph ..).mpr (pos.2.2.2.2.2 _ hp)⟩
  have gen := internal (P := P) (R := R) D.tr g
  have bas := NiceProof.basicProof D.zf ev
  obtain ⟨y,hy,_⟩ := (law.2.2.1 o).1 D.o
  obtain ⟨B,n,s⟩ := NiceProof.solve D.zf D.ac C P R P o τ y
  let _ := Core.interpret E
  obtain ⟨L',_,hL⟩ := relation D.zf D.o P
    (fun i p => ∃ a, Names.check E N o i a ∧ graphValue E n a p)
    (Core.exist (useOne N.checkF (s₃ 0) v2 v0 ⊓ Core.eval (s₃ 1) v0 v1)) ![o,n] (by
      intro i p
      simp only [Core.satisfies,existClause,Formula.realize_inf,oneReal,realEval,Option.elim]
      rfl)
  have eq (i a) (hi : E i D.o) (ha : Names.check E N o i a) (p) (hp : E p P) :
      graphValue E L' i p ↔ graphValue E B a p ∧ Atomic.test E C.member P R a τ p := by
    refine (hL i p).trans (Iff.trans ?_ (NiceProof.positive bas s a p))
    refine ⟨?_,fun t => ⟨hi,hp,a,ha,t⟩⟩
    rintro ⟨_,_,b,hb,t⟩
    rwa [((law.2.2.1 o).1 i).unique ha hb]
  refine ⟨L',?_,?_⟩
  · intro i hi p q hp hq j l comp
    obtain ⟨a,ha,_⟩ := (law.2.2.1 o).1 i
    exact s.2.1 a p q ((eq i a hi ha p hp).mp j).1 ((eq i a hi ha q hq).mp l).1 comp
  intro i hi
  obtain ⟨a,ha,_⟩ := (law.2.2.1 o).1 i
  have ca := (namesAgree E Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)
    (fun y z hz => ⟨⟨z,D.tr _ _ hz y.property⟩,rfl⟩) D.zf N law).2.1 o i a |>.mp ha
  have na := evaluations.1 P.val o.val topG.1 i.val a.val ca
  have va := (evaluations.2.2.1 _ _ _ _ pos.2.2.2 g.1).1 i.val a.val ca
  have th := (ForceAtomic.truth W P R o.val G pos g C c a τ i.val x
    ((ForceData.API.nameLaws.1 ..).mp na) nt va vx).1
  refine th.trans ⟨?_,fun ⟨p,hp,j⟩ => ⟨p,hp,((eq i a hi ha p (gen.1.1 p hp)).mp j).2⟩⟩
  rintro ⟨p,hp,t⟩
  have dom : ∃ b, graphValue E y a b := by
    obtain ⟨z,hz,_⟩ := pairExists E D.zf a o
    exact ⟨o,z,((law.2.2.1 o).2 D.o y hy z).mpr ⟨i,hi,a,ha,hz⟩,hz⟩
  obtain ⟨U,hU⟩ := cut D.zf P
    (fun z => ∃ q, graphValue E B a q ∧ graphValue E R z q)
    (Core.exist (Core.eval (s₂ 0) (s₂ 1) v0 ⊓ Core.eval (s₂ 2) v1 v0)) ![B,a,R]
    (by
      intro z
      simp only [Core.satisfies,existClause,Formula.realize_inf,realEval,Option.elim]
      rfl)
  have d : Core.Forcing.dense E P R U := by
    refine ⟨fun z hz => ((hU z).mp hz).1,?_⟩
    intro z hz
    obtain ⟨q,j,b,hb,bz,bq⟩ := NiceProof.cover c ⟨pre,topG⟩
      ⟨fun _ h => h,fun v hv => ⟨v,hv,pre.2.2.1 v hv⟩⟩ topG.1 s dom z hz (topG.2 z hz)
    exact ⟨b,(hU b).mpr ⟨hb,q,j,bq⟩,bz⟩
  obtain ⟨z,hz,zu⟩ := gen.2 U d
  obtain ⟨_,q,j,zq⟩ := (hU z).mp zu
  obtain ⟨_,hq,_,dec⟩ := NiceProof.admissible bas s j
  have qg := gen.1.2.2.1 _ hz q hq zq
  refine ⟨q,qg,(eq i a hi ha q hq).mpr ⟨j,dec.resolve_right ?_⟩⟩
  intro no
  obtain ⟨v,hv,vp,vq⟩ := gen.1.2.2.2 p hp q qg
  exact no ⟨v,gen.1.1 v hv,vq,monoM c pre.2.2 (gen.1.1 p hp) (gen.1.1 v hv) vp t⟩

private theorem initialSub {κ δ p : ZFSet.{u}} (hp : p ∈ initial κ δ) :
    p ∈ full κ ∧ project (below κ δ) p = p ∧ project (above κ δ) p = top := by
  obtain ⟨f,t,u⟩ := mem_product.mp hp
  refine ⟨mem_product.mpr ⟨f,?_,u⟩,?_,?_⟩
  · intro z hz
    obtain ⟨ξ,hξ,n,hn,a,ha,e⟩ := t _ hz
    exact ⟨ξ,(ZFSet.mem_inter.mp hξ).1,n,hn,a,ha,e⟩
  · apply ZFSet.ext
    intro z
    refine ZFSet.mem_sep.trans ⟨And.left,fun h => ⟨h,?_⟩⟩
    obtain ⟨ξ,hξ,n,_,a,_,e⟩ := t _ h
    exact ⟨ξ,hξ,_,e⟩
  apply ZFSet.ext
  intro z
  refine iff_of_false ?_ (ZFSet.notMem_empty _)
  intro h
  obtain ⟨hz,ξ,hξ,b,rfl⟩ := ZFSet.mem_sep.mp h
  obtain ⟨η,hη,n,_,a,_,e⟩ := t _ hz
  obtain ⟨rfl,_⟩ := ZFSet.pair_inj.mp e
  exact (ZFSet.mem_sep.mp hξ).2 (ZFSet.mem_inter.mp hη).2

omit [Nonempty W] in
private theorem readCode {U : Set ZFSet.{u}} (m : SetTheory.transitiveModel Vmem U Core.ZFC)
    (wu : W ⊆ U) (tr : Core.transitiveClass Vmem W)
    (A L' : W) (H x : ZFSet.{u}) (hu : H ∈ U) (sub : x ⊆ A.val)
    (code : ∀ i, E i A → (i.val ∈ x ↔ ∃ p : W, p.val ∈ H ∧ graphValue E L' i p)) :
    x ∈ U := by
  let _ : Nonempty U := ⟨⟨H,hu⟩⟩
  have M : modelsZF (rel U) := fun σ hs => m.2.2 σ (Set.mem_insert_of_mem _ hs)
  let J : U := ⟨_,hu⟩
  let B : U := ⟨_,wu L'.property⟩
  let T : U := ⟨_,wu A.property⟩
  let _ := Core.interpret (rel U)
  obtain ⟨d,hd⟩ := cut M T (fun i => ∃ p, rel U p J ∧ graphValue (rel U) B i p)
    (Core.bex (some 0) (Core.eval (s₂ 1) v1 v0)) ![J,B] (by
      intro i
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,realEval,Option.elim]
      rfl)
  suffices d.val = x by rw [← this]; exact d.property
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    let i : U := ⟨_,m.2.1 _ _ hz d.property⟩
    obtain ⟨hi,p,hp,g⟩ := (hd i).mp hz
    let j : W := ⟨z,tr _ _ hi A.property⟩
    have v := ((inclLift m.2.1).graph ..).mp g
    have t := (ExternalGround.values ..).mp v
    obtain ⟨a,b,_,e,_⟩ := (inclLift tr).pairDown (z := ⟨_,tr _ _ t L'.property⟩)
      ((ExternalGround.pairs i.val p.val _).mpr rfl)
    exact (code j hi).mpr ⟨b,show b.val ∈ H by rw [e]; exact hp,
      ((inclLift tr).graph L' j b).mpr (by rw [e]; exact v)⟩
  intro hz
  let i : W := ⟨z,tr _ _ (sub hz) A.property⟩
  obtain ⟨p,hp,g⟩ := (code i (sub hz)).mp hz
  exact (hd ⟨_,wu i.property⟩).mpr ⟨sub hz,⟨_,wu p.property⟩,hp,
    ((inclLift m.2.1).graph ..).mpr (((inclLift tr).graph ..).mp g)⟩

theorem boundedReals : Expected.boundedReals.{u} := by
  intro W κ G hc g x hx sub
  let k : W := ⟨κ,hc.2.choose⟩
  let _ : Nonempty W := ⟨k⟩
  obtain ⟨D⟩ := ChainCondition.getData (k := k) hc
  obtain ⟨hi,h⟩ := orders W κ hc
  have pos := h _ hi fun _ hz => hz
  let P : W := ⟨_,pos.2.1⟩
  let R : W := ⟨_,pos.2.2.1⟩
  let o : W := ⟨top,D.down (a := P) pos.2.2.2.2.1⟩
  obtain ⟨τ,hw,nt,vx⟩ := hx
  obtain ⟨L',anti,code⟩ := digitCode D P R o ⟨τ,hw⟩ G x pos g nt vx
  obtain ⟨δ,hd,b⟩ := boundCode D P R L' rfl rfl anti
  obtain ⟨H,K,gh,gk,f,_⟩ := factorization W κ G δ hc hd g
  have tk : top ∈ K := by
    obtain ⟨p,hp⟩ := gk.1.2.1
    have t := (CollapseOrder.API.productOrder (above κ δ)).2
    exact gk.1.2.2.1 p hp top t.1 (t.2 p (gk.1.1 p hp))
  have j (p) (hp : p ∈ initial κ δ) : p ∈ H ↔ p ∈ G := by
    obtain ⟨t,l,r⟩ := initialSub hp
    rw [f p t,l,r,and_iff_left tk]
  refine ⟨δ,hd,H,gh,j,?_⟩
  let _ := Core.interpret (rel W)
  have hl : below κ δ ∈ W := by
    let i : W := ⟨_,hi⟩
    let d : W := ⟨δ,D.down hd⟩
    have e : below κ δ = ZFSet.sep (fun z => z ∈ δ) i.val :=
      ZFSet.ext fun _ => ZFSet.mem_inter.trans ZFSet.mem_sep.symm
    rw [e]
    exact sepIn D.tr D.zf i _ (Core.mem none (some 0)) ![d] (fun z => by
      simp only [Core.satisfies,memReal,Option.elim]; rfl)
  have l := h _ hl fun _ hz => (ZFSet.mem_inter.mp hz).1
  obtain ⟨m,wu,hu,_⟩ := Forcing.preservation W _ _ _ _ l gh
  apply readCode m wu D.tr D.o L' H x hu (by rwa [omegaEq D])
  intro i hi
  refine (code i hi).trans ⟨?_,?_⟩
  · rintro ⟨p,hp,t⟩
    exact ⟨p,(j _ (b i hi p (g.1.1 _ hp) t)).mpr hp,t⟩
  rintro ⟨p,hp,t⟩
  exact ⟨p,(j _ (gh.1.1 _ hp)).mp hp,t⟩

end PC2D1.FND06.Collapse
