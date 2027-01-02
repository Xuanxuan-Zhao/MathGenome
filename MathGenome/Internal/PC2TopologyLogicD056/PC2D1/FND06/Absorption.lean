import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Absorption
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Collapse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.AbsorptionTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.AbsorptionTransport
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open private sepIn keys key legal finiteRep from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Collapse
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
universe u
namespace PC2D1.FND06.Absorption
variable {W : Set ZFSet.{u}} [Nonempty W] {κ δ : ZFSet.{u}}

theorem densePossible (w : ground W) {P R Q S f : W}
    (e : Dense.Emb (rel W) P R Q S f) (V) :
    possible W P.val R.val V ↔ possible W Q.val S.val V := by
  obtain ⟨a,b⟩ := Products.denseEmbedding W w P R Q S f e
  constructor
  · rintro ⟨G,g,rfl⟩
    obtain ⟨K,h⟩ := a G g
    exact ⟨K,h.2.1,h.2.2.2.2⟩
  rintro ⟨K,k,rfl⟩
  obtain ⟨G,h⟩ := b K k
  exact ⟨G,h.1,h.2.2.2.2.symm⟩

theorem rectanglePossible {P R o Q S t : W}
    (p : forcing W P.val R.val o.val) (q : forcing W Q.val S.val t.val) :
    ∃ D T, Products.rectangle W P R Q S D T ∧ ∀ V,
      followed W P.val R.val Q.val S.val V ↔ possible W D.val T.val V := by
  obtain ⟨D,T,r,a,b⟩ := Products.product W P R o Q S t p q
  refine ⟨D,T,r,fun V => ⟨?_,?_⟩⟩
  · rintro ⟨G,g,H,h,rfl⟩
    exact ⟨_,(a G H g h).1,(a G H g h).2.symm⟩
  rintro ⟨K,k,rfl⟩
  obtain ⟨G,H,g,h,_,e⟩ := b K k
  exact ⟨G,g,H,h,e⟩

theorem cutOrders (c : context W κ) (d : δ ∈ κ) :
    forcing W (initial κ δ) (order (initial κ δ)) top ∧
    forcing W (tail κ δ) (order (tail κ δ)) top := by
  obtain ⟨tr,M⟩ := groundZF W c.1
  obtain ⟨hi,h⟩ := Collapse.orders W κ c
  let i : W := ⟨_,hi⟩
  let a : W := ⟨δ,tr _ _ d c.2.choose⟩
  let _ := Core.interpret (rel W)
  constructor
  · apply h _ _ (fun _ hx => (ZFSet.mem_inter.mp hx).1)
    have e : below κ δ = ZFSet.sep (fun x => x ∈ δ) i.val :=
      ZFSet.ext fun _ => ZFSet.mem_inter.trans ZFSet.mem_sep.symm
    change below κ δ ∈ W
    rw [e]
    exact sepIn tr M i _ (Core.mem none (some 0)) ![a] (fun x => by
      simp only [Core.satisfies,memReal,Option.elim]; rfl)
  apply h _ _ (fun _ hx => (ZFSet.mem_sep.mp hx).1)
  exact sepIn tr M i (fun x => x ∉ δ)
    (Core.mem none (some 0)).not ![a] (fun x => by
      simp only [Core.satisfies,Formula.realize_not,memReal,Option.elim]; rfl)

/-- Both directions of the cut, including assembly from successive generics. -/
theorem cutPossible (c : context W κ) (d : δ ∈ κ) (V) :
    followed W (initial κ δ) (order (initial κ δ)) (tail κ δ) (order (tail κ δ)) V ↔
      possible W (full κ) (order (full κ)) V := by
  obtain ⟨l,r⟩ := cutOrders c d
  obtain ⟨hi,h⟩ := Collapse.orders W κ c
  have a := h _ hi fun _ hx => hx
  have tr := (groundZF W c.1).1
  let P : W := ⟨_,l.2.1⟩
  let R : W := ⟨_,l.2.2.1⟩
  let Q : W := ⟨_,r.2.1⟩
  let S : W := ⟨_,r.2.2.1⟩
  let U : W := ⟨_,a.2.1⟩
  let B : W := ⟨_,a.2.2.1⟩
  let o : W := ⟨top,tr _ _ l.2.2.2.2.1 P.property⟩
  obtain ⟨D,T,rect,e⟩ := rectanglePossible (P := P) (R := R) (o := o)
    (Q := Q) (S := S) (t := o) l r
  have dis : Disjoint (keys (below κ δ)) (keys (above κ δ)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨ξ,hξ,n,rfl⟩ ⟨η,hη,m,j⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp j
    exact (ZFSet.mem_sep.mp hη).2 (ZFSet.mem_inter.mp hξ).2
  have eq : keys (indices κ) = keys (below κ δ) ∪ keys (above κ δ) := by
    ext z
    constructor
    · rintro ⟨ξ,hξ,n,rfl⟩
      by_cases t : ξ ∈ δ
      · exact .inl ⟨ξ,ZFSet.mem_inter.mpr ⟨hξ,t⟩,n,rfl⟩
      exact .inr ⟨ξ,ZFSet.mem_sep.mpr ⟨hξ,t⟩,n,rfl⟩
    rintro (⟨ξ,hξ,n,j⟩|⟨ξ,hξ,n,j⟩)
    · exact ⟨ξ,(ZFSet.mem_inter.mp hξ).1,n,j⟩
    exact ⟨ξ,(ZFSet.mem_sep.mp hξ).1,n,j⟩
  have all := finiteRep tr (indices κ) U B rfl rfl
  rw [eq] at all
  obtain ⟨f,emb,_⟩ := Products.grouping W c.1 _ _ _ _ _ dis P R Q S D T U B
    (finiteRep tr _ P R rfl rfl) (finiteRep tr _ Q S rfl rfl) all rect (preorder W U B top a)
  exact (e V).trans (densePossible c.1 emb V)

open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private powerBound from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
open private higher selfCard selfCof from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
local notation "E" => rel W

/-- A cofinal family of at most b ordinals below b⁺ would cover b⁺ by
at most b sets of size at most b. All cardinal comparisons are internal. -/
private theorem regularSucc {k b l : W} (D : ChainCondition.Data W k)
    (s : isSuccessorCardinal E b l) (ob : setIncl E D.o b) :
    regularUncountable E l := by
  have M := D.zf
  have i := s.2.1
  have ol := i.1.1 b s.2.2.1
  refine ⟨i,⟨⟨l,selfCof i.1,selfCard M i⟩,?_⟩,D.o,D.ho,?_⟩
  · rintro t ht ⟨a,co,ca⟩
    obtain ⟨big,_,small⟩ := successorBounds E M b l s
    have ab := injectionTrans M (sizeInjections M ca.2.1).1 ((small t).mp ht).2
    have id : injectsInto E a a := inclusionInjection M fun _ x => x
    obtain ⟨f,hf,rg,_⟩ := cantorBernstein E M a a id id
    obtain ⟨u,hu,ub⟩ := boundedUnion E M D.ac b D.o s.1 D.ho ob a f hf ab
      (fun j y h => ((small y).mp (co.2.1 y ((rg y).mpr ⟨j,h⟩))).2)
    apply big
    apply injectionTrans M _ ub
    apply inclusionInjection M
    intro x hx
    obtain ⟨y,hy,xy⟩ := higher i.1
      (infiniteInitialLimit E M l D.o i D.ho (fun z hz => ol z (ob z hz))) hx
    obtain ⟨z,hz,yz⟩ := co.2.2 y hy
    obtain ⟨j,hj⟩ := (rg z).mp hz
    refine (hu x).mpr ⟨j,z,hj,?_⟩
    rcases yz with h|rfl
    · exact (ordMember i.1 (co.2.1 z hz)).1 y h x xy
    exact xy
  rcases (ordinalComparison E M D.o b (omegaInitial M D.ac D.ho).1 s.1.1).1 with h|h|h
  · exact ol _ h
  · exact h.symm ▸ s.2.2.1
  exact (ZFSet.mem_irrefl _ (ob b h)).elim

private theorem regularBetween {k a : W} (D : ChainCondition.Data W k)
    (ha : E a k) : ∃ l : W, E a l ∧ E l k ∧ regularUncountable E l := by
  obtain ⟨t,ct,ht⟩ := D.belowSmall ha
  have it := cardInitial D.zf ct
  have io := omegaInitial D.zf D.ac D.ho
  have aux : ∃ b : W, isInitial E b ∧ E b k ∧ setIncl E D.o b ∧ setIncl E t b := by
    rcases (ordinalComparison E D.zf D.o t io.1 it.1).1 with h|h|h
    · exact ⟨t,it,ht,it.1.1 _ h,fun _ x => x⟩
    · subst t
      exact ⟨D.o,io,D.ok,fun _ x => x,fun _ x => x⟩
    exact ⟨D.o,io,D.ok,fun _ x => x,io.1.1 _ h⟩
  obtain ⟨b,ib,bk,ob,tb⟩ := aux
  obtain ⟨l,s,_⟩ := hartogsSuccessor E D.zf b ib
  have small := (successorBounds E D.zf b l s).2.2
  refine ⟨l,(small a).mpr ⟨ordMember D.init.1 ha,injectionTrans D.zf
    (sizeInjections D.zf ct.2.1).1 (inclusionInjection D.zf tb)⟩,?_,regularSucc D s ob⟩
  rcases (ordinalComparison E D.zf l k s.2.1.1 D.init.1).1 with h|h|h
  · exact h
  · subst l
    obtain ⟨p,hp⟩ := power D.zf b
    have sp := powerBound D.zf D.ac (v := fun _ => k) (i := ()) D.lim (D.belowSmall bk) hp
    obtain ⟨u,cu,hu⟩ := sp
    exact ((cantorPower E D.zf b p hp).2.1 (injectionTrans D.zf
      (sizeInjections D.zf cu.2.1).1 ((small u).mp hu).2)).elim
  exact (s.2.2.2 k h ⟨D.init,bk⟩).elim

theorem coordinateAbove (c : context W κ) (d : δ ∈ κ) (P I : W)
    (e : I.val = initial κ δ) (s : ChainCondition.small W κ P.val) :
    ∃ l : W, l.val ∈ above κ δ ∧ regularUncountable E l ∧
      SmallForcing.Small E l I ∧ SmallForcing.Small E l P := by
  let k : W := ⟨κ,c.2.choose⟩
  obtain ⟨D⟩ := ChainCondition.getData (k := k) c
  let a : W := ⟨δ,D.down (a := k) d⟩
  have si : ChainCondition.small W κ I.val := by
    have m := I.property
    rw [e] at m ⊢
    exact (ChainCondition.API.bounded W κ (below κ δ) δ c
      (fun _ h => (ZFSet.mem_inter.mp h).1) d (fun _ h => (ZFSet.mem_inter.mp h).2)).2 m
  obtain ⟨_,i,ci,hi⟩ := si
  obtain ⟨_,p,cp,hp⟩ := s
  obtain ⟨b,hb,ib,pb⟩ := D.larger (a := i) (b := p) hi hp
  obtain ⟨z,hz,bz,az⟩ := D.larger (b := a) hb d
  obtain ⟨l,zl,lk,r⟩ := regularBetween D hz
  have lower (x : W) (hx : E x k) (sub : x.val ⊆ z.val) : E x l := by
    rcases D.init.1.2.2.2.1 x hx z hz with h|h|h
    · exact h.symm ▸ zl
    · exact r.1.1.1 z zl x h
    exact (ZFSet.mem_irrefl z.val (sub h)).elim
  refine ⟨l,ZFSet.mem_sep.mpr ⟨ZFSet.mem_sep.mpr ⟨lk,?_,?_⟩,
    ZFSet.mem_asymm (lower a d az)⟩,r,⟨i,ci,lower i hi (fun _ h => bz (ib h))⟩,
    ⟨p,cp,lower p hp (fun _ h => bz (pb h))⟩⟩
  · have tr (x : W) (ox : isOrdSet E x) : x.val.IsTransitive :=
      fun y hy t ht => ox.1 ⟨y,D.down hy⟩ hy ⟨t,D.tr _ _ ht (D.down hy)⟩ ht
    exact ⟨tr l r.1.1,fun {_ _ y} h g m => tr ⟨y,D.down m⟩ (ordMember r.1.1 m) _ g h⟩
  obtain ⟨o,ho,ol⟩ := r.2.2
  let D' : ChainCondition.Data W k :=
    { D with o := o, ho := ho, ok := D.init.1.1 l lk o ol }
  exact fun x hx => r.1.1.1 o ol ⟨x,D.down (a := o) (D'.omegaSub hx)⟩ (D'.omegaSub hx)

/-- The same regular coordinate supplies both dense copies of the sequence tree. -/
theorem trees : Expected.trees.{u} := by
  intro W κ δ P R o c d p s
  letI : Nonempty W := ⟨P⟩
  have g := (cutOrders c d).1
  let I : W := ⟨_,g.2.1⟩
  let J : W := ⟨_,g.2.2.1⟩
  let t : W := ⟨top,(groundZF W c.1).1 _ _ g.2.2.2.2.1 I.property⟩
  obtain ⟨l,h,r,i,q⟩ := coordinateAbove c d P I rfl s
  have m := (ZFSet.mem_sep.mp h).1
  exact ⟨l,I,J,h,r,rfl,rfl,i,q,
    AbsorptionTree.result W κ l I J t c m r g i,
    AbsorptionTree.result W κ l P R o c m r p q⟩

/-- Transport the comparison through the rest of the tail, then reassemble the cut. -/
theorem absorption : Expected.absorption.{u} := by
  intro W κ δ P R o c d p s V
  letI : Nonempty W := ⟨P⟩
  obtain ⟨l,I,J,h,_,i,j,_,_,ti,tp⟩ := trees W κ δ P R o c d p s
  have g : forcing W I.val J.val top := by rw [j,i]; exact (cutOrders c d).1
  let t : W := ⟨top,(groundZF W c.1).1 _ _ g.2.2.2.2.1 I.property⟩
  have eq := AbsorptionTransport.result W κ δ l P R o I J t c d h p g tp ti V
  rw [j,i] at eq
  exact eq.trans (cutPossible c d V)

end PC2D1.FND06.Absorption
