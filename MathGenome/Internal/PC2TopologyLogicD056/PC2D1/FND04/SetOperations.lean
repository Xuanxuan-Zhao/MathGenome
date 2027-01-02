import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SetOperations
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SetFamilies
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Recursion
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND04.SetOperations
open SetFamilies JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Recursion
open JointFoundations.FND02.Reflection (D)
open private graphExt extSet unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

section
variable {M : Type u} [Nonempty M] {E : M → M → Prop} (Z : modelsZF E)
variable {H G A B D₀ r b t w K f g x y z : M}
omit [Nonempty M] in
theorem dom (hf : graphOn E f G) (v : graphValue E f x y) : E x G :=
  (hf.1.1 x).mpr ⟨_,v⟩
omit [Nonempty M] in
theorem agree (hf : graphOn E f G) (v : graphValue E f x y) (u : graphValue E f x z) : y = z :=
  (hf.1.2 x (dom hf v)).unique v u

include Z in
theorem graph_eq (hf : graphOn E f G) (hg : graphOn E g G)
    (h : ∀ x y z, graphValue E f x y → graphValue E g x z → y = z) : f = g := by
  apply graphExt Z hf hg
  intro i a
  constructor
  · intro v
    obtain ⟨c,u⟩ := (hg.1.2 i (dom hf v)).exists
    exact (h i a c v u).symm ▸ u
  · intro v
    obtain ⟨c,u⟩ := (hf.1.2 i (dom hg v)).exists
    exact (h i c a u v) ▸ u

include Z in
theorem coords {a c : M} (p : kuratowski E x y z) (q : kuratowski E a c z) :
    x = a ∧ y = c := (pairEquality E Z _ _ _ _ _ _ p q).mp rfl

-- The rule ignores the history. The empty predecessor graph works on any internal set.
include Z in
theorem build (G : M) (R : M → M → Prop)
    (d : D E (fun s : Bool → M => R (s true) (s false)))
    (tot : ∀ i, E i G → ∃! a, R i a) :
    ∃ f, graphOn E f G ∧ ∀ i a, graphValue E f i a → R i a := by
  obtain ⟨n,p,v,h⟩ := D.binary (R := R) d
  let q : Rule n := FirstOrder.Language.Formula.relabel (Option.map some) p
  have spec (i g a : M) : ruleValue E q v i g a ↔ R i a := by
    let _ := Core.interpret E
    refine FirstOrder.Language.Formula.realize_relabel.trans (Iff.trans ?_ (h i a))
    unfold instanceRel Core.satisfies
    apply iff_of_eq
    congr 1
    funext j
    cases j <;> rfl
  obtain ⟨e,he⟩ := (emptySetSemantics E).mp (Z _ ((memZF _).mpr (.inr (.inl rfl))))
  have wf : minimalProperty E G e := by
    rintro c _ ⟨i,hi⟩
    exact ⟨i,hi,fun _ _ ⟨z,hz,_⟩ => he z hz⟩
  have total : totalRule E q v G e := by
    intro i hi _ _ g _
    simp only [spec]
    exact tot i hi
  obtain ⟨f,sol,_⟩ := (PC2D1.FND06.Recursion.setAndClosure E Z).2 q v G e wf total
  refine ⟨f,sol.2.1,?_⟩
  intro i a va
  obtain ⟨_,_,g,_,c,vc,hc⟩ := sol.2.2 i (dom sol.2.1 va)
  exact agree sol.2.1 vc va ▸ (spec i g c).mp hc

variable {α : Type}
theorem pairD (E : M → M → Prop) (i j k : α) :
    D E (fun s => kuratowski E (s i) (s j) (s k)) :=
  ⟨Fin 3,inferInstance,Core.pair 0 1 2,![.inl i,.inl j,.inl k],
    fun _s => (graphFormulas E _ 0 1 2).1⟩

theorem valD (E : M → M → Prop) (f : M) (i j : α) :
    D E (fun s => graphValue E f (s i) (s j)) :=
  (Reflection.graphD E (0 : Fin 3) 1 2).sub ![.inr f,.inl i,.inl j]

include Z in
theorem reindexGraph (m : IsMap E H G r) (a : graphOn E f G) :
    ∃! b, IsReindex E H G r f b := by
  let R := fun i y => ∃ j, graphValue E r i j ∧ graphValue E f j y
  have d : D E (fun s : Bool → M => R (s true) (s false)) := by
    unfold R
    apply D.ex
    exact (valD E r (some true) none).and (valD E f none (some false))
  have tot (i) (hi : E i H) : ∃! y, R i y := by
    obtain ⟨j,v⟩ := (m.1.1.2 i hi).exists
    obtain ⟨y,u⟩ := (a.1.2 j (m.2 _ _ v)).exists
    refine ⟨y,⟨j,v,u⟩,?_⟩
    rintro z ⟨k,w,t⟩
    obtain rfl := agree m.1 v w
    exact agree a t u
  obtain ⟨b,hb,h⟩ := build Z H R d tot
  have hb' : IsReindex E H G r f b := by
    refine ⟨m,a,hb,?_⟩
    intro i j v y
    constructor
    · intro u
      obtain ⟨k,w,t⟩ := h i y u
      exact (agree m.1 w v) ▸ t
    · intro u
      obtain ⟨z,w⟩ := (hb.1.2 i (dom m.1 v)).exists
      exact (tot i (dom m.1 v)).unique (h i z w) ⟨j,v,u⟩ ▸ w
  refine ⟨b,hb',?_⟩
  intro c hc
  apply graph_eq Z hc.2.2.1 hb
  intro i y z v w
  obtain ⟨j,u,t⟩ := h i z w
  exact agree a ((hc.2.2.2 _ _ u _).mp v) t

theorem inD (E : M → M → Prop) (a : M) (i : α) : D E (fun s => E (s i) a) :=
  (D.mem E true false).sub (fun b => if b then .inl i else .inr a)

include Z in
private theorem subsetOf (U : M) (P : M → Prop)
    (d : D E (fun s : Unit → M => P (s ()))) (h : ∀ z, P z → E z U) :
    ∃! S, ∀ z, E z S ↔ P z := by
  obtain ⟨n,p,v,r⟩ := Reflection.one (P := P) d
  obtain ⟨S,k,_⟩ := exactSubset E Z p v U
  have e (z) : E z S ↔ P z := (k z).trans (by rw [r]; exact and_iff_right_of_imp (h z))
  exact ⟨S,e,fun _ q => extSet Z fun z => (q z).trans (e z).symm⟩

include Z in
private theorem bound (X B : M) :
    ∃ U, ∀ a b z p Y, E a X → graphValue E B p Y → E b Y → kuratowski E a b z → E z U := by
  obtain ⟨r,hr,_⟩ := existsRange E Z B
  obtain ⟨v,hv⟩ := unionSet Z r
  obtain ⟨u,hu,_⟩ := existsProduct E Z X v
  exact ⟨u,fun a b z p Y ha h hb k =>
    (hu z).mpr ⟨a,ha,b,(hv b).mpr ⟨Y,(hr Y).mpr ⟨p,h⟩,hb⟩,k⟩⟩

include Z in
theorem extension (a : IsFamily E G A) : ∃! S, IsExtension E G A S := by
  obtain ⟨u,h⟩ := bound Z G A
  unfold IsExtension
  simp only [a,true_and]
  apply subsetOf Z u
  · apply D.ex
    apply D.ex
    apply D.ex
    exact (inD E G (some (some none))).and
      ((valD E A (some (some none)) (some none)).and
        ((D.mem E none (some none)).and (pairD E (some (some none)) none (some (some (some ()))))))
  · rintro z ⟨i,X,b,hi,v,hb,k⟩
    exact h i b z i X hi v hb k

local notation "i0" => none
local notation "i1" => some none
local notation "i2" => some (some none)
local notation "i3" => some (some (some none))
local notation "up4" x:max => some (some (some (some x)))

private theorem entryD (E : M → M → Prop) (B : M) (g X z : α) :
    D E (fun s => ∃ a p Y b, E a (s X) ∧ kuratowski E (s g) a p ∧
      graphValue E B p Y ∧ E b Y ∧ kuratowski E a b (s z)) := by
  apply D.ex
  apply D.ex
  apply D.ex
  apply D.ex
  exact (D.mem E i3 (up4 X)).and ((pairD E (up4 g) i3 i2).and
    ((valD E B i2 i1).and ((D.mem E i0 i1).and (pairD E i3 i0 (up4 z)))))

private theorem iffD {P Q : (α → M) → Prop} (p : D E P) (q : D E Q) :
    D E (fun s => P s ↔ Q s) :=
  ((p.imp q).and (q.imp p)).cong fun _ => iff_def.symm

include Z in
theorem sumAtExists (B g X : M) : ∃! S, SumAt E B g X S := by
  obtain ⟨u,h⟩ := bound Z X B
  unfold SumAt
  apply subsetOf Z u
  · exact (entryD E B (0 : Fin 3) 1 2).sub ![.inr g,.inr X,.inl ()]
  · rintro z ⟨a,p,Y,b,ha,_,v,hb,k⟩
    exact h a b z p Y ha v hb k

include Z in
theorem sums (a : IsFamily E G A) (B : M) : ∃! S, IsSum E G A B S := by
  let R := fun g S => ∃ X, graphValue E A g X ∧ SumAt E B g X S
  have d : D E (fun s : Bool → M => R (s true) (s false)) := by
    unfold R SumAt
    apply D.ex
    apply D.and (valD E A (some true) none)
    apply D.all
    exact iffD (D.mem E none (some (some false))) (entryD E B (some (some true)) i1 i0)
  have tot (g) (hg : E g G) : ∃! S, R g S := by
    obtain ⟨X,v⟩ := (a.1.2 g hg).exists
    obtain ⟨S,h,u⟩ := sumAtExists Z B g X
    refine ⟨S,⟨X,v,h⟩,?_⟩
    rintro T ⟨Y,w,k⟩
    obtain rfl := agree a v w
    exact u T k
  obtain ⟨S,f,h⟩ := build Z G R d tot
  refine ⟨S,⟨f,?_⟩,?_⟩
  · intro g X Y v w
    obtain ⟨T,t,k⟩ := h g Y w
    exact agree a t v ▸ k
  · intro T k
    apply graph_eq Z k.1 f
    intro g X Y v w
    obtain ⟨L,t,l⟩ := h g Y w
    exact (sumAtExists Z B g L).unique (k.2 _ _ _ t v) l

include Z in
theorem pairGraphs (e : IsExtension E G A D₀) (d : DataOver E H G A r b t) :
    ∃! w, IsMap E H D₀ w ∧ Paired E w r t := by
  let R := fun h z => ∃ i a, graphValue E r h i ∧ graphValue E t h a ∧ kuratowski E i a z
  have df : D E (fun s : Bool → M => R (s true) (s false)) := by
    unfold R
    apply D.ex
    apply D.ex
    exact (valD E r (some (some true)) i1).and
      ((valD E t (some (some true)) i0).and (pairD E i1 i0 (some (some false))))
  have m := d.1.1
  have n := d.2.2.1
  have tot (h) (hh : E h H) : ∃! z, R h z := by
    obtain ⟨i,v⟩ := (m.1.1.2 h hh).exists
    obtain ⟨a,u⟩ := (n.1.2 h hh).exists
    obtain ⟨z,k,l⟩ := pairExists E Z i a
    refine ⟨z,⟨i,a,v,u,k⟩,?_⟩
    rintro y ⟨j,c,p,q,t'⟩
    obtain rfl := agree m.1 v p
    obtain rfl := agree n u q
    exact l y t'
  obtain ⟨w,f,s⟩ := build Z H R df tot
  refine ⟨w,⟨⟨f,?_⟩,?_⟩,?_⟩
  · intro h z hz
    obtain ⟨i,a,v,u,k⟩ := s h z hz
    obtain ⟨X,vX⟩ := (e.1.1.2 i (m.2 _ _ v)).exists
    exact (e.2 z).mpr ⟨i,X,a,m.2 _ _ v,vX,d.2.2.2 _ _ _ ((d.1.2.2.2 _ _ v _).mpr vX) u,k⟩
  · intro h i a z v u hz
    obtain ⟨j,c,p,q,k⟩ := s h z hz
    obtain rfl := agree m.1 v p
    obtain rfl := agree n u q
    exact k
  · rintro y ⟨hy,p⟩
    apply graph_eq Z hy.1 f
    intro h i j hi hj
    obtain ⟨g,a,v,u,k⟩ := s h j hj
    exact (pairExists E Z g a).unique (p _ _ _ _ v u hi) k

include Z in
theorem splitGraphs (e : IsExtension E G A D₀) (m : IsMap E H D₀ w) :
    ∃! p : M × M × M, DataOver E H G A p.1 p.2.1 p.2.2 ∧ Paired E w p.1 p.2.2 := by
  let R := fun h i => ∃ z a, graphValue E w h z ∧ kuratowski E i a z
  let T := fun h a => ∃ z i, graphValue E w h z ∧ kuratowski E i a z
  have dr : D E (fun s : Bool → M => R (s true) (s false)) := by
    unfold R
    apply D.ex
    apply D.ex
    exact (valD E w (some (some true)) i1).and (pairD E (some (some false)) i0 i1)
  have dt : D E (fun s : Bool → M => T (s true) (s false)) := by
    unfold T
    apply D.ex
    apply D.ex
    exact (valD E w (some (some true)) i1).and (pairD E i0 (some (some false)) i1)
  have both (h) (hh : E h H) : (∃! i, R h i) ∧ (∃! a, T h a) := by
    obtain ⟨z,v⟩ := (m.1.1.2 h hh).exists
    obtain ⟨i,_,a,_,_,_,k⟩ := (e.2 z).mp (m.2 _ _ v)
    refine ⟨⟨i,⟨z,a,v,k⟩,?_⟩,⟨a,⟨z,i,v,k⟩,?_⟩⟩
    · rintro j ⟨y,c,u,p⟩
      obtain rfl := agree m.1 v u
      exact (coords Z p k).1
    · rintro c ⟨y,j,u,p⟩
      obtain rfl := agree m.1 v u
      exact (coords Z p k).2
  obtain ⟨r,f,hf⟩ := build Z H R dr fun h hh => (both h hh).1
  obtain ⟨t,n,hn⟩ := build Z H T dt fun h hh => (both h hh).2
  have mr : IsMap E H G r := by
    refine ⟨f,?_⟩
    intro h i v
    obtain ⟨z,a,u,k⟩ := hf h i v
    obtain ⟨j,_,_,hj,_,_,p⟩ := (e.2 z).mp (m.2 _ _ u)
    exact (coords Z p k).1 ▸ hj
  obtain ⟨b,hb,ub⟩ := reindexGraph Z mr e.1
  refine ⟨(r,b,t),⟨⟨hb,hb.2.2.1,n,?_⟩,?_⟩,?_⟩
  · intro h X a vx va
    obtain ⟨z,i,v,k⟩ := hn h a va
    obtain ⟨j,Y,c,_,vy,hc,p⟩ := (e.2 z).mp (m.2 _ _ v)
    obtain ⟨rfl,rfl⟩ := coords Z k p
    obtain ⟨l,u⟩ := (f.1.2 h (dom n va)).exists
    obtain rfl := (both h (dom n va)).1.unique (hf h l u) ⟨z,a,v,k⟩
    exact agree e.1 vy ((hb.2.2.2 _ _ u _).mp vx) ▸ hc
  · intro h i a z u q v
    obtain ⟨y,c,v',k⟩ := hf h i u
    obtain rfl := agree m.1 v v'
    exact (both h (dom n q)).2.unique (show T h c from ⟨z,i,v,k⟩) (hn h a q) ▸ k
  · rintro ⟨r',b',t'⟩ ⟨d,p⟩
    have f' : graphOn E r' H := d.1.1.1
    have n' : graphOn E t' H := d.2.2.1
    have er : r' = r := by
      apply graph_eq Z f' f
      intro h i j u v
      obtain ⟨z,c,q,_⟩ := hf h j v
      obtain ⟨a,s⟩ := (n'.1.2 h (dom f' u)).exists
      exact (both h (dom f' u)).1.unique ⟨z,a,q,p _ _ _ _ u s q⟩ (hf h j v)
    subst r'
    have eb : b' = b := ub b' d.1
    subst b'
    have et : t' = t := by
      apply graph_eq Z n' n
      intro h a c u v
      obtain ⟨z,i,q,_⟩ := hn h c v
      obtain ⟨j,s⟩ := (f.1.2 h (dom n' u)).exists
      exact (both h (dom n' u)).2.unique ⟨z,j,q,p _ _ _ _ s u q⟩ (hn h c v)
    rw [et]

include Z in
theorem liftGraph {D' : M} (e : IsExtension E G A D₀) (q : IsReindex E H G r A b)
    (e' : IsExtension E H b D') : ∃! l, IsLift E H G r A b D₀ D' l := by
  let R := fun z y => ∃ h i a, kuratowski E h a z ∧ graphValue E r h i ∧ kuratowski E i a y
  have d : D E (fun s : Bool → M => R (s true) (s false)) := by
    unfold R
    apply D.ex
    apply D.ex
    apply D.ex
    exact (pairD E i2 i0 (some (some (some true)))).and
      ((valD E r i2 i1).and (pairD E i1 i0 (some (some (some false)))))
  have tot (z) (hz : E z D') : ∃! y, R z y := by
    obtain ⟨h,_,a,hh,_,_,k⟩ := (e'.2 z).mp hz
    obtain ⟨i,v⟩ := (q.1.1.1.2 h hh).exists
    obtain ⟨y,p,u⟩ := pairExists E Z i a
    refine ⟨y,⟨h,i,a,k,v,p⟩,?_⟩
    rintro w ⟨j,l,c,k',v',p'⟩
    obtain ⟨rfl,rfl⟩ := coords Z k k'
    obtain rfl := agree q.1.1 v v'
    exact u w p'
  obtain ⟨l,f,s⟩ := build Z D' R d tot
  refine ⟨l,⟨q,e,e',⟨f,?_⟩,?_⟩,?_⟩
  · intro z y v
    obtain ⟨h,i,a,k,u,p⟩ := s z y v
    obtain ⟨j,X,c,_,vx,hc,k'⟩ := (e'.2 z).mp (dom f v)
    obtain ⟨rfl,rfl⟩ := coords Z k k'
    exact (e.2 y).mpr ⟨i,X,a,q.1.2 _ _ u,(q.2.2.2 _ _ u _).mp vx,hc,p⟩
  · intro z y
    refine ⟨fun v => ⟨dom f v,s z y v⟩,?_⟩
    rintro ⟨hz,h⟩
    obtain ⟨w,v⟩ := (f.1.2 z hz).exists
    exact (tot z hz).unique (s z w v) h ▸ v
  · rintro l' ⟨_,_,_,m,h⟩
    apply graph_eq Z m.1 f
    exact fun z y w v u => (tot z (dom f u)).unique ((h z y).mp v).2 (s z w u)

theorem internal : Expected.internal.{u} := by
  intro M _ E Z
  refine ⟨pairExists E Z,fun _ _ _ _ _ => coords Z,fun _ _ _ _ => reindexGraph Z,?_⟩
  intro G A a
  refine ⟨extension Z a,?_⟩
  intro D₀ e
  refine ⟨fun B _ => sums Z a B,fun _ _ _ _ => liftGraph Z e,
    fun _ _ => splitGraphs Z e,fun _ _ _ _ => pairGraphs Z e,?_⟩
  intro H w r b t K s m d p ms
  obtain ⟨w',hw,_⟩ := reindexGraph Z ms m.1
  obtain ⟨r',hr,_⟩ := reindexGraph Z ms d.1.1.1
  obtain ⟨b',hb,_⟩ := reindexGraph Z ms d.2.1
  obtain ⟨t',ht,_⟩ := reindexGraph Z ms d.2.2.1
  have base {f f' L : M} (a : IsMap E H L f) (q : IsReindex E K H s f f') :
      IsMap E K L f' := by
    refine ⟨q.2.2.1,?_⟩
    intro k x v
    obtain ⟨h,u⟩ := (ms.1.1.2 k (dom q.2.2.1 v)).exists
    exact a.2 _ _ ((q.2.2.2 _ _ u _).mp v)
  refine ⟨w',r',b',t',hw,hr,hb,ht,base m hw,
    ⟨⟨base d.1.1 hr,a,hb.2.2.1,?_⟩,hb.2.2.1,ht.2.2.1,?_⟩,?_⟩
  · intro k i v x
    obtain ⟨h,u⟩ := (ms.1.1.2 k (dom hr.2.2.1 v)).exists
    exact (hb.2.2.2 k h u x).trans (d.1.2.2.2 h i ((hr.2.2.2 k h u i).mp v) x)
  · intro k X c v y
    obtain ⟨h,u⟩ := (ms.1.1.2 k (dom hb.2.2.1 v)).exists
    exact d.2.2.2 h X c ((hb.2.2.2 _ _ u _).mp v) ((ht.2.2.2 _ _ u _).mp y)
  · intro k i c z v y l
    obtain ⟨h,u⟩ := (ms.1.1.2 k (dom hr.2.2.1 v)).exists
    exact p h i c z ((hr.2.2.2 _ _ u _).mp v) ((ht.2.2.2 _ _ u _).mp y)
      ((hw.2.2.2 _ _ u _).mp l)
end

section
variable {G H : ZFSet.{u}}
theorem pairV (x y z : ZFSet.{u}) : kuratowski V x y z ↔ z = ZFSet.pair x y := by
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    have ea : a = {x} := ZFSet.ext fun i =>
      (ha i).trans (or_self_iff.trans ZFSet.mem_singleton.symm)
    have eb : b = {x,y} := ZFSet.ext fun i => (hb i).trans ZFSet.mem_pair.symm
    subst a b
    exact ZFSet.ext fun i => (h i).trans ZFSet.mem_pair.symm
  · rintro rfl
    exact ⟨{x},fun _ => ZFSet.mem_singleton.trans or_self_iff.symm,
      {x,y},fun _ => ZFSet.mem_pair,fun _ => ZFSet.mem_pair⟩

theorem entry (A : Family G) (x y) :
    graphValue V (graph G A) x y ↔ ∃ i : G, i.val = x ∧ A i = y := by
  constructor
  · rintro ⟨z,h,k⟩
    obtain ⟨i,p⟩ := ZFSet.mem_range.mp h
    exact ⟨i,ZFSet.pair_inj.mp (p.trans ((pairV _ _ _).mp k))⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨_,ZFSet.mem_range.mpr ⟨i,rfl⟩,(pairV _ _ _).mpr rfl⟩

theorem atIndex (A : Family G) (i : G) :
    graphValue V (graph G A) i.val (A i) := (entry A _ _).mpr ⟨i,rfl,rfl⟩

theorem familyGraph (A : Family G) : IsFamily V G (graph G A) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x
    constructor
    · exact fun h => ⟨_,atIndex A ⟨x,h⟩⟩
    · rintro ⟨y,v⟩
      obtain ⟨i,rfl,_⟩ := (entry A _ _).mp v
      exact i.property
  · intro x h
    refine ⟨_,atIndex A ⟨x,h⟩,?_⟩
    intro y v
    obtain ⟨i,e,rfl⟩ := (entry A _ _).mp v
    exact congrArg A (Subtype.ext e)
  · intro z h
    obtain ⟨i,p⟩ := ZFSet.mem_range.mp h
    exact ⟨_,i.property,_,(pairV _ _ _).mpr p.symm⟩

theorem graph_inj {A B : Family G} (e : graph G A = graph G B) (i : G) : A i = B i :=
  agree (familyGraph B) (e ▸ atIndex A i : graphValue V (graph G B) i.val (A i)) (atIndex B i)

theorem decode {f} (h : IsFamily V G f) : ∃! A : Family G, graph G A = f := by
  choose A v using fun i : G => (h.1.2 i.val i.property).exists
  have e : graph G A = f := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
      obtain ⟨y,hy,k⟩ := v i
      exact (pairV _ _ _).mp k ▸ hy
    · intro hz
      obtain ⟨x,hx,y,k⟩ := h.2 _ hz
      have eq := agree h (v ⟨x,hx⟩) (show graphValue V f x y from ⟨z,hz,k⟩)
      exact ZFSet.mem_range.mpr ⟨⟨x,hx⟩,by rw [eq]; exact ((pairV _ _ _).mp k).symm⟩
  exact ⟨A,e,fun _ k => funext (graph_inj (k.trans e.symm))⟩

theorem mapV (r : H → G) : IsMap V H G (mapGraph r) := by
  refine ⟨familyGraph _,?_⟩
  intro x y v
  obtain ⟨i,_,rfl⟩ := (entry (G := H) (fun j => (r j).val) _ _).mp v
  exact (r i).property

theorem termV {A : Family G} (t : Term A) : IsTerm V G (graph G A) (termGraph t) := by
  refine ⟨familyGraph _,familyGraph _,?_⟩
  intro x X a u v
  obtain ⟨i,rfl,rfl⟩ := (entry A _ _).mp u
  have e := agree (familyGraph (G := G) (fun j => (t j).val)) (atIndex _ i) v
  exact e ▸ (t i).property

theorem extV (A : Family G) : IsExtension V G (graph G A) (extend A) := by
  refine ⟨familyGraph _,?_⟩
  intro z
  constructor
  · intro h
    obtain ⟨i,hi⟩ := ZFSet.mem_iUnion.mp h
    obtain ⟨a,p⟩ := ZFSet.mem_range.mp hi
    exact ⟨_,_,_,i.property,atIndex A i,a.property,(pairV _ _ _).mpr p.symm⟩
  · rintro ⟨x,X,a,_,v,h,k⟩
    obtain ⟨i,rfl,rfl⟩ := (entry A _ _).mp v
    exact ZFSet.mem_iUnion.mpr ⟨i,ZFSet.mem_range.mpr ⟨⟨a,h⟩,((pairV _ _ _).mp k).symm⟩⟩

theorem reindexV (A : Family G) (r : H → G) :
    IsReindex V H G (mapGraph r) (graph G A) (graph H (reindex A r)) := by
  refine ⟨mapV r,familyGraph _,familyGraph _,?_⟩
  intro h g v x
  obtain ⟨i,rfl,rfl⟩ := (entry (G := H) (fun j => (r j).val) _ _).mp v
  constructor
  · intro u
    exact agree (familyGraph (reindex A r)) (atIndex _ i) u ▸ atIndex A (r i)
  · intro u
    exact agree (familyGraph A) (atIndex _ (r i)) u ▸ atIndex (reindex A r) i

theorem liftV (A : Family G) (r : H → G) :
    IsLift V H G (mapGraph r) (graph G A) (graph H (reindex A r))
      (extend A) (extend (reindex A r)) (mapGraph (lift A r)) := by
  refine ⟨reindexV A r,extV A,extV _,mapV _,?_⟩
  intro z w
  let L : Family (extend (reindex A r)) := fun j => (lift A r j).val
  constructor
  · intro v
    obtain ⟨j,rfl,rfl⟩ := (entry L _ _).mp v
    obtain ⟨⟨i,a⟩,rfl⟩ := exists_tag (reindex A r) j
    refine ⟨(tag (reindex A r) i a).property,i.val,(r i).val,a.val,
      (pairV _ _ _).mpr rfl,atIndex (G := H) (fun j => (r j).val) i,?_⟩
    apply (pairV _ _ _).mpr
    unfold L
    exact congrArg Subtype.val (lift_tag A r i a)
  · rintro ⟨hz,h,g,a,p,v,q⟩
    obtain ⟨i,rfl,rfl⟩ := (entry (G := H) (fun j => (r j).val) _ _).mp v
    obtain ⟨x,X,b,_,u,hb,k⟩ := (extV (reindex A r)).2 z |>.mp hz
    obtain ⟨ex,eb⟩ := ZFSet.pair_inj.mp (((pairV _ _ _).mp k).symm.trans ((pairV _ _ _).mp p))
    subst x b
    have e := agree (familyGraph (reindex A r)) u (atIndex _ i)
    subst X
    apply (entry L _ _).mpr
    refine ⟨tag (reindex A r) i ⟨a,hb⟩,((pairV _ _ _).mp p).symm,?_⟩
    unfold L
    exact (congrArg Subtype.val (lift_tag A r i ⟨a,hb⟩)).trans ((pairV _ _ _).mp q).symm

theorem sumV (A : Family G) (B : Family (extend A)) :
    IsSum V G (graph G A) (graph (extend A) B) (graph G (sumFamily A B)) := by
  refine ⟨familyGraph _,?_⟩
  intro g X Y u v
  obtain ⟨i,rfl,rfl⟩ := (entry A _ _).mp u
  have e := agree (familyGraph (sumFamily A B)) v (atIndex _ i)
  subst Y
  intro z
  constructor
  · intro h
    obtain ⟨a,ha⟩ := ZFSet.mem_iUnion.mp h
    obtain ⟨b,k⟩ := ZFSet.mem_range.mp ha
    exact ⟨_,_,_,_,a.property,(pairV _ _ _).mpr rfl,atIndex B (tag A i a),
      b.property,(pairV _ _ _).mpr k.symm⟩
  · rintro ⟨a,p,T,b,ha,k,h,hb,q⟩
    have ep : p = (tag A i ⟨a,ha⟩).val := (pairV _ _ _).mp k
    subst p
    have et := agree (familyGraph B) h (atIndex B (tag A i ⟨a,ha⟩))
    subst T
    exact ZFSet.mem_iUnion.mpr ⟨⟨a,ha⟩,ZFSet.mem_range.mpr ⟨⟨b,hb⟩,((pairV _ _ _).mp q).symm⟩⟩

theorem actual : Expected.actual.{u} := by
  intro G H A
  refine ⟨familyGraph _,entry A,fun _ => decode,fun r => ⟨mapV r,reindexV A r,liftV A r⟩,
    ?_,termV,?_,extV A,sumV A,pairV⟩
  · intro f h
    obtain ⟨F,rfl,_⟩ := decode h.1
    let r : H → G := fun i => ⟨F i,h.2 _ _ (atIndex F i)⟩
    exact ⟨r,rfl,fun s e => funext fun i => Subtype.ext (graph_inj
      (A := fun j : H => (s j).val) (B := F) e i)⟩
  · intro f h
    obtain ⟨F,rfl,_⟩ := decode h.2.1
    let t : Term A := fun i => ⟨F i,h.2.2 _ _ _ (atIndex A i) (atIndex F i)⟩
    exact ⟨t,rfl,fun s e => funext fun i => Subtype.ext (graph_inj
      (A := fun j : G => (s j).val) (B := F) e i)⟩

theorem correspondence : Expected.correspondence.{u} := by
  intro G H K A
  refine ⟨fun w => funext fun h => tag_components A (w h),?_,fun _ _ => rfl,fun _ _ _ => rfl⟩
  rintro ⟨r,t⟩
  let pack : (H → Σ i : G, ↥(A i)) → Σ r : H → G, Term (reindex A r) :=
    fun p => ⟨fun h => (p h).1,fun h => (p h).2⟩
  exact congrArg pack (funext fun h => components_tag A (r h) (t h))
end
theorem projections : Expected.projections.{u} := by
  constructor
  · intro G A
    let p := splitMap A (id : extend A → extend A)
    refine ⟨⟨reindexV A p.1,termV (A := reindex A p.1) p.2⟩,?_⟩
    intro x g a z v u w
    obtain ⟨i,rfl,rfl⟩ := (entry (G := extend A) (fun j => j.val) _ _).mp w
    have eg : g = (p.1 i).val :=
      agree (mapV p.1).1 v (atIndex (G := extend A) (fun j => (p.1 j).val) i)
    have ea : a = (p.2 i).val :=
      agree (familyGraph (G := extend A) (fun j => (p.2 j).val)) u (atIndex _ i)
    subst g a
    exact (pairV _ _ _).mpr (congrArg Subtype.val (tag_components A i).symm)
  · intro M _ E Z G A D₀ e
    have d : D E (fun s : Bool → M => s true = s false) :=
      ⟨Bool,inferInstance,Core.eq true false,Sum.inl,fun _ => Iff.rfl⟩
    obtain ⟨w,f,h⟩ := build Z D₀ Eq d (fun i _ => ⟨i,rfl,fun _ k => k.symm⟩)
    have m : IsMap E D₀ D₀ w := ⟨f,fun i j v => h i j v ▸ dom f v⟩
    obtain ⟨⟨r,b,t⟩,⟨q,p⟩,_⟩ := splitGraphs Z e m
    refine ⟨r,b,t,q,?_⟩
    intro z g a hz k
    obtain ⟨y,v⟩ := (f.1.2 z hz).exists
    obtain rfl := h z y v
    obtain ⟨i,u⟩ := (q.1.1.1.1.2 z hz).exists
    obtain ⟨c,l⟩ := (q.2.2.1.1.2 z hz).exists
    obtain ⟨rfl,rfl⟩ := coords Z k (p _ _ _ _ u l v)
    exact ⟨u,l⟩

end PC2D1.FND04.SetOperations
