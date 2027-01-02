import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ChainCondition
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CollapseOrder
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Set.Card

open FirstOrder FirstOrder.Language JointFoundations.FND02
open JointFoundations.FND02.Core
open private extSet two unionSet power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval realGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private byInj powerBound SmallSetAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
universe u
namespace PC2D1.FND06.ChainCondition
open CollapseOrder
variable {W : Set ZFSet.{u}} [Nonempty W] {k : W}
local notation "E" => rel W
abbrev Sm (a b : W) := SmallSetAt (rel W) a b

structure Data (W : Set ZFSet.{u}) [Nonempty W] (k : W) where
  tr : Core.transitiveClass ForceData.Vmem W
  zf : modelsZF (rel W)
  ac : Core.satisfies (rel W) Core.choiceAx default
  init : isInitial (rel W) k
  reg : isCofinality (rel W) k k
  lim : Core.satisfies (rel W) (Core.strongLimit ()) (fun _ => k)
  o : W
  ho : Omega.leastInductive (rel W) o
  ok : rel W o k

theorem getData (h : context W k.val) : Nonempty (Data W k) := by
  have base : Core.transitiveClass ForceData.Vmem W ∧ ∀ σ ∈ Core.ZFC,
      Core.satisfies E σ default := by
    rcases h.1 with ⟨M,e,g⟩|⟨c,e,g⟩
    · subst W
      exact g.2
    · subst W
      have m := (definableInnerModel_iff ForceData.Vmem Core.ZFC c).mp g
      exact ⟨m.1,m.2.2⟩
  have H : modelsZF E := fun σ hs => base.2 σ (Set.mem_insert_of_mem _ hs)
  have ac := base.2 Core.choiceAx (Set.mem_insert _ _)
  have hi : Core.satisfies E (Core.stronglyInaccessible ()) (fun _ => k) := h.2.choose_spec
  let _ := Core.interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf] at hi
  obtain ⟨inf,reg⟩ := (cofinalRealize E (fun _ => k) () ()).2.2.mp hi.1.1
  obtain ⟨init,_⟩ := (sizeRealize E (fun _ => k) () ()).2.2.2.mp inf
  have t := hi.1.2
  simp only [Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,Core.successor,
    Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_not,
    Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,memReal,eqReal,Option.elim] at t
  obtain ⟨o,ok,ho⟩ := t
  exact ⟨⟨base.1,H,ac,init,reg,hi.2,o,ho,ok⟩⟩

namespace Data
variable (D : Data W k)
include D
theorem down {a : W} {x : ZFSet.{u}} (h : x ∈ a.val) : x ∈ W :=
  D.tr _ _ h a.property

theorem mono {a b : W} (hb : Sm k b) (sub : a.val ⊆ b.val) : Sm k a := by
  obtain ⟨l,c,h⟩ := hb
  exact byInj D.zf D.ac D.init.1 h (injectionTrans D.zf
    (inclusionInjection D.zf (b := b) fun _ ht => sub ht) (sizeInjections D.zf c.2.1).1)

theorem belowSmall {a : W} (h : E a k) : Sm k a :=
  byInj D.zf D.ac D.init.1 h (inclusionInjection D.zf fun _ hx => hx)

theorem pairVal {x y z : W} (h : twoSet E x y z) :
    z.val = ({x.val,y.val} : ZFSet) := by
  apply ZFSet.ext
  intro t
  rw [ZFSet.mem_pair]
  constructor
  · intro ht
    exact ((h ⟨t,D.down ht⟩).mp ht).imp (congrArg Subtype.val) (congrArg Subtype.val)
  · rintro (rfl|rfl)
    · exact (h x).mpr (.inl rfl)
    · exact (h y).mpr (.inr rfl)

theorem finiteMem {a : ZFSet.{u}} (ha : a.toSet.Finite) (hw : a.toSet ⊆ W) : a ∈ W := by
  suffices ∀ s : Set ZFSet.{u}, s.Finite → s ⊆ W → ∀ b : ZFSet.{u}, b.toSet = s → b ∈ W from
    this _ ha hw a rfl
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro _ b e
    obtain ⟨z,_,hz⟩ := D.ho.1.1
    have eq : b = z.val := ZFSet.ext fun x => iff_of_false
      (fun h => show x ∈ (∅ : Set ZFSet) from e ▸ (show x ∈ b.toSet from h))
      (fun h => hz ⟨x,D.down h⟩ h)
    exact eq.symm ▸ z.property
  | @insert x s _ _ ih =>
    intro sub b e
    let x' : W := ⟨x,sub (Set.mem_insert _ _)⟩
    let a' := ZFSet.sep (fun t => t ∈ s) b
    have ha' : a'.toSet = s := Set.ext fun t => ZFSet.mem_sep.trans
      ⟨And.right,fun ht => ⟨show t ∈ b.toSet from e.symm ▸ Set.mem_insert_of_mem x ht,ht⟩⟩
    let y : W := ⟨a',ih (fun _ ht => sub (Set.mem_insert_of_mem x ht)) _ ha'⟩
    obtain ⟨z,hz⟩ := two D.zf x' x'
    obtain ⟨p,hp⟩ := two D.zf z y
    obtain ⟨u,hu⟩ := unionSet D.zf p
    have eq : b = u.val := by
      apply ZFSet.ext
      intro t
      change t ∈ b.toSet ↔ _
      rw [e,Set.mem_insert_iff,← ha']
      constructor
      · rintro (rfl|ht)
        · exact (hu x').mpr ⟨z,(hp z).mpr (.inl rfl),(hz x').mpr (.inl rfl)⟩
        · exact (hu ⟨t,D.down (a := y) ht⟩).mpr ⟨y,(hp y).mpr (.inr rfl),ht⟩
      · intro ht
        let v : W := ⟨t,D.down ht⟩
        obtain ⟨w,hw,hv⟩ := (hu v).mp ht
        rcases (hp w).mp hw with rfl|rfl
        · exact .inl (congrArg Subtype.val (((hz v).mp hv).elim id id))
        · exact .inr hv
    exact eq.symm ▸ u.property

theorem omegaSub : ZFSet.omega ⊆ D.o.val := by
  have nums (n : ℕ) : ZFSet.mk (PSet.ofNat n) ∈ D.o.val := by
    induction n with
    | zero =>
      obtain ⟨z,h,hz⟩ := D.ho.1.1
      have e := (ZFSet.eq_empty z.val).mpr (fun x hx => hz ⟨x,D.down hx⟩ hx)
      change ∅ ∈ D.o.val
      rw [← e]
      exact h
    | succ n ih =>
      let x : W := ⟨_,D.down ih⟩
      obtain ⟨y,hy,s⟩ := D.ho.1.2 x ih
      have e : y.val = insert x.val x.val := by
        apply ZFSet.ext
        intro t
        rw [ZFSet.mem_insert_iff]
        constructor
        · intro ht
          exact ((s ⟨t,D.down ht⟩).mp ht).elim Or.inr (fun he => .inl (congrArg Subtype.val he))
        · rintro (rfl|ht)
          · exact (s x).mpr (.inr rfl)
          · exact (s ⟨t,D.down (a := x) ht⟩).mpr (.inl ht)
      change insert x.val x.val ∈ D.o.val
      rw [← e]
      exact hy
  intro x
  induction x using Quotient.inductionOn with
  | _ x =>
    rintro ⟨⟨n⟩,h⟩
    change ZFSet.mk x ∈ D.o.val
    rw [ZFSet.sound h]
    exact nums n

theorem larger {a b : W} (ha : E a k) (hb : E b k) :
    ∃ c, E c k ∧ a.val ⊆ c.val ∧ b.val ⊆ c.val := by
  have inc {x y : W} (hy : E y k) (h : E x y) : x.val ⊆ y.val :=
    fun t ht => (ordMember D.init.1 hy).1 x h ⟨t,D.down ht⟩ ht
  rcases D.init.1.2.2.2.1 a ha b hb with rfl|h|h
  · exact ⟨a,ha,fun _ ht => ht,fun _ ht => ht⟩
  · exact ⟨b,hb,inc hb h,fun _ ht => ht⟩
  · exact ⟨a,ha,fun _ ht => ht,inc ha h⟩

theorem powerSmall {a : W} (ha : Sm k a) :
    ∃ b : W, Sm k b ∧ ∀ x : W, x.val ⊆ a.val → E x b := by
  obtain ⟨b,hb⟩ := power D.zf a
  exact ⟨b,powerBound D.zf D.ac (v := fun _ => k) (i := ()) D.lim ha hb,
    fun x sub => (hb x).mpr fun _ h => sub h⟩

theorem pairsSmall {a : W} (ha : Sm k a) (tr : ∀ x ∈ a.val, x ⊆ a.val) :
    ∃ b : W, Sm k b ∧ a.val ⊆ b.val ∧
      (∀ x ∈ b.val, x ⊆ b.val) ∧ ∀ x ∈ a.val, ∀ y ∈ a.val, ZFSet.pair x y ∈ b.val := by
  have step {c : W} (sc : Sm k c) (tc : ∀ x ∈ c.val, x ⊆ c.val) :
      ∃ d : W, Sm k d ∧ c.val ⊆ d.val ∧ (∀ x ∈ d.val, x ⊆ d.val) ∧
        ∀ x : W, x.val ⊆ c.val → E x d := by
    obtain ⟨d,hd⟩ := power D.zf c
    have sub : c.val ⊆ d.val := fun x hx =>
      (hd ⟨x,D.down hx⟩).mpr fun _ h => tc x hx h
    refine ⟨d,powerBound D.zf D.ac (v := fun _ => k) (i := ()) D.lim sc hd,sub,?_,
      fun x h => (hd x).mpr fun _ ht => h ht⟩
    intro x hx t ht
    exact sub ((hd ⟨x,D.down hx⟩).mp hx ⟨t,D.tr _ _ ht (D.down hx)⟩ ht)
  obtain ⟨c,sc,ac,tc,hc⟩ := step ha tr
  obtain ⟨b,sb,cb,tb,hb⟩ := step sc tc
  refine ⟨b,sb,fun _ h => cb (ac h),tb,?_⟩
  intro x hx y hy
  let X : W := ⟨x,D.down hx⟩
  let Y : W := ⟨y,D.down hy⟩
  obtain ⟨z,⟨s,hs,p,hp,hz⟩,_⟩ := pairExists E D.zf X Y
  have e : z.val = ZFSet.pair x y := by
    rw [D.pairVal hz,D.pairVal hs,D.pairVal hp,ZFSet.pair_eq_singleton]
    rfl
  rw [← e]
  apply hb
  rw [D.pairVal hz]
  intro t ht
  rcases ZFSet.mem_pair.mp ht with rfl|rfl
  · apply hc
    rw [D.pairVal hs]
    exact fun _ h => (ZFSet.mem_pair.mp h).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hx)
  · apply hc
    rw [D.pairVal hp]
    exact fun _ h => (ZFSet.mem_pair.mp h).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)

theorem entryBound {δ : W} (hd : E δ k) :
    ∃ b : W, Sm k b ∧ ∀ ξ ∈ δ.val, ∀ n ∈ ZFSet.omega, ∀ a ∈ ξ, entry ξ n a ∈ b.val := by
  obtain ⟨c,hc,dc,oc⟩ := D.larger hd D.ok
  have tr : ∀ x ∈ c.val, x ⊆ c.val := fun x hx y hy =>
    (ordMember D.init.1 hc).1 ⟨x,D.down hx⟩ hx ⟨y,D.tr _ _ hy (D.down hx)⟩ hy
  obtain ⟨b,sb,cb,tb,hb⟩ := D.pairsSmall (D.belowSmall hc) tr
  obtain ⟨d,sd,_,_,h⟩ := D.pairsSmall sb tb
  exact ⟨d,sd,fun ξ hξ n hn a ha =>
    h ξ (cb (dc hξ)) _ (hb n (oc (D.omegaSub hn)) a (tr ξ (dc hξ) ha))⟩

theorem boundedProduct {δ : W} (hd : E δ k) {I : ZFSet.{u}} (hi : I ⊆ δ.val) :
    ∃ b : W, Sm k b ∧ product I ⊆ b.val := by
  obtain ⟨a,sa,h⟩ := D.entryBound hd
  obtain ⟨b,sb,hb⟩ := D.powerSmall sa
  refine ⟨b,sb,?_⟩
  intro p hp
  have sub : p ⊆ a.val := by
    intro z hz
    obtain ⟨ξ,hξ,n,hn,v,hv,rfl⟩ := (mem_product.mp hp).2.1 _ hz
    exact h ξ (hi hξ) n hn v hv
  exact hb ⟨p,D.finiteMem (mem_product.mp hp).1 (fun _ hz => D.down (sub hz))⟩ sub

theorem cover {A B : W} (sb : Sm k B) (R : W → W → Prop)
    {n : ℕ} (p : Form (Option (Option (Fin n)))) (v : Fin n → W)
    (form : ∀ i a, instanceRel E p v i a ↔ ∀ x, E x a ↔ E x A ∧ R i x)
    (sets : ∀ i, ∃ a, ∀ x, E x a ↔ E x A ∧ R i x)
    (all : ∀ x, E x A → ∃ i, E i B ∧ R i x)
    (fib : ∀ i a, E i B → (∀ x, E x a ↔ E x A ∧ R i x) → Sm k a) : Sm k A := by
  have total (i : W) (_ : E i B) : ∃! a, instanceRel E p v i a := by
    obtain ⟨a,ha⟩ := sets i
    exact ⟨a,(form i a).mpr ha,fun b hb =>
      extSet D.zf fun x => ((form i b).mp hb x).trans (ha x).symm⟩
  obtain ⟨f,⟨hf,hv⟩,_⟩ := exactGraph E D.zf p v B total
  obtain ⟨u,hu,su⟩ := (smallUnions E D.zf D.ac k D.o D.init D.ho
    (D.init.1.1 _ D.ok) D.reg B f hf sb (by
      intro i a h
      obtain ⟨hi,t⟩ := (hv i a).mp h
      exact fib i a hi ((form i a).mp t))).2
  have eq : A = u := by
    apply extSet D.zf
    intro x
    rw [hu]
    constructor
    · intro hx
      obtain ⟨i,hi,r⟩ := all x hx
      obtain ⟨a,t,_⟩ := total i hi
      exact ⟨i,a,(hv i a).mpr ⟨hi,t⟩,((form i a).mp t x).mpr ⟨hx,r⟩⟩
    · rintro ⟨i,a,h,ha⟩
      exact (((form i a).mp ((hv i a).mp h).2 x).mp ha).1
  rwa [eq]

end Data

theorem API.bounded : Expected.bounded.{u} := by
  intro W κ I δ h _ hd hi
  let k : W := ⟨κ,h.2.choose⟩
  let : Nonempty W := ⟨k⟩
  obtain ⟨D⟩ := getData (k := k) h
  obtain ⟨b,sb,hb⟩ := D.boundedProduct (δ := ⟨δ,D.down (a := k) hd⟩) hd hi
  exact ⟨⟨b.val,hb,b.property,sb⟩,fun hw => ⟨hw,D.mono (a := ⟨_,hw⟩) sb hb⟩⟩

open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

namespace Data
variable (D : Data W k)
include D

theorem supportBound {I p : ZFSet.{u}} (hi : I ⊆ indices k.val) (hp : p ∈ product I) :
    ∃ δ : W, E δ k ∧ ∀ ξ n a, entry ξ n a ∈ p → ξ ∈ δ.val := by
  have h : ∀ s : Set ZFSet.{u}, s.Finite → s ⊆ p.toSet →
      ∃ δ : W, E δ k ∧ ∀ ξ n a, entry ξ n a ∈ s → ξ ∈ δ.val := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact fun _ => ⟨D.o,D.ok,fun _ _ _ h => h.elim⟩
    | @insert z s _ _ ih =>
      intro sub
      obtain ⟨b,hb,t⟩ := ih (fun _ h => sub (Set.mem_insert_of_mem _ h))
      obtain ⟨ξ,hξ,n,_,a,_,rfl⟩ := (mem_product.mp hp).2.1 z (sub (Set.mem_insert _ _))
      have hξk : ξ ∈ k.val := (ZFSet.mem_sep.mp (hi hξ)).1
      obtain ⟨c,hc,h⟩ := higher D.init.1
        (infiniteInitialLimit E D.zf k D.o D.init D.ho (D.init.1.1 _ D.ok))
        (show E ⟨ξ,D.down hξk⟩ k from hξk)
      obtain ⟨d,hd,bd,cd⟩ := D.larger hb hc
      refine ⟨d,hd,?_⟩
      intro η m v hv
      rcases Set.mem_insert_iff.mp hv with e|e
      · rw [(ZFSet.pair_inj.mp e).1]
        exact cd h
      · exact bd (t η m v e)
  exact h _ (mem_product.mp hp).1 (fun _ hx => hx)

omit D in
theorem conflict {I p q : ZFSet.{u}} (hp : p ∈ product I) (hq : q ∈ product I)
    (bad : Core.Forcing.incompatible ForceData.Vmem (product I) (order (product I)) p q) :
    ∃ ξ n a b, entry ξ n a ∈ p ∧ entry ξ n b ∈ q ∧ entry ξ n b ∉ p := by
  by_contra no
  have agree (ξ n a b) (h : entry ξ n a ∈ p) (t : entry ξ n b ∈ q) : a = b :=
    (mem_product.mp hp).2.2 ξ n a b h (by
      by_contra missing
      exact no ⟨ξ,n,a,b,h,t,missing⟩)
  obtain ⟨fp,tp,up⟩ := mem_product.mp hp
  obtain ⟨fq,tq,uq⟩ := mem_product.mp hq
  have r : p ∪ q ∈ product I := by
    refine mem_product.mpr ⟨(fp.union fq).subset (fun _ h => ZFSet.mem_union.mp h),
      fun z h => (ZFSet.mem_union.mp h).elim (tp z) (tq z),?_⟩
    intro ξ n a b ha hb
    rcases ZFSet.mem_union.mp ha with h|h <;> rcases ZFSet.mem_union.mp hb with t|t
    · exact up _ _ _ _ h t
    · exact agree _ _ _ _ h t
    · exact (agree _ _ _ _ t h).symm
    · exact uq _ _ _ _ h t
  exact bad ⟨_,r,stronger_iff.mpr ⟨r,hp,fun _ h => ZFSet.mem_union.mpr (.inl h)⟩,
    stronger_iff.mpr ⟨r,hq,fun _ h => ZFSet.mem_union.mpr (.inr h)⟩⟩

def branch (p i x : W) := (E i p ∧ x = p) ∨ (¬ E i p ∧ E i x)

def branchF {α : Type} (p i x : α) : Form α :=
  (Core.mem i p ⊓ Core.eq x p) ⊔ ((Core.mem i p).not ⊓ Core.mem i x)

theorem branches {A B p : W} (sb : Sm k B)
    (all : ∀ x, E x A → ∃ i, E i B ∧ branch p i x)
    (fib : ∀ i a, E i B → (∀ x, E x a ↔ E x A ∧ branch p i x) → Sm k a) : Sm k A := by
  let _ := Core.interpret E
  refine D.cover sb (branch p) (n := 2)
    (Core.exactSet (Core.mem none (some (some (some 0))) ⊓
      branchF (some (some (some 1))) (some (some none)) none) none)
    (fun j => if j = 0 then A else p) ?_ ?_ all fib
  · intro i a
    simp [Core.instanceRel,Core.satisfies,Core.exactSet,branchF,branch,
      univClause,memReal,eqReal,Option.elim]
  · intro i
    refine cut D.zf A (branch p i) (k := 2)
      (branchF (some 0) (some 1) none) (fun j => if j = 0 then p else i) ?_
    intro x
    simp [Core.satisfies,branchF,branch,memReal,eqReal,Option.elim]

def members (a : W) : Set W := {x | E x a}

omit D [Nonempty W] in
theorem finiteMembers {a : W} (ha : a.val.toSet.Finite) : (members a).Finite :=
  ha.preimage (f := Subtype.val) Subtype.val_injective.injOn

/-- Each recursive call fixes one more entry shared by the entire family.
The index set for the calls is small because only conflicts with p matter. -/
theorem layerSmall {I : ZFSet.{u}} (hi : I ⊆ indices k.val) {A : W}
    (anti : Core.Forcing.antichain ForceData.Vmem (product I) (order (product I)) A.val)
    (N : ℕ) (bound : ∀ x, E x A → (members x).ncard ≤ N) : Sm k A := by
  suffices ∀ (r : ℕ) (T : Set W) (C : W), T.Finite → N < T.ncard + r →
      (∀ x, E x C → E x A ∧ T ⊆ members x) → Sm k C from
    this (N+1) ∅ A Set.finite_empty (by simp) (fun _ h => ⟨h,Set.empty_subset _⟩)
  intro r
  induction r with
  | zero =>
    intro T C _ hr h
    apply D.mono (D.belowSmall D.ok)
    intro x hx
    let y : W := ⟨x,D.down hx⟩
    obtain ⟨hy,sub⟩ := h y hx
    have fin := finiteMembers (a := y) (mem_product.mp (anti.1 _ hy)).1
    have le := (Set.ncard_le_ncard sub fin).trans (bound y hy)
    omega
  | succ r ih =>
    intro T C ft hr h
    by_cases ex : ∃ p, E p C ∧ ∃ i, E i p
    · obtain ⟨p,hp,j,hj⟩ := ex
      have pm : p.val ∈ product I := anti.1 _ (h p hp).1
      obtain ⟨δ,hd,dom⟩ := D.supportBound hi pm
      obtain ⟨B,sb,entries⟩ := D.entryBound hd
      have ps : p.val ⊆ B.val := by
        intro z hz
        obtain ⟨ξ,_,n,hn,a,ha,rfl⟩ := (mem_product.mp pm).2.1 z hz
        exact entries ξ (dom _ _ _ hz) n hn a ha
      apply D.branches (A := C) (p := p) sb
      · intro x hx
        by_cases e : x = p
        · exact ⟨j,ps hj,.inl ⟨hj,e⟩⟩
        have xm : x.val ∈ product I := anti.1 _ (h x hx).1
        obtain ⟨ξ,n,a,b,u,v,w⟩ := conflict pm xm
          (anti.2 _ _ (h p hp).1 (h x hx).1 (fun eq => e (Subtype.ext eq.symm)))
        obtain ⟨η,_,m,hm,c,hc,eq⟩ := (mem_product.mp xm).2.1 _ v
        obtain ⟨rfl,eq'⟩ := ZFSet.pair_inj.mp eq
        obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq'
        exact ⟨⟨_,D.down v⟩,entries ξ (dom _ _ _ u) n hm b hc,.inr ⟨w,v⟩⟩
      · intro i a _ ha
        by_cases ip : E i p
        · obtain ⟨U,su,hu⟩ := D.powerSmall sb
          apply D.mono su
          intro y hy
          let x : W := ⟨y,D.down hy⟩
          have eq : x = p := ((ha x).mp hy).2.elim And.right (fun t => (t.1 ip).elim)
          exact hu x (eq.symm ▸ ps)
        · have fresh : i ∉ T := fun hit => ip ((h p hp).2 hit)
          refine ih (insert i T) a (ft.insert _) ?_ ?_
          · rw [Set.ncard_insert_of_notMem fresh ft]
            omega
          · intro x hx
            obtain ⟨hc,b⟩ := (ha x).mp hx
            have ix : E i x := b.elim (fun t => (ip t.1).elim) And.right
            exact ⟨(h x hc).1,Set.insert_subset ix (h x hc).2⟩
    · obtain ⟨U,su,hu⟩ := D.powerSmall (D.belowSmall D.ok)
      apply D.mono su
      intro y hy
      let x : W := ⟨y,D.down hy⟩
      exact hu x fun t ht => (ex ⟨x,hy,⟨t,D.down (a := x) ht⟩,ht⟩).elim

def enumerates (n a : W) := ∃ f, graphOn E f n ∧ isRange E f a

def enumF {α : Type} (n a : α) : Form α :=
  Core.exist (Core.functionGraph none (some n) ⊓
    Core.exactSet (Core.rangeEntry (some none) none) (some a))

theorem enumExists {a : W} (fin : (members a).Finite) :
    ∃ n, E n D.o ∧ enumerates n a := by
  have make : ∀ s : Set W, s.Finite → s ⊆ members a →
      ∃ n f, E n D.o ∧ Omega.finiteSeq E a n f ∧
        ∀ y, y ∈ s ↔ ∃ i, graphValue E f i y := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      intro _
      obtain ⟨z,hz,void⟩ := D.ho.1.1
      have no (x y : W) : ¬ graphValue E z x y := fun ⟨t,ht,_⟩ => void t ht
      refine ⟨z,z,hz,⟨⟨⟨fun x => iff_of_false (void x) (fun ⟨y,h⟩ => no x y h),
        fun x h => (void x h).elim⟩,fun x h => (void x h).elim⟩,
        fun x y h => (no x y h).elim⟩,?_⟩
      exact fun y => iff_of_false (Set.notMem_empty _) (fun ⟨x,h⟩ => no x y h)
    | @insert y s _ _ ih =>
      intro sub
      obtain ⟨n,f,hn,hf,ran⟩ := ih (fun _ h => sub (Set.mem_insert_of_mem _ h))
      obtain ⟨m,hm,step⟩ := D.ho.1.2 n hn
      obtain ⟨g,⟨app,hg⟩,_⟩ := ((finiteSequences E D.zf D.o D.ho a).2 n hn).2 f hf
        |>.2.2 y (sub (Set.mem_insert _ _)) m step
      refine ⟨m,g,hm,hg,?_⟩
      intro t
      rw [Set.mem_insert_iff,ran]
      constructor
      · rintro (rfl|⟨i,z,hz,h⟩)
        · obtain ⟨z,hz,_⟩ := pairExists E D.zf n t
          exact ⟨n,z,(app z).mpr (.inr hz),hz⟩
        · exact ⟨i,z,(app z).mpr (.inl hz),h⟩
      · rintro ⟨i,z,hz,h⟩
        rcases (app z).mp hz with old|new
        · exact .inr ⟨i,z,old,h⟩
        · exact .inl (((pairEquality E D.zf _ _ _ _ _ _ h new).mp rfl).2)
  obtain ⟨n,f,hn,hf,r⟩ := make _ fin (fun _ h => h)
  exact ⟨n,hn,f,hf.1,r⟩

theorem finiteNat {n : W} (hn : E n D.o) : (members n).Finite := by
  suffices ∀ x : ZFSet.{u}, ∀ h : x ∈ W, E ⟨x,h⟩ D.o → (members (W := W) ⟨x,h⟩).Finite from
    this _ n.property hn
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro h hx
    let m : W := ⟨x,h⟩
    rcases ((omegaOrder E D.zf D.o D.ho).2 m hx).2.2.1 with empty|⟨i,hi,s⟩
    · exact Set.finite_empty.subset (fun y hy => (empty y hy).elim)
    · have fi := ih i.val ((s i).mpr (.inr rfl)) i.property hi
      exact (fi.insert i).subset fun t ht => ((s t).mp ht).symm

omit D [Nonempty W] in
theorem enumBound {n a : W} (fin : (members n).Finite) (ha : enumerates n a) :
    (members a).ncard ≤ (members n).ncard := by
  classical
  obtain ⟨f,hf,ran⟩ := ha
  let g (x : W) := if h : E x n then (hf.1.2 x h).choose else x
  have sub : members a ⊆ g '' members n := by
    intro y hy
    obtain ⟨x,h⟩ := (ran y).mp hy
    have hx := (hf.1.1 x).mpr ⟨y,h⟩
    refine ⟨x,hx,?_⟩
    simp only [g,dite_eq_left hx]
    exact (hf.1.2 x hx).unique (hf.1.2 x hx).choose_spec.1 h
  exact (Set.ncard_le_ncard sub (fin.image g)).trans (Set.ncard_image_le fin)

theorem chainSmall {I : ZFSet.{u}} (hi : I ⊆ indices k.val) {A : W}
    (anti : Core.Forcing.antichain ForceData.Vmem (product I) (order (product I)) A.val) :
    Sm k A := by
  let _ := Core.interpret E
  refine D.cover (D.belowSmall D.ok) enumerates (n := 1)
    (Core.exactSet (Core.mem none (some (some (some 0))) ⊓
      enumF (some (some none)) none) none) (fun _ => A) ?_ ?_ ?_ ?_
  · intro i a
    simp only [Core.instanceRel,Core.satisfies,Core.exactSet,enumF,enumerates,Core.rangeEntry,
      univClause,existClause,Formula.realize_inf,Formula.realize_iff,memReal,realGraph,
      realEval,Option.elim,isRange]
  · intro i
    refine cut D.zf A (enumerates i) (k := 1) (enumF (some 0) none) (fun _ => i) ?_
    intro x
    simp only [Core.satisfies,Core.exactSet,enumF,enumerates,Core.rangeEntry,
      univClause,existClause,Formula.realize_inf,Formula.realize_iff,memReal,realGraph,
      realEval,Option.elim,isRange]
  · intro x hx
    exact D.enumExists (finiteMembers (mem_product.mp (anti.1 _ hx)).1)
  · intro i a hi' ha
    have sub : a.val ⊆ A.val := fun x hx => ((ha ⟨x,D.down hx⟩).mp hx).1
    exact D.layerSmall hi (A := a)
      ⟨fun _ h => anti.1 _ (sub h),fun x y h t => anti.2 x y (sub h) (sub t)⟩
      (members i).ncard (fun x hx => enumBound (D.finiteNat hi') ((ha x).mp hx).2)

end Data

theorem API.chain : Expected.chain.{u} := by
  intro W κ I A h hi ha anti
  let k : W := ⟨κ,h.2.choose⟩
  let : Nonempty W := ⟨k⟩
  obtain ⟨D⟩ := getData (k := k) h
  exact ⟨ha,D.chainSmall (A := ⟨A,ha⟩) hi anti⟩

namespace Data
variable (D : Data W k)
include D

theorem natUp {n : W} (hn : E n D.o) : n.val ∈ ZFSet.omega := by
  suffices ∀ x : ZFSet.{u}, ∀ h : x ∈ W, E ⟨x,h⟩ D.o → x ∈ ZFSet.omega from
    this _ n.property hn
  intro x
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro h hx
    let m : W := ⟨x,h⟩
    rcases ((omegaOrder E D.zf D.o D.ho).2 m hx).2.2.1 with empty|⟨i,hi,s⟩
    · rw [(ZFSet.eq_empty x).mpr (fun t ht => empty ⟨t,D.down (a := m) ht⟩ ht)]
      exact ZFSet.omega_zero
    · have nat := ih i.val ((s i).mpr (.inr rfl)) i.property hi
      have eq : x = insert i.val i.val := by
        apply ZFSet.ext
        intro t
        rw [ZFSet.mem_insert_iff]
        constructor
        · intro ht
          exact ((s ⟨t,D.down (a := m) ht⟩).mp ht).elim Or.inr
            (fun e => .inl (congrArg Subtype.val e))
        · rintro (rfl|ht)
          · exact (s i).mpr (.inr rfl)
          · exact (s ⟨t,D.down ht⟩).mpr (.inl ht)
      rw [eq]
      exact ZFSet.omega_succ nat

theorem pairIff (x y z : W) : kuratowski E x y z ↔ z.val = ZFSet.pair x.val y.val := by
  have up {u : W} (hu : kuratowski E x y u) : u.val = ZFSet.pair x.val y.val := by
    obtain ⟨s,hs,p,hp,h⟩ := hu
    rw [D.pairVal h,D.pairVal hs,D.pairVal hp,ZFSet.pair_eq_singleton]
    rfl
  refine ⟨up,fun e => ?_⟩
  obtain ⟨u,h,_⟩ := pairExists E D.zf x y
  rwa [show z = u from Subtype.ext (e.trans (up h).symm)]

def hit (p ξ n a : W) := ∃ t, kuratowski E n a t ∧ graphValue E p ξ t

theorem hitIff (p ξ n a : W) : hit p ξ n a ↔ entry ξ.val n.val a.val ∈ p.val := by
  constructor
  · rintro ⟨t,ht,z,hz,h⟩
    change z.val ∈ p.val at hz
    rw [(D.pairIff _ _ _).mp h,(D.pairIff _ _ _).mp ht] at hz
    exact hz
  · intro h
    obtain ⟨t,ht,_⟩ := pairExists E D.zf n a
    exact ⟨t,ht,⟨_,D.down h⟩,h,(D.pairIff _ _ _).mpr (by
      rw [(D.pairIff _ _ _).mp ht]; rfl)⟩

theorem enumFinite {i a : W} (hi : E i D.o) (ha : enumerates i a) : a.val.toSet.Finite := by
  classical
  obtain ⟨f,hf,ran⟩ := ha
  let g (x : W) := if h : E x i then (hf.1.2 x h).choose.val else x.val
  apply ((D.finiteNat hi).image g).subset
  intro y hy
  let z : W := ⟨y,D.down (a := a) hy⟩
  obtain ⟨x,h⟩ := (ran z).mp hy
  have hx := (hf.1.1 x).mpr ⟨z,h⟩
  refine ⟨x,hx,?_⟩
  simp only [g,dite_eq_left hx]
  exact congrArg Subtype.val ((hf.1.2 x hx).unique (hf.1.2 x hx).choose_spec.1 h)

def valid (o I p : W) :=
  (∃ i, E i o ∧ enumerates i p) ∧
  (∀ z, E z p → ∃ ξ, E ξ I ∧ ∃ n, E n o ∧ ∃ a, E a ξ ∧
    ∃ t, kuratowski E n a t ∧ kuratowski E ξ t z) ∧
  ∀ ξ n a b, hit p ξ n a → hit p ξ n b → a = b

theorem validIff (I p : W) : valid D.o I p ↔ condition I.val p.val := by
  constructor
  · rintro ⟨⟨i,hi,en⟩,typed,uniq⟩
    have ty : ∀ z ∈ p.val, ∃ ξ ∈ I.val, ∃ n ∈ ZFSet.omega, ∃ a ∈ ξ, z = entry ξ n a := by
      intro z hz
      obtain ⟨ξ,hξ,n,hn,a,ha,t,ht,h⟩ := typed ⟨z,D.down hz⟩ hz
      refine ⟨_,hξ,_,D.natUp hn,_,ha,?_⟩
      exact ((D.pairIff _ _ _).mp h).trans (congrArg (ZFSet.pair ξ.val) ((D.pairIff _ _ _).mp ht))
    refine ⟨D.enumFinite hi en,ty,?_⟩
    intro ξ n a b h g
    obtain ⟨u,hu,m,hm,v,hv,e⟩ := ty _ h
    obtain ⟨rfl,e2⟩ := ZFSet.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e2
    obtain ⟨w,_,l,_,c,hc,e⟩ := ty _ g
    obtain ⟨rfl,e2⟩ := ZFSet.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e2
    have hw := D.down hu
    exact congrArg Subtype.val (uniq ⟨ξ,hw⟩ ⟨n,D.down (D.omegaSub hm)⟩
      ⟨a,D.tr _ _ hv hw⟩ ⟨b,D.tr _ _ hc hw⟩
      ((D.hitIff _ _ _ _).mpr h) ((D.hitIff _ _ _ _).mpr g))
  · rintro ⟨fin,ty,uniq⟩
    refine ⟨D.enumExists (finiteMembers fin),?_,fun ξ n a b h g => Subtype.ext
      (uniq _ _ _ _ ((D.hitIff _ _ _ _).mp h) ((D.hitIff _ _ _ _).mp g))⟩
    intro z hz
    obtain ⟨ξ,hξ,n,hn,a,ha,e⟩ := ty _ hz
    let X : W := ⟨ξ,D.down hξ⟩
    let N : W := ⟨n,D.down (D.omegaSub hn)⟩
    let A : W := ⟨a,D.down (a := X) ha⟩
    obtain ⟨t,ht,_⟩ := pairExists E D.zf N A
    refine ⟨X,hξ,N,D.omegaSub hn,A,ha,t,ht,(D.pairIff _ _ _).mpr ?_⟩
    rw [(D.pairIff _ _ _).mp ht]
    exact e

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "lift2" x:max => some (some x)
local notation "lift4" x:max => some (some (some (some x)))

def hitF {α : Type} (p ξ n a : α) : Form α :=
  Core.exist (Core.pair (some n) (some a) v0 ⊓ Core.eval (some p) (some ξ) v0)

def validF {α : Type} (o I p : α) : Form α :=
  Core.bex o (enumF v0 (some p)) ⊓
  Core.ball p (Core.bex (some I) (Core.bex (lift2 o) (Core.bex v1
    (Core.exist (Core.pair v2 v1 v0 ⊓ Core.pair v3 v0 v4))))) ⊓
  Core.univ (Core.univ (Core.univ (Core.univ
    ((hitF (lift4 p) v3 v2 v1).imp ((hitF (lift4 p) v3 v2 v0).imp (Core.eq v1 v0))))))

theorem productInGround {I B : W} (hb : product I.val ⊆ B.val) :
    product I.val ∈ W := by
  let _ := Core.interpret E
  have rp {α : Type} (x y z : α) (s : α → W) :
      @Formula.Realize L W (Core.interpret E) α (Core.pair x y z) s ↔
        kuratowski E (s x) (s y) (s z) := (graphFormulas E s x y z).1
  have sep : ∃ P, ∀ p, E p P ↔ E p B ∧ valid D.o I p := by
    refine cut D.zf B (valid D.o I) (k := 2)
      (validF (some 0) (some 1) none) (fun i => if i = 0 then D.o else I) ?_
    intro x
    simp [Core.satisfies,validF,valid,Core.bex,Core.ball,hitF,hit,enumF,enumerates,
      Core.exactSet,Core.rangeEntry,univClause,existClause,memReal,realGraph,
      rp,realEval,eqReal,Option.elim,isRange,and_assoc]
  obtain ⟨P,hP⟩ := sep
  have e : product I.val = P.val := by
    apply ZFSet.ext
    intro p
    constructor
    · intro hp
      let x : W := ⟨p,D.down (hb hp)⟩
      exact (hP x).mpr ⟨hb hp,(D.validIff I x).mpr (mem_product.mp hp)⟩
    · intro hp
      let x : W := ⟨p,D.down hp⟩
      exact mem_product.mpr ((D.validIff I x).mp ((hP x).mp hp).2)
  rw [e]
  exact P.property

end Data

theorem API.boundedInGround (W : Set ZFSet.{u}) (κ I δ : ZFSet.{u}) (h : context W κ)
    (hw : I ∈ W) (hd : δ ∈ κ) (hi : I ⊆ δ) : small W κ (product I) := by
  let k : W := ⟨κ,h.2.choose⟩
  let : Nonempty W := ⟨k⟩
  obtain ⟨D⟩ := getData (k := k) h
  obtain ⟨b,sb,hb⟩ := D.boundedProduct (δ := ⟨δ,D.down (a := k) hd⟩) hd hi
  have hp := D.productInGround (I := ⟨I,hw⟩) hb
  exact ⟨hp,D.mono (a := ⟨_,hp⟩) sb hb⟩

end PC2D1.FND06.ChainCondition
