import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ExternalGround
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Metatheory
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Posets
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Omega JointFoundations.FND02.Core.Forcing
universe u
local notation "E" => (fun x y : ZFSet => x ∈ y)
local notation "Eₘ" M:max => (fun x y : ↥(M : ZFSet) => Subtype.val x ∈ Subtype.val y)
namespace JointFoundations.FND02.ExternalGround

open private ambientPair ambientGraph from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AmbientSets

theorem ambientConsequence :
  ∀ {α : Type} (p : Form α), Core.entails Core.ZFC p → ∀ v : α → ZFSet.{u}, truth E p v := by
  intro α p hp v
  let _ := Core.interpret (fun x y : ZFSet.{u} => x ∈ y)
  let _ : ZFSet.{u} ⊨ Core.ZFC := ambientZFC
  exact entailsAt Core.ZFC p v hp

theorem guarded :
  ∀ (M : ZFSet.{u}) {α : Type} (p : Form α) (s : α → M),
  truth E (translate (Core.mem none (some none)) some p) (fun i => i.elim M (Subtype.val ∘ s)) ↔
  truth (Eₘ M) p s := by
  intro M α p s
  exact (setInterpretation E M p s).symm

theorem finiteGround :
  ∀ (T : L.Theory) {α : Type} (ps : List (Form α)), (∀ p ∈ ps, Core.entails T p) →
  ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ T ∧ ∀ (M : ZFSet.{u}) [Nonempty ↥M],
    (∀ σ ∈ S, truth E (translate (Core.mem none (some none)) some σ)
      (fun i => i.elim M (Subtype.val ∘ (default : Empty → M)))) →
    ∀ p ∈ ps, ∀ v : α → M, truth (Eₘ M) p v := by
  intro T α ps h
  obtain ⟨S, hs, hps⟩ := finite_consequences T ps h
  refine ⟨S, hs, ?_⟩
  intro M _ hM p hp v
  let _ := Core.interpret (Eₘ M)
  let _ : ↥M ⊨ (S : L.Theory) :=
    Theory.Model.mk fun σ hσ => (guarded M σ default).mp (hM σ hσ)
  exact entailsAt (S : L.Theory) p v (hps p hp)

theorem subsets :
  ∀ (A : ZFSet.{u}) (s : Set ZFSet.{u}), s ⊆ A.toSet ↔ ∃ b : ZFSet.{u}, incl E b A ∧ b.toSet = s := by
  intro A s
  constructor
  · intro h
    exact ⟨ZFSet.sep (· ∈ s) A, fun _ ht => (ZFSet.mem_sep.mp ht).1,
      Set.ext fun x => ZFSet.mem_sep.trans ⟨And.right, fun hx => ⟨h hx, hx⟩⟩⟩
  · rintro ⟨b, hb, rfl⟩
    exact fun _ => hb _

theorem pairs :
  ∀ x y z : ZFSet.{u}, kuratowski E x y z ↔ z = ZFSet.pair x y := by
  exact ambientPair

theorem values :
  ∀ f x y : ZFSet.{u}, graphValue E f x y ↔ ZFSet.pair x y ∈ f := by
  intro f x y
  simp only [graphValue, pairs, exists_eq_right]

theorem relations :
  ∀ (A B : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u} → Prop), ∃ R : ZFSet.{u}, R ⊆ A.prod B ∧
  ∀ x y, graphValue E R x y ↔ x ∈ A ∧ y ∈ B ∧ r x y := by
  intro A B r
  refine ⟨ZFSet.pairSep r A B, ZFSet.subset_def.mpr ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,e,_⟩ := ZFSet.mem_pairSep.mp hz
    exact ZFSet.mem_prod.mpr ⟨x,hx,y,hy,e⟩
  · intro x y
    rw [values, ZFSet.mem_pairSep]
    constructor
    · rintro ⟨a,ha,b,hb,e,hr⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      exact ⟨ha,hb,hr⟩
    · rintro ⟨ha,hb,hr⟩
      exact ⟨x,ha,y,hb,rfl,hr⟩

theorem products :
  ∀ a b p : ZFSet.{u}, isProduct E a b p ↔ p = a.prod b := by
  intro a b p
  simp only [isProduct, pairs, ZFSet.ext_iff (x := p) (y := a.prod b), ZFSet.mem_prod]

private theorem rangeValue {a : ZFSet.{u}} (g : ↥a → ZFSet.{u}) (x y : ZFSet.{u}) :
    graphValue E (ZFSet.range fun i : ↥a => ZFSet.pair i.val (g i)) x y ↔
    ∃ i : ↥a, i.val = x ∧ g i = y := by
  rw [values, ZFSet.mem_range]
  exact exists_congr fun i => ZFSet.pair_inj

theorem functions :
  ∀ f a : ZFSet.{u}, graphOn E f a ↔
  ∃ g : ↥a → ZFSet.{u}, f = ZFSet.range (fun i : ↥a => ZFSet.pair i.val (g i)) := by
  intro f a
  constructor
  · intro h
    choose g hg using fun i : ↥a => (h.1.2 i.val i.property).exists
    refine ⟨g, ZFSet.ext fun z => ?_⟩
    rw [ZFSet.mem_range]
    constructor
    · intro hz
      obtain ⟨x,hx,y,hp⟩ := h.2 z hz
      have e := (h.1.2 x hx).unique (hg ⟨x,hx⟩) ⟨z,hz,hp⟩
      exact ⟨⟨x,hx⟩, (congrArg (ZFSet.pair x) e).trans ((pairs _ _ _).mp hp).symm⟩
    · rintro ⟨i,rfl⟩
      exact (values _ _ _).mp (hg i)
  · rintro ⟨g,rfl⟩
    obtain ⟨b,hb,hv⟩ := ambientGraph a g
    suffices b = ZFSet.range (fun i : ↥a => ZFSet.pair i.val (g i)) from this ▸ hb
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_range]
    constructor
    · intro hz
      obtain ⟨x,hx,y,hp⟩ := hb.2 z hz
      have e := (hb.1.2 x hx).unique (hv ⟨x,hx⟩) ⟨z,hz,hp⟩
      exact ⟨⟨x,hx⟩, (congrArg (ZFSet.pair x) e).trans ((pairs _ _ _).mp hp).symm⟩
    · rintro ⟨i,rfl⟩
      exact (values _ _ _).mp (hv i)

private def num : ℕ → ZFSet.{u}
  | 0 => ∅
  | n+1 => insert (num n) (num n)

private theorem numInjective : Function.Injective num.{u} := by
  have lt {m n : ℕ} (h : m < n) : num.{u} m ∈ num n := by
    induction n with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      rw [num, ZFSet.mem_insert_iff]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|l
      · exact Or.inl (congrArg num e)
      · exact Or.inr (ih l)
  intro m n e
  rcases lt_trichotomy m n with l|rfl|l
  · exact (ZFSet.mem_irrefl _ (by simpa only [e] using lt l : num.{u} n ∈ num n)).elim
  · rfl
  · exact (ZFSet.mem_irrefl _ (by simpa only [e] using lt l : num.{u} n ∈ num n)).elim

private theorem least : leastInductive E (ZFSet.range num.{u}) := by
  refine ⟨⟨⟨num 0, ZFSet.mem_range_self 0, ZFSet.notMem_empty⟩, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
    exact ⟨num (n+1), ZFSet.mem_range_self (f := num.{u}) (n+1), fun _ => ZFSet.mem_insert_iff.trans or_comm⟩
  · intro a ha x hx
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
    clear hx
    induction n with
    | zero =>
      obtain ⟨z,hz,he⟩ := ha.1
      have e : z = ∅ := ZFSet.ext fun t => iff_of_false (he t) (ZFSet.notMem_empty _)
      rw [num, ← e]
      exact hz
    | succ n ih =>
      obtain ⟨y,hy,he⟩ := ha.2 _ ih
      have e : y = num (n+1) := ZFSet.ext fun t => (he t).trans (or_comm.trans ZFSet.mem_insert_iff.symm)
      exact e ▸ hy

theorem countability :
  ∀ A : ZFSet.{u}, atMostCountable E A ↔ Countable ↥A := by
  intro A
  constructor
  · rintro ⟨o,ho,f,hf,hr,hi⟩
    have ex (i : ↥A) : ∃ n, graphValue E f i.val (num n) := by
      obtain ⟨y,hy,_⟩ := hf.1.2 i.val i.property
      obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp (ho.2 _ least.1 y (hr _ _ hy))
      exact ⟨n,hy⟩
    choose g hg using ex
    exact ⟨g, fun i j e => Subtype.ext (hi _ _ _ (hg i) (e.symm ▸ hg j))⟩
  · rintro ⟨g,hg⟩
    let k := num.{u} ∘ g
    refine ⟨_, least, _, (functions _ A).mpr ⟨k,rfl⟩, ?_, ?_⟩
    · intro x y h
      obtain ⟨i,rfl,rfl⟩ := (rangeValue k x y).mp h
      exact ZFSet.mem_range_self (f := num.{u}) (g i)
    · intro x y n hx hy
      obtain ⟨i,rfl,rfl⟩ := (rangeValue k x n).mp hx
      obtain ⟨j,rfl,e⟩ := (rangeValue k y _).mp hy
      exact congrArg Subtype.val (hg (numInjective e.symm))

theorem groundSubset :
  ∀ (M : ZFSet.{u}), transSet E M → ∀ a b : ↥M, incl (Eₘ M) a b ↔ a.val ⊆ b.val := by
  intro M h a b
  rw [ZFSet.subset_def]
  exact ⟨fun H t ht => H ⟨t,h _ a.property t ht⟩ ht, fun H _ ht => H ht⟩

private theorem two {M : ZFSet.{u}} (h : transSet E M) (x y z : ↥M) :
    twoSet (Eₘ M) x y z ↔ z.val = {x.val,y.val} := by
  constructor
  · intro H
    apply ZFSet.ext
    intro t
    rw [ZFSet.mem_pair]
    constructor
    · intro ht
      exact ((H ⟨t,h _ z.property t ht⟩).mp ht).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (H x).mpr (.inl rfl)
      · exact (H y).mpr (.inr rfl)
  · intro e t
    change t.val ∈ z.val ↔ _
    rw [e,ZFSet.mem_pair,Subtype.ext_iff,Subtype.ext_iff]

theorem groundPair :
  ∀ (M : ZFSet.{u}), transSet E M → ∀ x y z : ↥M, kuratowski (Eₘ M) x y z ↔ z.val = ZFSet.pair x.val y.val := by
  intro M h x y z
  simp only [kuratowski, two h, ZFSet.pair_eq_singleton]
  constructor
  · rintro ⟨s,hs,p,hp,hz⟩
    rw [hz,hs,hp]
    rfl
  · intro e
    have hs : ({x.val} : ZFSet.{u}) ∈ M := h _ z.property _ (e.symm ▸
      (ZFSet.mem_pair.mpr (.inl rfl) : ({x.val} : ZFSet.{u}) ∈ ZFSet.pair x.val y.val))
    have hp : ({x.val,y.val} : ZFSet.{u}) ∈ M := h _ z.property _ (e.symm ▸
      (ZFSet.mem_pair.mpr (.inr rfl) : ({x.val,y.val} : ZFSet.{u}) ∈ ZFSet.pair x.val y.val))
    exact ⟨⟨_,hs⟩,rfl,⟨_,hp⟩,rfl,e⟩

theorem groundValue :
  ∀ (M : ZFSet.{u}), transSet E M → ∀ f x y : ↥M, graphValue (Eₘ M) f x y ↔ ZFSet.pair x.val y.val ∈ f.val := by
  intro M h f x y
  constructor
  · rintro ⟨z,hz,hp⟩
    exact (groundPair M h x y z).mp hp ▸ (show z.val ∈ f.val from hz)
  · intro hp
    exact ⟨⟨_,h _ f.property _ hp⟩,hp,(groundPair M h _ _ _).mpr rfl⟩

private theorem coords {M : ZFSet.{u}} (h : transSet E M) {x y : ZFSet.{u}}
    (hp : ZFSet.pair x y ∈ M) : x ∈ M ∧ y ∈ M := by
  have ht := h _ (h _ hp {x,y} (ZFSet.mem_pair.mpr (.inr rfl)))
  exact ⟨ht _ (ZFSet.mem_pair.mpr (.inl rfl)), ht _ (ZFSet.mem_pair.mpr (.inr rfl))⟩

theorem groundFunction :
  ∀ (M : ZFSet.{u}), transSet E M → ∀ f a : ↥M, graphOn (Eₘ M) f a ↔ graphOn E f.val a.val := by
  intro M h f a
  have val (x y : ↥M) : graphValue (Eₘ M) f x y ↔ graphValue E f.val x.val y.val :=
    (groundValue M h f x y).trans (values _ _ _).symm
  have liftVal {x y : ZFSet.{u}} (hv : graphValue E f.val x y) : x ∈ M ∧ y ∈ M :=
    coords h (h _ f.property _ ((values _ _ _).mp hv))
  constructor
  · intro H
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨y,hy⟩ := (H.1.1 ⟨x,h _ a.property _ hx⟩).mp hx
        exact ⟨_, (val _ y).mp hy⟩
      · rintro ⟨y,hy⟩
        obtain ⟨u,v⟩ := liftVal hy
        exact (H.1.1 ⟨x,u⟩).mpr ⟨⟨y,v⟩,(val _ _).mpr hy⟩
    · intro x hx
      let i : ↥M := ⟨x,h _ a.property _ hx⟩
      obtain ⟨y,hy,hu⟩ := H.1.2 i hx
      refine ⟨_, (val i y).mp hy, fun z hz => ?_⟩
      exact congrArg Subtype.val (hu ⟨z,(liftVal hz).2⟩ ((val _ _).mpr hz))
    · intro z hz
      obtain ⟨x,hx,y,hp⟩ := H.2 ⟨z,h _ f.property _ hz⟩ hz
      exact ⟨x.val,hx,y.val,(pairs _ _ _).mpr ((groundPair M h _ _ _).mp hp)⟩
  · intro H
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨y,hy⟩ := (H.1.1 x.val).mp hx
        exact ⟨⟨y,(liftVal hy).2⟩,(val _ _).mpr hy⟩
      · rintro ⟨y,hy⟩
        exact (H.1.1 x.val).mpr ⟨_,(val _ _).mp hy⟩
    · intro x hx
      obtain ⟨y,hy,hu⟩ := H.1.2 x.val hx
      exact ⟨⟨y,(liftVal hy).2⟩,(val _ _).mpr hy,
        fun z hz => Subtype.ext (hu z.val ((val _ _).mp hz))⟩
    · intro z hz
      obtain ⟨x,hx,y,hp⟩ := H.2 z.val hz
      obtain ⟨u,v⟩ := liftVal (x := x) (y := y) ⟨_,hz,hp⟩
      exact ⟨⟨x,u⟩,hx,⟨y,v⟩,(groundPair M h _ _ _).mpr ((pairs _ _ _).mp hp)⟩

theorem groundProduct :
  ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet E M → truth (Eₘ M) Core.pairingAx default →
  ∀ a b p : ↥M, isProduct (Eₘ M) a b p ↔ p.val = a.val.prod b.val := by
  intro M _ h ax a b p
  have mk := (pairingSemantics (Eₘ M)).mp ax
  rw [← products]
  constructor
  · intro H z
    constructor
    · intro hz
      obtain ⟨x,hx,y,hy,hp⟩ := (H ⟨z,h _ p.property _ hz⟩).mp hz
      exact ⟨x.val,hx,y.val,hy,(pairs _ _ _).mpr ((groundPair M h _ _ _).mp hp)⟩
    · rintro ⟨x,hx,y,hy,hp⟩
      let i : ↥M := ⟨x,h _ a.property _ hx⟩
      let j : ↥M := ⟨y,h _ b.property _ hy⟩
      obtain ⟨s,hs⟩ := mk i i
      obtain ⟨t,ht⟩ := mk i j
      obtain ⟨w,hw⟩ := mk s t
      have hw' : kuratowski (Eₘ M) i j w := ⟨s,hs,t,ht,hw⟩
      have e : z = w.val := ((pairs _ _ _).mp hp).trans ((groundPair M h i j w).mp hw').symm
      subst z
      exact (H w).mpr ⟨i,hx,j,hy,hw'⟩
  · intro H z
    rw [show (Eₘ M) z p ↔ _ from H z.val]
    constructor
    · rintro ⟨x,hx,y,hy,hp⟩
      exact ⟨⟨x,h _ a.property _ hx⟩,hx,⟨y,h _ b.property _ hy⟩,hy,
        (groundPair M h _ _ _).mpr ((pairs _ _ _).mp hp)⟩
    · rintro ⟨x,hx,y,hy,hp⟩
      exact ⟨x.val,hx,y.val,hy,(pairs _ _ _).mpr ((groundPair M h _ _ _).mp hp)⟩

private theorem step {M : ZFSet.{u}} (h : transSet E M) (R x y : ↥M) :
    stronger (Eₘ M) R x y ↔ stronger E R.val x.val y.val :=
  (groundValue M h R x y).trans (values _ _ _).symm

theorem groundPoset :
  ∀ (M : ZFSet.{u}), transSet E M → ∀ P R one : ↥M,
  isForcing (Eₘ M) P R one ↔ isForcing E P.val R.val one.val := by
  intro M h P R one
  let c (x : ZFSet.{u}) (hx : x ∈ P.val) : ↥M := ⟨x,h _ P.property _ hx⟩
  have s := step h R
  constructor
  · rintro ⟨⟨⟨⟨x,hx⟩,rel,refl,tr⟩,anti⟩,ho,top⟩
    refine ⟨⟨⟨⟨x.val,hx⟩,?_,fun p hp => (s _ _).mp (refl (c p hp) hp),?_⟩,?_⟩,
      ho,fun p hp => (s _ _).mp (top (c p hp) hp)⟩
    · intro z hz
      obtain ⟨i,hi,j,hj,hp⟩ := rel ⟨z,h _ R.property _ hz⟩ hz
      exact ⟨i.val,hi,j.val,hj,(pairs _ _ _).mpr ((groundPair M h _ _ _).mp hp)⟩
    · intro r q p hr hq hp u v
      exact (s _ _).mp (tr (c r hr) (c q hq) (c p hp) hr hq hp ((s _ _).mpr u) ((s _ _).mpr v))
    · intro p q hp hq u v
      exact congrArg Subtype.val (anti (c p hp) (c q hq) hp hq ((s _ _).mpr u) ((s _ _).mpr v))
  · rintro ⟨⟨⟨⟨x,hx⟩,rel,refl,tr⟩,anti⟩,ho,top⟩
    refine ⟨⟨⟨⟨c x hx,hx⟩,?_,fun p hp => (s _ _).mpr (refl p.val hp),?_⟩,?_⟩,
      ho,fun p hp => (s _ _).mpr (top p.val hp)⟩
    · intro z hz
      obtain ⟨i,hi,j,hj,hp⟩ := rel z.val hz
      exact ⟨c i hi,hi,c j hj,hj,(groundPair M h _ _ _).mpr ((pairs _ _ _).mp hp)⟩
    · intro r q p hr hq hp u v
      exact (s _ _).mpr (tr _ _ _ hr hq hp ((s _ _).mp u) ((s _ _).mp v))
    · intro p q hp hq u v
      exact Subtype.ext (anti _ _ hp hq ((s _ _).mp u) ((s _ _).mp v))

theorem groundDense :
  ∀ (M : ZFSet.{u}), transSet E M → ∀ P R D : ↥M,
  dense (Eₘ M) P R D ↔ dense E P.val R.val D.val := by
  intro M h P R D
  unfold dense
  rw [groundSubset M h, ZFSet.subset_def]
  constructor
  · rintro ⟨hs,H⟩
    refine ⟨fun _ ht => hs ht, fun q hq => ?_⟩
    obtain ⟨r,hr,he⟩ := H ⟨q,h _ P.property _ hq⟩ hq
    exact ⟨r.val,hr,(step h _ _ _).mp he⟩
  · rintro ⟨hs,H⟩
    refine ⟨fun {_} => hs _, fun q hq => ?_⟩
    obtain ⟨r,hr,he⟩ := H q.val hq
    exact ⟨⟨r,h _ D.property _ hr⟩,hr,(step h _ _ _).mpr he⟩

theorem groundFilter :
  ∀ (M : ZFSet.{u}), transSet E M → ∀ (P R : ↥M) (G : ZFSet.{u}) (_ : G ⊆ P.val),
  filterOn (Eₘ M) P R {x | x.val ∈ G} ↔ isFilter E P.val R.val G := by
  intro M h P R G hg
  let c (x : ZFSet.{u}) (hx : x ∈ G) : ↥M := ⟨x,h _ P.property _ (hg hx)⟩
  constructor
  · rintro ⟨_,⟨x,hx⟩,up,dir⟩
    refine ⟨fun _ hy => hg hy,⟨x.val,hx⟩,?_,?_⟩
    · intro p hp q hq he
      exact up (c p hp) hp ⟨q,h _ P.property _ hq⟩ hq ((step h _ _ _).mpr he)
    · intro p hp q hq
      obtain ⟨r,hr,u,v⟩ := dir (c p hp) hp (c q hq) hq
      exact ⟨r.val,hr,(step h _ _ _).mp u,(step h _ _ _).mp v⟩
  · rintro ⟨_,⟨x,hx⟩,up,dir⟩
    refine ⟨fun _ hy => hg hy,⟨c x hx,hx⟩,?_,?_⟩
    · intro p hp q hq he
      exact up p.val hp q.val hq ((step h _ _ _).mp he)
    · intro p hp q hq
      obtain ⟨r,hr,u,v⟩ := dir p.val hp q.val hq
      exact ⟨c r hr,hr,(step h _ _ _).mpr u,(step h _ _ _).mpr v⟩

theorem groundGeneric :
  ∀ (M : ZFSet.{u}), transSet E M → ∀ (P R : ↥M) (G : ZFSet.{u}) (_ : G ⊆ P.val),
  genericOver (Eₘ M) P R {x | x.val ∈ G} ↔ isGeneric E M P.val R.val G := by
  intro M h P R G hg
  unfold genericOver isGeneric
  rw [groundFilter M h P R G hg]
  apply and_congr_right
  intro _
  constructor
  · intro H D hd he
    obtain ⟨p,hp,hD⟩ := H ⟨D,hd⟩ ((groundDense M h P R _).mpr he)
    exact ⟨p.val,hp,hD⟩
  · intro H D he
    obtain ⟨p,hp,hD⟩ := H D.val D.property ((groundDense M h P R D).mp he)
    exact ⟨⟨p,h _ D.property _ hD⟩,hp,hD⟩

end JointFoundations.FND02.ExternalGround
