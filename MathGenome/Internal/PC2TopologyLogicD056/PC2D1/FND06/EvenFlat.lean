import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenFlat
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Relativize
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.EvenFlat
open PreExtender TypeRecords LiftData ResponseTree D01_09e1 FixedDelta EvenRound D01_09c2
universe u
set_option maxHeartbeats 1200000
variable {M N : Type u} [Nonempty M] [Nonempty N] {W : World M} {U : World N} {p : N → M}

/-- A transitive presentation of one model inside another with a definable range. -/
structure Inclusion (U : World N) (W : World M) (p : N → M) : Prop where
  small : modelsZF U.r
  big : modelsZF W.r
  inj : Function.Injective p
  mem : ∀ x z, W.r z (p x) ↔ ∃ y, U.r y x ∧ p y = z
  dom : D W.r (fun s : Unit → M => ∃ x, p x = s ())

namespace Inclusion
variable (I : Inclusion U W p)
include I
theorem rel (x y) : W.r (p x) (p y) ↔ U.r x y := by
  rw [I.mem]
  simp [I.inj.eq_iff]

theorem pair (x y) : p (U.pair x y) = W.pair (p x) (p y) := by
  have two {a b t} (h : twoSet U.r a b t) : twoSet W.r (p a) (p b) (p t) := by
    intro z
    rw [I.mem]
    unfold twoSet at h
    simp only [h, or_and_right, exists_or, exists_eq_left, eq_comm (a := z)]
  obtain ⟨_,a,_,b,c⟩ := U.pairs x y
  exact (pairExists W.r I.big _ _).unique ⟨_,two a,_,two b,two c⟩ (W.pairs _ _)

theorem num (k) : p (U.num k) = W.num k := by
  induction k with
  | zero => exact setExt I.big fun z => by rw [I.mem]; simp [U.zero,W.zero]
  | succ k ih =>
    apply setExt I.big
    intro z
    rw [I.mem,W.succ,← ih,I.mem]
    simp only [U.succ,or_and_right,exists_or,exists_eq_left,eq_comm (a := z)]

/-- Relativize a formula and its parameters to the range of the presentation. -/
theorem extend {α : Type} {P : (α → N) → Prop} (d : D U.r P) :
    ∃ Q : (α → M) → Prop, D W.r Q ∧ ∀ s, Q (p ∘ s) ↔ P s := by
  classical
  obtain ⟨n,f,v,h⟩ := one (P := fun z => ∃ x, p x = z) I.dom
  let c : ClassCode M := ⟨n,f,v⟩
  let S := Core.classSet W.r c
  have hs (z) : z ∈ S ↔ ∃ x, p x = z := h z
  let j : N → S := fun x => ⟨p x,(hs _).mpr ⟨x,rfl⟩⟩
  have bj : Function.Bijective j := by
    refine ⟨fun _ _ e => I.inj (congrArg Subtype.val e),fun z => ?_⟩
    obtain ⟨x,e⟩ := (hs _).mp z.property
    exact ⟨x,Subtype.ext e⟩
  let _ := Core.interpret U.r
  let _ := Core.interpret (fun x y : S => W.r x.val y.val)
  let e : L.Equiv N S := {
    toEquiv := Equiv.ofBijective j bj
    map_fun' := fun f => nomatch f
    map_rel' := fun _ _ => I.rel _ _ }
  obtain ⟨ι,fi,g,a,hg⟩ := d
  let l : ι ⊕ Fin c.arity → α ⊕ M := Sum.elim (Sum.map id p ∘ a) (Sum.inr ∘ c.params)
  refine ⟨fun s => Core.satisfies W.r (SetTheory.relative c g) (Sum.elim s id ∘ l),
    ⟨_,inferInstance,_,l,fun _ => Iff.rfl⟩,fun s => ?_⟩
  let t := Sum.elim s id ∘ a
  have eq : Sum.elim (p ∘ s) id ∘ l = Sum.elim (Subtype.val ∘ (j ∘ t)) c.params := by
    funext i
    cases i with
    | inr => rfl
    | inl i => simp only [l,t,Function.comp_apply,Sum.elim_inl]; cases a i <;> rfl
  dsimp only
  rw [eq]
  exact (Relativize.parameters W.r c g (j ∘ t)).trans
    ((FirstOrder.Language.StrongHomClass.realize_formula e g (v := t)).trans (hg s))


def Same (p : N → M) (R : N → N → N → Prop) (S : M → M → M → Prop) (x : N) :=
  ∀ y z, R x y z ↔ S (p x) (p y) (p z)

abbrev Def3 {A : Type u} [Nonempty A] (E : A → A → Prop) (R : A → A → A → Prop) :=
  ∀ {α : Type} (x y z : α), D E (fun s => R (s x) (s y) (s z))

theorem dDom {α : Type} (i : α) : D W.r (fun s => ∃ x, p x = s i) :=
  I.dom.sub (fun _ => .inl i)

/-- Comparison at one input is definable in the ambient model. The two other
inputs are quantified over the range of the presentation. -/
theorem guard {R : N → N → N → Prop} {S : M → M → M → Prop}
    (r : Def3 U.r R) (s : Def3 W.r S) {α : Type} (i : α) :
    D W.r (fun v => ∀ x, p x = v i → Same p R S x) := by
  obtain ⟨Q,d,h⟩ := I.extend (r (0 : Fin 3) 1 2)
  let T := fun a b c => Q ![a,b,c]
  have dt : Def3 W.r T := by
    intro β a b c
    apply (d.sub ![.inl a,.inl b,.inl c]).cong
    intro v
    unfold T
    apply iff_of_eq
    congr 1
    funext i
    fin_cases i <;> rfl
  have e (a b c) : T (p a) (p b) (p c) ↔ R a b c := by
    have eq : ![p a,p b,p c] = p ∘ ![a,b,c] := by funext j; fin_cases j <;> rfl
    unfold T
    rw [eq]
    exact h _
  have dd : D W.r (fun v : α → M => (∃ x, p x = v i) →
      ∀ y, (∃ x, p x = y) → ∀ z, (∃ x, p x = z) → (T (v i) y z ↔ S (v i) y z)) := by
    repeat' first | refine I.dDom _ | refine dt _ _ _ | refine s _ _ _
                  | apply D.imp | apply D.all | apply diff
  apply dd.cong
  intro v
  constructor
  · intro g x hx y z
    rw [← e,hx]
    exact g ⟨x,hx⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩
  · rintro g ⟨x,hx⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩
    rw [← hx,e]
    exact g x hx y z

/-- Induct in the ambient model on a pair code. The recursive hypotheses
cover the tail and both components of the tail. -/
theorem compare {R : N → N → N → Prop} {S : M → M → M → Prop}
    (r : Def3 U.r R) (s : Def3 W.r S)
    (step : ∀ x, (∀ a b, x = U.pair a b → Same p R S b ∧
      ∀ c d, b = U.pair c d → Same p R S c ∧ Same p R S d) → Same p R S x) :
    ∀ x, Same p R S x := by
  have all : ∀ w, ∀ x, p x = w → Same p R S x := by
    refine pairInduction I.big (fun i => I.guard r s i) ?_
    rintro _ ih x rfl
    apply step
    rintro a b rfl
    have t := ih _ _ (I.pair a b)
    refine ⟨t.1 b rfl,?_⟩
    rintro c d rfl
    have k := t.2 _ _ (I.pair c d)
    exact ⟨k.1 c rfl,k.2 d rfl⟩
  exact fun x => all _ x rfl


theorem succ (a b) : Internal.Succ U a b ↔ Internal.Succ W (p a) (p b) := by
  constructor
  · intro h z
    unfold Internal.Succ at h
    rw [I.mem,I.mem]
    simp only [h,or_and_right,exists_or,exists_eq_left,eq_comm (a := z)]
  · intro h z
    simpa only [I.rel,I.inj.eq_iff] using h (p z)

theorem nat (n) : Internal.NatCode U n ↔ Internal.NatCode W (p n) := by
  constructor
  · intro h
    obtain ⟨o,ho,hn⟩ := natFacts I.small h
    obtain ⟨w,⟨hw,_⟩,_⟩ := omegaExists W.r I.big
    refine ⟨w,(UP.omegaReal _).mpr hw,?_⟩
    suffices ∀ x, W.r x (p o) → W.r x w from this _ ((I.rel _ _).mpr hn)
    refine setInduction I.big ((dparam () (p o)).imp (dparam () w)) ?_
    intro x ih hx
    obtain ⟨a,ha,rfl⟩ := (I.mem o _).mp hx
    rcases ((omegaOrder U.r I.small o ho).2 a ha).2.2.1 with e|⟨i,hi,s⟩
    · obtain ⟨z,hz,ez⟩ := hw.1.1
      have eq : p a = z := setExt I.big fun t => by
        rw [I.mem]
        simp [show ∀ y, ¬ U.r y a from e,show ∀ y, ¬ W.r y z from ez]
      rwa [eq]
    have next := (I.succ i a).mp s
    obtain ⟨z,hz,ez⟩ := hw.1.2 _ (ih _ ((next _).mpr (.inr rfl)) ((I.rel _ _).mpr hi))
    rwa [setExt I.big (a := p a) (b := z) (fun t => (next t).trans (ez t).symm)]
  · intro h
    obtain ⟨w,hw,hn⟩ := natFacts I.big h
    obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists U.r I.small
    refine ⟨o,(UP.omegaReal _).mpr ho,(I.rel _ _).mp (hw.2 (p o) ?_ _ hn)⟩
    constructor
    · obtain ⟨z,hz,e⟩ := ho.1.1
      refine ⟨p z,(I.rel _ _).mpr hz,fun t ht => ?_⟩
      obtain ⟨y,hy,_⟩ := (I.mem z t).mp ht
      exact e y hy
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := (I.mem o _).mp hx
      obtain ⟨b,hb,s⟩ := ho.1.2 _ ha
      exact ⟨p b,(I.rel _ _).mpr hb,(I.succ _ _).mp s⟩

theorem trans (a) : Core.transSet U.r a ↔ Core.transSet W.r (p a) := by
  constructor
  · intro h x hx y hy
    obtain ⟨i,hi,rfl⟩ := (I.mem _ _).mp hx
    obtain ⟨j,hj,rfl⟩ := (I.mem _ _).mp hy
    exact (I.rel _ _).mpr (h _ hi _ hj)
  · intro h i hi j hj
    exact (I.rel _ _).mp (h _ ((I.rel _ _).mpr hi) _ ((I.rel _ _).mpr hj))

theorem ordinal (a) : isOrdSet U.r a ↔ isOrdSet W.r (p a) := by
  constructor
  · intro h
    refine ordOfTransitiveMembers I.big ((I.trans a).mp h.1) ?_
    intro x hx
    obtain ⟨j,hj,rfl⟩ := (I.mem _ _).mp hx
    exact (I.trans j).mp (ordMember h hj).1
  · intro h
    exact ordOfTransitiveMembers I.small ((I.trans a).mpr h.1)
      (fun i hi => (I.trans i).mpr (ordMember h ((I.rel _ _).mpr hi)).1)


/-- Compare the two internal rank functions by ambient set induction. -/
theorem level (x κ) : inV U x κ ↔ inV W (p x) (p κ) := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have A := hier U.r I.small Fin.elim0
  have B := hier W.r I.big Fin.elim0
  let R := fun a b (_ : N) => instanceRel U.r r Fin.elim0 a b
  let S := fun a b (_ : M) => instanceRel W.r r Fin.elim0 a b
  have dr : Def3 U.r R := fun i j _ => drel r i j
  have ds : Def3 W.r S := fun i j _ => drel r i j
  have all : ∀ w, ∀ a, p a = w → Same p R S a := by
    refine setInduction I.big (I.guard dr ds ()) ?_
    rintro _ ih a rfl b z
    obtain ⟨i,hi⟩ := (A.1.1 a).exists
    obtain ⟨j,hj⟩ := (B.1.1 (p a)).exists
    have eq : p i = j := by
      apply setExt I.big
      intro t
      rw [I.mem,(B.1.2 _ _ hj).2.1]
      constructor
      · rintro ⟨v,hv,rfl⟩
        obtain ⟨d,hd,l,hl,h⟩ := ((A.1.2 _ _ hi).2.1 v).mp hv
        exact ⟨p d,(I.rel _ _).mpr hd,p l,
          (ih _ ((I.rel _ _).mpr hd) d rfl l z).mp hl,h.imp (I.rel _ _).mpr (congrArg p)⟩
      · rintro ⟨d,hd,l,hl,h⟩
        obtain ⟨u,hu,rfl⟩ := (I.mem _ _).mp hd
        obtain ⟨v,hv⟩ := (A.1.1 u).exists
        have el := (B.1.1 (p u)).unique hl ((ih _ hd u rfl v z).mp hv)
        subst l
        rcases h with h|rfl
        · obtain ⟨m,hm,rfl⟩ := (I.mem _ _).mp h
          exact ⟨m,((A.1.2 _ _ hi).2.1 m).mpr ⟨u,hu,v,hv,.inl hm⟩,rfl⟩
        · exact ⟨v,((A.1.2 _ _ hi).2.1 v).mpr ⟨u,hu,v,hv,.inr rfl⟩,rfl⟩
    subst j
    constructor
    · intro h
      rwa [(A.1.1 a).unique h hi]
    · intro h
      rwa [I.inj ((B.1.1 _).unique h hj)]
  have ok : IsOrdinal U.r κ ↔ IsOrdinal W.r (p κ) :=
    (ordinalRealize U.r (fun _ => κ) ()).2.1.trans ((I.ordinal _).trans
      (ordinalRealize W.r (fun _ => p κ) ()).2.1.symm)
  by_cases h : IsOrdinal U.r κ
  · obtain ⟨a,ha⟩ := (A.2.2.1 κ ((ordinalRealize _ (fun _ => κ) ()).2.1.mp h)).exists
    obtain ⟨b,hb⟩ := (B.2.2.1 (p κ) ((ordinalRealize _ (fun _ => p κ) ()).2.1.mp (ok.mp h))).exists
    obtain ⟨i,hi⟩ := (A.1.1 x).exists
    rw [inVIff I.small A ha,inVIff I.big B hb,
      (A.2.2.2.1 _ _ ha).2.2.2.2.2 x i hi,
      (B.2.2.2.1 _ _ hb).2.2.2.2.2 _ _ ((all _ x rfl i i).mp hi),I.rel]
  exact iff_of_false (fun g => h g.1) (fun g => h (ok.mpr g.1))


theorem unpack {a b x} (h : p x = W.pair a b) :
    ∃ i j, x = U.pair i j ∧ p i = a ∧ p j = b := by
  obtain ⟨_,_,t,ht,ht'⟩ := W.pairs a b
  obtain ⟨u,_,eu⟩ := (I.mem x t).mp (h.symm ▸ (ht' t).mpr (.inr rfl))
  subst t
  obtain ⟨i,_,rfl⟩ := (I.mem _ _).mp ((ht _).mpr (.inl rfl))
  obtain ⟨j,_,rfl⟩ := (I.mem _ _).mp ((ht _).mpr (.inr rfl))
  exact ⟨i,j,I.inj (h.trans (I.pair _ _).symm),rfl,rfl⟩

theorem pred {a x} (h : Internal.Succ W a (p x)) :
    ∃ i, Internal.Succ U i x ∧ p i = a := by
  obtain ⟨i,_,rfl⟩ := (I.mem _ _).mp ((h _).mpr (.inr rfl))
  exact ⟨i,(I.succ _ _).mpr h,rfl⟩

theorem vec (t n) : Internal.Vec U n t ↔ Internal.Vec W (p n) (p t) := by
  let R := fun a b (_ : N) => Internal.Vec U b a
  let S := fun a b (_ : M) => Internal.Vec W b a
  suffices ∀ a, Same p R S a from this t n n
  refine I.compare (fun a b _ => dVec I.small b a) (fun a b _ => dVec I.big b a) ?_
  intro a ih b z
  constructor
  · rintro ⟨g,hg,step⟩
    rcases step _ _ _ hg with ⟨rfl,rfl⟩|⟨j,x,y,h,rfl,hy⟩
    · simp only [S,I.num]
      exact deriveAtom fun _ => .inl ⟨rfl,rfl⟩
    · unfold S
      rw [I.pair]
      exact vecCons I.big ((I.succ _ _).mp h) _ (((ih _ _ rfl).1 j z).mp ⟨g,hy,step⟩)
  · rintro ⟨g,hg,step⟩
    rcases step _ _ _ hg with ⟨e,f⟩|⟨j,x,y,h,e,hy⟩
    · have eb := I.inj (e.trans (I.num 0).symm)
      have ea := I.inj (f.trans (I.num 0).symm)
      exact deriveAtom fun _ => .inl ⟨eb,ea⟩
    · obtain ⟨u,v,rfl,rfl,rfl⟩ := I.unpack e
      obtain ⟨k,hk,rfl⟩ := I.pred h
      exact vecCons I.small hk _ (((ih _ _ rfl).1 k z).mpr ⟨g,hy,step⟩)

theorem get (t i x) : Internal.Get U t i x ↔ Internal.Get W (p t) (p i) (p x) := by
  refine I.compare (R := Internal.Get U) (S := Internal.Get W)
    (dGet I.small) (dGet I.big) ?_ t i x
  intro a ih b z
  constructor
  · rintro ⟨g,hg,step⟩
    obtain ⟨u,v,rfl,h⟩ := step _ _ _ hg
    rw [I.pair]
    rcases h with ⟨rfl,rfl⟩|⟨j,h,hv⟩
    · exact deriveAtom fun _ => ⟨_,_,rfl,.inl ⟨I.num _,rfl⟩⟩
    · exact getCons I.big ((I.succ _ _).mp h) _ (((ih _ _ rfl).1 j z).mp ⟨g,hv,step⟩)
  · rintro ⟨g,hg,step⟩
    obtain ⟨u,v,e,h⟩ := step _ _ _ hg
    obtain ⟨l,r,rfl,rfl,rfl⟩ := I.unpack e
    rcases h with ⟨e,f⟩|⟨j,h,hv⟩
    · exact deriveAtom fun _ => ⟨_,_,rfl,.inl ⟨I.inj (e.trans (I.num _).symm),I.inj f⟩⟩
    · obtain ⟨k,hk,rfl⟩ := I.pred h
      exact getCons I.small hk _ (((ih _ _ rfl).1 k z).mpr ⟨g,hv,step⟩)


theorem output {t i y} (h : Internal.Get W (p t) i y) : ∃ x, p x = y := by
  suffices ∀ a, (∃ b, p b = a) → ∀ j z, Internal.Get W a j z → ∃ x, p x = z from
    this _ ⟨t,rfl⟩ _ _ h
  refine pairInduction I.big ?_ ?_
  · intro β j
    repeat' first | refine I.dDom _ | refine dGet I.big _ _ _ | apply D.all | apply D.imp
  rintro _ ih ⟨b,rfl⟩ j z ⟨g,hg,step⟩
  obtain ⟨l,r,e,h⟩ := step _ _ _ hg
  obtain ⟨c,d,_,rfl,rfl⟩ := I.unpack e
  rcases h with ⟨_,rfl⟩|⟨k,_,hk⟩
  · exact ⟨_,rfl⟩
  exact (ih _ _ e).1 ⟨d,rfl⟩ k z ⟨g,hk,step⟩

theorem injection (i j t) : Internal.Inj U i j t ↔ Internal.Inj W (p i) (p j) (p t) := by
  unfold Internal.Inj
  rw [← I.nat,← I.nat,← I.vec]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · refine fun h => ⟨?_,?_⟩
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := (I.mem _ _).mp hx
      obtain ⟨b,g,m⟩ := h.1 _ ha
      exact ⟨_,(I.get _ _ _).mp g,(I.rel _ _).mpr m⟩
    · intro x y z hx hy g l
      obtain ⟨a,ha,rfl⟩ := (I.mem _ _).mp hx
      obtain ⟨b,hb,rfl⟩ := (I.mem _ _).mp hy
      obtain ⟨c,rfl⟩ := I.output g
      exact congrArg p (h.2 _ _ _ ha hb ((I.get _ _ _).mpr g) ((I.get _ _ _).mpr l))
  · refine fun h => ⟨?_,?_⟩
    · intro x hx
      obtain ⟨b,g,m⟩ := h.1 _ ((I.rel _ _).mpr hx)
      obtain ⟨a,ha,rfl⟩ := (I.mem _ _).mp m
      exact ⟨_,(I.get _ _ _).mpr g,ha⟩
    · exact fun _ _ _ x y g l => I.inj (h.2 _ _ _ ((I.rel _ _).mpr x)
        ((I.rel _ _).mpr y) ((I.get _ _ _).mp g) ((I.get _ _ _).mp l))

theorem args {R : N → N → Prop} {S : M → M → Prop}
    (e : ∀ x y, R x y ↔ S (p x) (p y)) (i t u) :
    Internal.args U R i t u ↔ Internal.args W S (p i) (p t) (p u) := by
  unfold Internal.args
  rw [← I.vec,← I.vec]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h x hx
    obtain ⟨a,ha,rfl⟩ := (I.mem _ _).mp hx
    obtain ⟨b,c,g,l,r⟩ := h _ ha
    exact ⟨_,_,(I.get _ _ _).mp g,(I.get _ _ _).mp l,(e _ _).mp r⟩
  · intro h x hx
    obtain ⟨b,c,g,l,r⟩ := h _ ((I.rel _ _).mpr hx)
    obtain ⟨v,rfl⟩ := I.output g
    obtain ⟨w,rfl⟩ := I.output l
    exact ⟨_,_,(I.get _ _ _).mpr g,(I.get _ _ _).mpr l,(e _ _).mpr r⟩


theorem parts {x y} (h : ∃ a, p a = W.pair x y) : (∃ a, p a = x) ∧ ∃ b, p b = y := by
  obtain ⟨a,e⟩ := h
  obtain ⟨b,c,_,f,g⟩ := I.unpack e
  exact ⟨⟨_,f⟩,_,g⟩

theorem free (n κ x y) : Internal.free U n κ none none x y ↔
    Internal.free W (p n) (p κ) none none (p x) (p y) := by
  unfold Internal.free
  simp only [Option.elim,exists_eq_left]
  constructor
  · rintro (⟨i,hi,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨z,hz,rfl,rfl⟩) <;>
      simp only [I.pair,I.num]
    · exact .inl ⟨_,(I.rel _ _).mpr hi,rfl,rfl⟩
    · exact .inr (.inl ⟨True.intro,True.intro⟩)
    · exact .inr (.inr (.inl ⟨True.intro,True.intro⟩))
    · exact .inr (.inr (.inr ⟨_,(I.level _ _).mp hz,rfl,True.intro⟩))
  · rintro (⟨i,hi,e,f⟩|⟨e,f⟩|⟨e,f⟩|⟨z,hz,e,f⟩)
    · obtain ⟨a,ha,rfl⟩ := (I.mem _ _).mp hi
      simp only [← I.num,← I.pair,I.inj.eq_iff] at e f
      exact .inl ⟨_,ha,e,f⟩
    · simp only [← I.num,← I.pair,I.inj.eq_iff] at e f
      exact .inr (.inl ⟨e,f⟩)
    · simp only [← I.num,← I.pair,I.inj.eq_iff] at e f
      exact .inr (.inr (.inl ⟨e,f⟩))
    · obtain ⟨a,rfl⟩ := (I.parts ⟨_,e⟩).2
      simp only [← I.num,← I.pair,I.inj.eq_iff] at e f
      exact .inr (.inr (.inr ⟨_,(I.level _ _).mpr hz,e,f⟩))

theorem term {R : N → N → Prop} {S : M → M → Prop} (r : Def₂ U.r R) (s : Def₂ W.r S)
    (e : ∀ x y, R x y ↔ S (p x) (p y)) (a x y) :
    Internal.term U false R a x y ↔ Internal.term W false S (p a) (p x) (p y) := by
  refine I.compare (R := fun v t z => Internal.term U false R t v z)
    (S := fun v t z => Internal.term W false S t v z)
    (fun v t z => dTerm I.small false r t v z) (fun v t z => dTerm I.big false s t v z) ?_ x a y
  intro v ih t z
  constructor
  · intro h
    rcases termStep I.small h with ⟨rfl,hh⟩|⟨b,c,rfl,⟨rfl,rfl⟩|⟨i,j,rfl,g,rfl⟩⟩
    · rw [I.num]
      exact baseTerm ((e _ _).mp hh)
    · exact deriveAtom fun _ => .inr ⟨_,_,I.pair _ _,.inl ⟨I.num _,I.num _⟩⟩
    · simp only [Bool.false_eq_true,ite_false,I.pair,I.num]
      exact termPush I.big _ (((ih _ _ rfl).1 c j).mp g)
  · intro h
    rcases termStep I.big h with ⟨f,hh⟩|⟨b,c,f,g⟩
    · have et := I.inj (f.trans (I.num 0).symm)
      subst t
      exact baseTerm ((e _ _).mpr hh)
    obtain ⟨l,m,rfl,rfl,rfl⟩ := I.unpack f
    rcases g with ⟨u,w⟩|⟨i,j,u,g,w⟩
    · exact deriveAtom fun _ => .inr ⟨_,_,rfl,.inl
        ⟨I.inj (u.trans (I.num 0).symm),I.inj (w.trans (I.num 0).symm)⟩⟩
    · obtain ⟨i',rfl⟩ := (I.parts ⟨_,u⟩).2
      obtain ⟨j',rfl⟩ := (I.parts (x := W.num 1) (y := j) ⟨_,w⟩).2
      simp only [Bool.false_eq_true,ite_false,← I.num,← I.pair,I.inj.eq_iff] at u w
      subst v z
      exact termPush I.small _ (((ih _ _ rfl).1 m j').mpr g)


theorem atom {R : N → N → Prop} {S : M → M → Prop}
    (e : ∀ x y, R x y ↔ S (p x) (p y)) (a b) :
    Internal.atom U R a b ↔ Internal.atom W S (p a) (p b) := by
  constructor
  · rintro (⟨rfl,rfl⟩|⟨t,v,w,y,z,tag,rfl,hv,hw,rfl⟩|
      ⟨i,j,f,v,w,x,y,z,u,hf,rfl,hv,hw,hx,rfl⟩|⟨i,v,w,x,y,z,u,hi,rfl,hv,hw,hx,rfl⟩)
    · exact .inl ⟨I.num _,I.num _⟩
    · refine .inr (.inl ⟨p t,p v,p w,p y,p z,?_,?_,(e _ _).mp hv,(e _ _).mp hw,?_⟩)
      · rcases tag with rfl|rfl|rfl <;> simp [I.num]
      all_goals simp only [I.pair]
    · refine .inr (.inr (.inl ⟨_,_,_,_,_,_,_,_,_,(I.injection _ _ _).mp hf,?_,
        (e _ _).mp hv,(e _ _).mp hw,(I.args e _ _ _).mp hx,?_⟩)) <;> simp only [I.pair,I.num]
    · refine .inr (.inr (.inr ⟨_,_,_,_,_,_,_,(I.nat _).mp hi,?_,
        (e _ _).mp hv,(e _ _).mp hw,(I.args e _ _ _).mp hx,?_⟩)) <;> simp only [I.pair,I.num]
  · rintro (⟨h,g⟩|⟨t,v,w,y,z,tag,h,hv,hw,g⟩|
      ⟨i,j,f,v,w,x,y,z,u,hf,h,hv,hw,hx,g⟩|⟨i,v,w,x,y,z,u,hi,h,hv,hw,hx,g⟩)
    · exact .inl ⟨I.inj (h.trans (I.num _).symm),I.inj (g.trans (I.num _).symm)⟩
    · obtain ⟨t',rfl⟩ := (I.parts ⟨_,h⟩).1
      obtain ⟨⟨v',rfl⟩,w',rfl⟩ := I.parts (I.parts ⟨_,h⟩).2
      obtain ⟨⟨y',rfl⟩,z',rfl⟩ := I.parts (I.parts ⟨_,g⟩).2
      simp only [← I.num,← I.pair,I.inj.eq_iff] at tag h g
      exact .inr (.inl ⟨_,_,_,_,_,tag,h,(e _ _).mpr hv,(e _ _).mpr hw,g⟩)
    · obtain ⟨⟨i',rfl⟩,l⟩ := I.parts (I.parts ⟨_,h⟩).2
      obtain ⟨⟨j',rfl⟩,ll⟩ := I.parts l
      obtain ⟨⟨f',rfl⟩,lll⟩ := I.parts ll
      obtain ⟨⟨v',rfl⟩,llll⟩ := I.parts lll
      obtain ⟨⟨w',rfl⟩,x',rfl⟩ := I.parts llll
      obtain ⟨⟨y',rfl⟩,ly⟩ := I.parts (I.parts (I.parts (I.parts (I.parts ⟨_,g⟩).2).2).2).2
      obtain ⟨⟨z',rfl⟩,u',rfl⟩ := I.parts ly
      simp only [← I.num,← I.pair,I.inj.eq_iff] at h g
      exact .inr (.inr (.inl ⟨_,_,_,_,_,_,_,_,_,(I.injection _ _ _).mpr hf,h,
        (e _ _).mpr hv,(e _ _).mpr hw,(I.args e _ _ _).mpr hx,g⟩))
    · obtain ⟨⟨i',rfl⟩,l⟩ := I.parts (I.parts ⟨_,h⟩).2
      obtain ⟨⟨v',rfl⟩,ll⟩ := I.parts l
      obtain ⟨⟨w',rfl⟩,x',rfl⟩ := I.parts ll
      obtain ⟨⟨y',rfl⟩,ly⟩ := I.parts (I.parts (I.parts ⟨_,g⟩).2).2
      obtain ⟨⟨z',rfl⟩,u',rfl⟩ := I.parts ly
      simp only [← I.num,← I.pair,I.inj.eq_iff] at h g
      exact .inr (.inr (.inr ⟨_,_,_,_,_,_,_,(I.nat _).mpr hi,h,
        (e _ _).mpr hv,(e _ _).mpr hw,(I.args e _ _ _).mpr hx,g⟩))


theorem rename {R : N → N → Prop} {S : M → M → Prop} (r : Def₂ U.r R) (s : Def₂ W.r S)
    (e : ∀ x y, R x y ↔ S (p x) (p y)) (a x y) :
    Ren U R a x y ↔ Ren W S (p a) (p x) (p y) := by
  refine I.compare (R := fun v t z => Ren U R t v z) (S := fun v t z => Ren W S t v z)
    (fun v t z => dRen I.small r t v z) (fun v t z => dRen I.big s t v z) ?_ x a y
  intro v ih t z
  dsimp only
  rw [renEq I.small,renEq I.big]
  unfold RenStep
  refine or_congr (I.atom (I.term r s e t) _ _) ?_
  constructor
  · rintro (⟨i,j,k,l,rfl,rfl,h,g⟩|⟨i,j,rfl,rfl,h⟩)
    · obtain ⟨u,w⟩ := (ih _ _ rfl).2 _ _ rfl
      exact .inl ⟨_,_,_,_,by simp only [I.pair,I.num],by simp only [I.pair,I.num],
        (u _ _).mp h,(w _ _).mp g⟩
    · have f := ((ih _ _ rfl).1 _ _).mp h
      simp only [I.pair,I.num] at f ⊢
      exact .inr ⟨_,_,rfl,rfl,f⟩
  · rintro (⟨i,j,k,l,h,g,hi,hj⟩|⟨i,j,h,g,hi⟩)
    · obtain ⟨⟨i',rfl⟩,j',rfl⟩ := I.parts (I.parts ⟨_,h⟩).2
      obtain ⟨⟨k',rfl⟩,l',rfl⟩ := I.parts (I.parts ⟨_,g⟩).2
      simp only [← I.num,← I.pair,I.inj.eq_iff] at h g
      obtain ⟨u,w⟩ := (ih _ _ h).2 _ _ rfl
      exact .inl ⟨_,_,_,_,h,g,(u _ _).mpr hi,(w _ _).mpr hj⟩
    · obtain ⟨i',rfl⟩ := (I.parts ⟨_,h⟩).2
      obtain ⟨j',rfl⟩ := (I.parts ⟨_,g⟩).2
      simp only [← I.num,← I.pair,I.inj.eq_iff] at h g hi
      exact .inr ⟨_,_,h,g,((ih _ _ h).1 _ _).mpr hi⟩

theorem legal (n : ℕ) (κ x) :
    Internal.legal U (U.num n) κ x ↔ Internal.legal W (W.num n) (p κ) (p x) := by
  have h := I.rename (dFree I.small _ _ _ _) (dFree I.big _ _ _ _)
    (I.free (U.num n) κ) (U.num 0) x x
  rw [I.num,I.num] at h
  exact h

end Inclusion


section Restriction
variable (H : modelsZF W.r)
include H

theorem termFixed {R : M → M → Prop} (d : Def₂ W.r R) (e : ∀ x y, R x y → x = y) :
    ∀ v s z, Internal.term W false R s v z → v = z := by
  refine pairInduction H ?_ ?_
  · intro β i
    repeat' first | refine dTerm H false d _ _ _ | refine deq _ _ _ | apply D.all | apply D.imp
  intro v ih s z g
  rcases termStep H g with ⟨_,h⟩|⟨a,b,_,⟨rfl,rfl⟩|⟨i,j,rfl,h,rfl⟩⟩
  · exact e _ _ h
  · rfl
  · exact congrArg (W.pair (W.num 1)) ((ih _ _ rfl).1 _ _ h)

theorem atomFixed {R : M → M → Prop} (e : ∀ x y, R x y → x = y) :
    ∀ x y, Internal.atom W R x y → x = y := by
  have args {n t u} (hn : Internal.NatCode W n) (a : Internal.args W R n t u) : t = u := by
    refine vecExt H hn a.1 a.2.1 ?_
    intro i hi
    obtain ⟨v,y,g,h,r⟩ := a.2.2 i hi
    obtain rfl := e _ _ r
    exact ⟨_,g,h⟩
  rintro _ _ (⟨rfl,rfl⟩|⟨t,v,w,y,z,_,rfl,hv,hw,rfl⟩|
      ⟨i,j,f,v,w,x,y,z,u,hf,rfl,hv,hw,hx,rfl⟩|⟨i,v,w,x,y,z,u,hi,rfl,hv,hw,hx,rfl⟩)
  · rfl
  · rw [e _ _ hv,e _ _ hw]
  · rw [e _ _ hv,e _ _ hw,args hf.1 hx]
  · rw [e _ _ hv,e _ _ hw,args hi hx]

theorem renameFixed {R : M → M → Prop} (d : Def₂ W.r R) (e : ∀ x y, R x y → x = y) :
    ∀ v s z, Ren W R s v z → v = z := by
  refine pairInduction H ?_ ?_
  · intro β i
    repeat' first | refine dRen H d _ _ _ | refine deq _ _ _ | apply D.all | apply D.imp
  intro v ih s z g
  rcases (renEq H).mp g with h|⟨i,j,k,l,rfl,rfl,u,w⟩|⟨i,j,rfl,rfl,u⟩
  · exact atomFixed H (fun x y => termFixed H d e x s y) _ _ h
  · obtain ⟨a,b⟩ := (ih _ _ rfl).2 _ _ rfl
    rw [a _ _ u,b _ _ w]
  · rw [(ih _ _ rfl).1 _ _ u]

/-- An initial injection leaves every retained name unchanged. The slot
restriction therefore selects exactly the formulas legal at the shorter length. -/
theorem slots {l n f κ b} (hf : initialSlots W l n f) (x) :
    x ∈ Internal.slots W l n f κ b ↔ W.r x b ∧ Internal.legal W l κ x := by
  have eq : Internal.free W l κ (some f) none = Internal.free W l κ none none := by
    funext v w
    apply propext
    unfold Internal.free
    refine or_congr ?_ Iff.rfl
    apply exists_congr
    intro i
    refine and_congr_right fun h => and_congr_right fun _ => exists_congr fun j => ?_
    exact and_congr ⟨fun g => getUnique H g (hf.2 i h),fun e => e.symm ▸ hf.2 i h⟩ Iff.rfl
  change (Internal.Inj W l n f ∧ ∃ y, Ren W (Internal.free W l κ (some f) none)
    (W.num 0) x y ∧ W.r y b) ↔ _
  rw [eq]
  constructor
  · rintro ⟨_,y,g,h⟩
    have e : x = y := renameFixed H (dFree H l κ none none) (by
      rintro a b (⟨i,_,rfl,j,hj,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩)
      · change j = i at hj
        rw [hj]
      all_goals rfl) _ _ _ g
    subst y
    exact ⟨h,g⟩
  · exact fun h => ⟨hf.1,x,h.2,h.1⟩

end Restriction


theorem restrictExists (H : modelsZF W.r) (n : ℕ) (κ b : M) :
    ∃ r, flat W (W.num (n+1)) κ b (W.num n) r := by
  let f := D01_09c5.keep n
  have hf : initialSlots W (W.num n) (W.num (n+1)) (injectionCode W f) := by
    refine ⟨injectionValid H f,?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ := numIndex hi
    exact vectorGet H (fun m => W.num (f m).val) j
  have d : D W.r (fun s : Unit → M => Internal.legal W (W.num n) κ (s ())) :=
    (dLegal H (0 : Fin 3) 1 2).sub ![.inr (W.num n),.inr κ,.inl ()]
  obtain ⟨_,φ,v,h⟩ := one (P := Internal.legal W (W.num n) κ) d
  obtain ⟨r,g,_⟩ := exactSubset W.r H φ v b
  refine ⟨r,W.succ n,_,hf,Set.ext fun x => ?_⟩
  exact (g x).trans ((and_congr Iff.rfl (h x)).trans (slots H hf x).symm)

theorem ambient (I : Inclusion U W p) {n : ℕ} {m κ b r}
    (h : flat U m κ b (U.num n) r) (x : M) :
    W.r x (p r) ↔ W.r x (p b) ∧ Internal.legal W (W.num n) (p κ) x := by
  obtain ⟨_,f,hf,eq⟩ := h
  have test (a) : U.r a r ↔ U.r a b ∧ Internal.legal U (U.num n) κ a :=
    (Set.ext_iff.mp eq a).trans (slots I.small hf a)
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := (I.mem _ _).mp hx
    obtain ⟨hb,hl⟩ := (test a).mp ha
    exact ⟨(I.rel _ _).mpr hb,(I.legal _ _ _).mp hl⟩
  · rintro ⟨hx,hl⟩
    obtain ⟨a,ha,rfl⟩ := (I.mem _ _).mp hx
    exact (I.rel _ _).mpr ((test _).mpr ⟨ha,(I.legal _ _ _).mpr hl⟩)

theorem inclusion {P : Data M} {A n} (h : assumptions W P A) (D : ThroughOdd W P n)
    (i) (hi : i ≤ 2*n+1) (V : World (D.t.M i).X) (vr : V.r = (D.t.M i).r) :
    Inclusion V W (D.p i) := by
  have hist := D.history.1
  refine ⟨?_,zf h,(hist.view i hi).inj,?_,hist.domain i hi⟩
  · rw [vr]
    exact fun φ hφ => hist.zfc i hi φ (.inr hφ)
  · rw [vr]
    exact (hist.view i hi).members

/-- Compare the two restrictions by their ambient membership tests. Once the
body and domain have matching images, this argument works at any round. -/
theorem agreement : agreementExpected.{u} := by
  intro M _ W P A h n k D _ i a U V ur vr κ b K B r _ _ ek eb _ fl
  have left := inclusion h D i (Nat.le_succ _) U ur
  have right := inclusion h D a (Nat.le_refl _) V vr
  obtain ⟨s,hs⟩ := restrictExists right.small (k+1) K B
  refine ⟨s,setExt (zf h) fun x => ?_,hs⟩
  rw [ambient left fl,ambient right hs,ek,eb]

end PC2D1.FND06.EvenFlat

