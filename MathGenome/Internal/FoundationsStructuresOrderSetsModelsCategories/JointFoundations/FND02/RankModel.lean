import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.RankModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.ClassRec Core.OrdinalRec Core.Truth Codes Codes.Grid
open private extSet two unionSet power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval seqIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private HierarchyProof.closedApp HierarchyProof.closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private levelContains levelInduction byInj from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes

namespace Stage
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {K k a b f o : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "u4" x:max => some (some (some (some x)))

structure Closed (E : M → M → Prop) (K : M) : Prop where
  tr : Core.transSet E K
  omega : ∃ o, E o K ∧ Omega.leastInductive E o
  sub : ∀ {a b}, E a K → setIncl E b a → E b K
  pair : ∀ {a b p}, E a K → E b K → twoSet E a b p → E p K
  union : ∀ {a b}, E a K → (∀ x, E x b ↔ ∃ y, E y a ∧ E x y) → E b K
  pow : ∀ {a b}, E a K → (∀ x, E x b ↔ setIncl E x a) → E b K
  range : ∀ {a f b}, E a K → graphOn E f a → isRange E f b →
    (∀ x y, graphValue E f x y → E y K) → E b K

private theorem bound (H : modelsZF E) (ac : satisfies E choiceAx default)
    (hk : isInitial E k) (ho : Omega.leastInductive E o) (sub : setIncl E o k)
    (reg : isCofinality E k k) (small : ∃ l, isCardOf E a l ∧ E l k)
    (hf : graphOn E f a) (hb : isRange E f b) (r : Rel 0)
    (hr : Rank.ranks E (instanceRel E r Fin.elim0))
    (into : ∀ y z, E y b → instanceRel E r Fin.elim0 y z → E z k) :
    ∃ d, E d k ∧ ∀ y z, E y b → instanceRel E r Fin.elim0 y z → E z d := by
  obtain ⟨l,⟨_,⟨g,hg,onto,inj⟩,_⟩,hl⟩ := small
  let p : Rel 2 := exist (exist (Core.eval (u4 0) v1 v3 ⊓ Core.eval (u4 1) v1 v0 ⊓
    HierarchyProof.closedApp r v0 v2))
  have spec (i z : M) : instanceRel E p ![g,f] i z ↔
      ∃ x y, graphValue E g x i ∧ graphValue E f x y ∧ instanceRel E r Fin.elim0 y z := by
    let _ := interpret E
    unfold instanceRel Core.satisfies
    simp only [p,existClause,Formula.realize_inf,realEval,HierarchyProof.closedReal,Option.elim,and_assoc]
    rfl
  have total (i) (hi : E i l) : ∃! z, instanceRel E p ![g,f] i z := by
    obtain ⟨x,hx⟩ := (onto i).mp hi
    have xa := (hg.1.1 x).mpr ⟨_,hx⟩
    obtain ⟨y,hy,uy⟩ := hf.1.2 x xa
    obtain ⟨z,hz,uz⟩ := hr.1 y
    refine ⟨z,(spec i z).mpr ⟨x,y,hx,hy,hz⟩,?_⟩
    intro t ht
    obtain ⟨x',y',hx',hy',ht'⟩ := (spec i t).mp ht
    obtain rfl := inj _ _ _ hx' hx
    obtain rfl := uy _ hy'
    exact uz _ ht'
  obtain ⟨s,hs,vals⟩ := (exactGraph E H p ![g,f] l total).exists
  obtain ⟨d,hd,h⟩ := shortSequenceBound E H ac k o hk ho sub reg l s hl hs (by
    intro i z hz
    obtain ⟨x,y,_,hy,hr'⟩ := (spec i z).mp ((vals i z).mp hz).2
    exact into y z ((hb y).mpr ⟨x,hy⟩) hr')
  refine ⟨d,hd,?_⟩
  intro y z hy hz
  obtain ⟨x,hx⟩ := (hb y).mp hy
  obtain ⟨i,hi⟩ := (hg.1.1 x).mp ((hf.1.1 x).mpr ⟨_,hx⟩)
  exact h i z ((vals i z).mpr ⟨(onto i).mpr ⟨_,hi⟩,(spec i z).mpr ⟨x,y,hi,hx,hz⟩⟩)

private theorem closure (H : modelsZF E) (ac : satisfies E choiceAx default)
    {α : Type} (v : α → M) (i : α) (hi : satisfies E (stronglyInaccessible i) v)
    {n} (q : Rel n) (u : Fin n → M) (r : Rel 0)
    (hh : hierarchy E (instanceRel E r Fin.elim0) (instanceRel E q u)) :
    ∃ K, instanceRel E q u (v i) K ∧ Closed E K := by
  have sizes := rankSizes E H ac v i hi q u _ hh
  let _ := interpret E
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf] at hi
  obtain ⟨inf,reg⟩ := (cofinalRealize E v i i).2.2.mp hi.1.1
  obtain ⟨hk,o,ho,sub⟩ := (sizeRealize E v i i).2.2.2.mp inf
  have lim := infiniteInitialLimit E H (v i) o hk ho sub
  have ok : E o (v i) := by
    have h := hi.1.2
    simp only [Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,Core.successor,
      Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_not,
      Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,memReal,eqReal,Option.elim] at h
    obtain ⟨t,ht,lt⟩ := h
    change Omega.leastInductive E t at lt
    rwa [extSet H (a := o) (b := t) (fun x => ⟨ho.2 t lt.1 x,lt.2 o ho.1 x⟩)]
  obtain ⟨K,hK,_⟩ := hh.2.2.1 _ hk.1
  have tr := (hh.2.2.2.1 _ K hK).1
  have rk := (hh.2.2.2.1 _ K hK).2.2.2.2.2
  let R := instanceRel E r (Fin.elim0 : Fin 0 → M)
  have hrs : Rank.ranks E R := hh.1
  have down {t d : M} (hd : E d (v i)) (ht : isOrdSet E t) (incl : setIncl E t d) :
      E t (v i) := by
    rcases (ordinalComparison E H t d ht (ordMember hk.1 hd)).2.2.2.1.mp incl with h|h
    · exact hk.1.1 d hd t h
    · exact h.symm ▸ hd
  have pack {a d : M} (hd : E d (v i)) (h : ∀ x z, E x a → R x z → E z d) : E a K := by
    obtain ⟨t,ht,_⟩ := hrs.1 a
    have ht' := hrs.2 a t ht
    exact (rk a t ht).mpr (down hd ht'.1 ((ht'.2.2.2 d (ordMember hk.1 hd)).mpr
      fun x hx z hz => h x z hx hz))
  have lower {a d x z : M} (ha : R a d) (hx : E x a) (hz : R x z) : E z d :=
    ((hrs.2 a d ha).2.1 z).mpr ⟨x,hx,z,hz,.inr rfl⟩
  refine ⟨K,hK,tr,⟨o,?_,ho⟩,?_,?_,?_,?_,?_⟩
  · apply levelContains H hh hK _ o ok
    intro b B hb hB
    exact (levelInduction H hk.1 hh (fun a A ha hA ih =>
      ⟨sizes.1 a A ha hA,levelContains H hh hA fun c C hc hC => (ih c C hc hC).2⟩)
      b B hb hB).2
  · intro a b ha s
    obtain ⟨d,hd,_⟩ := hrs.1 a
    exact pack ((rk a d hd).mp ha) fun x _ hx hz => lower hd (s x hx) hz
  · intro a b p ha hb hp
    obtain ⟨d,hd,_⟩ := hrs.1 a
    obtain ⟨e,he,_⟩ := hrs.1 b
    have dk := (rk a d hd).mp ha
    have ek := (rk b e he).mp hb
    have both : ∃ t, E t (v i) ∧ E d t ∧ E e t := by
      rcases (ordinalComparison E H d e (hrs.2 _ _ hd).1 (hrs.2 _ _ he).1).1 with h|h|h
      · obtain ⟨t,ht,et⟩ := higher hk.1 lim ek
        exact ⟨t,ht,(ordMember hk.1 ht).1 _ et _ h,et⟩
      · obtain ⟨t,ht,et⟩ := higher hk.1 lim ek
        exact ⟨t,ht,h.symm ▸ et,et⟩
      · obtain ⟨t,ht,dt⟩ := higher hk.1 lim dk
        exact ⟨t,ht,dt,(ordMember hk.1 ht).1 _ dt _ h⟩
    obtain ⟨t,ht,dt,et⟩ := both
    apply pack ht
    intro x z hx hz
    rcases (hp x).mp hx with rfl|rfl
    · exact ((hrs.1 _).unique hd hz) ▸ dt
    · exact ((hrs.1 _).unique he hz) ▸ et
  · intro a b ha hb
    obtain ⟨d,hd,_⟩ := hrs.1 a
    apply pack ((rk a d hd).mp ha)
    intro x z hx hz
    obtain ⟨y,hy,hxy⟩ := (hb x).mp hx
    obtain ⟨t,ht,_⟩ := hrs.1 y
    exact (hrs.2 _ _ hd).1.1 t (lower hd hy ht) z (lower ht hxy hz)
  · intro a b ha hb
    obtain ⟨d,hd,_⟩ := hrs.1 a
    obtain ⟨t,ht,dt⟩ := higher hk.1 lim ((rk a d hd).mp ha)
    apply pack ht
    intro x z hx hz
    have sz := ((hrs.2 x z hz).2.2.2 d (hrs.2 _ _ hd).1).mpr
      fun y hy _ hw => lower hd ((hb x).mp hx y hy) hw
    rcases (ordinalComparison E H z d (hrs.2 _ _ hz).1 (hrs.2 _ _ hd).1).2.2.2.1.mp sz with h|h
    · exact (ordMember hk.1 ht).1 _ dt _ h
    · exact h.symm ▸ dt
  · intro a f b ha hf hb into
    obtain ⟨d,hd,h⟩ := bound H ac hk ho sub reg ((sizes.2 K hK).1 a ha) hf hb r hrs (by
      intro y z hy hz
      obtain ⟨x,hx⟩ := (hb y).mp hy
      exact (rk y z hz).mp (into x y hx))
    exact pack hd h

local notation "U" => {x : M // E x K}
local notation "D" => (fun x y : U => E (Subtype.val x) (Subtype.val y))
variable (C : Closed E K)
include C

section
omit [Nonempty M]
private theorem twoAbs (x y z : U) :
    twoSet D x y z ↔ twoSet E x.val y.val z.val := by
  constructor
  · intro h t
    constructor
    · intro ht
      exact ((h ⟨t,C.tr _ z.property _ ht⟩).mp ht).imp
        (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (h x).mpr (.inl rfl)
      · exact (h y).mpr (.inr rfl)
  · intro h t
    exact (h t.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

private theorem pairAbs (x y z : U) :
    kuratowski D x y z ↔ kuratowski E x.val y.val z.val := by
  constructor
  · rintro ⟨s,hs,p,hp,hz⟩
    exact ⟨_,(twoAbs C _ _ _).mp hs,_,(twoAbs C _ _ _).mp hp,(twoAbs C _ _ _).mp hz⟩
  · rintro ⟨s,hs,p,hp,hz⟩
    let a : U := ⟨s,C.pair x.property x.property hs⟩
    let b : U := ⟨p,C.pair x.property y.property hp⟩
    exact ⟨a,(twoAbs C x x a).mpr hs,b,(twoAbs C x y b).mpr hp,(twoAbs C a b z).mpr hz⟩

private theorem coords {x y z : M} (hz : E z K) (h : kuratowski E x y z) :
    E x K ∧ E y K := by
  obtain ⟨_,_,p,hp,hz'⟩ := h
  have pk := C.tr _ hz p ((hz' p).mpr (.inr rfl))
  exact ⟨C.tr _ pk x ((hp x).mpr (.inl rfl)),C.tr _ pk y ((hp y).mpr (.inr rfl))⟩

private theorem valAbs (f x y : U) :
    graphValue D f x y ↔ graphValue E f.val x.val y.val := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨_,hp,(pairAbs C x y p).mp h⟩
  · rintro ⟨p,hp,h⟩
    let z : U := ⟨p,C.tr _ f.property _ hp⟩
    exact ⟨z,hp,(pairAbs C x y z).mpr h⟩

private theorem valIn (f : U) {x y : M} (h : graphValue E f.val x y) : E x K ∧ E y K := by
  obtain ⟨p,hp,t⟩ := h
  exact coords C (C.tr _ f.property _ hp) t

private theorem graphAbs (f a : U) : graphOn D f a ↔ graphOn E f.val a.val := by
  constructor
  · intro h
    have tot (x) (hx : E x a.val) : ∃! y, graphValue E f.val x y := by
      let i : U := ⟨x,C.tr _ a.property _ hx⟩
      obtain ⟨y,hy,uy⟩ := h.1.2 i hx
      exact ⟨_,(valAbs C f i y).mp hy,fun z hz => congrArg Subtype.val
        (uy ⟨z,(valIn C f hz).2⟩ ((valAbs C f i _).mpr hz))⟩
    refine ⟨⟨fun x => ⟨fun hx => (tot x hx).exists,?_⟩,tot⟩,?_⟩
    · rintro ⟨y,hy⟩
      obtain ⟨xi,yi⟩ := valIn C f hy
      exact (h.1.1 ⟨x,xi⟩).mpr ⟨⟨y,yi⟩,(valAbs C f _ _).mpr hy⟩
    · intro p hp
      let z : U := ⟨p,C.tr _ f.property _ hp⟩
      obtain ⟨x,hx,y,t⟩ := h.2 z hp
      exact ⟨x.val,hx,y.val,(pairAbs C x y z).mp t⟩
  · intro h
    have tot (x : U) (hx : E x.val a.val) : ∃! y, graphValue D f x y := by
      obtain ⟨y,hy,uy⟩ := h.1.2 _ hx
      exact ⟨⟨y,(valIn C f hy).2⟩,(valAbs C f x _).mpr hy,
        fun z hz => Subtype.ext (uy _ ((valAbs C f x z).mp hz))⟩
    refine ⟨⟨fun x => ⟨fun hx => (tot x hx).exists,?_⟩,tot⟩,?_⟩
    · rintro ⟨y,hy⟩
      exact (h.1.1 _).mpr ⟨_,(valAbs C f x y).mp hy⟩
    · intro p hp
      obtain ⟨x,hx,y,t⟩ := h.2 _ hp
      obtain ⟨xi,yi⟩ := coords C p.property t
      exact ⟨⟨x,xi⟩,hx,⟨y,yi⟩,(pairAbs C _ _ p).mpr t⟩

end

private theorem image (H : modelsZF E) (ha : E a K) (R : M → M → Prop)
    {n} (p : Rel n) (v : Fin n → M)
    (spec : ∀ x y, instanceRel E p v x y ↔ R x y)
    (tot : ∀ x, E x a → ∃! y, R x y)
    (into : ∀ x y, E x a → R x y → E y K) :
    ∃ b, E b K ∧ ∀ y, E y b ↔ ∃ x, E x a ∧ R x y := by
  obtain ⟨g,hg,vals⟩ := (exactGraph E H p v a (by
    intro x hx
    simp only [spec]
    exact tot x hx)).exists
  simp only [spec] at vals
  obtain ⟨b,hb,_⟩ := existsRange E H g
  exact ⟨b,C.range ha hg hb (fun x y h => (vals x y).mp h |>.elim (into x y)),
    fun y => (hb y).trans (exists_congr fun x => vals x y)⟩

private theorem graphIn (H : modelsZF E) (ha : E a K) (hf : graphOn E f a)
    (into : ∀ x y, graphValue E f x y → E y K) : E f K := by
  let p : Rel 1 := exist (Core.eval (some (some (some 0))) v2 v0 ⊓ Core.pair v2 v0 v1)
  let R (x z : M) := ∃ y, graphValue E f x y ∧ kuratowski E x y z
  obtain ⟨b,bk,hb⟩ := image C H ha R p ![f] (by
    intro x y
    simp only [instanceRel,p,sat_ex,sat_inf,sat_eval,sat_pair,Option.elim]
    rfl) (by
    intro x hx
    obtain ⟨y,hy,uy⟩ := hf.1.2 x hx
    obtain ⟨z,hz,uz⟩ := pairExists E H x y
    refine ⟨z,⟨y,hy,hz⟩,?_⟩
    rintro t ⟨w,hw,ht⟩
    obtain rfl := uy _ hw
    exact uz _ ht) (by
    rintro x z hx ⟨y,hy,s,hs,t,ht,hz⟩
    have xk := C.tr _ ha x hx
    exact C.pair (C.pair xk xk hs) (C.pair xk (into _ _ hy) ht) hz)
  have eq : b = f := by
    apply extSet H
    intro z
    rw [hb]
    constructor
    · rintro ⟨x,_,y,⟨t,ht,hp⟩,hz⟩
      exact (pairExists E H x y).unique hp hz ▸ ht
    · intro hz
      obtain ⟨x,hx,y,h⟩ := hf.2 z hz
      exact ⟨x,hx,y,⟨z,hz,h⟩,h⟩
  exact eq ▸ bk

variable [ne : Nonempty {x : M // E x K}]
include ne

private theorem choice (H : modelsZF E) (ac : satisfies E choiceAx default) :
    satisfies D choiceAx default := by
  apply (choiceSemantics D).mpr
  rintro I A ⟨g,h⟩
  obtain ⟨f,hf,s⟩ := (choiceSemantics E).mp ac I.val A.val ⟨(graphAbs C A I).mp g,by
    intro i hi y hy
    obtain ⟨ik,yk⟩ := valIn C A hy
    obtain ⟨x,hx⟩ := h ⟨i,ik⟩ hi ⟨y,yk⟩ ((valAbs C A _ _).mpr hy)
    exact ⟨x.val,hx⟩⟩
  have fk := graphIn C H I.property hf (by
    intro i x hx
    have hi := (hf.1.1 i).mpr ⟨_,hx⟩
    obtain ⟨y,hy⟩ := (((graphAbs C A I).mp g).1.1 i).mp hi
    obtain ⟨t,ht,vt⟩ := s i hi y hy
    obtain rfl := (hf.1.2 i hi).unique hx vt
    exact C.tr _ (valIn C A hy).2 _ ht)
  let F : U := ⟨f,fk⟩
  refine ⟨F,(graphAbs C F I).mpr hf,?_⟩
  intro i hi y hy
  obtain ⟨x,hx,vx⟩ := s _ hi _ ((valAbs C A i y).mp hy)
  exact ⟨⟨x,C.tr _ y.property _ hx⟩,hx,(valAbs C F i _).mpr vx⟩

private theorem sep (H : modelsZF E) {n} (p : Form (Option (Fin n))) :
    satisfies D (separation p) default := by
  apply (separationSemantics D p).mpr
  intro a v
  let j : Option (Fin (n+1)) := some 0
  let t := translate (Core.mem none (some j)) (Option.map Fin.succ) p
  let w : Fin (n+1) → M := Fin.cons K (Subtype.val ∘ v)
  obtain ⟨b,hb,_⟩ := exactSubset E H t w a.val
  refine ⟨⟨b,C.sub a.property (fun x hx => ((hb x).mp hx).1)⟩,?_⟩
  intro x
  apply (hb x.val).trans
  apply and_congr_right'
  symm
  apply interpretation E {x | E x K} (Core.mem none (some j)) (Option.map Fin.succ)
    p (fun i => i.elim x v) (fun i => i.elim x.val w)
  · rintro (_|i)
    · rfl
    · simp [w]
  · intro z
    rfl

private theorem rep (H : modelsZF E) {n} (p : Rel n) :
    satisfies D (replacement p) default := by
  apply (replacementSemantics D p).mpr
  intro a v ht
  let j : Option (Option (Fin (n+1))) := some (some 0)
  let m := Option.map (Option.map (@Fin.succ n))
  let t := translate (Core.mem none (some j)) m p
  let w : Fin (n+1) → M := Fin.cons K (Subtype.val ∘ v)
  let R (x y : M) := E y K ∧ instanceRel E t w x y
  have spec (x y : U) : instanceRel D p v x y ↔ instanceRel E t w x.val y.val := by
    apply interpretation E {x | E x K} (Core.mem none (some j)) m p
      (fun i => i.elim y (fun l => l.elim x v))
      (fun i => i.elim y.val (fun l => l.elim x.val w))
    · rintro (_|_|i)
      · rfl
      · rfl
      · simp [m,w]
    · intro z
      rfl
  obtain ⟨b,bk,hb⟩ := image C H a.property R (Core.mem v0 j ⊓ t) w (by
    intro x y
    exact sat_inf _ _ _) (by
    intro x hx
    let i : U := ⟨x,C.tr _ a.property x hx⟩
    obtain ⟨y,hy,uy⟩ := ht i hx
    exact ⟨y.val,⟨y.property,(spec i y).mp hy⟩,fun z hz =>
      congrArg Subtype.val (uy ⟨z,hz.1⟩ ((spec i _).mpr hz.2))⟩) (fun _ _ _ h => h.1)
  refine ⟨⟨b,bk⟩,?_⟩
  intro y
  apply (hb y.val).trans
  constructor
  · rintro ⟨x,hx,_,h⟩
    exact ⟨⟨x,C.tr _ a.property _ hx⟩,hx,(spec _ y).mpr h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x.val,hx,y.property,(spec x y).mp h⟩

private theorem model (H : modelsZF E) (ac : satisfies E choiceAx default) :
    ∀ σ ∈ ZFC, satisfies D σ default := by
  intro σ h
  rcases (memZFC σ).mp h with rfl|h
  · exact choice C H ac
  rcases (memZF σ).mp h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨_,p,rfl⟩|⟨_,p,rfl⟩
  · apply (extensionalitySemantics D).mpr
    intro a b hab
    apply Subtype.ext
    apply extSet H
    intro x
    exact ⟨fun hx => (hab ⟨x,C.tr _ a.property _ hx⟩).mp hx,
      fun hx => (hab ⟨x,C.tr _ b.property _ hx⟩).mpr hx⟩
  · apply (emptySetSemantics D).mpr
    obtain ⟨o,ok,ho⟩ := C.omega
    obtain ⟨z,hz,t⟩ := ho.1.1
    exact ⟨⟨z,C.tr _ ok _ hz⟩,fun x => t x.val⟩
  · apply (pairingSemantics D).mpr
    intro x y
    obtain ⟨p,hp⟩ := two H x.val y.val
    exact ⟨⟨p,C.pair x.property y.property hp⟩,(twoAbs C x y _).mpr hp⟩
  · apply (unionSemantics D).mpr
    intro a
    obtain ⟨b,hb⟩ := unionSet H a.val
    refine ⟨⟨b,C.union a.property hb⟩,fun x => (hb x.val).trans ?_⟩
    constructor
    · rintro ⟨y,hy,hx⟩
      exact ⟨⟨y,C.tr _ a.property _ hy⟩,hy,hx⟩
    · rintro ⟨y,hy,hx⟩
      exact ⟨y.val,hy,hx⟩
  · apply (powerSetSemantics D).mpr
    intro a
    obtain ⟨b,hb⟩ := power H a.val
    refine ⟨⟨b,C.pow a.property hb⟩,fun x => (hb x.val).trans ?_⟩
    exact ⟨fun h y => h y.val,fun h y hy => h ⟨y,C.tr _ x.property _ hy⟩ hy⟩
  · apply (infinitySemantics D).mpr
    obtain ⟨o,ok,ho⟩ := C.omega
    obtain ⟨z,hz,t⟩ := ho.1.1
    refine ⟨⟨o,ok⟩,⟨⟨z,C.tr _ ok _ hz⟩,hz,fun x => t x.val⟩,?_⟩
    intro x hx
    obtain ⟨y,hy,s⟩ := ho.1.2 _ hx
    exact ⟨⟨y,C.tr _ ok _ hy⟩,hy,fun i =>
      (s i.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩
  · apply (foundationSemantics D).mpr
    rintro a ⟨x,hx⟩
    obtain ⟨y,hy,t⟩ := (foundationSemantics E).mp
      (H _ ((memZF _).mpr (by simp))) a.val ⟨x.val,hx⟩
    exact ⟨⟨y,C.tr _ a.property _ hy⟩,hy,fun i => t i.val⟩
  · exact sep C H p
  · exact rep C H p

omit C ne in
private theorem satCode {α : Type} (P : Programs) (v : α → M) (m e c s : α) :
    satisfies E (Formula.relabel ![m,e,m,c,s] (satisfaction P false 0 1 2 3 4)) v ↔
    TrueAt E P false (v m) (v e) (v m) (v c) (v s) := by
  let _ := interpret E
  unfold TrueAt JointFoundations.FND02.satisfies Core.satisfies
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

private def coded {α : Type} (P : Programs) (m e o c a i j x y : α) : Form α :=
  exist (mapEntry (some o) (some m) v0 ⊓ Core.subset (some a) v0 ⊓
    Core.eval v0 (some i) (some x) ⊓ Core.eval v0 (some j) (some y) ⊓
    Formula.relabel ![some m,some e,some m,some c,v0] (satisfaction P false 0 1 2 3 4))

omit C ne in
private theorem codedReal (H : modelsZF E) {α : Type} (P : Programs) (v : α → M)
    (m e o c a i j x y : α) :
    satisfies E (coded P m e o c a i j x y) v ↔
    Specs.JointFoundations.FND02.codedInstance E P (v m) (v e) (v o) (v c) (v a)
      (v i) (v j) (v x) (v y) := by
  have map (w : Option α → M) (n t s : Option α) :
      satisfies E (mapEntry n t s) w ↔ Omega.finiteSeq E (w t) (w n) (w s) :=
    (graphFormulas E w n t s).2.2.2.2.2.2.2.2.trans (seqIff H _ _ _).symm
  have sub (w : Option α → M) (t s : Option α) :
      satisfies E (Core.subset t s) w ↔ setIncl E (w t) (w s) := by
    let _ := interpret E
    simp only [Core.satisfies,Core.subset,Core.ball,univClause,Formula.realize_imp,
      memReal,Option.elim,setIncl]
  simp only [coded,sat_ex,sat_inf,map,sub,sat_eval,satCode,Option.elim,and_assoc,
    Specs.JointFoundations.FND02.codedInstance]

end Stage
open Stage

theorem rankModel : Specs.JointFoundations.FND02.rankModel_type.{w} := by
  intro M _ E H ac α v k hk n q u r w₀ hh
  rw [show w₀ = Fin.elim0 from Subsingleton.elim _ _] at hh
  obtain ⟨K,hK,C⟩ := closure H ac v k hk q u r hh
  obtain ⟨o,ok,ho⟩ := C.omega
  let : Nonempty {x // E x K} := ⟨⟨o,ok⟩⟩
  refine ⟨K,hK,C.tr,⟨inferInstance,model C H ac⟩,?_⟩
  obtain ⟨P,hP⟩ := internalCodes.{w}
  obtain ⟨machine,laws,reps,_⟩ := hP E H o ho
  obtain ⟨e,he,vals,_⟩ := setSatGuard E H o ho machine P laws reps K (fun h => h _ ok)
  refine ⟨e,he,vals,?_⟩
  intro T d c params i j a ha
  let s : Fin 7 → M := ![K,e,d,c,params,i,j]
  constructor
  · let p : Form (Option (Fin 7)) := coded T (some 0) (some 1) (some 2) (some 3)
      (some 4) (some 5) (some 5) none none
    obtain ⟨b,hb,_⟩ := exactSubset E H p s a
    refine ⟨b,C.sub ha (fun x hx => ((hb x).mp hx).1),?_⟩
    intro x
    exact (hb x).trans (and_congr_right' (codedReal H T (fun l => l.elim x s)
      (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 5) none none))
  · intro tot
    let z := fun i : Fin 7 => some (some i)
    let p : Rel 7 := Core.mem none (z 0) ⊓ coded T (z 0) (z 1) (z 2) (z 3)
      (z 4) (z 5) (z 6) (some none) none
    apply Stage.image C H ha (fun x y => E y K ∧
      Specs.JointFoundations.FND02.codedInstance E T K e d c params i j x y)
      p s _ tot (fun _ _ _ h => h.1)
    intro x y
    simp only [instanceRel,p,sat_inf,memClause,codedReal H]
    rfl

end JointFoundations.FND02
