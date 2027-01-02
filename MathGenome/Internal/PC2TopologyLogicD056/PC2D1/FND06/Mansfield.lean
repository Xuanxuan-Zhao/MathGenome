import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OracleRuns
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Mansfield
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankSearch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Constructible
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C02_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.Mansfield
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Recursion Core.Absolute
open Codes Codes.Grid RankSearch.Internal
open private power extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut indBy valSub restrOfSub restrOn nextEq voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private graphOf relationOf selectNext predEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {α : Type}
variable {A R h f T o r a x y l i j n p q : M}
local notation "b0" => none
local notation "b1" => some none
local notation "b2" => some (some none)
local notation "b3" => some (some (some none))
private abbrev u2 (x : α) := some (some x)
private abbrev u3 (x : α) := some (u2 x)
private abbrev u4 (x : α) := some (u3 x)

private def Digit (E : M → M → Prop) (p i d : M) :=
  ∃ x t, kuratowski E x t p ∧ graphValue E x i d

private def Apart (E : M → M → Prop) (p q : M) :=
  ∃ i d e, Digit E p i d ∧ Digit E q i e ∧ d ≠ e

private def Split (E : M → M → Prop) (R T p : M) :=
  ∃ q, E q T ∧ graphValue E R q p ∧ ∃ s, E s T ∧ graphValue E R s p ∧ Apart E q s

private def digitF (p i d : α) : Form α :=
  Core.exist (Core.exist (Core.pair b1 b0 (u2 p) ⊓ Core.eval b1 (u2 i) (u2 d)))

private theorem digitReal (v : α → M) (p i d : α) :
    Core.satisfies E (digitF p i d) v ↔ Digit E (v p) (v i) (v d) := by
  simp only [digitF,sat_ex,sat_inf,sat_pair,sat_eval,Option.elim,u2,Digit]

private def apartF (p q : α) : Form α :=
  Core.exist (Core.exist (Core.exist (digitF (u3 p) b2 b1 ⊓ digitF (u3 q) b2 b0 ⊓
    (Core.eq b1 b0).not)))

private theorem apartReal (v : α → M) (p q : α) :
    Core.satisfies E (apartF p q) v ↔ Apart E (v p) (v q) := by
  simp only [apartF,sat_ex,sat_inf,digitReal,sat_not,sat_eq,Option.elim,u3,u2,Apart,ne_eq,and_assoc]

private def splitF (R T p : α) : Form α :=
  Core.bex T (Core.eval (some R) b0 (some p) ⊓
    Core.bex (some T) (Core.eval (u2 R) b0 (u2 p) ⊓ apartF b1 b0))

private theorem splitReal (v : α → M) (R T p : α) :
    Core.satisfies E (splitF R T p) v ↔ Split E (v R) (v T) (v p) := by
  simp only [splitF,sat_bex,sat_inf,apartReal,sat_eval,Option.elim,u2,Split]

-- Intersect the derivatives of all earlier stages. This includes the empty
-- intersection at zero, where the ambient node set is the only constraint.
private def Survives (E : M → M → Prop) (R g p : M) :=
  ∀ i T, graphValue E g i T → E p T ∧ Split E R T p

private def survF (R g p : α) : Form α :=
  Core.univ (Core.univ ((Core.eval (u2 g) b1 b0).imp
    (Core.mem (u2 p) b0 ⊓ splitF (u2 R) b0 (u2 p))))

private theorem survReal (v : α → M) (R g p : α) :
    Core.satisfies E (survF R g p) v ↔ Survives E (v R) (v g) (v p) := by
  simp only [survF,sat_all,sat_imp,sat_eval,sat_inf,memClause,splitReal,u2,Option.elim,Survives]

private def prune : Rule 2 :=
  Core.univ ((Core.mem b0 b1).iff (Core.mem b0 (u4 0) ⊓ survF (u4 1) b2 b0))

private theorem pruneReal (A R t g Y : M) :
    ruleValue E prune ![A,R] t g Y ↔ ∀ p, E p Y ↔ E p A ∧ Survives E R g p := by
  simp only [ruleValue,prune,sat_all,Core.Truth.sat_iff,memClause,sat_inf,survReal,Option.elim]
  rfl

private def History (E : M → M → Prop) (A R h f : M) :=
  isOrdSet E h ∧ graphOn E f h ∧ ∀ j Y, graphValue E f j Y → ∀ p,
    E p Y ↔ E p A ∧ ∀ i, E i j → ∀ T, graphValue E f i T → E p T ∧ Split E R T p

-- Hartogs applied to the power set forces two stages to agree. Every
-- member of the later stage must split in the earlier one.
private theorem deletion (Z : modelsZF E) (A R : M) :
    ∃ h f j T, History E A R h f ∧ graphValue E f j T ∧ ∀ p, E p T → Split E R T p := by
  obtain ⟨P,hP⟩ := power Z A
  obtain ⟨h,oh,small,_⟩ := hartogs E Z P
  obtain ⟨_,recursion⟩ := transfiniteRecursion.{u} prune
  have total : OrdinalRec.total E prune ![A,R] := by
    intro t _ g _
    obtain ⟨Y,e⟩ := cut Z A (Survives E R g) (survF (some 0) (some 1) b0)
      ![R,g] (fun _ => survReal _ _ _ _)
    simp only [pruneReal]
    exact ⟨Y,e,fun B b => extSet Z fun p => (b p).trans (e p).symm⟩
  obtain ⟨f,⟨hf,step⟩,_⟩ := (recursion E Z _ total).2.1 h oh
  have hist : History E A R h f := by
    refine ⟨oh,hf,?_⟩
    intro j Y v p
    have hj := (hf.1.1 j).mpr ⟨Y,v⟩
    obtain ⟨g,hg,B,w,b⟩ := step j hj
    obtain rfl := (hf.1.2 j hj).unique w v
    rw [(pruneReal _ _ _ _ _).mp b]
    apply and_congr_right
    intro _
    constructor
    · rintro a i hi T ⟨z,hz,e⟩
      exact a i T ⟨z,(hg z).mpr ⟨hz,i,hi,T,e⟩,e⟩
    · rintro a i T ⟨z,hz,e⟩
      obtain ⟨u,k,hk,w,d⟩ := (hg z).mp hz
      obtain ⟨rfl,rfl⟩ := (pairEquality E Z i T k w z z e d).mp rfl
      exact a i hk T ⟨z,u,e⟩
  by_contra fail
  refine small ⟨f,hf,fun j Y v => (hP Y).mpr fun p hp =>
    ((hist.2.2 j Y v p).mp hp).1,?_⟩
  intro i j T u v
  have same (i j) (u : graphValue E f i T) (v : graphValue E f j T) (e : E i j) : False :=
    fail ⟨h,f,i,T,hist,u,fun p hp => (((hist.2.2 j T v p).mp hp).2 i e T u).2⟩
  rcases oh.2.2.2.1 i ((hf.1.1 i).mpr ⟨_,u⟩) j ((hf.1.1 j).mpr ⟨_,v⟩) with eq|a|a
  · exact eq
  · exact (same i j u v a).elim
  · exact (same j i v u a).elim

section Transfer
variable {S : Set M} [Nonempty S] (d : Down E S)
include d

omit [Nonempty M] [Nonempty S] in
private theorem digitUp {p i t : S} (h : Digit (sub E S) p i t) :
    Digit E p.val i.val t.val := by
  obtain ⟨x,y,e,v⟩ := h
  exact ⟨_,_,pairUp d e,(valueIff d _ _ _).mp v⟩

omit [Nonempty M] [Nonempty S] in
private theorem digitDown {p : S} {i t : M} (h : Digit E p.val i t) :
    ∃ hi ht, Digit (sub E S) p ⟨i,hi⟩ ⟨t,ht⟩ := by
  obtain ⟨x,y,e,v⟩ := h
  obtain ⟨hx,hy⟩ := components d p.property e
  obtain ⟨hi,ht⟩ := valueMem d (f := ⟨x,hx⟩) v
  exact ⟨hi,ht,⟨x,hx⟩,⟨y,hy⟩,pairDown d e,(valueIff d _ _ _).mpr v⟩

omit [Nonempty M] [Nonempty S] in
private theorem splitAbs (R T p : S) :
    Split (sub E S) R T p ↔ Split E R.val T.val p.val := by
  constructor
  · rintro ⟨q,hq,v,s,hs,w,i,x,y,a,b,e⟩
    exact ⟨q.val,hq,(valueIff d _ _ _).mp v,s.val,hs,(valueIff d _ _ _).mp w,
      i.val,x.val,y.val,digitUp d a,digitUp d b,fun h => e (Subtype.ext h)⟩
  · rintro ⟨q,hq,v,s,hs,w,i,x,y,a,b,e⟩
    let Q : S := ⟨q,d _ _ hq T.property⟩
    let U : S := ⟨s,d _ _ hs T.property⟩
    obtain ⟨hi,hx,k⟩ := digitDown d (p := Q) a
    obtain ⟨_,hy,m⟩ := digitDown d (p := U) b
    exact ⟨Q,hq,(valueIff d _ _ _).mpr v,U,hs,(valueIff d _ _ _).mpr w,
      ⟨i,hi⟩,⟨x,hx⟩,⟨y,hy⟩,k,m,fun h => e (congrArg Subtype.val h)⟩

private theorem historyUp (Z : modelsZF E) {A R h f : S}
    (H : History (sub E S) A R h f) : History E A.val R.val h.val f.val := by
  refine ⟨(ordIff Z d _).mp H.1,(graphIff d _ _).mp H.2.1,?_⟩
  intro j Y v p
  obtain ⟨hj,hY⟩ := valueMem d (f := f) v
  let J : S := ⟨j,hj⟩
  have e := H.2.2 J ⟨Y,hY⟩ ((valueIff d _ _ _).mpr v)
  constructor
  · intro hp
    let P : S := ⟨p,d _ _ hp hY⟩
    obtain ⟨a,b⟩ := (e P).mp hp
    refine ⟨a,?_⟩
    intro i hi T w
    obtain ⟨u,t⟩ := valueMem d (f := f) w
    obtain ⟨k,l⟩ := b ⟨i,u⟩ hi ⟨T,t⟩ ((valueIff d _ _ _).mpr w)
    exact ⟨k,(splitAbs d _ _ _).mp l⟩
  · rintro ⟨a,b⟩
    let P : S := ⟨p,d _ _ a A.property⟩
    apply (e P).mpr
    refine ⟨a,?_⟩
    intro i hi T w
    obtain ⟨k,l⟩ := b i.val hi T.val ((valueIff d _ _ _).mp w)
    exact ⟨k,(splitAbs d _ _ _).mpr l⟩

private def ReadCone (E : M → M → Prop) (R T p i t : M) :=
  ∃ q, E q T ∧ graphValue E R q p ∧ Digit E q i t

-- The cone determines a total graph if it covers x and never splits.
-- Construct that graph in S using only the cone parameters.
private theorem recover (Z : modelsZF E) (W : modelsZF (sub E S)) (o R T p : S)
    (gx : graphOn E x o.val) (ns : ¬ Split E R.val T.val p.val)
    (cover : ∀ i t, graphValue E x i t → ReadCone E R.val T.val p.val i t) : x ∈ S := by
  have read (i t : S) (hi : sub E S i o) : ReadCone (sub E S) R T p i t ↔ graphValue E x i.val t.val := by
    constructor
    · rintro ⟨q,hq,v,b⟩
      obtain ⟨z,hz⟩ := (gx.1.1 i.val).mp hi
      obtain ⟨s,hs,w,c⟩ := cover _ _ hz
      have eq : t.val = z := by
        by_contra ne
        exact ns ⟨q.val,hq,(valueIff d _ _ _).mp v,s,hs,w,_,_,_,digitUp d b,c,ne⟩
      rwa [eq]
    · intro v
      obtain ⟨q,hq,u,b⟩ := cover _ _ v
      let Q : S := ⟨q,d _ _ hq T.property⟩
      obtain ⟨_,_,k⟩ := digitDown d (p := Q) b
      exact ⟨Q,hq,(valueIff d _ _ _).mpr u,k⟩
  let F : BinaryForm (Fin 3) := Core.bex (u2 1)
    (Core.eval (u3 0) b0 (u3 2) ⊓ digitF b0 b2 b1)
  have spec (i t) : instanceRel (sub E S) F ![R,T,p] i t ↔ ReadCone (sub E S) R T p i t := by
    simp only [instanceRel,F,sat_bex,sat_inf,sat_eval,digitReal]
    rfl
  have tot (i : S) (hi : sub E S i o) : ∃! t, ReadCone (sub E S) R T p i t := by
    obtain ⟨t,v⟩ := (gx.1.1 i.val).mp hi
    obtain ⟨q,hq,_,b⟩ := cover _ _ v
    obtain ⟨_,ht,_⟩ := digitDown d (p := ⟨q,d _ _ hq T.property⟩) b
    exact ⟨⟨t,ht⟩,(read _ _ hi).mpr v,fun z hz =>
      Subtype.ext ((gx.1.2 _ hi).unique ((read _ _ hi).mp hz) v)⟩
  obtain ⟨g,hg,eq⟩ := graphOf W o _ _ _ spec tot
  have inc : incl E g.val x := by
    intro z hz
    obtain ⟨i,hi,t,k⟩ := ((graphIff d _ _).mp hg).2 z hz
    obtain ⟨u,v⟩ := components d (d _ _ hz g.property) k
    obtain ⟨w,hw,m⟩ := (read ⟨i,u⟩ ⟨t,v⟩ hi).mp
      ((eq _ _).mp ((valueIff d _ _ _).mpr ⟨z,hz,k⟩)).2
    exact (pairExists _ Z i t).unique m k ▸ hw
  have e : g.val = x := extSet Z fun z =>
    ⟨inc z,fun hz => (restrOfSub Z gx ((graphIff d _ _).mp hg) inc z).mpr ⟨hz,gx.2 z hz⟩⟩
  exact e ▸ g.property
end Transfer

open private approx approxExists tripleForm restrictReal tripleReal triplePair restrictMaps monoRestr
  commonBound from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankSearch

private def approxF (x y l n p : α) : Form α :=
  Core.exist (Core.exist (Core.exist (
    Core.restriction (u3 x) (u3 n) b2 ⊓ Core.restriction (u3 y) (u3 n) b1 ⊓
    Core.restriction (u3 l) (u3 n) b0 ⊓ tripleForm (u3 p) b2 b1 b0)))

private theorem approxReal (v : α → M) (x y l n p : α) :
    Core.satisfies E (approxF x y l n p) v ↔ approx E (v x) (v y) (v l) (v n) (v p) := by
  simp only [approxF,sat_ex,sat_inf,restrictReal,tripleReal,Option.elim,u3,u2,and_assoc,approx]

-- Minimize over bad stages inside the ambient model, so the argument
-- also works for models whose ordinals are externally ill-founded.
private theorem persists {S : Set M} [Nonempty S] (d : Down E S)
    (Z : modelsZF E) (W : modelsZF (sub E S)) (O B D H F : S)
    (ho : leastInductive E O.val) (tree : SearchTree E O.val r a none B.val D.val)
    (hist : History E B.val D.val H.val F.val) (gx : Maps E x O.val O.val)
    (gy : Maps E y O.val O.val) (cert : Certified E O.val r x y a l) (out : x ∉ S)
    (v : graphValue E F.val j T) (hn : E n O.val) (ap : approx E x y l n p) : E p T := by
  let Bad := fun i => ∃ U, graphValue E F.val i U ∧ ∃ m, E m O.val ∧
    ∃ b, approx E x y l m b ∧ ¬ E b U
  obtain ⟨C,hC⟩ := cut Z H.val Bad (Core.exist (Core.eval (u2 0) b1 b0 ⊓
    Core.bex (u2 1) (Core.exist (approxF (u4 2) (u4 3) (u4 4) b1 b0 ⊓
      (Core.mem b0 b2).not)))) ![F.val,O.val,x,y,l] (by
        intro i
        simp only [sat_ex,sat_inf,sat_eval,sat_bex,approxReal,sat_not,memClause]
        rfl)
  by_contra fail
  obtain ⟨i,hi,minimal⟩ := hist.1.2.1 C (fun k hk => ((hC k).mp hk).1)
    ⟨j,(hC j).mpr ⟨(hist.2.1.1.1 j).mpr ⟨_,v⟩,T,v,n,hn,p,ap,fail⟩⟩
  obtain ⟨ih,U,w,m,hm,b,hb,missing⟩ := (hC i).mp hi
  have node {n u t k p} (en : E n O.val) (hu : isRestriction E x n u)
      (ht : isRestriction E y n t) (hk : isRestriction E l n k) (e : triplePair E p u t k) :
      Node E O.val r a none p n u t k := by
    refine ⟨en,restrictMaps Z ho gx en hu,restrictMaps Z ho gy en ht,
      restrictMaps Z ho cert.1 en hk,e,by simp,?_⟩
    rintro i j ⟨s,hs,c,g,hc,hg,cu,gt,test⟩ z z' vz vz'
    have kl : incl E k l := fun a ha => ((hk a).mp ha).1
    exact cert.2 i j ⟨s,hs,c,g,hc,hg,fun a ha => ((hu a).mp (cu _ ha)).1,
      fun a ha => ((ht a).mp (gt _ ha)).1,test⟩ _ _ (valSub kl vz) (valSub kl vz')
  obtain ⟨u,t,k,hu,ht,hk,e⟩ := hb
  have N := node hm hu ht hk e
  have bB := (tree.1 b).mpr ⟨_,_,_,_,N⟩
  apply missing
  refine (hist.2.2 i U w b).mpr ⟨bB,?_⟩
  intro s hs V hV
  have all (n p) (en : E n O.val) (a : approx E x y l n p) : E p V := by
    by_contra bad
    exact minimal s ((hC s).mpr ⟨hist.1.1 i ih s hs,V,hV,n,en,p,a,bad⟩) hs
  refine ⟨all m b hm ⟨u,t,k,hu,ht,hk,e⟩,?_⟩
  by_contra ns
  apply out
  apply recover d Z W O D ⟨V,(valueMem d (f := F) hV).2⟩ ⟨b,d _ _ bB B.property⟩ gx.1 ns
  intro z c val
  obtain ⟨L,hL,ml,zL⟩ := commonBound Z ho hm ((gx.1.1.1 z).mpr ⟨_,val⟩)
  obtain ⟨q,hq,_⟩ := approxExists Z x y l L
  refine ⟨q,all _ _ hL hq,?_⟩
  obtain ⟨X,Y,K,Xr,Yr,Kr,pair⟩ := hq
  have sub := ((omegaOrder E Z _ ho).2 L hL).1 m ml
  refine ⟨(tree.2 q b).mpr ⟨_,_,_,_,_,_,_,_,node hL Xr Yr Kr pair,N,ml,
    monoRestr hu Xr sub,monoRestr ht Yr sub,monoRestr hk Kr sub⟩,?_⟩
  obtain ⟨g,_,pg⟩ := pair
  obtain ⟨a,ha,pa⟩ := val
  exact ⟨X,g,pg,a,(Xr a).mpr ⟨ha,z,zL,c,pa⟩,pa⟩

private theorem select (Z : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (T : M) (P : M → M → Prop) {k : ℕ} (p : BinaryForm (Fin k)) (v : Fin k → M)
    (real : ∀ x y, instanceRel E p v x y ↔ P x y)
    (tot : ∀ x, E x T → ∃ y, E y T ∧ P x y) :
    ∃ g, graphOn E g T ∧ ∀ x y, graphValue E g x y → E y T ∧ P x y := by
  obtain ⟨D,rel,h⟩ := relationOf Z T T P p v real
  obtain ⟨g,hg,k⟩ := selectNext Z ac (X := T) (R := D) ⟨rel,by
    intro x hx
    obtain ⟨y,hy,e⟩ := tot x hx
    exact ⟨y,hy,(h _ _).mpr ⟨hx,hy,e⟩⟩⟩
  exact ⟨g,hg,fun x y e => ((h x y).mp (k _ _ e).2).2⟩

private structure Fork (E : M → M → Prop) (R T L D : M) : Prop where
  left : graphOn E L T
  right : graphOn E D T
  goodL : ∀ p q, graphValue E L p q → E q T ∧ graphValue E R q p
  goodD : ∀ p q, graphValue E D p q → E q T ∧ graphValue E R q p
  apart : ∀ p q s, graphValue E L p q → graphValue E D p s → Apart E q s

private theorem forks (Z : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (stable : ∀ p, E p T → Split E R T p) : ∃ L D, Fork E R T L D := by
  let P (p q : M) := graphValue E R q p ∧ ∃ s, E s T ∧ graphValue E R s p ∧ Apart E q s
  obtain ⟨L,hL,u⟩ := select Z ac T P
    (Core.eval (u2 0) b0 b1 ⊓ Core.bex (u2 1) (Core.eval (u3 0) b0 b2 ⊓ apartF b1 b0))
    ![R,T] (by intro x y; simp only [instanceRel,sat_inf,sat_eval,sat_bex,apartReal]; rfl) stable
  let Q (p s : M) := graphValue E R s p ∧ ∃ q, graphValue E L p q ∧ Apart E q s
  obtain ⟨D,hD,v⟩ := select Z ac T Q
    (Core.eval (u2 0) b0 b1 ⊓ Core.exist (Core.eval (u3 1) b2 b0 ⊓ apartF b0 b1))
    ![R,L] (by intro x y; simp only [instanceRel,sat_inf,sat_eval,sat_ex,apartReal]; rfl) (by
      intro p hp
      obtain ⟨q,hq⟩ := (hL.1.1 p).mp hp
      obtain ⟨s,hs,w,b⟩ := (u _ _ hq).2.2
      exact ⟨s,hs,w,q,hq,b⟩)
  refine ⟨L,D,hL,hD,fun p q e => ⟨(u _ _ e).1,(u _ _ e).2.1⟩,
    fun p q e => ⟨(v _ _ e).1,(v _ _ e).2.1⟩,?_⟩
  intro p q s w z
  obtain ⟨t,ht,b⟩ := (v _ _ z).2.2
  rwa [(hL.1.2 p ((hL.1.1 p).mpr ⟨_,w⟩)).unique w ht]

variable {L D c b g z : M}

private def Move (E : M → M → Prop) (L D c i p q : M) :=
  (E i c ∧ graphValue E L p q) ∨ (¬ E i c ∧ graphValue E D p q)

private def moveF (L D c i p q : α) : Form α :=
  (Core.mem i c ⊓ Core.eval L p q) ⊔ ((Core.mem i c).not ⊓ Core.eval D p q)

private theorem moveReal (v : α → M) (L D c i p q : α) :
    Core.satisfies E (moveF L D c i p q) v ↔ Move E (v L) (v D) (v c) (v i) (v p) (v q) := by
  simp only [moveF,sat_or,sat_inf,sat_not,sat_eval,memClause,Move]

omit [Nonempty M] in
private theorem moveGood (K : Fork E R T L D) (m : Move E L D c i p q) :
    E q T ∧ graphValue E R q p := m.elim (fun h => K.goodL _ _ h.2) (fun h => K.goodD _ _ h.2)

private def Path (E : M → M → Prop) (o z p L D c f : M) :=
  graphOn E f o ∧ graphValue E f z p ∧
    ∀ i, E i o → ∃ j, E j o ∧ nextSet E i j ∧
      ∃ u v, graphValue E f i u ∧ graphValue E f j v ∧ Move E L D c i u v

private abbrev u5 (x : α) := some (u4 x)

private def moveRule : BinaryForm (Fin 5) :=
  Core.exist (Core.domain b2 b0 ⊓ Core.exist (Core.successor b0 b1 ⊓
    Core.exist (Core.eval (u4 none) b1 b0 ⊓
      (moveF (u5 0) (u5 1) (u5 2) b1 b0 b3 ⊔
        ((Core.mem b0 (u5 3)).not ⊓ Core.eq b3 (u5 4))))))

private theorem ruleReal (Z : modelsZF E) (hr : graphOn E g i) :
    instanceRel E moveRule ![L,D,c,T,p] g y ↔ ∃ j, nextSet E j i ∧
      ∃ x, graphValue E g j x ∧ (Move E L D c j x y ∨ (¬ E x T ∧ y = p)) := by
  have h : instanceRel E moveRule ![L,D,c,T,p] g y ↔
      ∃ d, (∀ t, E t d ↔ ∃ u, graphValue E g t u) ∧ ∃ j, nextSet E j d ∧
        ∃ x, graphValue E g j x ∧ (Move E L D c j x y ∨ (¬ E x T ∧ y = p)) := by
    simp only [instanceRel,moveRule,Core.domain,sat_ex,sat_inf,sat_all,Core.Truth.sat_iff,
      sat_eval,Compiler.sat_succ,moveReal,sat_or,sat_not,memClause,sat_eq]
    rfl
  rw [h]
  constructor
  · rintro ⟨d,hd,k⟩
    obtain rfl := extSet Z (a := d) (b := i) fun t => (hd t).trans (hr.1.1 t).symm
    exact k
  · exact fun h => ⟨i,hr.1.1,h⟩

-- At step i read the bit i ∈ c. A fallback value for histories outside
-- T makes the recursion total, and the actual path stays inside T.
private theorem follow (Z : modelsZF E) (ho : leastInductive E o) (K : Fork E R T L D)
    (hp : E p T) (hz : E z o) (ez : voidSet E z) (c : M) : ∃ f, Path E o z p L D c f := by
  have total (i) (hi : E i o) (ne : ¬ voidSet E i) (g) (hg : graphOn E g i) :
      ∃! y, instanceRel E moveRule ![L,D,c,T,p] g y := by
    obtain ⟨j,hj,s⟩ := ((omegaOrder _ Z _ ho).2 i hi).2.2.1.resolve_left ne
    obtain ⟨x,hx,ux⟩ := hg.1.2 j ((s j).mpr (.inr rfl))
    have unique : ∃! y, Move E L D c j x y ∨ (¬ E x T ∧ y = p) := by
      by_cases ht : E x T
      · by_cases h : E j c
        · simpa [Move,h,ht] using K.left.1.2 x ht
        · simpa [Move,h,ht] using K.right.1.2 x ht
      · refine ⟨p,.inr ⟨ht,rfl⟩,?_⟩
        rintro y ((⟨_,v⟩|⟨_,v⟩)|⟨_,e⟩)
        · exact (ht ((K.left.1.1 x).mpr ⟨_,v⟩)).elim
        · exact (ht ((K.right.1.1 x).mpr ⟨_,v⟩)).elim
        · exact e
    obtain ⟨y,v,u⟩ := unique
    refine ⟨y,(ruleReal Z hg).mpr ⟨j,s,x,hx,v⟩,?_⟩
    intro b hb
    obtain ⟨k,t,w,hw,m⟩ := (ruleReal Z hg).mp hb
    obtain rfl := predEq Z ho hj s t
    obtain rfl := ux w hw
    exact u _ m
  obtain ⟨f,hf,_⟩ := (omegaRecursion E Z o ho _ _ p total).2.1
  have inside (i) (hi : E i o) : ∃ x, E x T ∧ graphValue E f i x := by
    obtain ⟨x,hx,g,hg,w⟩ := hf.2 i hi
    refine ⟨x,?_,hx⟩
    rcases w with ⟨_,rfl⟩ | ⟨_,w⟩
    · exact hp
    obtain ⟨_,_,_,_,m|⟨_,rfl⟩⟩ := (ruleReal Z (restrOn Z hf.1 ((omegaOrder _ Z _ ho).1 i hi) hg)).mp w
    · exact (moveGood K m).1
    · exact hp
  refine ⟨f,hf.1,?_,?_⟩
  · obtain ⟨x,hx,_,_,w⟩ := hf.2 z hz
    rwa [← (w.resolve_right (fun h => h.1 ez)).2]
  intro i hi
  obtain ⟨j,hj,s⟩ := ho.1.2 i hi
  obtain ⟨x,hx,v⟩ := inside i hi
  obtain ⟨y,w,g,hg,t⟩ := hf.2 j hj
  obtain ⟨k,hk,b,hb,m⟩ := (ruleReal Z (restrOn Z hf.1 ((omegaOrder _ Z _ ho).1 j hj) hg)).mp
    (t.resolve_left (fun h => h.1 i ((s i).mpr (.inr rfl)))).2
  rw [predEq Z ho hi s hk] at hb m
  obtain ⟨a,ha,r⟩ := hb
  have fb : graphValue E f i b := ⟨a,((hg a).mp ha).1,r⟩
  rw [(hf.1.1.2 i hi).unique fb v] at m
  exact ⟨j,hj,s,x,y,v,w,m.resolve_right (fun h => h.1 hx)⟩

private def Output (E : M → M → Prop) (o f x : M) :=
  graphOn E x o ∧ ∀ i q, graphValue E f i q → ∀ j t, Digit E q j t → graphValue E x j t

private def ImageAt (E : M → M → Prop) (o z p L D c x : M) :=
  ∃ f, Path E o z p L D c f ∧ Output E o f x

private theorem graphReal (v : α → M) (x y : α) :
    Core.satisfies E (Core.functionGraph x y) v ↔ graphOn E (v x) (v y) :=
  (graphFormulas E v x y x).2.2.1

private def pathF (o z p L D c f : α) : Form α :=
  Core.functionGraph f o ⊓ Core.eval f z p ⊓
    Core.ball o (Core.bex (some o) (Core.successor b1 b0 ⊓
      Core.exist (Core.exist (Core.eval (u4 f) b3 b1 ⊓ Core.eval (u4 f) b2 b0 ⊓
        moveF (u4 L) (u4 D) (u4 c) b3 b1 b0))))

private theorem pathReal (v : α → M) (o z p L D c f : α) :
    Core.satisfies E (pathF o z p L D c f) v ↔ Path E (v o) (v z) (v p) (v L) (v D) (v c) (v f) := by
  simp only [pathF,graphReal,sat_inf,sat_eval,Core.ball,sat_all,sat_imp,memClause,sat_bex,
    Compiler.sat_succ,sat_ex,moveReal,Option.elim,u4,u3,u2,and_assoc,Path]

private def outputF (o f x : α) : Form α :=
  Core.functionGraph x o ⊓ Core.univ (Core.univ ((Core.eval (u2 f) b1 b0).imp
    (Core.univ (Core.univ ((digitF b2 b1 b0).imp (Core.eval (u4 x) b1 b0))))))

private theorem outputReal (v : α → M) (o f x : α) :
    Core.satisfies E (outputF o f x) v ↔ Output E (v o) (v f) (v x) := by
  simp only [outputF,graphReal,sat_inf,sat_eval,sat_all,sat_imp,digitReal,Option.elim,u4,u3,u2,Output]

private def imageF : BinaryForm (Fin 5) :=
  Core.exist (pathF (u3 0) (u3 1) (u3 2) (u3 3) (u3 4) b2 b0 ⊓ outputF (u3 0) b0 b1)

private theorem imageReal (o z p L D c x : M) :
    instanceRel E imageF ![o,z,p,L,D] c x ↔ ImageAt E o z p L D c x := by
  simp only [instanceRel,imageF,sat_ex,sat_inf,pathReal,outputReal]
  rfl

open private Run.mk Run.zf Run.omega Run.graph Run.step from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankSearch
open private Run collect Stage containsStage runWitness Extends from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankSearch

private theorem toRun (Z : modelsZF E) (ho : leastInductive E o)
    (tree : SearchTree E o r a none A R) (K : Fork E R T L D)
    (path : Path E o z p L D c f) : Run E o r a none f := by
  refine Run.mk Z ho path.1 ?_
  intro i hi
  obtain ⟨j,hj,s,u,v,h,k,m⟩ := path.2.2 i hi
  exact ⟨j,hj,s,u,v,h,k,(tree.2 v u).mp (moveGood K m).2⟩

private theorem hasOutput (C : Run E o r a none f) : ∃ x, Output E o f x := by
  obtain ⟨x,gx,inc⟩ := collect C 0
  refine ⟨x,gx.1,?_⟩
  rintro i q v j t ⟨b,e,hb,w⟩
  obtain ⟨n,u,y,k,h,_⟩ := containsStage C (((Run.graph C).1.1 i).mpr ⟨_,v⟩)
  have hinc : incl E u x := inc i n u y k h
  obtain ⟨_,P,hP,g,_,hg⟩ := h
  obtain rfl := ((Run.graph C).1.2 i (((Run.graph C).1.1 i).mpr ⟨_,v⟩)).unique hP v
  obtain ⟨rfl,_⟩ := (pairEquality E (Run.zf C) _ _ _ _ _ _ hb hg).mp rfl
  exact valSub hinc w

private theorem prefixDigit (C : Run E o r a none f) (out : Output E o f x)
    (v : graphValue E f n q) (hi : E i n) (w : graphValue E x i j) : Digit E q i j := by
  obtain ⟨m,u,y,k,h,le⟩ := containsStage C (((Run.graph C).1.1 n).mpr ⟨_,v⟩)
  obtain ⟨gu,P,hP,g,_,hg⟩ := h
  obtain rfl := ((Run.graph C).1.2 n (((Run.graph C).1.1 n).mpr ⟨_,v⟩)).unique hP v
  obtain ⟨d,hd⟩ := (gu.1.1.1 i).mp (le _ hi)
  have e : Digit E P i d := ⟨u,g,hg,hd⟩
  rwa [(out.1.1.2 i ((out.1.1.1 i).mpr ⟨_,w⟩)).unique w (out.2 _ _ v _ _ e)]

open private minimalOfRanking from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.AbsoluteTree
-- Read a path again with its observed first coordinate fixed, so the
-- rank-search witness certifies the very same output.
private theorem projects (H : SetTheory.models E Core.ZFC)
    (oa : isOrdSet E a) (C : Run E o r a none f) (out : Output E o f x) : Projection E o r x := by
  have fixNode {i p n u v k} (h : graphValue E f i p) (b : Node E o r a none p n u v k) :
      Node E o r a (some x) p n u v k := by
    obtain ⟨hn,gu,gv,gk,⟨q,w,g⟩,_,test⟩ := b
    refine ⟨hn,gu,gv,gk,⟨q,w,g⟩,?_,test⟩
    intro t ht
    obtain rfl := Option.some.inj ht
    intro z hz
    obtain ⟨j,_,d,e⟩ := gu.1.2 z hz
    obtain ⟨b,hb,pb⟩ := out.2 i p h j d ⟨u,q,g,z,hz,e⟩
    exact (pairExists _ (Run.zf C) j d).unique pb e ▸ hb
  have B : Run E o r a (some x) f := by
    refine Run.mk (Run.zf C) (Run.omega C) (Run.graph C) ?_
    intro i hi
    obtain ⟨j,hj,s,p,q,v,w,n,b,d,k,m,X,Y,L,N,U,t⟩ := (Run.step C) i hi
    exact ⟨j,hj,s,p,q,v,w,_,_,_,_,_,_,_,_,fixNode w N,fixNode v U,t⟩
  have maps : Maps E x o o := by
    refine ⟨out.1,?_⟩
    intro i d h
    obtain ⟨n,hn,s⟩ := (Run.omega C).1.2 i ((out.1.1.1 i).mpr ⟨_,h⟩)
    obtain ⟨q,v⟩ := ((Run.graph C).1.1 n).mp hn
    obtain ⟨u,t,g,k⟩ := prefixDigit C out v ((s i).mpr (.inr rfl)) h
    obtain ⟨m,X,Y,K,S,_⟩ := containsStage C hn
    obtain ⟨G,P,w,b,_,pb⟩ := S
    obtain rfl := ((Run.graph C).1.2 n hn).unique w v
    obtain ⟨rfl,_⟩ := (pairEquality E (Run.zf C) _ _ _ _ _ _ g pb).mp rfl
    exact G.2 _ _ k
  obtain ⟨u,y,l,_,gy,fix,cert⟩ := runWitness B (by rintro _ h; cases h; exact maps)
  have eq := fix x rfl
  subst u
  obtain ⟨R,hR,_⟩ := RankSearch.internalBound E H o (Run.omega C) r x y maps gy
  refine ⟨maps,y,gy,R,hR,?_⟩
  apply minimalOfRanking (Run.zf C) (f := l)
  refine ⟨cert.1.1,?_⟩
  intro i hi b w
  exact ⟨ordMember oa (cert.1.2 i b w),
    fun j _ h t v => cert.2 j i ((hR _ _).mp h).2.2 t b v w⟩

private theorem nextMove (Z : modelsZF E) (P : Path E o z p L D c f)
    (hi : E i o) (s : nextSet E i j) (v : graphValue E f i q) :
    ∃ t, graphValue E f j t ∧ Move E L D c i q t := by
  obtain ⟨k,_,e,u,t,h,w,m⟩ := P.2.2 i hi
  obtain rfl := nextEq Z s e
  obtain rfl := (P.1.1.2 i hi).unique h v
  exact ⟨t,w,m⟩

private theorem common (Z : modelsZF E) (ho : leastInductive E o) (ez : voidSet E z)
    (K : Fork E R T L D) (P : Path E o z p L D c f) (Q : Path E o z p L D b g) :
    ∀ n, E n o → (∀ i, E i n → (E i c ↔ E i b)) →
      ∃ q, graphValue E f n q ∧ graphValue E g n q := by
  refine indBy Z ho (fun n => (∀ i, E i n → (E i c ↔ E i b)) → ∃ q, graphValue E f n q ∧ graphValue E g n q) ((Core.ball b0 ((Core.mem b0 (u2 0)).iff (Core.mem b0 (u2 1)))).imp
    (Core.exist (Core.eval (u2 2) b1 b0 ⊓ Core.eval (u2 3) b1 b0))) ![c,b,f,g] ?_ ?_ ?_
  · intro n
    simp only [Core.ball,sat_all,sat_imp,memClause,Core.Truth.sat_iff,sat_ex,sat_inf,sat_eval]
    rfl
  · intro t et _
    obtain rfl := voidEq Z et ez
    exact ⟨p,P.2.1,Q.2.1⟩
  intro i j hi s ih e
  obtain ⟨q,h,w⟩ := ih fun a ha => e _ ((s a).mpr (.inl ha))
  obtain ⟨u,v,m⟩ := nextMove Z P hi s h
  obtain ⟨t,d,k⟩ := nextMove Z Q hi s w
  have a := e i ((s i).mpr (.inr rfl))
  have eq : u = t := by
    by_cases t' : E i c
    · simp only [Move,t',a.mp t',true_and,not_true_eq_false,false_and,or_false] at m k
      exact (K.left.1.2 _ ((K.left.1.1 _).mpr ⟨_,m⟩)).unique m k
    · simp only [Move,t',mt a.mpr t',false_and,not_false_eq_true,true_and,false_or] at m k
      exact (K.right.1.2 _ ((K.right.1.1 _).mpr ⟨_,m⟩)).unique m k
  exact ⟨u,v,eq.symm ▸ d⟩

private theorem separate (Z : modelsZF E) (ho : leastInductive E o) (ez : voidSet E z)
    (K : Fork E R T L D) (hc : setIncl E c o) (hb : setIncl E b o)
    (h : ImageAt E o z p L D c x) (k : ImageAt E o z p L D b x) : c = b := by
  obtain ⟨f,P,X⟩ := h
  obtain ⟨g,Q,Y⟩ := k
  obtain ⟨B,hB⟩ := cut Z o (fun i => ¬ (E i c ↔ E i b))
    ((Core.mem b0 (some 0)).iff (Core.mem b0 (some 1))).not ![c,b] (by
      intro t
      simp only [sat_not,Core.Truth.sat_iff,memClause]
      rfl)
  by_contra ne
  have nonempty : ∃ i, E i B := by
    by_contra empty
    apply ne
    apply extSet Z
    intro i
    by_cases hi : E i o
    · by_contra bad
      exact empty ⟨i,(hB i).mpr ⟨hi,bad⟩⟩
    exact iff_of_false (mt (hc i) hi) (mt (hb i) hi)
  obtain ⟨i,hi,minimal⟩ := (Verify.omegaOrd Z ho).2.1 B (fun j hj => ((hB j).mp hj).1) nonempty
  obtain ⟨io,diff⟩ := (hB i).mp hi
  obtain ⟨q,v,w⟩ := common Z ho ez K P Q i io (by
    intro j hj
    by_contra bad
    exact minimal j ((hB j).mpr ⟨(omegaOrder E Z o ho).1 i io j hj,bad⟩) hj)
  obtain ⟨j,_,s⟩ := ho.1.2 i io
  obtain ⟨u,vu,m⟩ := nextMove Z P io s v
  obtain ⟨t,vt,n⟩ := nextMove Z Q io s w
  have clash {a b : M} (ha : ∀ i d, Digit E a i d → graphValue E x i d)
      (hb : ∀ i d, Digit E b i d → graphValue E x i d) (e : Apart E a b) : False := by
    obtain ⟨i,d,l,h,k,ne⟩ := e
    have v := ha _ _ h
    exact ne ((X.1.1.2 _ ((X.1.1.1 i).mpr ⟨_,v⟩)).unique v (hb _ _ k))
  rcases m with ⟨a,m⟩|⟨a,m⟩ <;> rcases n with ⟨d,n⟩|⟨d,n⟩
  · exact diff (iff_of_true a d)
  · exact clash (X.2 _ _ vu) (Y.2 _ _ vt) (K.apart _ _ _ m n)
  · exact clash (Y.2 _ _ vt) (X.2 _ _ vu) (K.apart _ _ _ n m)
  · exact diff (iff_of_false a d)

private theorem embed (H : SetTheory.models E Core.ZFC) (Z : modelsZF E)
    (ho : leastInductive E o) (oa : isOrdSet E a) (tree : SearchTree E o r a none A R)
    (hp : E p T) (stable : ∀ q, E q T → Split E R T q)
    (U : Set M) (e : ∀ x, x ∈ U ↔ Projection E o r x) : CantorCopy E o U := by
  obtain ⟨L,D,K⟩ := forks Z (H _ (Set.mem_insert _ _)) stable
  obtain ⟨z,hz,ez⟩ := ho.1.1
  obtain ⟨B,hB⟩ := power Z o
  have cont {c b x y} (h : ImageAt E o z p L D c x) (k : ImageAt E o z p L D b y)
      (n) (hn : E n o) (eq : ∀ i, E i n → (E i c ↔ E i b)) (i) (hi : E i n)
      (j) (v : graphValue E x i j) : graphValue E y i j := by
    obtain ⟨f,P,X⟩ := h
    obtain ⟨g,Q,Y⟩ := k
    obtain ⟨q,w,t⟩ := common Z ho ez K P Q n hn eq
    exact Y.2 _ _ t i j (prefixDigit (toRun Z ho tree K P) X w hi v)
  have total (c) (_ : E c B) : ∃! x, ImageAt E o z p L D c x := by
    obtain ⟨f,P⟩ := follow Z ho K hp hz ez c
    obtain ⟨x,X⟩ := hasOutput (toRun Z ho tree K P)
    have v : ImageAt E o z p L D c x := ⟨f,P,X⟩
    refine ⟨x,v,?_⟩
    intro y w
    obtain ⟨g,Q,Y⟩ := w
    have inc : incl E y x := by
      intro t ht
      obtain ⟨i,hi,j,u⟩ := Y.1.2 t ht
      obtain ⟨n,hn,s⟩ := ho.1.2 i hi
      obtain ⟨b,hb,d⟩ := cont ⟨g,Q,Y⟩ v n hn (fun _ _ => Iff.rfl) i ((s i).mpr (.inr rfl))
        j ⟨t,ht,u⟩
      exact (pairExists E Z _ _).unique d u ▸ hb
    exact extSet Z fun t => ⟨inc t,fun ht =>
      (restrOfSub Z X.1 Y.1 inc t).mpr ⟨ht,X.1.2 t ht⟩⟩
  obtain ⟨F,hF,k⟩ := graphOf Z B _ _ _ (imageReal o z p L D) total
  refine ⟨B,F,hB,hF,?_,?_,?_⟩
  · intro c x h
    obtain ⟨_,f,P,X⟩ := (k c x).mp h
    exact (e x).mpr (projects H oa (toRun Z ho tree K P) X)
  · intro c b x h w
    obtain ⟨hc,u⟩ := (k c x).mp h
    obtain ⟨hb,v⟩ := (k b x).mp w
    exact separate Z ho ez K ((hB _).mp hc) ((hB _).mp hb) u v
  · exact fun c b x y h w => cont ((k _ _).mp h).2 ((k _ _).mp w).2

private theorem forget (H : SetTheory.models E Core.ZFC) : modelsZF E :=
  fun σ h => H σ (Set.mem_insert_of_mem _ h)

theorem inner : Expected.inner.{u} := by
  intro M _ E H o ho S I d hd U e
  by_cases h : U ⊆ S
  · exact .inl h
  right
  obtain ⟨x,hx,out⟩ := Set.not_subset.mp h
  obtain ⟨gx,y,gy,G,rel,wf⟩ := (e x).mp hx
  obtain ⟨B,hB,bound⟩ := RankSearch.internalBound E H o ho d x y gx gy
  have wfB : minimalProperty E o B := by
    intro b inc ne
    obtain ⟨i,hi,m⟩ := wf b inc ne
    exact ⟨i,hi,fun j hj v => m j hj ((rel j i).mpr ((hB j i).mp v))⟩
  obtain ⟨a,oa,⟨b,ba⟩,_,l,cert⟩ := bound.mp wfB
  let _ : Nonempty S := ⟨⟨d,hd⟩⟩
  have Z := forget H
  have J : SetTheory.models (sub E S) Core.ZFC := I.2.2
  have W := forget J
  have down : Down E S := I.1
  let D : S := ⟨d,hd⟩
  let A : S := ⟨a,I.2.1 a ((Reflection.ordIff E a).mpr oa)⟩
  have ord := (ordIff Z down A).mpr oa
  have pos : ∃ t, sub E S t A := ⟨⟨b,down _ _ ba A.property⟩,ba⟩
  obtain ⟨O,⟨hO,_⟩,_⟩ := omegaExists _ W
  have up := omegaUp Z down hO (fun n hn => ((omegaOrder _ W O hO).2 n hn).2.2.1)
  have eq : o = O.val := extSet Z (fun t => ⟨ho.2 _ up.1 t,up.2 _ ho.1 t⟩)
  subst o
  obtain ⟨⟨N,R,tree⟩,_⟩ := RankSearch.internalSearch _ J O hO D A ord pos none (by simp)
  have trans : SetTheory.transitiveModel E S Core.ZFC := ⟨⟨d,hd⟩,down,I.2.2⟩
  have search : SearchTree E O.val d a none N.val R.val :=
    (RankSearch.transfer E H S trans O hO D A ord pos none (by simp) N R tree).1
  obtain ⟨h,f,j,T,hist,v,k⟩ := deletion W N R
  obtain ⟨n,hn,_⟩ := ho.1.1
  obtain ⟨p,hp,_⟩ := approxExists Z x y l n
  have mem := persists down Z W O N R h f ho search (historyUp down Z hist)
    gx gy cert out ((valueIff down f j T).mp v) hn hp
  refine embed H Z ho oa search mem ?_ U e
  intro q hq
  let Q : S := ⟨q,down _ _ hq T.property⟩
  exact (splitAbs down R T Q).mp (k Q hq)

open private Common Common.mk tupleMem from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankSearch

-- The full set of finite sequences agrees between the two models.
-- Bounded absoluteness then puts the comparison table in S.
private theorem relative (H : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
    {S : Set M} (I : Core.innerModel E Core.ZFC S) (hr : r ∈ S)
    (U : Set M) (hU : RelativeProjection E o r U) : U ⊆ S ∨ CantorCopy E o U := by
  let _ : Nonempty S := ⟨⟨r,hr⟩⟩
  have Z := forget H
  have W := forget (E := sub E S) I.2.2
  have down : Down E S := I.1
  obtain ⟨O,⟨hO,_⟩,_⟩ := omegaExists _ W
  have up := omegaUp Z down hO (fun n hn => ((omegaOrder _ W O hO).2 n hn).2.2.1)
  have eq : o = O.val := extSet Z (fun t => ⟨ho.2 _ up.1 t,up.2 _ ho.1 t⟩)
  subst o
  obtain ⟨seq,d,hs,⟨φ,hφ,hd⟩,e⟩ := hU
  obtain ⟨B,hB,_⟩ := (finiteSequences _ W O hO O).1
  have ctx : Common E S O := Common.mk Z W down hO
  have eqB : seq = B.val := by
    apply extSet Z
    intro f
    rw [hs]
    constructor
    · rintro ⟨n,hn,v⟩
      let F : S := ⟨f,tupleMem ctx (b := O) hn v⟩
      exact (hB F).mpr ⟨⟨n,down _ _ hn O.property⟩,hn,(finiteIff down _ _ _).mpr v⟩
    · intro hf
      obtain ⟨n,hn,v⟩ := (hB ⟨f,down _ _ hf B.property⟩).mp hf
      exact ⟨n.val,hn,(finiteIff down _ _ _).mp v⟩
  subst seq
  let R : S := ⟨r,hr⟩
  obtain ⟨D,hD,_⟩ := exactSubset _ W φ ![O,B,R] O
  have eqD : d = D.val := by
    apply extSet Z
    intro i
    rw [hd]
    by_cases hi : E i O.val
    · let t : S := ⟨i,down _ _ hi O.property⟩
      have h := deltaZeroAbsolute E S down φ hφ (fun j => j.elim t ![O,B,R])
      have a : Core.truth E φ (fun j => j.elim i ![O.val,B.val,r]) ↔
          Core.satisfies (sub E S) φ (fun j => j.elim t ![O,B,R]) := by
        have equiv : (Subtype.val ∘ (fun j : Option (Fin 3) => j.elim t ![O,B,R])) =
            (fun j => j.elim i ![O.val,B.val,r]) := by
          funext j
          cases j with
          | none => rfl
          | some k => fin_cases k <;> rfl
        rw [equiv] at h
        exact h.symm
      rw [a]
      exact (hD t).symm
    · exact iff_of_false (fun k => hi k.1)
        (fun k => hi (((hD ⟨i,down _ _ k D.property⟩).mp k).1))
  exact inner E H _ ho S I d (eqD.symm ▸ D.property) U e

theorem mansfield : Expected.mansfield.{u} := by
  obtain ⟨P,_,_,_,_,construction⟩ := PC2D1.FND06.Constructible.construction.{u}
  refine ⟨P,?_⟩
  intro M _ E H o ho
  obtain ⟨machines,levels⟩ := (construction E (forget H)).2.2 o ho
  refine ⟨machines,?_⟩
  intro r hr
  obtain ⟨laws,model,mem,_⟩ := levels r hr
  exact ⟨laws,mem,inner E H o ho _ model,relative H ho model mem⟩


open private pairNForm pairNReal pairNIff from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankSearch
open FND05
namespace OracleCoding

-- Number variables and finite sequence variables have separate contexts.
inductive Ar : Type → Type → Type 1
  | zero {a b : Type} (i : a) : Ar a b
  | succ {a b : Type} (i j : a) : Ar a b
  | pair {a b : Type} (i j k : a) : Ar a b
  | lt {a b : Type} (i j : a) : Ar a b
  | bit {a b : Type} (i : a) : Ar a b
  | read {a b : Type} (f : b) (i j : a) : Ar a b
  | neg {a b : Type} (p : Ar a b) : Ar a b
  | conj {a b : Type} (p q : Ar a b) : Ar a b
  | ex {a b : Type} (p : Ar (Option a) b) : Ar a b
  | hist {a b : Type} (n : a) (p : Ar a (Option b)) : Ar a b

variable {β γ : Type}
abbrev push {A B : Type*} (x : B) (v : A → B) (i : Option A) := i.elim x v

abbrev Hist := ℕ × (ℕ → ℕ)
def Ar.run (r : Set ℕ) : {a b : Type} → Ar a b → (a → ℕ) → (b → Hist) → Prop
  | _,_,.zero i,v,_ => v i = 0
  | _,_,.succ i j,v,_ => v j = v i + 1
  | _,_,.pair i j k,v,_ => v k = Nat.pair (v i) (v j)
  | _,_,.lt i j,v,_ => v i < v j
  | _,_,.bit i,v,_ => v i ∈ r
  | _,_,.read f i j,v,w => v i < (w f).1 ∧ v j = (w f).2 (v i)
  | _,_,.neg p,v,w => ¬ p.run r v w
  | _,_,.conj p q,v,w => p.run r v w ∧ q.run r v w
  | _,_,.ex p,v,w => ∃ i, p.run r (push i v) w
  | _,_,.hist n p,v,w => ∃ f, p.run r v (push (v n,f) w)

def Ar.form : {a b c : Type} → Ar a b → c → c → (a → c) → (b → c) → Form c
  | _,_,_,.zero i,_,_,v,_ => Core.empty (v i)
  | _,_,_,.succ i j,_,_,v,_ => Core.successor (v i) (v j)
  | _,_,_,.pair i j k,o,_,v,_ => pairNForm o (v i) (v j) (v k)
  | _,_,_,.lt i j,_,_,v,_ => Core.mem (v i) (v j)
  | _,_,_,.bit i,_,r,v,_ => Core.mem (v i) r
  | _,_,_,.read f i j,_,_,v,w => Core.eval (w f) (v i) (v j)
  | _,_,_,.neg p,o,r,v,w => (p.form o r v w).not
  | _,_,_,.conj p q,o,r,v,w => p.form o r v w ⊓ q.form o r v w
  | _,_,_,.ex p,o,r,v,w => Core.bex o (p.form (some o) (some r)
      (Option.map v) (some ∘ w))
  | _,_,_,.hist n p,o,r,v,w => Core.mem (v n) o ⊓ Core.exist (seqForm (some o) (some (v n)) none ⊓
      p.form (some o) (some r) (some ∘ v) (Option.map w))

theorem absolute {S : Set M} [Nonempty S] {O : S} (Z : modelsZF E)
    (W : modelsZF (sub E S)) (d : Down E S) (ho : leastInductive (sub E S) O)
    (p : Ar α β) (t r : γ) (v : α → γ) (w : β → γ) (s : γ → S) (hs : s t = O) :
    Core.satisfies (sub E S) (p.form t r v w) s ↔
      Core.satisfies E (p.form t r v w) (Subtype.val ∘ s) := by
  have C : Common E S O := Common.mk Z W d ho
  induction p generalizing γ with
  | zero i =>
    rw [Ar.form,sat_empty,sat_empty]
    exact ⟨voidUp d,fun h x => h x.val⟩
  | succ i j =>
    rw [Ar.form,Compiler.sat_succ,Compiler.sat_succ]
    exact ⟨nextUp d,fun h x => by simpa [Function.comp,Subtype.val_inj,sub] using h x.val⟩
  | pair i j k =>
    rw [Ar.form,pairNReal,pairNReal,Function.comp_apply,hs]
    exact pairNIff C _ _ _
  | lt | bit => simp only [Ar.form,memClause]; rfl
  | read => rw [Ar.form,sat_eval,sat_eval]; exact valueIff d _ _ _
  | neg p ih => rw [Ar.form,sat_not,sat_not]; exact not_congr (ih t r v w s hs)
  | conj p q h k => rw [Ar.form,sat_inf,sat_inf]; exact and_congr (h t r v w s hs) (k t r v w s hs)
  | ex p ih =>
    rw [Ar.form,sat_bex,sat_bex]
    have step (x : S) := ih (some t) (some r) (Option.map v) (some ∘ w) (push x s) hs
    have eq (x : S) : Subtype.val ∘ push x s = push x.val (Subtype.val ∘ s) := by
      funext i; cases i <;> rfl
    simp only [eq] at step
    constructor
    · rintro ⟨x,h,k⟩; exact ⟨x.val,h,(step x).mp k⟩
    · rintro ⟨x,h,k⟩
      let X : S := ⟨x,d _ _ h (s t).property⟩
      exact ⟨X,h,(step X).mpr k⟩
  | hist n p ih =>
    rw [Ar.form,sat_inf,sat_inf]
    apply and_congr_right
    intro hn
    change sub E S (s (v n)) (s t) at hn
    rw [sat_ex,sat_ex]
    simp only [sat_inf,seqSpec,Option.elim,Function.comp_apply,hs]
    have step (x : S) := ih (some t) (some r) (some ∘ v) (Option.map w) (push x s) hs
    have eq (x : S) : Subtype.val ∘ push x s = push x.val (Subtype.val ∘ s) := by
      funext i; cases i <;> rfl
    simp only [eq] at step
    constructor
    · rintro ⟨x,h,k⟩; exact ⟨x.val,(finiteIff d _ _ _).mp h,(step x).mp k⟩
    · rintro ⟨x,h,k⟩
      rw [hs] at hn
      let X : S := ⟨x,tupleMem C (b := O) hn h⟩
      exact ⟨X,(finiteIff d _ _ _).mpr h,(step X).mpr k⟩


variable {D : Machine E o}
abbrev num (D : Machine E o) (i : ℕ) := (D.ops.num i).val
local notation "η" => num D

def Reads (D : Machine E o) (f : M) (w : Hist) :=
  ∀ i j, graphValue E f (num D i) (num D j) ↔ i < w.1 ∧ j = w.2 i

omit [Nonempty M] in
theorem readsOf (L : D.Laws) {n : ℕ} (h : finiteSeq E o (η n) f) (g : ℕ → ℕ)
    (hg : ∀ i < n, graphValue E f (η i) (η (g i))) : Reads D f (n,g) := by
  intro i j
  constructor
  · intro a
    have hi := (h.1.1.1 _).mpr ⟨_,a⟩
    have k := (L.lt_num i n).mp hi
    exact ⟨k,L.inject (Subtype.ext ((h.1.1.2 _ hi).unique a (hg _ k)))⟩
  · rintro ⟨hi,rfl⟩; exact hg _ hi

theorem writeHist (Z : modelsZF E) (ho : leastInductive E o) (L : D.Laws)
    (g : ℕ → ℕ) (n : ℕ) :
    ∃ f, finiteSeq E o (η n) f ∧ Reads D f (n,g) := by
  suffices ∃ f, finiteSeq E o (η n) f ∧ ∀ i < n, graphValue E f (η i) (η (g i)) by
    obtain ⟨f,h,k⟩ := this
    exact ⟨f,h,readsOf L h g k⟩
  induction n with
  | zero =>
    have z : voidSet E (η 0) := L.empty
    exact ⟨η 0,⟨⟨⟨fun i => ⟨fun h => (z i h).elim,by
      rintro ⟨_,p,h,_⟩; exact (z p h).elim⟩,fun i h => (z i h).elim⟩,
      fun i h => (z i h).elim⟩,by rintro _ _ ⟨p,h,_⟩; exact (z p h).elim⟩,
      fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    obtain ⟨f,h,k⟩ := ih
    obtain ⟨b,⟨app,hb⟩,_⟩ := ((finiteSequences E Z o ho o).2 (η n)
      (D.ops.num n).property).2 f h |>.2.2 (η (g n)) (D.ops.num _).property
        (η (n+1)) (L.next _)
    refine ⟨b,hb,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact valSub (fun z hz => (app z).mpr (.inl hz)) (k i hi)
    · obtain ⟨p,hp,_⟩ := pairExists E Z (η i) (η (g i))
      exact ⟨p,(app p).mpr (.inr hp),hp⟩


theorem standard (Z : modelsZF E) (ho : leastInductive E o) (L : D.Laws)
    (rep : D.represents canonical) (onto : Function.Surjective D.ops.num)
    (p : Ar α β) (t r : γ) (v : α → γ) (w : β → γ) (s : γ → M) (hs : s t = o)
    (a : α → ℕ) (b : β → Hist) (hv : ∀ i, s (v i) = η (a i))
    (hw : ∀ j, Reads D (s (w j)) (b j)) :
    Core.satisfies E (p.form t r v w) s ↔ p.run {i | E (η i) (s r)} a b := by
  have cover (x : M) (hx : E x o) : ∃ i, η i = x := by
    obtain ⟨i,e⟩ := onto ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val e⟩
  have inj : Function.Injective (num D) := fun _ _ e => L.inject (Subtype.ext e)
  induction p generalizing γ with
  | zero i =>
    rw [Ar.form,sat_empty,hv,Ar.run]
    exact ⟨fun h => inj (voidEq Z h L.empty),fun e => e.symm ▸ (show voidSet E (η 0) from L.empty)⟩
  | succ i j =>
    rw [Ar.form,Compiler.sat_succ,hv,hv,Ar.run]
    exact ⟨fun h => inj (nextEq Z h (L.next _)),fun e => by rw [e]; exact L.next _⟩
  | pair i j k =>
    rw [Ar.form,pairNReal,hs,hv,hv,hv,Ar.run,← inj.eq_iff]
    unfold num
    rw [← L.standardPair]
    exact rep .pair _ _ (D.ops.num (a i)) _
  | lt i j =>
    simp only [Ar.form,memClause,hv,Ar.run]
    exact L.lt_num _ _
  | bit i => simp only [Ar.form,memClause,hv,Ar.run,Set.mem_ofPred_eq]
  | read f i j => rw [Ar.form,sat_eval,hv,hv,Ar.run]; exact hw _ _ _
  | neg p ih => rw [Ar.form,sat_not,Ar.run]; exact not_congr (ih t r v w s hs a b hv hw)
  | conj p q h k =>
    rw [Ar.form,sat_inf,Ar.run]; exact and_congr (h t r v w s hs a b hv hw) (k t r v w s hs a b hv hw)
  | ex p ih =>
    rw [Ar.form,sat_bex,hs,Ar.run]
    have step (i : ℕ) := ih (some t) (some r) (Option.map v) (some ∘ w) (push (η i) s)
      hs (push i a) b (by rintro (_|j); exact rfl; exact hv j) hw
    constructor
    · rintro ⟨x,h,k⟩
      obtain ⟨i,rfl⟩ := cover _ h
      exact ⟨i,(step i).mp k⟩
    · rintro ⟨i,h⟩; exact ⟨η i,(D.ops.num i).property,(step i).mpr h⟩
  | hist n p ih =>
    simp only [Ar.form,sat_inf,memClause,hs,hv,sat_ex,seqSpec,Option.elim,Ar.run]
    have step (x : M) (g : ℕ → ℕ) (h : Reads D x (a n,g)) :=
      ih (some t) (some r) (some ∘ v) (Option.map w) (push x s) hs a (push (a n,g) b)
        hv (by rintro (_|j); exact h; exact hw j)
    constructor
    · rintro ⟨_,x,h,k⟩
      have vals (i : ℕ) : ∃ j, i < a n → graphValue E x (η i) (η j) := by
        by_cases hi : i < a n
        · obtain ⟨y,hy⟩ := (h.1.1.1 _).mp ((L.lt_num i _).mpr hi)
          obtain ⟨j,rfl⟩ := cover _ (h.2 _ _ hy)
          exact ⟨j,fun _ => hy⟩
        · exact ⟨0,fun e => (hi e).elim⟩
      choose g hg using vals
      exact ⟨g,(step x g (readsOf L h g hg)).mp k⟩
    · rintro ⟨g,h⟩
      obtain ⟨x,hx,j⟩ := writeHist Z ho L g (a n)
      exact ⟨(D.ops.num _).property,x,hx,(step x g j).mpr h⟩


def Rep (f : ℕ → ℕ) :=
  ∀ (α β : Type) (x y : α), ∃ p : Ar α β, ∀ r v w, p.run r v w ↔ v y = f (v x)

private def iter (f g : ℕ → ℕ) (z : ℕ) : ℕ → ℕ
  | 0 => f z
  | n+1 => g (Nat.pair z (Nat.pair n (iter f g z n)))

open Ar
private theorem steps {g : ℕ → ℕ} (G : Rep g) (z i : α) (h : β) :
    ∃ p : Ar α β, ∀ r v w, p.run r v w ↔
      v i < (w h).1 ∧ v i + 1 < (w h).1 ∧
      (w h).2 (v i + 1) = g (Nat.pair (v z) (Nat.pair (v i) ((w h).2 (v i)))) := by
  -- Bind the old value, next index, new value and the two pair codes.
  obtain ⟨p,hp⟩ := G (Option (Option (Option (Option (Option α))))) β b0 b2
  refine ⟨.ex (.conj (.read h (some i) b0)
    (.ex (.conj (.succ (u2 i) b0)
      (.ex (.conj (.read h b1 b0)
        (.ex (.conj (.pair (u4 i) b3 b0)
          (.ex (.conj (.pair (some (u4 z)) b1 b0) p))))))))),?_⟩
  intro r v w
  simp only [Ar.run,hp,push,Option.elim]
  simp

private theorem iteration {f g : ℕ → ℕ} (F : Rep f) (G : Rep g) (z n y : α) (β : Type) :
    ∃ p : Ar α β, ∀ r v w, p.run r v w ↔ v y = iter f g (v z) (v n) := by
  obtain ⟨p,hp⟩ := F (Option (Option (Option α))) (Option β) (u3 z) b0
  obtain ⟨q,hq⟩ := steps G (u3 z) b0 (none : Option β)
  refine ⟨.ex (.conj (.succ (some n) b0) (.hist b0
    (.ex (.conj (.zero b0) (.conj
      (.ex (.conj (.read b0 b1 b0) p))
      (.conj (.read b0 (u2 n) (u2 y))
        (.neg (.ex (.conj (.lt b0 (u3 n)) (.neg q)))))))))),?_⟩
  intro r v w
  simp only [Ar.run,hp,hq,push,Option.elim]
  simp only [exists_eq_left, Nat.zero_lt_succ, Nat.lt_succ_self, true_and,
    and_assoc, not_exists, not_and]
  constructor
  · rintro ⟨l,h0,hy,hl⟩
    have eq (j : ℕ) (hj : j ≤ v n) : l j = iter f g (v z) j := by
      induction j with
      | zero => exact h0
      | succ j ih =>
        rw [iter,← ih (by omega)]
        by_contra e
        exact hl j hj (fun _ _ => e)
    exact hy.trans (eq _ le_rfl)
  · intro h
    exact ⟨iter f g (v z),rfl,h,fun j hj bad => bad (by omega) (by omega) rfl⟩

theorem represent {f : ℕ → ℕ} (h : Nat.Primrec f) : Rep f := by
  induction h with
  | zero => exact fun _ _ _ y => ⟨.zero y,fun _ _ _ => Iff.rfl⟩
  | succ => exact fun _ _ x y => ⟨.succ x y,fun _ _ _ => Iff.rfl⟩
  | left =>
    intro a b x y
    refine ⟨.ex (.pair (some y) b0 (some x)),fun r v w => ?_⟩
    simp only [Ar.run,push,Option.elim]
    constructor
    · rintro ⟨j,e⟩; rw [e,Nat.unpair_pair]
    · intro h; exact ⟨(v x).unpair.2,by rw [h,Nat.pair_unpair]⟩
  | right =>
    intro a b x y
    refine ⟨.ex (.pair b0 (some y) (some x)),fun r v w => ?_⟩
    simp only [Ar.run,push,Option.elim]
    constructor
    · rintro ⟨j,e⟩; rw [e,Nat.unpair_pair]
    · intro h; exact ⟨(v x).unpair.1,by rw [h,Nat.pair_unpair]⟩
  | pair _ _ F G =>
    intro a b x y
    obtain ⟨p,hp⟩ := F (Option a) b (some x) b0
    obtain ⟨q,hq⟩ := G (Option (Option a)) b (u2 x) b0
    refine ⟨.ex (.conj p (.ex (.conj q (.pair b1 b0 (u2 y))))),fun r v w => ?_⟩
    simp [Ar.run,hp,hq,push,u2]
  | comp _ _ F G =>
    intro a b x y
    obtain ⟨p,hp⟩ := G (Option a) b (some x) b0
    obtain ⟨q,hq⟩ := F (Option a) b b0 (some y)
    refine ⟨.ex (.conj p q),fun r v w => ?_⟩
    simp [Ar.run,hp,hq,push]
  | @prec f g _ _ F G =>
    intro a b x y
    obtain ⟨p,hp⟩ := iteration F G b1 b0 (u2 y) b
    refine ⟨.ex (.ex (.conj (.pair b1 b0 (u2 x)) p)),fun r v w => ?_⟩
    simp only [Ar.run,hp,push,Option.elim]
    have eq (z n : ℕ) : iter f g z n = Nat.rec (f z)
        (fun j u => g (Nat.pair z (Nat.pair j u))) n := by
      induction n <;> simp [iter, *]
    constructor
    · rintro ⟨z,n,e,h⟩
      rw [e,Nat.unpaired,Nat.unpair_pair]
      exact h.trans (eq z n)
    · intro h
      exact ⟨_,_,(Nat.pair_unpair (v x)).symm,h.trans (eq _ _).symm⟩


open Oracle
private theorem boolTest {f : ℕ → Bool} (h : Primrec f) (x : α) (β : Type) :
    ∃ p : Ar α β, ∀ r v w, p.run r v w ↔ f (v x) = true := by
  obtain ⟨p,hp⟩ := represent (Primrec.nat_iff.mp ((Primrec.dom_bool Bool.toNat).comp h))
    (Option α) β (some x) b0
  refine ⟨.ex (.conj p (.neg (.zero b0))),fun r v w => ?_⟩
  simp [Ar.run,hp,push]

private theorem logTest (t q : α) (β : Type) (b : Bool) :
    ∃ p : Ar α β, ∀ r v w, p.run r v w ↔ (v q,b) ∈ (decodeTranscript (v t)).2 := by
  let test (z : ℕ) := decide ((decodeTranscript z.unpair.1).2[z.unpair.2.unpair.1]? =
      some (z.unpair.2.unpair.2,b))
  have h : Primrec test := by
    have l := Primrec.snd.comp (primitive.2.1.comp (Primrec.fst.comp Primrec.unpair))
    have ij := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
    exact (Primrec.eq.comp (Primrec.list_getElem?.comp l (Primrec.fst.comp ij))
      (Primrec.option_some.comp ((Primrec.snd.comp ij).pair (.const b)))).decide
  obtain ⟨p,hp⟩ := boolTest h (b0 : Option (Option (Option α))) β
  refine ⟨.ex (.ex (.conj (.pair b1 (u2 q) b0)
    (.ex (.conj (.pair (u3 t) b1 b0) p)))),fun r v w => ?_⟩
  simp [Ar.run,hp,push,test,u3,u2,List.mem_iff_getElem?]

private theorem checkTest (e : ℕ) (x t : α) (β : Type) :
    ∃ p : Ar α β, ∀ r v w, p.run r v w ↔
      verify e (v x) (decodeTranscript (v t)).1 (decodeTranscript (v t)).2 1 = true := by
  let test (z : ℕ) := verify e z.unpair.1 (decodeTranscript z.unpair.2).1
    (decodeTranscript z.unpair.2).2 1
  have h : Primrec test := by
    have a := primitive.2.1.comp (Primrec.snd.comp Primrec.unpair)
    exact primitive.2.2.2.comp (.pair (.const e) ((Primrec.fst.comp Primrec.unpair).pair
      ((Primrec.fst.comp a).pair ((Primrec.snd.comp a).pair (.const 1)))))
  obtain ⟨p,hp⟩ := boolTest h (b0 : Option α) β
  refine ⟨.ex (.conj (.pair (some x) (some t) b0) p),fun r v w => ?_⟩
  simp [Ar.run,hp,push,test]

private theorem goodLog (t : α) (β : Type) :
    ∃ p : Ar α β, ∀ r v w, p.run r v w ↔
      agrees (full r) (decodeTranscript (v t)).2 := by
  obtain ⟨p,hp⟩ := logTest (some t) b0 β true
  obtain ⟨q,hq⟩ := logTest (some t) b0 β false
  refine ⟨.conj (.neg (.ex (.conj p (.neg (.bit b0)))))
    (.neg (.ex (.conj q (.bit b0)))),fun r v w => ?_⟩
  simp only [Ar.run,hp,hq,push,Option.elim,not_exists,not_and,not_not]
  constructor
  · rintro ⟨a,b⟩ ⟨i,_|_⟩ h
    · simp [full,Oracle.bit,b i h]
    · simp [full,Oracle.bit,a i h]
  · intro h
    constructor
    · intro i hi; simpa [full,Oracle.bit] using h (i,true) hi
    · intro i hi; simpa [full,Oracle.bit] using h (i,false) hi

theorem program (e : ℕ) :
    ∃ p : Ar Unit Empty, ∀ r i, p.run r (fun _ => i) Empty.elim ↔ 1 ∈ phi e r i := by
  obtain ⟨p,hp⟩ := checkTest e (some ()) b0 Empty
  obtain ⟨q,hq⟩ := goodLog (b0 : Option Unit) Empty
  refine ⟨.ex (.conj p q),fun r i => ?_⟩
  simp only [Ar.run,hp,hq,push,Option.elim,phi,exactness.2.2]
  constructor
  · rintro ⟨t,h,k⟩; exact ⟨_,_,h,k⟩
  · rintro ⟨s,l,h,k⟩
    exact ⟨transcriptCode s l,by rw [decode_code_log]; exact h,by rw [decode_code_log]; exact k⟩


noncomputable def compiled (e : ℕ) : Form (Option (Fin 2)) :=
  (program e).choose.form (some 0) (some 1) (fun _ => none) Empty.elim

def Table (E : M → M → Prop) (o r : M) (e : ℕ) (d : M) :=
  ∀ i, E i d ↔ E i o ∧ Core.satisfies E (compiled e) (fun j => j.elim i ![o,r])

theorem build (H : SetTheory.models E Core.ZFC) (ho : leastInductive E o)
    {S : Set M} (I : Core.innerModel E Core.ZFC S) (hr : r ∈ S) (e : ℕ) :
    ∃ d ∈ S, Table E o r e d := by
  let _ : Nonempty S := ⟨⟨r,hr⟩⟩
  have Z := forget H
  have W := forget (E := sub E S) I.2.2
  have down : Down E S := I.1
  obtain ⟨O,⟨hO,_⟩,_⟩ := omegaExists _ W
  have up := omegaUp Z down hO (fun n hn => ((omegaOrder _ W O hO).2 n hn).2.2.1)
  have eq : o = O.val := extSet Z (fun t => ⟨ho.2 _ up.1 t,up.2 _ ho.1 t⟩)
  subst o
  let R : S := ⟨r,hr⟩
  obtain ⟨d,hd,_⟩ := exactSubset _ W (compiled e) ![O,R] O
  refine ⟨d.val,d.property,fun i => ?_⟩
  by_cases hi : E i O.val
  · let X : S := ⟨i,down _ _ hi O.property⟩
    have a := absolute Z W down hO (program e).choose (some (0 : Fin 2)) (some 1)
      (fun _ => none) Empty.elim (push X ![O,R]) rfl
    have eqv : Subtype.val ∘ push X ![O,R] = push i ![O.val,r] := by
      funext j
      cases j with
      | none => rfl
      | some k => fin_cases k <;> rfl
    rw [eqv] at a
    exact (hd X).trans (and_congr Iff.rfl a)
  · exact iff_of_false (fun h => hi (((hd ⟨i,down _ _ h d.property⟩).mp h).1))
      (fun h => hi h.1)

def traceOf (D : Machine E o) (r : M) : Set ℕ := {i | E (num D i) r}

theorem correct (Z : modelsZF E) (ho : leastInductive E o) (L : D.Laws)
    (rep : D.represents canonical) (onto : Function.Surjective D.ops.num)
    (r : M) (e : ℕ) (d : M) (h : Table E o r e d) (i : ℕ) :
    i ∈ traceOf D d ↔ 1 ∈ phi e (traceOf D r) i := by
  have a := standard Z ho L rep onto (program e).choose (some (0 : Fin 2)) (some 1)
    (fun _ => none) Empty.elim (push (η i) ![o,r]) rfl
    (fun _ => i) Empty.elim (fun _ => rfl) (fun j => nomatch j)
  exact (h (η i)).trans ((and_iff_right (D.ops.num i).property).trans
    (a.trans ((program e).choose_spec (traceOf D r) i)))

end OracleCoding
open OracleCoding

theorem recursive : Expected.recursive.{u} := by
  obtain ⟨P,_,_,_,_,construction⟩ := PC2D1.FND06.Constructible.construction.{u}
  refine ⟨P,compiled,?_⟩
  intro M _ E H o ho
  obtain ⟨machines,levels⟩ := (construction E (forget H)).2.2 o ho
  refine ⟨machines,?_⟩
  intro r hr
  obtain ⟨laws,model,mem,_⟩ := levels r hr
  have dich := inner E H o ho _ model
  refine ⟨laws,mem,?_,?_⟩
  · intro e
    obtain ⟨d,hd,t⟩ := build H ho model mem e
    exact ⟨d,hd,t,dich d hd⟩
  intro D L rep onto
  have c := correct (forget H) ho L rep onto r
  refine ⟨c,?_⟩
  intro A hA
  obtain ⟨B,⟨e,he⟩,hB⟩ := (RankSearch.faithful (some (traceOf D r)) A).mp hA
  obtain ⟨d,hd,t⟩ := build H ho model mem e
  have eq : traceOf D d = B := by
    ext i
    rw [c e d t i]
    have m : Oracle.characteristic B i ∈ Oracle.phi e (traceOf D r) i := he i
    have a : Oracle.characteristic B i = 1 ↔ i ∈ B := by
      simp [Oracle.characteristic,Oracle.bit]
    exact ⟨fun h => a.mp (Part.mem_unique m h),fun h => (a.mpr h) ▸ m⟩
  refine ⟨e,d,t,hd,?_,RankSearch.agreement E H o ho D L rep onto d,
    dich d hd _ (fun _ => Iff.rfl)⟩
  rw [← eq] at hB
  exact hB

end PC2D1.FND06.Mansfield

