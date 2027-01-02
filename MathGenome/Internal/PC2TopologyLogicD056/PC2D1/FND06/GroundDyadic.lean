import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GroundDyadic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.AbsoluteTree
import Batteries.Tactic.OpenPrivate
universe u
namespace PC2D1.FND06.GroundDyadic
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open Core.Recursion FirstOrder.Language
open PC2D1.FND06.GroundCodes
open JointFoundations.FND02.Codes JointFoundations.FND02.Codes.Grid Core.Truth
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "s2" x:max => some (some (x))
local notation "s3" x:max => some (some (some (x)))
local notation "s4" x:max => some (some (some (some (x))))
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut restrOn valSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private indBy closeZero closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private two unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private restrOfSub nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {M : Type u} {E : M → M → Prop} {α : Type}
variable {o a U V n k m b : M}
section
variable [Nonempty M]
private theorem appendReal {α : Type} (v : α → M) (h n a g : α) :
    Core.satisfies E (appendForm h n a g) v ↔ appended E (v h) (v n) (v a) (v g) := by
  simp only [appendForm,sat_all,sat_iff,sat_or,memClause,sat_pair,Option.elim,appended]
private theorem subReal (v : α → M) (s t : α) :
    Core.satisfies E (Core.subset s t) v ↔ incl E (v s) (v t) := by
  simp only [Core.subset,Core.ball,sat_all,sat_imp,memClause,Option.elim,incl]
private theorem cpReal (v : α → M) (a n k U p : α) :
    Core.satisfies E (cpF a n k U p) v ↔ Copies E (v a) (v n)
      (fun t => finiteSeq E (v a) (v k) t ∧ Inside E (v U) t) (v p) := by
  simp only [cpF,sat_ex,sat_inf,seqSpec,insideF,sat_bex,subReal,sat_pair,
    Option.elim,Copies,Inside]

private theorem countReal (v : α → M) (a n k U : α) :
    Core.satisfies E (countF a n k U) v ↔ Fits E
      (Copies E (v a) (v n) (fun t => finiteSeq E (v a) (v k) t ∧ Inside E (v U) t))
      (finiteSeq E (v a) (v k)) := by
  simp only [countF,sat_ex,sat_inf,sat_all,sat_imp,cpReal,seqSpec,sat_eval,sat_eq,Option.elim,Fits]

theorem massReal {M : Type u} [Nonempty M] {E : M → M → Prop} {α : Type}
    (v : α → M) (o a U n : α) :
    Core.satisfies E (massForm o a U n) v ↔ MassBound E (v o) (v a) (v U) (v n) := by
  simp only [massForm,Core.ball,sat_all,sat_imp,memClause,countReal,Option.elim,MassBound]
end
private theorem fitsOfInjection {X Y : M} {P Q : M → Prop}
    (hX : ∀ x, E x X ↔ P x) (hY : ∀ y, E y Y ↔ Q y) (h : injectsInto E X Y) :
    Fits E P Q := by
  obtain ⟨f,hf,r,u⟩ := h
  refine ⟨f,?_,fun x y z _ _ => u x y z⟩
  intro x hx
  obtain ⟨y,v⟩ := (hf.1.1 x).mp ((hX x).mpr hx)
  exact ⟨y,(hY y).mp (r _ _ v),v⟩

theorem compareFits {M : Type u} [Nonempty M] {E : M → M → Prop}
    (H : SetTheory.models E Core.ZFC)
    {P Q : M → Prop} {X Y : M} (hX : ∀ x, E x X ↔ P x) (hY : ∀ y, E y Y ↔ Q y) :
    Fits E P Q ∨ Fits E Q P := by
  have Z : modelsZF E := fun σ p => H σ (Set.mem_insert_of_mem _ p)
  have ac := H _ (Set.mem_insert _ _)
  obtain ⟨m,⟨hm,_⟩,_⟩ := cardinalExists E Z ac X
  obtain ⟨n,⟨hn,_⟩,_⟩ := cardinalExists E Z ac Y
  rcases (ordinalComparison E Z m n hm.1 hn.1).1 with e|e|e
  · exact .inl (fitsOfInjection hX hY ((cardinalComparison E Z X Y m n hm hn).1.mpr (.inl e)))
  · exact .inl (fitsOfInjection hX hY ((cardinalComparison E Z X Y m n hm hn).1.mpr (.inr e)))
  · exact .inr (fitsOfInjection hY hX ((cardinalComparison E Z Y X n m hn hm).1.mpr (.inl e)))

theorem thinLevel [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (thin : ¬ Thick E o a U) (hn : E n o) :
    ∃ k, E k o ∧ Fits E
      (Copies E a n (fun t => finiteSeq E a k t ∧ ¬ Inside E U t)) (finiteSeq E a k) := by
  have Z : modelsZF E := fun σ p => H σ (Set.mem_insert_of_mem _ p)
  have fail := mt (fun h => show Thick E o a U from ⟨n,hn,h⟩) thin
  push Not at fail
  obtain ⟨k,hk,h⟩ := fail
  obtain ⟨X,hX,_⟩ := ((finiteSequences E Z o ho a).2 n hn).1
  obtain ⟨Y,hY,_⟩ := ((finiteSequences E Z o ho a).2 k hk).1
  obtain ⟨B,hB⟩ := cut Z Y (fun t => ¬ Inside E U t) (k := 1)
    (insideF (some 0) v0).not ![U] (by
      intro t
      simp only [sat_not,insideF,sat_bex,subReal,Option.elim,Inside]
      rfl)
  obtain ⟨P,hP,_⟩ := existsProduct E Z X B
  have t (p) : E p P ↔ Copies E a n (fun t => finiteSeq E a k t ∧ ¬ Inside E U t) p := by
    rw [hP p]
    simp only [hX,hB,hY,Copies]
  exact ⟨k,hk,(compareFits H t hY).resolve_right h⟩

section
variable [Nonempty M] (Z : modelsZF E)
include Z

private theorem unsnoc {x y i j c d r : M} (s : nextSet E i j)
    (hx : finiteSeq E a i x) (hy : finiteSeq E a i y) (hr : finiteSeq E a j r)
    (p : appended E x i c r) (q : appended E y i d r) : x = y ∧ c = d := by
  obtain ⟨u,hu,_⟩ := pairExists E Z i c
  obtain ⟨v,hv,_⟩ := pairExists E Z i d
  exact ⟨(existsRestriction E Z r i).unique
    (restrOfSub Z hr.1 hx.1 fun t h => (p t).mpr (.inl h))
    (restrOfSub Z hr.1 hy.1 fun t h => (q t).mpr (.inl h)),
    (hr.1.1.2 i ((s i).mpr (.inr rfl))).unique
      ⟨u,(p u).mpr (.inr hu),hu⟩ ⟨v,(q v).mpr (.inr hv),hv⟩⟩

private theorem hitSet (ho : leastInductive E o) (hk : E k o) (a U : M) :
    ∃ B, ∀ t, E t B ↔ finiteSeq E a k t ∧ Inside E U t := by
  obtain ⟨Y,hY,_⟩ := ((finiteSequences E Z o ho a).2 k hk).1
  obtain ⟨B,hB⟩ := cut Z Y (Inside E U) (k := 1) (insideF (some 0) v0) ![U] (by
    intro t
    simp only [insideF,sat_bex,subReal,Option.elim,Inside]
    rfl)
  exact ⟨B,fun t => (hB t).trans (and_congr_left' (hY t))⟩

private theorem matchLevel (ho : leastInductive E o) (hn : E n o) (hk : E k o)
    (R : M → M → Prop) {l : ℕ} (p : BinaryForm (Fin l)) (v : Fin l → M)
    (real : ∀ x y, instanceRel E p v x y ↔ R x y)
    (total : ∀ s, finiteSeq E a n s → ∀ t, finiteSeq E a k t → Inside E U t →
      ∀ x, kuratowski E s t x → ∃ y, finiteSeq E a k y ∧ R x y)
    (inj : ∀ x z y, finiteSeq E a k y → R x y → R z y → x = z) :
    Fits E (Copies E a n (fun t => finiteSeq E a k t ∧ Inside E U t)) (finiteSeq E a k) := by
  obtain ⟨X,hX,_⟩ := ((finiteSequences E Z o ho a).2 n hn).1
  obtain ⟨Y,hY,_⟩ := ((finiteSequences E Z o ho a).2 k hk).1
  obtain ⟨P,hP,_⟩ := existsProduct E Z X Y
  obtain ⟨g,_,hg⟩ := relationOf Z P Y R p v real
  refine ⟨g,?_,?_⟩
  · rintro x ⟨s,hs,t,⟨ht,h⟩,e⟩
    obtain ⟨y,hy,r⟩ := total s hs t ht h x e
    exact ⟨y,hy,(hg x y).mpr ⟨(hP x).mpr ⟨s,(hX s).mpr hs,t,(hY t).mpr ht,e⟩,
      (hY y).mpr hy,r⟩⟩
  · intro x z y _ _ h q
    exact inj x z y ((hY y).mp ((hg x y).mp h).2.1) ((hg x y).mp h).2.2 ((hg z y).mp q).2.2
end

/-- Extend the input word and its matched output with the same bit. -/
private def extendRel (F : M → M → Prop) (a n i U f x y : M) :=
  ∃ s, finiteSeq F a n s ∧ ∃ t, finiteSeq F a i t ∧ Inside F U t ∧
    ∃ c, (∃ u, appended F t i c u ∧ kuratowski F s u x) ∧
      ∃ r, finiteSeq F a i r ∧ appended F r i c y ∧
        ∃ p, kuratowski F s t p ∧ graphValue F f p r

private def extendF (a n i U f x y : α) :=
  Core.exist (seqForm (some a) (some n) v0 ⊓ Core.exist
    (seqForm (s2 a) (s2 i) v0 ⊓ (insideF (s2 U) v0 ⊓ Core.exist
      (Core.exist (appendForm v2 (s4 i) v1 v0 ⊓ Core.pair v3 v0 (s4 x)) ⊓
       Core.exist (seqForm (s4 a) (s4 i) v0 ⊓ (appendForm v0 (s4 i) v1 (s4 y) ⊓
         Core.exist (Core.pair (some v3) v3 v0 ⊓ Core.eval (some (s4 f)) v0 v1)))))))

private theorem extendLevel [Nonempty M] (Z : modelsZF E) (ho : leastInductive E o)
    (hn : E n o) {i j : M} (hi : E i o) (ij : nextSet E i j)
    (back : ∀ t, finiteSeq E a i t → ∀ c u, appended E t i c u → Inside E U u → Inside E U t)
    (h : Fits E (Copies E a n (fun t => finiteSeq E a i t ∧ Inside E U t)) (finiteSeq E a i)) :
    Fits E (Copies E a n (fun t => finiteSeq E a j t ∧ Inside E U t)) (finiteSeq E a j) := by
  obtain ⟨f,total,inj⟩ := h
  refine matchLevel Z ho hn (closeNext Z ho.1 hi ij) (extendRel E a n i U f)
    (l := 5) (extendF (s2 0) (s2 1) (s2 2) (s2 3) (s2 4) v1 v0) ![a,n,i,U,f] ?_ ?_ ?_
  · intro x y
    simp only [instanceRel,extendF,sat_ex,sat_inf,seqSpec,insideF,sat_bex,subReal,
      appendReal,sat_pair,sat_eval,Option.elim,extendRel,Inside]
    rfl
  · intro s hs u hu hit x hx
    obtain ⟨t,c,ht,hc,w⟩ := splitLast Z ho hi ij hu
    have ht' := back t ht c u w hit
    obtain ⟨p,hp,_⟩ := pairExists E Z s t
    obtain ⟨r,hr,e⟩ := total p ⟨s,hs,t,⟨ht,ht'⟩,hp⟩
    obtain ⟨y,⟨q,hy⟩,_⟩ := (((finiteSequences E Z o ho a).2 i hi).2 r hr).2.2 c hc j ij
    exact ⟨y,hy,s,hs,t,ht,ht',c,⟨u,w,hx⟩,r,hr,q,p,hp,e⟩
  · rintro x z y hy ⟨s,hs,t,ht,h,c,⟨u,w,hx⟩,r,hr,q,p,hp,e⟩
      ⟨s',hs',t',ht',h',c',⟨u',w',hz⟩,r',hr',q',p',hp',e'⟩
    obtain ⟨rfl,rfl⟩ := unsnoc Z ij hr hr' hy q q'
    have ep := inj p p' r ⟨s,hs,t,⟨ht,h⟩,hp⟩ ⟨s',hs',t',⟨ht',h'⟩,hp'⟩ e e'
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ hp hp').mp ep
    have eu : u = u' := extSet Z fun l => (w l).trans (w' l).symm
    exact (pairEquality E Z _ _ _ _ _ _ hx hz).mpr ⟨rfl,eu⟩

/-- An estimate on the strings of a single level gives the open-table
estimate at every depth. The induction predicate is the formula countF. -/
theorem liftBound {M : Type u} [Nonempty M] {E : M → M → Prop} {o a U n k : M}
    (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (hn : E n o) (hk : E k o)
    (level : ∀ x, E x U → finiteSeq E a k x)
    (bound : Fits E (Copies E a n (fun x => E x U)) (finiteSeq E a k)) :
    MassBound E o a U n := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  let P := fun j => Fits E (Copies E a n (fun t => finiteSeq E a j t ∧ Inside E U t))
    (finiteSeq E a j)
  have ord := (omegaOrder E Z o ho).2
  have early (j) (hj : E j o) (notLater : ¬ E k j) : P j := by
    have eq (t) (ht : finiteSeq E a j t) (hit : Inside E U t) : j = k ∧ E t U := by
      obtain ⟨u,hu,l⟩ := hit
      have w := level u hu
      rcases (ord k hk).2.2.2.1 j hj with e|rfl|e
      · obtain ⟨y,v⟩ := (w.1.1.1 j).mp e
        exact ((ord j hj).2.1 ((ht.1.1.1 j).mpr ⟨y,valSub l v⟩)).elim
      · have ut := (existsRestriction E Z t j).unique (restrOfSub Z ht.1 w.1 l)
          (restrOfSub Z ht.1 ht.1 fun _ h => h)
        exact ⟨rfl,ut ▸ hu⟩
      · exact (notLater e).elim
    unfold P
    by_cases e : j = k
    · subst j
      have sub (x) (h : Copies E a n (fun t => finiteSeq E a k t ∧ Inside E U t) x) :
          Copies E a n (fun t => E t U) x := by
        obtain ⟨s,hs,t,⟨ht,hit⟩,p⟩ := h
        exact ⟨s,hs,t,(eq t ht hit).2,p⟩
      obtain ⟨f,hf,inj⟩ := bound
      exact ⟨f,fun x hx => hf x (sub x hx), fun x z y hx hz => inj x z y (sub x hx) (sub z hz)⟩
    · have noneHit (t) (h : finiteSeq E a j t ∧ Inside E U t) : False :=
        e (eq t h.1 h.2).1
      refine ⟨U,?_,?_⟩
      · rintro x ⟨_,_,t,h,_⟩
        exact (noneHit t h).elim
      · rintro x z y ⟨_,_,t,h,_⟩
        exact (noneHit t h).elim
  refine indBy Z ho P (k := 3) (countF (some 0) (some 1) v0 (some 2)) ![a,n,U] ?_
    (fun z hz => early z (closeZero Z ho.1 hz) (hz k)) ?_
  · intro j
    exact countReal (fun i : Option (Fin 3) => i.elim j ![a,n,U]) (some 0) (some 1) v0 (some 2)
  · intro i j hi ij ih
    by_cases h : E k j
    · have sub : incl E k i := ((ij k).mp h).elim ((ord i hi).1 k) (fun e => e ▸ fun _ q => q)
      refine extendLevel Z ho hn hi ij ?_ ih
      rintro t ht c u w ⟨r,hr,l⟩
      refine ⟨r,hr,?_⟩
      intro z hz
      rcases (w z).mp (l z hz) with v|v
      · exact v
      · have d := ((level r hr).1.1.1 i).mpr ⟨c,z,hz,v⟩
        exact ((ord i hi).2.1 (sub i d)).elim
    · exact early j (closeNext Z ho.1 hi ij) h

theorem thinCover {M : Type u} [Nonempty M] {E : M → M → Prop} {o a V n : M}
    (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (_hv : OpenTable E o a V) (thin : ¬ Thick E o a V) (hn : E n o) :
    ∃ W, OpenTable E o a W ∧ MassBound E o a W n ∧
      ∀ x, finiteSeq E a o x → ¬ Inside E V x → Inside E W x := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨k,hk,h⟩ := thinLevel H ho thin hn
  obtain ⟨Y,hY,_⟩ := ((finiteSequences E Z o ho a).2 k hk).1
  obtain ⟨B,hB⟩ := cut Z Y (fun t => ¬ Inside E V t) (k := 1)
    (insideF (some 0) v0).not ![V] (by
      intro t
      simp only [sat_not,insideF,sat_bex,subReal,Option.elim,Inside]
      rfl)
  have level (t) (ht : E t B) := (hY t).mp ((hB t).mp ht).1
  refine ⟨B,fun t ht => ⟨k,hk,level t ht⟩,liftBound H ho hn hk level ?_,?_⟩
  · simpa only [hB,hY] using h
  · intro x hx miss
    obtain ⟨s,r,_⟩ := existsRestriction E Z x k
    have l : incl E s x := fun z hz => ((r z).mp hz).1
    have w : finiteSeq E a k s := ⟨restrOn Z hx.1 ((omegaOrder E Z o ho).1 k hk) r,
      fun i y t => hx.2 i y (valSub l t)⟩
    refine ⟨s,(hB s).mpr ⟨(hY s).mpr w,?_⟩,l⟩
    rintro ⟨t,ht,p⟩
    exact miss ⟨t,ht,fun z hz => l z (p z hz)⟩

/-- The bit c indicates whether t was transported into B or was already in B. -/
private def tagRel (F : M → M → Prop) (A f z w t u c : M) :=
  (F t A ∧ graphValue F f t u ∧ c = z) ∨ (t = u ∧ c = w)

private def tagF (A f z w t u c : α) :=
  (Core.mem t A ⊓ (Core.eval f t u ⊓ Core.eq c z)) ⊔ (Core.eq t u ⊓ Core.eq c w)

private def mergeRel (F : M → M → Prop) (a n b A B f g z w x y : M) :=
  ∃ s, finiteSeq F a n s ∧ ∃ t, kuratowski F s t x ∧
    ∃ u, F u B ∧ ∃ c, tagRel F A f z w t u c ∧
      ∃ r, finiteSeq F a b r ∧ appended F s n c r ∧
        ∃ q, kuratowski F r u q ∧ graphValue F g q y

private def sendF (a n b g s c u y : α) :=
  Core.exist (seqForm (some a) (some b) v0 ⊓ (appendForm (some s) (some n) (some c) v0 ⊓
    Core.exist (Core.pair v1 (s2 u) v0 ⊓ Core.eval (s2 g) v0 (s2 y))))

private def mergeF (a n b A B f g z w x y : α) :=
  Core.exist (seqForm (some a) (some n) v0 ⊓ Core.exist (Core.pair v1 v0 (s2 x) ⊓
    Core.exist (Core.mem v0 (s3 B) ⊓ Core.exist
      (tagF (s4 A) (s4 f) (s4 z) (s4 w) v2 v1 v0 ⊓
        sendF (s4 a) (s4 n) (s4 b) (s4 g) v3 v0 v1 (s4 y)))))

private theorem mergeLevel [Nonempty M] (Z : modelsZF E) (ho : leastInductive E o)
    (ha : Two E a) (hn : E n o) (nb : nextSet E n b) (hk : E k o) {A B W : M}
    (cover : ∀ t, finiteSeq E a k t → Inside E W t → E t A ∨ E t B)
    (small : Fits E (fun t => E t A) (fun t => E t B))
    (large : Fits E (Copies E a b (fun t => E t B)) (finiteSeq E a k)) :
    Fits E (Copies E a n (fun t => finiteSeq E a k t ∧ Inside E W t)) (finiteSeq E a k) := by
  obtain ⟨z,hz,w,zw,wa⟩ := ha
  have ne : z ≠ w := fun e => hz z (e.symm ▸ (zw z).mpr (.inr rfl))
  have za := (wa z).mpr (.inl ((zw z).mpr (.inr rfl)))
  have wa' := (wa w).mpr (.inr rfl)
  obtain ⟨f,move,one⟩ := small
  obtain ⟨g,send,unique⟩ := large
  refine matchLevel Z ho hn hk (mergeRel E a n b A B f g z w) (l := 9)
    (mergeF (s2 0) (s2 1) (s2 2) (s2 3) (s2 4) (s2 5) (s2 6) (s2 7) (s2 8) v1 v0)
    ![a,n,b,A,B,f,g,z,w] ?_ ?_ ?_
  · intro x y
    simp only [instanceRel,mergeF,sendF,tagF,sat_ex,sat_inf,seqSpec,memClause,
      sat_or,sat_eq,appendReal,sat_pair,sat_eval,Option.elim,mergeRel,tagRel]
    rfl
  · intro s hs t ht h x hx
    have pick : ∃ u, E u B ∧ ∃ c, E c a ∧ tagRel E A f z w t u c := by
      rcases cover t ht h with l|r
      · obtain ⟨u,hu,e⟩ := move t l
        exact ⟨u,hu,z,za,.inl ⟨l,e,rfl⟩⟩
      · exact ⟨t,r,w,wa',.inr ⟨rfl,rfl⟩⟩
    obtain ⟨u,hu,c,hc,tag⟩ := pick
    obtain ⟨r,⟨ap,hr⟩,_⟩ := (((finiteSequences E Z o ho a).2 n hn).2 s hs).2.2 c hc b nb
    obtain ⟨q,hq,_⟩ := pairExists E Z r u
    obtain ⟨y,hy,e⟩ := send q ⟨r,hr,u,hu,hq⟩
    exact ⟨y,hy,s,hs,t,hx,u,hu,c,tag,r,hr,ap,q,hq,e⟩
  · rintro x x' y _ ⟨s,hs,t,hx,u,hu,c,tag,r,hr,ap,q,hq,e⟩
      ⟨s',hs',t',hx',u',hu',c',tag',r',hr',ap',q',hq',e'⟩
    have eq := unique q q' y ⟨r,hr,u,hu,hq⟩ ⟨r',hr',u',hu',hq'⟩ e e'
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ hq hq').mp eq
    obtain ⟨rfl,rfl⟩ := unsnoc Z nb hs hs' hr ap ap'
    refine (pairEquality E Z _ _ _ _ _ _ hx hx').mpr ⟨rfl,?_⟩
    rcases tag with ⟨l,p,d⟩|⟨l,d⟩ <;> rcases tag' with ⟨l',p',d'⟩|⟨l',d'⟩
    · exact one t t' u l l' p p'
    · exact (ne (d.symm.trans d')).elim
    · exact (ne (d'.symm.trans d)).elim
    · exact l.trans l'.symm

theorem unionBound {M : Type u} [Nonempty M] {E : M → M → Prop} {o a n b U V : M}
    (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a) (hn : E n o) (nb : nextSet E n b)
    (hu : OpenTable E o a U) (hv : OpenTable E o a V)
    (bu : MassBound E o a U b) (bv : MassBound E o a V b) :
    ∃ W, OpenTable E o a W ∧ MassBound E o a W n ∧
      ∀ x, finiteSeq E a o x → Inside E U x ∨ Inside E V x → Inside E W x := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨D,hD⟩ := two Z U V
  obtain ⟨W,hW⟩ := unionSet Z D
  have mem (t) : E t W ↔ E t U ∨ E t V := by
    rw [hW]
    constructor
    · rintro ⟨d,hd,e⟩
      rcases (hD d).mp hd with rfl|rfl
      · exact .inl e
      · exact .inr e
    · exact fun h => Or.elim h (fun e => ⟨U,(hD U).mpr (.inl rfl),e⟩)
        (fun e => ⟨V,(hD V).mpr (.inr rfl),e⟩)
  have hit (x) : Inside E W x ↔ Inside E U x ∨ Inside E V x := by
    simp only [Inside,mem,or_and_right,exists_or]
  refine ⟨W,fun t h => ((mem t).mp h).elim (hu t) (hv t),?_,fun x _ => (hit x).mpr⟩
  intro k hk
  obtain ⟨A,hA⟩ := hitSet Z ho hk a U
  obtain ⟨B,hB⟩ := hitSet Z ho hk a V
  rcases compareFits H (X := A) (Y := B) (P := fun t => E t A) (Q := fun t => E t B)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) with e|e
  · refine mergeLevel Z ho ha hn nb hk ?_ e ?_
    · intro t ht h
      exact ((hit t).mp h).imp (fun l => (hA t).mpr ⟨ht,l⟩) (fun l => (hB t).mpr ⟨ht,l⟩)
    · simpa only [hB] using bv k hk
  · refine mergeLevel Z ho ha hn nb hk ?_ e ?_
    · intro t ht h
      exact ((hit t).mp h).symm.imp (fun l => (hB t).mpr ⟨ht,l⟩) (fun l => (hA t).mpr ⟨ht,l⟩)
    · simpa only [hA] using bu k hk

end PC2D1.FND06.GroundDyadic
