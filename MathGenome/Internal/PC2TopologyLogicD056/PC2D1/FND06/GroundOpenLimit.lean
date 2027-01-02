import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GroundOpenLimit
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundDyadic
import Batteries.Tactic.OpenPrivate
universe u
namespace PC2D1.FND06.GroundOpenLimit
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
open PC2D1.FND06.GroundDyadic
open private fitsOfInjection subReal appendReal unsnoc countReal hitSet matchLevel from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundDyadic
local notation "s5" x:max => some (s4 x)
local notation "v4" => some v3
local notation "v5" => some v4
section
variable [Nonempty M]
private theorem pullAppend (H : modelsZF E) {o a i : M} (ho : leastInductive E o)
    (hi : E i o) (B R b : M) :
    ∃ r, ∀ x, finiteSeq E a i x → ∀ y, E y B →
      (graphValue E r x y ↔ ∃ z, appended E x i b z ∧ graphValue E R z y) := by
  obtain ⟨A,hA,_⟩ := ((finiteSequences E H o ho a).2 i hi).1
  let p : BinaryForm (Fin 3) :=
    Core.exist (appendForm v2 (s3 0) (s3 1) v0 ⊓ Core.eval (s3 2) v0 v1)
  obtain ⟨r,_,hr⟩ := relationOf H A B
    (fun x y => ∃ z, appended E x i b z ∧ graphValue E R z y) p ![i,b,R] (by
      intro x y
      simp only [instanceRel,p,sat_ex,sat_inf,appendReal,sat_eval,Option.elim]
      rfl)
  exact ⟨r,fun x hx y hy => (hr x y).trans (and_iff_right ((hA x).mpr hx) |>.trans
    (and_iff_right hy))⟩
end
private theorem flipRelation [Nonempty M] (H : modelsZF E) (A B f : M) :
    ∃ r, ∀ x y, graphValue E r x y ↔ E x A ∧ E y B ∧ graphValue E f y x := by
  obtain ⟨r,_,h⟩ := relationOf H A B (fun x y => graphValue E f y x) (k := 1)
    (Core.eval (s2 0) v0 v1) ![f] (by
      intro x y
      simp only [instanceRel,sat_eval,Option.elim]
      rfl)
  exact ⟨r,h⟩
section
variable [Nonempty M] (H : modelsZF E) (ho : leastInductive E o)
include H ho

theorem commonBound (hn : E n o) (hm : E m o) :
    ∃ k, E k o ∧ (E n k ∨ n = k) ∧ (E m k ∨ m = k) := by
  rcases ((omegaOrder E H o ho).2 m hm).2.2.2.1 n hn with h|h|h
  · exact ⟨m,hm,.inl h,.inr rfl⟩
  · exact ⟨m,hm,.inr h,.inr rfl⟩
  · exact ⟨n,hn,.inr rfl,.inl h⟩
end
open private dcReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private voidEq nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {o a k X R : M}

def LevelBound (F : M → M → Prop) (o a k : M) :=
  ∀ R, (∀ x, finiteSeq F a k x → ∀ i, F i o → graphValue F R x i →
    ∀ j, F j o → graphValue F R x j → i = j) →
      ∃ m, F m o ∧ ∀ x, finiteSeq F a k x → ∀ i, F i o → graphValue F R x i → F i m

private def boundF : Form (Option (Fin 2)) :=
  Core.univ ((Core.univ ((seqForm (s3 1) v2 v0).imp
    (Core.ball (s3 0) ((Core.eval v2 v1 v0).imp
      (Core.ball (s4 0) ((Core.eval v3 v2 v0).imp (Core.eq v1 v0))))))).imp
    (Core.bex (s2 0) (Core.univ ((seqForm (s4 1) v3 v0).imp
      (Core.ball (s4 0) ((Core.eval v3 v1 v0).imp (Core.mem v0 v2)))))))

section
variable [Nonempty M] (H : modelsZF E) (ho : leastInductive E o)
include H ho

theorem levelBound (ha : Two E a) : ∀ k, E k o → LevelBound E o a k := by
  refine indBy H ho (LevelBound E o a) boundF ![o,a] ?_ ?_ ?_
  · intro n
    simp only [boundF,sat_all,sat_imp,seqSpec,Core.ball,sat_bex,sat_eval,memClause,
      sat_eq,Option.elim,LevelBound]
    rfl
  · intro z hz R single
    have eq (x) (hx : finiteSeq E a z x) : x = z := extSet H fun t =>
      iff_of_false (fun ht => by
        obtain ⟨i,hi,_⟩ := hx.1.2 t ht
        exact hz i hi) (hz t)
    by_cases h : ∃ i, E i o ∧ graphValue E R z i
    · obtain ⟨i,hi,v⟩ := h
      obtain ⟨m,hm,s⟩ := ho.1.2 i hi
      refine ⟨m,hm,?_⟩
      intro x hx j hj w
      obtain rfl := (eq x hx).symm
      exact (s j).mpr (.inr (single _ hx j hj w i hi v))
    · refine ⟨z,closeZero H ho.1 hz,?_⟩
      intro x hx i hi t
      rw [eq x hx] at t
      exact (h ⟨i,hi,t⟩).elim
  · intro n m hn s ih R single
    have slice (b) (hb : E b a) : ∃ r, E r o ∧
        ∀ x, finiteSeq E a n x → ∀ y, appended E x n b y →
          ∀ i, E i o → graphValue E R y i → E i r := by
      obtain ⟨P,hP⟩ := pullAppend H (a := a) ho hn o R b
      have one (x) (hx : finiteSeq E a n x) (i) (hi : E i o) (v : graphValue E P x i)
          (j) (hj : E j o) (w : graphValue E P x j) : i = j := by
        obtain ⟨y,u,e⟩ := (hP x hx i hi).mp v
        obtain ⟨y',u',e'⟩ := (hP x hx j hj).mp w
        obtain ⟨t,⟨l,r⟩,_⟩ := ((finiteSequences E H o ho a).2 n hn).2 x hx |>.2.2 b hb m s
        rw [show y = t from extSet H fun z => (u z).trans (l z).symm] at e
        rw [show y' = t from extSet H fun z => (u' z).trans (l z).symm] at e'
        exact single t r i hi e j hj e'
      obtain ⟨r,hr,u⟩ := ih P one
      exact ⟨r,hr,fun x hx y t i hi v => u x hx i hi ((hP x hx i hi).mpr ⟨y,t,v⟩)⟩
    obtain ⟨z,hz,u,v,w⟩ := ha
    obtain ⟨p,hp,l⟩ := slice z ((w z).mpr (.inl ((v z).mpr (.inr rfl))))
    obtain ⟨q,hq,r⟩ := slice u ((w u).mpr (.inr rfl))
    obtain ⟨b,hb,e,t⟩ := commonBound H ho hp hq
    have sub (x) (h : E x b ∨ x = b) : incl E x b :=
      h.elim (((omegaOrder E H o ho).2 b hb).1 x) (fun eq j hj => eq ▸ hj)
    refine ⟨b,hb,?_⟩
    intro y hy i hi g
    obtain ⟨x,c,hx,hc,a'⟩ := splitLast H ho hn s hy
    rcases (w c).mp hc with hu|h
    · rcases (v c).mp hu with h|h
      · exact (hz c h).elim
      · subst c
        exact sub p e i (l x hx y a' i hi g)
    · subst c
      exact sub q t i (r x hx y a' i hi g)

private theorem orbitUnique {f z u : M} (hf : graphOn E f o) (hz : voidSet E z)
    (start : graphValue E f z u) (miss : ∀ y, ¬ graphValue E R y u)
    (one : ∀ x y t, graphValue E R x t → graphValue E R y t → x = y)
    (step : ∀ i, E i o → ∀ j, nextSet E i j → ∀ x y,
      graphValue E f i x → graphValue E f j y → graphValue E R x y) :
    ∀ i, E i o → ∀ j, E j o → ∀ x, graphValue E f i x → graphValue E f j x → i = j := by
  let p : Form (Option (Fin 2)) :=
    Core.ball (some 0) (Core.univ ((Core.eval (s3 1) v2 v0).imp
      ((Core.eval (s3 1) v1 v0).imp (Core.eq v2 v1))))
  have no (i j x) (hi : E i o) (s : nextSet E i j) (v : graphValue E f j x)
      (w : graphValue E f z x) : False := by
    obtain ⟨y,hy⟩ := (hf.1.1 i).mp hi
    have e := (hf.1.2 z (closeZero H ho.1 hz)).unique w start
    subst x
    exact miss y (step i hi j s y u hy v)
  refine indBy H ho (fun i => ∀ j, E j o → ∀ x, graphValue E f i x →
    graphValue E f j x → i = j) p ![o,f] ?_ ?_ ?_
  · intro i
    simp only [p,Core.ball,sat_all,sat_imp,sat_eval,memClause,sat_eq,Option.elim]
    rfl
  · intro i e j hj x v w
    rw [voidEq H e hz] at v ⊢
    rcases ((omegaOrder E H o ho).2 j hj).2.2.1 with t|⟨r,hr,s⟩
    · exact voidEq H hz t
    · exact (no r j x hr s w v).elim
  · intro i m hi s ih j hj x v w
    rcases ((omegaOrder E H o ho).2 j hj).2.2.1 with t|⟨r,hr,h⟩
    · rw [voidEq H t hz] at w
      exact (no i m x hi s v w).elim
    · obtain ⟨y,hy⟩ := (hf.1.1 i).mp hi
      obtain ⟨y',hy'⟩ := (hf.1.1 r).mp hr
      have e := one y y' x (step i hi m s y x hy v) (step r hr j h y' x hy' w)
      subst y'
      have ir := ih r hr y hy hy'
      subst r
      exact nextEq H s h
end
theorem levelPigeon [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a) (hk : E k o)
    (level : ∀ x, E x X ↔ finiteSeq E a k x)
    (rel : ∀ z, E z R → ∃ x, E x X ∧ ∃ y, E y X ∧ kuratowski E x y z)
    (serial : ∀ x, E x X → ∃ y, E y X ∧ graphValue E R x y)
    (one : ∀ x y t, graphValue E R x t → graphValue E R y t → x = y)
    (u : M) (hu : E u X) : ∃ y, graphValue E R y u := by
  by_contra bad
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  have dc := acImpliesDC E Z (H _ (Set.mem_insert _ _))
  obtain ⟨f,hf,⟨z,_,hz,v⟩,s⟩ := dcReal.mp dc o ho X R ⟨⟨u,hu⟩,rel,serial⟩ u hu
  have step (i) (hi : E i o) (j) (t : nextSet E i j) (x y) (e : graphValue E f i x)
      (l : graphValue E f j y) : graphValue E R x y := by
    obtain ⟨r,hr,q,b,_,c,_,p,w,g⟩ := s i hi
    have eq := nextEq Z q t
    subst r
    rwa [(hf.1.2 i hi).unique e p,(hf.1.2 j hr).unique l w]
  have inj := orbitUnique Z ho hf hz v (R := R) (fun y h => bad ⟨y,h⟩) one step
  obtain ⟨P,t⟩ := flipRelation Z X o f
  obtain ⟨r,hr,bound⟩ := levelBound Z ho ha k hk P (by
    intro x _ i hi e j hj l
    exact inj i hi j hj x ((t x i).mp e).2.2 ((t x j).mp l).2.2)
  obtain ⟨_,_,_,x,hx,_,_,w,_⟩ := s r hr
  exact ((omegaOrder E Z o ho).2 r hr).2.1
    (bound x ((level x).mp hx) r hr ((t x r).mpr ⟨hx,hr,w⟩))

private def Good (E : M → M → Prop) (a n U k : M) :=
  Fits E (Copies E a n (fun t => finiteSeq E a k t ∧ Inside E U t)) (finiteSeq E a k)

/-- At a successor level, split off the last bit, match the prefix into
the copies at the preceding level, reattach the bit and use the given
successor-level matching. -/
private def route (E : M → M → Prop) (a i P f g x y : M) :=
  ∃ r, finiteSeq E a i r ∧ ∃ c, appended E r i c x ∧
    ∃ p, E p P ∧ graphValue E f r p ∧
    ∃ s t, kuratowski E s t p ∧ finiteSeq E a i t ∧
    ∃ u, appended E t i c u ∧ ∃ q, kuratowski E s u q ∧ graphValue E g q y

local notation "s6" x:max => some (s5 x)
local notation "s7" x:max => some (s6 x)
local notation "v6" => some v5
private def routeF (a i P f g x y : α) :=
  Core.exist (seqForm (some a) (some i) v0 ⊓ Core.exist (appendForm v1 (s2 i) v0 (s2 x) ⊓
    Core.bex (s2 P) (Core.eval (s3 f) v2 v0 ⊓ Core.exist (Core.exist
      (Core.pair v1 v0 v2 ⊓ (seqForm (s5 a) (s5 i) v0 ⊓ Core.exist
        (appendForm v1 (s6 i) v4 v0 ⊓ Core.exist
          (Core.pair v3 v1 v0 ⊓ Core.eval (s7 g) v0 (s7 y)))))))))

section
variable [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a)
include H ho ha
/-- If there is no direct matching at the shorter length, cardinal
comparison gives an injection in the reverse direction. The route built
from it must be onto by finite pigeonhole, so the reverse injection itself
is onto and can be inverted. -/
private theorem descend {i j : M} (hn : E n o) (hi : E i o) (ij : nextSet E i j)
    (good : Good E a n U j) : Good E a n U i := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  have hj := closeNext Z ho.1 hi ij
  obtain ⟨A,hA,_⟩ := ((finiteSequences E Z o ho a).2 n hn).1
  obtain ⟨B,hB⟩ := hitSet Z ho hi a U
  obtain ⟨P,hP',_⟩ := existsProduct E Z A B
  have hP (p) : E p P ↔ Copies E a n (fun t => finiteSeq E a i t ∧ Inside E U t) p := by
    rw [hP' p]
    simp only [Copies,hA,hB]
  obtain ⟨I,hI,_⟩ := ((finiteSequences E Z o ho a).2 i hi).1
  obtain ⟨J,hJ,_⟩ := ((finiteSequences E Z o ho a).2 j hj).1
  have ac := H _ (Set.mem_insert _ _)
  obtain ⟨m,⟨hm,_⟩,_⟩ := cardinalExists E Z ac P
  obtain ⟨l,⟨hl,_⟩,_⟩ := cardinalExists E Z ac I
  by_cases le : E m l ∨ m = l
  · exact fitsOfInjection hP hI ((cardinalComparison E Z P I m l hm hl).1.mpr le)
  have lt := ((ordinalComparison E Z m l hm.1 hl.1).1).resolve_left
    (fun e => le (.inl e))
  obtain ⟨f,hf,rf,jf⟩ := (cardinalComparison E Z I P l m hl hm).1.mpr
    (.inl (lt.resolve_left (fun e => le (.inr e))))
  obtain ⟨g,tg,jg⟩ := good
  obtain ⟨D,rel,d⟩ := relationOf Z J J (route E a i P f g) (k := 5)
    (routeF (s2 0) (s2 1) (s2 2) (s2 3) (s2 4) v1 v0) ![a,i,P,f,g] (by
      intro x y
      simp only [instanceRel,routeF,sat_ex,sat_inf,sat_bex,sat_eval,appendReal,
        seqSpec,sat_pair,Option.elim,route]
      rfl)
  have up {s t p c u q} (hp : E p P) (e : kuratowski E s t p)
      (ap : appended E t i c u) (hu : finiteSeq E a j u) (w : kuratowski E s u q) :
      Copies E a n (fun t => finiteSeq E a j t ∧ Inside E U t) q := by
    obtain ⟨s',hs,t',⟨_,v,hv,sub⟩,e'⟩ := (hP p).mp hp
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ e e').mp rfl
    exact ⟨_,hs,_,⟨hu,v,hv,fun z h => (ap z).mpr (.inl (sub z h))⟩,w⟩
  have serial (x) (hx : E x J) : ∃ y, E y J ∧ graphValue E D x y := by
    obtain ⟨r,c,hr,hc,ap⟩ := splitLast Z ho hi ij ((hJ x).mp hx)
    obtain ⟨p,v⟩ := (hf.1.1 r).mp ((hI r).mpr hr)
    have hp := rf r p v
    obtain ⟨s,hs,t,⟨ht,h⟩,e⟩ := (hP p).mp hp
    obtain ⟨u,⟨w,hu⟩,_⟩ := (((finiteSequences E Z o ho a).2 i hi).2 t ht).2.2 c hc j ij
    obtain ⟨q,hq,_⟩ := pairExists E Z s u
    obtain ⟨y,hy,b⟩ := tg q (up hp e w hu hq)
    exact ⟨y,(hJ y).mpr hy,(d x y).mpr ⟨hx,(hJ y).mpr hy,r,hr,c,ap,p,hp,v,s,t,e,ht,u,w,q,hq,b⟩⟩
  have decode {x y s t p c u q} (hx : E x J) (h : route E a i P f g x y)
      (hp : E p P) (e : kuratowski E s t p) (ht : finiteSeq E a i t)
      (ap : appended E t i c u) (hu : finiteSeq E a j u) (w : kuratowski E s u q)
      (v : graphValue E g q y) :
      ∃ r, finiteSeq E a i r ∧ graphValue E f r p ∧ appended E r i c x := by
    obtain ⟨r,hr,b,l,p',hp',v',s',t',e',ht',u',ap',q',w',z⟩ := h
    obtain ⟨r',b',hr',hb',l'⟩ := splitLast Z ho hi ij ((hJ x).mp hx)
    obtain ⟨rfl,rfl⟩ := unsnoc Z ij hr hr' ((hJ x).mp hx) l l'
    obtain ⟨u'',⟨a',hu'⟩,_⟩ := (((finiteSequences E Z o ho a).2 i hi).2 t' ht').2.2 b hb' j ij
    have eu : u' = u'' := extSet Z fun z => (ap' z).trans (a' z).symm
    subst u''
    have eq := jg q q' y (up hp e ap hu w) (up hp' e' ap' hu' w') v z
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ w w').mp eq
    obtain ⟨rfl,rfl⟩ := unsnoc Z ij ht ht' hu ap ap'
    exact ⟨r,hr,(pairExists E Z _ _).unique e' e ▸ v',l⟩
  have one (x z y) (v : graphValue E D x y) (w : graphValue E D z y) : x = z := by
    obtain ⟨hx,_,r,hr,c,l,p,hp,v',s,t,e,ht,u,ap,q,hq,b⟩ := (d x y).mp v
    obtain ⟨hz,_,g'⟩ := (d z y).mp w
    obtain ⟨r',c',hr',hc,l'⟩ := splitLast Z ho hi ij ((hJ x).mp hx)
    obtain ⟨rfl,rfl⟩ := unsnoc Z ij hr hr' ((hJ x).mp hx) l l'
    obtain ⟨u',⟨a',hu⟩,_⟩ := (((finiteSequences E Z o ho a).2 i hi).2 t ht).2.2 c hc j ij
    have eu : u = u' := extSet Z fun z => (ap z).trans (a' z).symm
    subst u'
    obtain ⟨r',_,v'',l''⟩ := decode hz g' hp e ht ap hu hq b
    have er := jf r r' p v' v''
    subst r'
    exact extSet Z fun z => (l z).trans (l'' z).symm
  obtain ⟨F,hF⟩ := flipRelation Z P I f
  refine ⟨F,?_,?_⟩
  · intro p hp
    obtain ⟨s,hs,t,⟨ht,h⟩,e⟩ := hp
    have ep := (hP p).mpr ⟨s,hs,t,⟨ht,h⟩,e⟩
    obtain ⟨c,_,b,cb,ba⟩ := id ha
    obtain ⟨u,⟨ap,hu⟩,_⟩ := (((finiteSequences E Z o ho a).2 i hi).2 t ht).2.2 b
      ((ba b).mpr (.inr rfl)) j ij
    obtain ⟨q,hq,_⟩ := pairExists E Z s u
    obtain ⟨y,hy,v⟩ := tg q (up ep e ap hu hq)
    obtain ⟨x,w⟩ := levelPigeon H ho ha hj hJ rel serial one y ((hJ y).mpr hy)
    obtain ⟨hx,_,l⟩ := (d x y).mp w
    obtain ⟨r,hr,z,_⟩ := decode hx l ep e ht ap hu hq v
    exact ⟨r,hr,(hF p r).mpr ⟨ep,(hI r).mpr hr,z⟩⟩
  · intro p q r _ _ v w
    exact (hf.1.2 r ((hF p r).mp v).2.1).unique ((hF p r).mp v).2.2 ((hF q r).mp w).2.2
end

private def send (E : M → M → Prop) (a n A B f g z x y : M) :=
  ∃ s, finiteSeq E a n s ∧ ∃ c, E c a ∧ ∃ t u, E t A ∧ kuratowski E u t x ∧ appended E s n c u ∧
    ∃ r, ((c = z ∧ r = t) ∨ (c ≠ z ∧ E r B ∧ graphValue E f t r)) ∧
      ∃ q, kuratowski E s r q ∧ graphValue E g q y

private def sendF (a n A B f g z x y : α) :=
  Core.exist (seqForm (some a) (some n) v0 ⊓ Core.bex (some a) (Core.exist (Core.exist
    (Core.mem v1 (s4 A) ⊓ (Core.pair v0 v1 (s4 x) ⊓ (appendForm v3 (s4 n) v2 v0 ⊓
      Core.exist (((Core.eq v3 (s5 z) ⊓ Core.eq v0 v2) ⊔
        ((Core.eq v3 (s5 z)).not ⊓ (Core.mem v0 (s5 B) ⊓ Core.eval (s5 f) v2 v0))) ⊓
         Core.exist (Core.pair v5 v1 v0 ⊓ Core.eval (s6 g) v0 (s6 y)))))))))

section
variable [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a)
include H ho ha

private theorem persists (hn : E n o) (hk : E k o) (bad : ¬ Good E a n U k) :
    ∀ j, E j o → ¬ E j k → ¬ Good E a n U j := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  have ord := (omegaOrder E Z o ho).2
  refine indBy Z ho _ (k := 4)
    ((Core.mem v0 (some 0)).not.imp (countF (some 1) (some 2) v0 (some 3)).not)
    ![k,a,n,U] ?_ ?_ ?_
  · intro j
    simp only [sat_imp,sat_not,memClause,countReal,Option.elim,Good]
    rfl
  · intro z hz h
    rcases (ord k hk).2.2.2.1 z (closeZero Z ho.1 hz) with e|rfl|e
    · exact (h e).elim
    · exact bad
    · exact (hz k e).elim
  · intro i j hi ij ih h g
    by_cases e : E i k
    · rcases (ord k hk).2.2.2.1 j (closeNext Z ho.1 hi ij) with l|rfl|l
      · exact h l
      · exact bad g
      · rcases (ij k).mp l with t|rfl
        · exact (ord k hk).2.1 ((ord k hk).1 i e k t)
        · exact (ord k hk).2.1 e
    exact ih e (descend H ho ha hn hi ij g)

/-- For two disjoint parts of a bounded table, an injection from the
first into the second pays for one additional bit of precision on the
first. The two values of the bit use the two parts separately. -/
private theorem half {A B W : M} (hn : E n o) (nb : nextSet E n b) (hk : E k o)
    (small : Good E a n U k)
    (hA : ∀ t, E t A ↔ finiteSeq E a k t ∧ Inside E W t)
    (sub : ∀ t, E t A ∨ E t B → finiteSeq E a k t ∧ Inside E U t)
    (dis : ∀ t, E t A → E t B → False)
    (le : Fits E (fun t => E t A) (fun t => E t B)) : Good E a b W k := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨z,hz,w,zw,wa⟩ := ha
  obtain ⟨f,tf,jf⟩ := le
  obtain ⟨g,tg,jg⟩ := small
  refine matchLevel Z ho (closeNext Z ho.1 hn nb) hk (send E a n A B f g z) (l := 7)
    (sendF (s2 0) (s2 1) (s2 2) (s2 3) (s2 4) (s2 5) (s2 6) v1 v0)
    ![a,n,A,B,f,g,z] ?_ ?_ ?_
  · intro x y
    simp only [instanceRel,sendF,sat_bex,sat_ex,sat_inf,memClause,sat_pair,seqSpec,appendReal,
      sat_or,sat_not,sat_eq,sat_eval,Option.elim,send,ne_eq]
    rfl
  · intro u hu t ht v x e
    obtain ⟨s,c,hs,hc,l⟩ := splitLast Z ho hn nb hu
    have at' := (hA t).mpr ⟨ht,v⟩
    have pick : ∃ r, (E r A ∨ E r B) ∧
        ((c = z ∧ r = t) ∨ (c ≠ z ∧ E r B ∧ graphValue E f t r)) := by
      by_cases h : c = z
      · exact ⟨t,.inl at',.inl ⟨h,rfl⟩⟩
      obtain ⟨r,hr,p⟩ := tf t at'
      exact ⟨r,.inr hr,.inr ⟨h,hr,p⟩⟩
    obtain ⟨r,hr,tag⟩ := pick
    obtain ⟨q,hq,_⟩ := pairExists E Z s r
    obtain ⟨y,hy,p⟩ := tg q ⟨s,hs,r,sub r hr,hq⟩
    exact ⟨y,hy,s,hs,c,hc,t,u,at',e,l,r,tag,q,hq,p⟩
  · rintro x x' y _ ⟨s,hs,c,hc,t,u,ht,e,l,r,tag,q,hq,p⟩
      ⟨s',hs',c',hc',t',u',ht',e',l',r',tag',q',hq',p'⟩
    have hr : E r A ∨ E r B := tag.elim (fun h => .inl (h.2.symm ▸ ht)) (fun h => .inr h.2.1)
    have hr' : E r' A ∨ E r' B := tag'.elim (fun h => .inl (h.2.symm ▸ ht')) (fun h => .inr h.2.1)
    have eq := jg q q' y ⟨s,hs,r,sub r hr,hq⟩ ⟨s',hs',r',sub r' hr',hq'⟩ p p'
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ hq hq').mp eq
    have bit (d) (hd : E d a) (h : d ≠ z) : d = w := by
      rcases (wa d).mp hd with q|q
      · exact ((zw d).mp q).elim (fun v => (hz d v).elim) (fun v => (h v).elim)
      exact q
    have both : c = c' ∧ t = t' := by
      rcases tag with ⟨h,v⟩|⟨h,bv,v⟩ <;> rcases tag' with ⟨h',v'⟩|⟨h',bv',v'⟩
      · exact ⟨h.trans h'.symm,v.symm.trans v'⟩
      · exact (dis r (v.symm ▸ ht) bv').elim
      · exact (dis r (v'.symm ▸ ht') bv).elim
      · exact ⟨(bit c hc h).trans (bit c' hc' h').symm,jf t t' r ht ht' v v'⟩
    obtain ⟨rfl,rfl⟩ := both
    exact (pairEquality E Z _ _ _ _ _ _ e e').mpr
      ⟨extSet Z fun z => (l z).trans (l' z).symm,rfl⟩

private theorem remainder {A W : M} (hn : E n o) (nb : nextSet E n b) (hk : E k o)
    (small : MassBound E o a U n)
    (bad : ¬ Good E a b A k)
    (sa : ∀ t, Inside E A t → Inside E U t)
    (sw : ∀ t, Inside E W t → Inside E U t)
    (dis : ∀ j t, finiteSeq E a j t → Inside E A t → Inside E W t → False)
    (late : ∀ j, E j k → ∀ t, finiteSeq E a j t → ¬ Inside E W t) :
    MassBound E o a W b := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  intro j hj
  by_cases e : E j k
  · refine ⟨W,?_,?_⟩
    · rintro x ⟨_,_,t,⟨ht,h⟩,_⟩
      exact (late j e t ht h).elim
    · rintro x y z ⟨_,_,t,⟨ht,h⟩,_⟩
      exact (late j e t ht h).elim
  obtain ⟨X,hX⟩ := hitSet Z ho hj a A
  obtain ⟨Y,hY⟩ := hitSet Z ho hj a W
  have sub (t) (h : E t X ∨ E t Y) : finiteSeq E a j t ∧ Inside E U t := by
    rw [hX,hY] at h
    exact h.elim (fun p => ⟨p.1,sa t p.2⟩) (fun p => ⟨p.1,sw t p.2⟩)
  have ne (t) (x : E t X) (y : E t Y) := dis j t ((hX t).mp x).1 ((hX t).mp x).2 ((hY t).mp y).2
  rcases compareFits H (X := X) (Y := Y) (P := fun t => E t X) (Q := fun t => E t Y)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) with l|l
  · exact (persists H ho ha (closeNext Z ho.1 hn nb) hk bad j hj e
      (half H ho ha hn nb hj (small j hj) hX sub ne l)).elim
  exact half H ho ha hn nb hj (small j hj) hY (fun t h => sub t h.symm)
    (fun t y x => ne t x y) l
end

private def Early (E : M → M → Prop) (f k x : M) :=
  ∃ i, E i k ∧ ∃ U, graphValue E f i U ∧ Inside E U x

private def earlyF (f k x : α) :=
  Core.bex k (Core.exist (Core.eval (s2 f) v1 v0 ⊓ insideF v0 (s2 x)))

private theorem earlyReal [Nonempty M] (v : α → M) (f k x : α) :
    Core.satisfies E (earlyF f k x) v ↔ Early E (v f) (v k) (v x) := by
  simp only [earlyF,sat_bex,sat_ex,sat_inf,sat_eval,insideF,subReal,Option.elim,Early,Inside]

/-- A word witnesses a hit at an index strictly below its length.
Consequently all hits at a fixed level use a bounded set of indices. -/
private def Stage (E : M → M → Prop) (o a f t : M) :=
  ∃ i, E i o ∧ finiteSeq E a i t ∧ Early E f i t

private def stageF (o a f t : α) :=
  Core.bex o (seqForm (some a) v0 (some t) ⊓ earlyF (some f) v0 (some t))

private theorem stageReal [Nonempty M] (v : α → M) (o a f t : α) :
    Core.satisfies E (stageF o a f t) v ↔ Stage E (v o) (v a) (v f) (v t) := by
  simp only [stageF,sat_bex,sat_inf,seqSpec,earlyReal,Option.elim,Stage]

private def Approx (E : M → M → Prop) (o a f n : M) :=
  ∃ k, E k o ∧ ∃ T, (∀ t, E t T → Stage E o a f t) ∧ MassBound E o a T n ∧
    ∀ x, finiteSeq E a o x → Early E f o x → ¬ Early E f k x → Inside E T x

private def approxF (o a f n : α) :=
  Core.bex o (Core.exist (Core.ball v0 (stageF (s3 o) (s3 a) (s3 f) v0) ⊓
    (massForm (s2 o) (s2 a) v0 (s2 n) ⊓ Core.univ ((seqForm (s3 a) (s3 o) v0).imp
      ((earlyF (s3 f) (s3 o) v0).imp ((earlyF (s3 f) v2 v0).not.imp (insideF v1 v0)))))))


private theorem insideUp {x y : M} (s : incl E x y) (h : Inside E U x) : Inside E U y := by
  obtain ⟨t,ht,l⟩ := h
  exact ⟨t,ht,fun z hz => s z (l z hz)⟩

private theorem earlyUp {f x y i j : M} (l : incl E i j) (s : incl E x y)
    (h : Early E f i x) : Early E f j y := by
  obtain ⟨r,hr,V,v,h⟩ := h
  exact ⟨r,l r hr,V,v,insideUp s h⟩

section
variable [Nonempty M] (Z : modelsZF E)
include Z

private theorem nested {x s t i j d : M} (hx : finiteSeq E a d x)
    (hs : finiteSeq E a i s) (ht : finiteSeq E a j t)
    (p : incl E s x) (q : incl E t x) (l : incl E i j) : incl E s t := by
  intro z hz
  obtain ⟨r,hr,b,k⟩ := hs.1.2 z hz
  obtain ⟨b',w⟩ := (ht.1.1.1 r).mp (l r hr)
  have h := valSub p (show graphValue E s r b from ⟨z,hz,k⟩)
  have eq := (hx.1.1.2 r ((hx.1.1.1 r).mpr ⟨_,h⟩)).unique h (valSub q w)
  subst b'
  obtain ⟨z',hz',p'⟩ := w
  rwa [(pairExists E Z _ _).unique k p']

variable (ho : leastInductive E o)
include ho
private theorem longer {x s i r : M} (hx : finiteSeq E a o x)
    (hi : E i o) (hs : finiteSeq E a i s) (l : incl E s x) (hr : E r o) :
    ∃ t j, E j o ∧ finiteSeq E a j t ∧ incl E t x ∧ incl E s t ∧ E r j ∧ incl E i j := by
  obtain ⟨m,hm,e,h⟩ := commonBound Z ho hi hr
  obtain ⟨j,hj,mj⟩ := ho.1.2 m hm
  obtain ⟨t,v,_⟩ := existsRestriction E Z x j
  have q : incl E t x := fun z hz => ((v z).mp hz).1
  have ht : finiteSeq E a j t :=
    ⟨restrOn Z hx.1 ((omegaOrder E Z o ho).1 j hj) v,fun u y b => hx.2 u y (valSub q b)⟩
  have ij := ((omegaOrder E Z o ho).2 j hj).1 i ((mj i).mpr e)
  exact ⟨t,j,hj,ht,q,nested Z hx hs ht l q ij,(mj r).mpr h,ij⟩

private theorem zeroMass {z : M} (hz : voidSet E z) (a U : M) : MassBound E o a U z := by
  intro k hk
  refine matchLevel Z ho (closeZero Z ho.1 hz) hk
    (fun x y => kuratowski E z y x) (l := 1) (Core.pair (s2 0) v0 v1) ![z] ?_ ?_ ?_
  · intro x y
    simp only [instanceRel,sat_pair,Option.elim]
    rfl
  · intro s hs t ht _ x h
    have eq : s = z := extSet Z fun u => iff_of_false (fun v => by
      obtain ⟨i,hi,_⟩ := hs.1.2 u v
      exact hz i hi) (hz u)
    exact ⟨t,ht,eq ▸ h⟩
  · exact fun _ _ _ _ h v => (pairExists E Z _ _).unique h v

private theorem initial {z f : M} (hz : voidSet E z)
    (tables : ∀ i, E i o → ∀ U, graphValue E f i U → OpenTable E o a U) :
    Approx E o a f z := by
  obtain ⟨D,hD,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨T,hT⟩ := cut Z D (Stage E o a f) (k := 3)
    (stageF (some 0) (some 1) (some 2) v0) ![o,a,f] (by
      intro t
      simp only [stageReal,Option.elim]
      rfl)
  refine ⟨z,closeZero Z ho.1 hz,T,fun t h => ((hT t).mp h).2,zeroMass Z ho hz a T,?_⟩
  rintro x hx ⟨r,hr,U,v,s,hs,l⟩ _
  obtain ⟨i,hi,w⟩ := tables r hr U v s hs
  obtain ⟨t,j,hj,ht,q,p,e,_⟩ := longer Z ho hx hi w l hr
  exact ⟨t,(hT t).mpr ⟨(hD t).mpr ⟨j,hj,ht⟩,j,hj,ht,r,e,U,v,s,hs,p⟩,q⟩
end

private def Keep (E : M → M → Prop) (k U A t : M) :=
  (∃ y, graphValue E t k y) ∧ Inside E U t ∧ ¬ Inside E A t

private def keepF (k U A t : α) :=
  Core.exist (Core.eval (some t) (some k) v0) ⊓ (insideF U t ⊓ (insideF A t).not)

private theorem insideReal [Nonempty M] (v : α → M) (U x : α) :
    Core.satisfies E (insideF U x) v ↔ Inside E (v U) (v x) := by
  simp only [insideF,sat_bex,subReal,Option.elim,Inside]

private theorem keepReal [Nonempty M] (v : α → M) (k U A t : α) :
    Core.satisfies E (keepF k U A t) v ↔ Keep E (v k) (v U) (v A) (v t) := by
  simp only [keepF,sat_inf,sat_ex,sat_eval,insideReal,sat_not,Option.elim,Keep]

private theorem approxReal [Nonempty M] (v : α → M) (o a f n : α) :
    Core.satisfies E (approxF o a f n) v ↔ Approx E (v o) (v a) (v f) (v n) := by
  simp only [approxF,sat_bex,sat_ex,sat_inf,Core.ball,sat_all,memClause,sat_imp,
    stageReal,massReal,seqSpec,earlyReal,sat_not,insideReal,Option.elim,Approx]


/-- Remove the cylinders already seen at a level violating the next estimate.
All words in the new table have a coordinate at that level. -/
private theorem improve [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a) {f : M}
    (hn : E n o) (nb : nextSet E n b) (ih : Approx E o a f n) :
    Approx E o a f b := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨r,hr,U,stage,small,cov⟩ := ih
  by_cases h : MassBound E o a U b
  · exact ⟨r,hr,U,stage,h,cov⟩
  unfold MassBound at h
  push Not at h
  obtain ⟨k,hk,bad⟩ := h
  obtain ⟨A,hA⟩ := hitSet Z ho hk a U
  have fail : ¬ Good E a b A k := by
    rintro ⟨g,hg,ug⟩
    have sub (p) (hp : Copies E a b (fun t => finiteSeq E a k t ∧ Inside E U t) p) :
        Copies E a b (fun t => finiteSeq E a k t ∧ Inside E A t) p := by
      obtain ⟨s,hs,t,ht,e⟩ := hp
      exact ⟨s,hs,t,⟨ht.1,t,(hA t).mpr ht,fun _ v => v⟩,e⟩
    exact bad ⟨g,fun p hp => hg p (sub p hp),fun p q t hp hq => ug p q t (sub p hp) (sub q hq)⟩
  obtain ⟨D,hD,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨W,hW⟩ := cut Z D (fun t => Stage E o a f t ∧ Keep E k U A t) (k := 6)
    (stageF (some 0) (some 1) (some 2) v0 ⊓ keepF (some 3) (some 4) (some 5) v0)
    ![o,a,f,k,U,A] (by
      intro t
      simp only [sat_inf,stageReal,keepReal,Option.elim]
      rfl)
  have ord := (omegaOrder E Z o ho).2
  obtain ⟨m,hm,rm,km⟩ := commonBound Z ho hr hk
  have sub (i) (e : E i m ∨ i = m) : incl E i m :=
    e.elim ((ord m hm).1 i) (fun eq => eq ▸ fun _ v => v)
  refine ⟨m,hm,W,fun t ht => ((hW t).mp ht).2.1,?_,?_⟩
  · apply remainder H ho ha hn nb hk small fail
    · rintro t ⟨s,hs,l⟩
      exact insideUp l ((hA s).mp hs).2
    · rintro t ⟨s,hs,l⟩
      exact insideUp l ((hW s).mp hs).2.2.2.1
    · rintro j t ht ⟨s,hs,l⟩ ⟨u,hu,q⟩
      obtain ⟨_,⟨i,hi,v,_⟩,p,_,avoid⟩ := (hW u).mp hu
      exact avoid ⟨s,hs,nested Z ht ((hA s).mp hs).1 v l q
        ((ord i hi).1 k ((v.1.1.1 k).mpr p))⟩
    · rintro j e t ht ⟨s,hs,l⟩
      obtain ⟨y,v⟩ := ((hW s).mp hs).2.2.1
      have kj := (ht.1.1.1 k).mpr ⟨y,valSub l v⟩
      exact (ord k hk).2.1 ((ord k hk).1 j e k kj)
  · intro x hx hit avoid
    have noA : ¬ Inside E A x := by
      rintro ⟨s,hs,l⟩
      obtain ⟨w,u,hu,q⟩ := (hA s).mp hs
      obtain ⟨i,hi,v,p⟩ := stage u hu
      have ik : incl E i k := by
        intro j hj
        obtain ⟨y,g⟩ := (v.1.1.1 j).mp hj
        exact (w.1.1.1 j).mpr ⟨y,valSub q g⟩
      exact avoid (earlyUp (fun j hj => sub k km j (ik j hj)) (fun z hz => l z (q z hz)) p)
    obtain ⟨s,hs,l⟩ := cov x hx hit (fun p => avoid (earlyUp (sub r rm) (fun _ v => v) p))
    obtain ⟨i,hi,v,p⟩ := stage s hs
    obtain ⟨t,j,hj,ht,q,w,kj,ij⟩ := longer Z ho hx hi v l hk
    refine ⟨t,(hW t).mpr ⟨(hD t).mpr ⟨j,hj,ht⟩,⟨j,hj,ht,earlyUp ij w p⟩,
      (ht.1.1.1 k).mp kj,⟨s,hs,w⟩,fun h => noA (insideUp q h)⟩,q⟩

theorem tailBound {M : Type u} [Nonempty M] {E : M → M → Prop} {o a f n : M}
    (H : SetTheory.models E Core.ZFC) (ho : leastInductive E o) (ha : Two E a)
    (_hf : graphOn E f o)
    (tables : ∀ i, E i o → ∀ U, graphValue E f i U → OpenTable E o a U)
    (hn : E n o) : ∃ k, E k o ∧ ∃ T, OpenTable E o a T ∧ MassBound E o a T n ∧
      ∀ x, finiteSeq E a o x →
        (∃ i, E i o ∧ ∃ U, graphValue E f i U ∧ Inside E U x) →
        (¬ ∃ j, E j k ∧ ∃ V, graphValue E f j V ∧ Inside E V x) →
        Inside E T x := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  have all : ∀ i, E i o → Approx E o a f i := by
    refine indBy Z ho (Approx E o a f) (k := 3)
      (approxF (some 0) (some 1) (some 2) v0) ![o,a,f] ?_
      (fun _ hz => initial Z ho hz tables) (fun _ _ hi ij => improve H ho ha hi ij)
    intro i
    exact approxReal (fun j : Option (Fin 3) => j.elim i ![o,a,f]) (some 0) (some 1) (some 2) v0
  obtain ⟨k,hk,T,s,b,c⟩ := all n hn
  refine ⟨k,hk,T,?_,b,c⟩
  intro t ht
  obtain ⟨i,hi,v,_⟩ := s t ht
  exact ⟨i,hi,v⟩

end PC2D1.FND06.GroundOpenLimit
