import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GroundSandwich
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundOpenLimit
import Batteries.Tactic.OpenPrivate
universe u
namespace PC2D1.FND06.GroundSandwich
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
open private nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {M : Type u} {E : M → M → Prop} {α : Type}
variable {o a U V k b : M}
open PC2D1.FND06.GroundDyadic PC2D1.FND06.GroundOpenLimit
open private hitSet from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundDyadic
open private insideReal insideUp nested earlyReal Early earlyF from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GroundOpenLimit
open private dcReal graphOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Arithmetic.uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02

abbrev API.Regular := @PC2D1.FND06.GroundSandwich.Regular
abbrev API.regularForm := @PC2D1.FND06.GroundSandwich.regularForm

section
variable [Nonempty M]
private theorem tableReal (v : α → M) (o a U : α) :
    Core.satisfies E (tableF o a U) v ↔ OpenTable E (v o) (v a) (v U) := by
  simp only [tableF,Core.ball,sat_all,sat_imp,memClause,sat_bex,seqSpec,Option.elim,OpenTable,Word]

private theorem gapReal (v : α → M) (o a X n U : α) :
    Core.satisfies E (gapF o a X n U) v ↔ Gap E (v o) (v a) (v X) (v n) (v U) := by
  simp only [gapF,sat_inf,tableReal,sat_ex,massReal,sat_all,sat_imp,seqSpec,memClause,
    insideReal,sat_not,Option.elim,Gap]
end

theorem regularReal {M : Type u} [Nonempty M] {E : M → M → Prop} {α : Type}
    (v : α → M) (o a X : α) :
    Core.satisfies E (regularForm o a X) v ↔ Regular E (v o) (v a) (v X) := by
  simp only [regularForm,Core.ball,sat_all,sat_imp,memClause,sat_ex,gapReal,Option.elim,Regular]

theorem complRegular {M : Type u} [Nonempty M] {E : M → M → Prop} {o a X Y : M}
    (_H : SetTheory.models E Core.ZFC) (_ho : leastInductive E o) (_ha : Two E a)
    (r : Regular E o a X) (eq : ∀ x, finiteSeq E a o x → (E x Y ↔ ¬ E x X)) :
    Regular E o a Y := by
  intro n hn
  obtain ⟨U,hU,V,G,hV,hG,b,h⟩ := r n hn
  refine ⟨V,hV,U,G,hU,hG,b,?_⟩
  intro x hx
  obtain ⟨u,v,g⟩ := h x hx
  rw [eq x hx,not_not]
  exact ⟨v,u,fun p q => g q p⟩

theorem openRegular {M : Type u} [Nonempty M] {E : M → M → Prop} {o a X U : M}
    (H : SetTheory.models E Core.ZFC) (ho : leastInductive E o) (ha : Two E a)
    (hU : OpenTable E o a U) (eq : ∀ x, finiteSeq E a o x → (E x X ↔ Inside E U x)) :
    Regular E o a X := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨f,hf,F⟩ := graphOf Z o (fun i B => ∀ t, E t B ↔ finiteSeq E a i t ∧ Inside E U t)
    (k := 2) (Core.univ ((Core.mem v0 v1).iff
      (seqForm (s3 0) v2 v0 ⊓ insideF (s3 1) v0))) ![a,U] (by
        intro i B
        simp only [instanceRel,sat_all,sat_iff,memClause,sat_inf,seqSpec,insideReal,Option.elim]
        rfl) (by
        intro i hi
        obtain ⟨B,hB⟩ := hitSet Z ho hi a U
        exact ⟨B,hB,fun C hC => extSet Z fun t => (hC t).trans (hB t).symm⟩)
  intro n hn
  obtain ⟨k,hk,G,hG,b,c⟩ := tailBound H ho ha hf
    (fun i hi B v t ht => ⟨i,hi,(((F i B).mp v).2 t |>.mp ht).1⟩) hn
  obtain ⟨A,hA,_⟩ := ((finiteSequences E Z o ho a).2 k hk).1
  obtain ⟨V,hV⟩ := cut Z A (fun t => ¬ Inside E U t) (k := 1)
    (insideF (some 0) v0).not ![U] (by intro t; simp only [sat_not,insideReal,Option.elim]; rfl)
  refine ⟨U,hU,V,G,fun t ht => ⟨k,hk,(hA t).mp ((hV t).mp ht).1⟩,hG,b,?_⟩
  intro x hx
  refine ⟨(eq x hx).mp,?_,?_⟩
  · intro h
    obtain ⟨t,v,_⟩ := existsRestriction E Z x k
    have l : incl E t x := fun z hz => ((v z).mp hz).1
    have ht : finiteSeq E a k t :=
      ⟨restrOn Z hx.1 ((omegaOrder E Z o ho).1 k hk) v,fun i y e => hx.2 i y (valSub l e)⟩
    exact ⟨t,(hV t).mpr ⟨(hA t).mpr ht,fun e => h ((eq x hx).mpr (insideUp l e))⟩,l⟩
  · rintro ⟨s,hs,l⟩ ⟨t,ht,q⟩
    obtain ⟨i,hi,si⟩ := hU s hs
    obtain ⟨B,v⟩ := (hf.1.1 i).mp hi
    apply c x hx ⟨i,hi,B,v,s,(((F i B).mp v).2 s).mpr ⟨si,s,hs,fun _ e => e⟩,l⟩
    rintro ⟨j,hj,C,w,r,hr,p⟩
    obtain ⟨sr,u⟩ := (((F j C).mp w).2 r).mp hr
    obtain ⟨d,bad⟩ := (hV t).mp ht
    exact bad (insideUp (nested Z hx sr ((hA t).mp d) p q
      (((omegaOrder E Z o ho).2 k hk).1 j hj)) u)

section
variable [Nonempty M] (Z : modelsZF E) (ho : leastInductive E o)
include Z ho

private theorem meetTables (hU : OpenTable E o a U) (hV : OpenTable E o a V) :
    ∃ W, OpenTable E o a W ∧ ∀ x, finiteSeq E a o x →
      (Inside E W x ↔ Inside E U x ∧ Inside E V x) := by
  obtain ⟨D,hD,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨W,hW⟩ := cut Z D (fun t => Inside E U t ∧ Inside E V t) (k := 2)
    (insideF (some 0) v0 ⊓ insideF (some 1) v0) ![U,V] (by
      intro t
      simp only [sat_inf,insideReal,Option.elim]
      rfl)
  refine ⟨W,fun t ht => (hD t).mp ((hW t).mp ht).1,?_⟩
  intro x hx
  constructor
  · rintro ⟨s,hs,l⟩
    obtain ⟨_,u,v⟩ := (hW s).mp hs
    exact ⟨insideUp l u,insideUp l v⟩
  rintro ⟨⟨s,hs,l⟩,t,ht,q⟩
  obtain ⟨i,hi,si⟩ := hU s hs
  obtain ⟨j,hj,tj⟩ := hV t ht
  obtain ⟨r,hr,ir,jr⟩ := commonBound Z ho hi hj
  obtain ⟨u,v,_⟩ := existsRestriction E Z x r
  have sub : incl E u x := fun z hz => ((v z).mp hz).1
  have hu : finiteSeq E a r u :=
    ⟨restrOn Z hx.1 ((omegaOrder E Z o ho).1 r hr) v,fun d y e => hx.2 d y (valSub sub e)⟩
  have le (d) (h : E d r ∨ d = r) : incl E d r :=
    h.elim (((omegaOrder E Z o ho).2 r hr).1 d) (fun eq z hz => eq ▸ hz)
  exact ⟨u,(hW u).mpr ⟨(hD u).mpr ⟨r,hr,hu⟩,⟨s,hs,nested Z hx si hu l sub (le i ir)⟩,
    t,ht,nested Z hx tj hu q sub (le j jr)⟩,sub⟩

private theorem joinTables {g : M} (a : M)
    (tables : ∀ i, E i o → ∀ U, graphValue E g i U → OpenTable E o a U) :
    ∃ W, OpenTable E o a W ∧ ∀ x, Inside E W x ↔ Early E g o x := by
  obtain ⟨D,hD,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨W,hW⟩ := cut Z D (Early E g o) (k := 2)
    (earlyF (some 0) (some 1) v0) ![g,o] (by
      intro t
      exact earlyReal (fun j : Option (Fin 2) => j.elim t ![g,o]) (some 0) (some 1) v0)
  refine ⟨W,fun t ht => (hD t).mp ((hW t).mp ht).1,?_⟩
  intro x
  constructor
  · rintro ⟨s,hs,l⟩
    obtain ⟨_,i,hi,U,v,u⟩ := (hW s).mp hs
    exact ⟨i,hi,U,v,insideUp l u⟩
  rintro ⟨i,hi,U,v,s,hs,l⟩
  exact ⟨s,(hW s).mpr ⟨(hD s).mpr (tables i hi U v s hs),i,hi,U,v,s,hs,fun _ e => e⟩,l⟩
end

private def Rest (E : M → M → Prop) (o a X g k p i : M) :=
  ∃ d, graphValue E p i d ∧ ∃ V G, OpenTable E o a V ∧ OpenTable E o a G ∧
    MassBound E o a G d ∧ ∀ x, finiteSeq E a o x →
      (¬ E x X → Inside E V x) ∧
      (Early E g k x → ¬ Early E g i x → Inside E V x → Inside E G x)

private def restF (o a X g k p i : α) :=
  Core.exist (Core.eval (some p) (some i) v0 ⊓ Core.exist (Core.exist
    (tableF (s3 o) (s3 a) v1 ⊓ (tableF (s3 o) (s3 a) v0 ⊓
      (massForm (s3 o) (s3 a) v0 v2 ⊓ Core.univ ((seqForm (s4 a) (s4 o) v0).imp
        (((Core.mem v0 (s4 X)).not.imp (insideF v2 v0)) ⊓
         ((earlyF (s4 g) (s4 k) v0).imp ((earlyF (s4 g) (s4 i) v0).not.imp
           ((insideF v2 v0).imp (insideF v1 v0)))))))))))

private theorem restReal [Nonempty M] (v : α → M) (o a X g k p i : α) :
    Core.satisfies E (restF o a X g k p i) v ↔
      Rest E (v o) (v a) (v X) (v g) (v k) (v p) (v i) := by
  simp only [restF,sat_ex,sat_inf,sat_eval,tableReal,massReal,sat_all,sat_imp,seqSpec,
    sat_not,memClause,insideReal,earlyReal,Option.elim,Rest]

private def Schedule (E : M → M → Prop) (o p : M) :=
  ∀ i, E i o → ∃ d, E d o ∧ graphValue E p i d ∧
    ∀ j, nextSet E i j → ∃ e, E e o ∧ nextSet E d e ∧ graphValue E p j e

private theorem schedule [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (hb : E b o) :
    ∃ p, graphOn E p o ∧ Schedule E o p ∧ ∃ z, voidSet E z ∧ graphValue E p z b := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨R,r,h⟩ := relationOf Z o o (nextSet E) (k := 0)
    (Core.successor v1 v0) ![] (by
      intro i j
      simp only [instanceRel,Compiler.sat_succ,Option.elim])
  have dc := acImpliesDC E Z (H _ (Set.mem_insert _ _))
  obtain ⟨p,hp,⟨z,_,hz,v⟩,s⟩ := dcReal.mp dc o ho o R ⟨⟨b,hb⟩,r,by
    intro i hi
    obtain ⟨j,hj,t⟩ := ho.1.2 i hi
    exact ⟨j,hj,(h i j).mpr ⟨hi,hj,t⟩⟩⟩ b hb
  refine ⟨p,hp,?_,z,hz,v⟩
  intro i hi
  obtain ⟨j,_,ij,d,hd,e,he,u,w,q⟩ := s i hi
  refine ⟨d,hd,u,?_⟩
  intro j' ij'
  rw [nextEq Z ij' ij]
  exact ⟨e,he,((h d e).mp q).2.2,w⟩

private def Pick (E : M → M → Prop) (o a f p i U : M) :=
  ∃ Y, graphValue E f i Y ∧ ∃ d, graphValue E p i d ∧
    ∃ e, nextSet E d e ∧ Gap E o a Y e U

local notation "s5" x:max => some (s4 x)

private theorem pickTables [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) {f p : M} (hf : graphOn E f o)
    (reg : ∀ i, E i o → ∀ Y, graphValue E f i Y → Regular E o a Y)
    (s : Schedule E o p) :
    ∃ g, graphOn E g o ∧ ∀ i U, graphValue E g i U → Pick E o a f p i U := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  obtain ⟨D,hD,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨B,hB⟩ := power Z D
  obtain ⟨g,hg,w⟩ := Arithmetic.uniform Z (H _ (Set.mem_insert _ _)) o B (Pick E o a f p)
    (n := 4) (Core.exist (Core.eval (s3 2) v2 v0 ⊓
      Core.exist (Core.eval (s4 3) v3 v0 ⊓ Core.exist
        (Core.successor v1 v0 ⊓ gapF (s5 0) (s5 1) v2 v0 v3)))) ![o,a,f,p] (by
          intro i U
          simp only [instanceRel,sat_ex,sat_inf,sat_eval,Compiler.sat_succ,gapReal,Option.elim,Pick]
          rfl) (by
          intro i hi
          obtain ⟨Y,v⟩ := (hf.1.1 i).mp hi
          obtain ⟨d,hd,u,_⟩ := s i hi
          obtain ⟨e,he,t⟩ := ho.1.2 d hd
          obtain ⟨U,hU⟩ := reg i hi Y v e he
          exact ⟨U,(hB U).mpr (fun x hx => (hD x).mpr (hU.1 x hx)),Y,v,d,u,e,t,hU⟩)
  exact ⟨g,hg,fun i U v => (w i U v).2⟩

private theorem restEnd [Nonempty M] (Z : modelsZF E) (ho : leastInductive E o)
    {p X g : M} (hp : graphOn E p o) (hk : E k o) : Rest E o a X g k p k := by
  obtain ⟨d,v⟩ := (hp.1.1 k).mp hk
  obtain ⟨z,hz,h⟩ := ho.1.1
  obtain ⟨D,hD,_⟩ := (finiteSequences E Z o ho a).1
  refine ⟨d,v,D,z,fun t ht => (hD t).mp ht,fun t ht => (h t ht).elim,?_,?_⟩
  · intro l _
    have bad (r) (hr : Copies E a d (fun t => finiteSeq E a l t ∧ Inside E z t) r) : False := by
      obtain ⟨_,_,_,⟨_,s,hs,_⟩,_⟩ := hr
      exact h s hs
    exact ⟨z,fun r hr => (bad r hr).elim,fun r _ _ hr => (bad r hr).elim⟩
  intro x hx
  obtain ⟨t,u,_⟩ := existsRestriction E Z x z
  have l : incl E t x := fun w hw => ((u w).mp hw).1
  have ht : finiteSeq E a z t :=
    ⟨restrOn Z hx.1 ((omegaOrder E Z o ho).1 z hz) u,fun i y e => hx.2 i y (valSub l e)⟩
  exact ⟨fun _ => ⟨t,(hD t).mpr ⟨z,hz,ht⟩,l⟩,fun e ne => (ne e).elim⟩

open private voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

/-- Starting with the empty interval at k, add one summand on the left.
Induction on failure runs forward, so no external finiteness is required. -/
private theorem restStart [Nonempty M] (H : SetTheory.models E Core.ZFC)
    (ho : leastInductive E o) (ha : Two E a) {p X f g z : M}
    (hp : graphOn E p o) (s : Schedule E o p) (hg : graphOn E g o)
    (pick : ∀ i U, graphValue E g i U → Pick E o a f p i U)
    (sub : ∀ x, finiteSeq E a o x → ∀ i, E i o → ∀ Y, graphValue E f i Y → E x Y → E x X)
    (hk : E k o) (hz : voidSet E z) : Rest E o a X g k p z := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  by_contra bad
  have fail : ∀ i, E i o → ¬ Rest E o a X g k p i := by
    refine indBy Z ho _ (k := 6)
      (restF (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) v0).not
      ![o,a,X,g,k,p] ?_ ?_ ?_
    · intro i
      simp only [sat_not,restReal,Option.elim]
      rfl
    · intro w hw
      rwa [voidEq Z hw hz]
    intro i j hi ij ih r
    apply ih
    obtain ⟨d,hd,v,t⟩ := s i hi
    obtain ⟨e,_,de,w⟩ := t j ij
    obtain ⟨e',w',V,G,hV,hG,m,c⟩ := r
    have ee := (hp.1.2 j (closeNext Z ho.1 hi ij)).unique w' w
    subst e'
    obtain ⟨U,u⟩ := (hg.1.1 i).mp hi
    obtain ⟨Y,y,d',v',b',db,_,B,A,hB,hA,l,q⟩ := pick i U u
    have dd := (hp.1.2 i hi).unique v' v
    subst d'
    have be := nextEq Z db de
    subst b'
    obtain ⟨W,hW,meet⟩ := meetTables Z ho hV hB
    obtain ⟨T,hT,b,cov⟩ := unionBound H ho ha hd de hG hA m l
    refine ⟨d,v,W,T,hW,hT,b,?_⟩
    intro x hx
    obtain ⟨outer,gap⟩ := c x hx
    obtain ⟨_,other,both⟩ := q x hx
    refine ⟨fun h => (meet x hx).mpr ⟨outer h,other (fun hY => h (sub x hx i hi Y y hY))⟩,?_⟩
    intro hit miss h
    obtain ⟨left,right⟩ := (meet x hx).mp h
    apply cov x hx
    by_cases a' : Early E g j x
    · obtain ⟨r,hr,C,vC,inside⟩ := a'
      rcases (ij r).mp hr with e'|rfl
      · exact (miss ⟨r,e',C,vC,inside⟩).elim
      · have eq := (hg.1.2 _ hi).unique vC u
        subst C
        exact .inr (both inside right)
    exact .inl (gap hit a' left)
  exact fail k hk (restEnd Z ho hp hk)

theorem unionRegular {M : Type u} [Nonempty M] {E : M → M → Prop} {o a X f : M}
    (H : SetTheory.models E Core.ZFC) (ho : leastInductive E o) (ha : Two E a)
    (hf : graphOn E f o)
    (reg : ∀ i, E i o → ∀ Y, graphValue E f i Y → Regular E o a Y)
    (eq : ∀ x, finiteSeq E a o x → (E x X ↔ ∃ i, E i o ∧ ∃ Y, graphValue E f i Y ∧ E x Y)) :
    Regular E o a X := by
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  intro n hn
  obtain ⟨b,hb,nb⟩ := ho.1.2 n hn
  obtain ⟨p,hp,s,z,hz,v⟩ := schedule H ho hb
  obtain ⟨g,hg,pick⟩ := pickTables H ho hf reg s
  have tables (i) (_ : E i o) (U) (u : graphValue E g i U) : OpenTable E o a U := by
    obtain ⟨_,_,_,_,_,_,h,_⟩ := pick i U u
    exact h
  obtain ⟨W,hW,join⟩ := joinTables Z ho a tables
  obtain ⟨k,hk,T,hT,t,tail⟩ := tailBound H ho ha hg tables hb
  obtain ⟨d,w,V,G,hV,hG,m,c⟩ := restStart H ho ha hp s hg pick
    (fun x hx i hi Y y h => (eq x hx).mpr ⟨i,hi,Y,y,h⟩) hk hz
  have db := (hp.1.2 z (closeZero Z ho.1 hz)).unique w v
  subst d
  obtain ⟨A,hA,l,cov⟩ := unionBound H ho ha hn nb hT hG t m
  refine ⟨W,hW,V,A,hV,hA,l,?_⟩
  intro x hx
  obtain ⟨other,both⟩ := c x hx
  refine ⟨?_,other,?_⟩
  · intro h
    obtain ⟨i,hi,Y,y,hy⟩ := (eq x hx).mp h
    obtain ⟨U,u⟩ := (hg.1.1 i).mp hi
    obtain ⟨Y',y',_,_,_,_,_,_,_,_,_,_,q⟩ := pick i U u
    have e := (hf.1.2 i hi).unique y' y
    subst Y'
    exact (join x).mpr ⟨i,hi,U,u,(q x hx).1 hy⟩
  intro u r
  apply cov x hx
  by_cases h : Early E g k x
  · exact .inr (both h (by rintro ⟨i,hi,_⟩; exact hz i hi) r)
  exact .inl (tail x hx ((join x).mp u) h)

end PC2D1.FND06.GroundSandwich
