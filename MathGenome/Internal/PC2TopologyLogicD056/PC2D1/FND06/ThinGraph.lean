import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinGraph
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinArithmetic
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinTableau
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinTrees
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Bernstein
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ThinArithmetic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ThinTableau
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ThinTrees
namespace PC2D1.FND06.ThinGraph
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible CountableLevels Bernstein Bernstein.Trees
open private naturalFacts noLoop comparable from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private graphOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
universe u
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o A C G : M}

omit [Nonempty M] in
theorem thinProduct_of_thin (h : graphOn E G C) (t : Thin E o C) :
    ThinProduct E o G := by
  rintro ⟨f,g,hf,⟨B,hB,hg⟩,_,into,inj⟩
  have total (x y) (p : graphValue E f x y) : ∃ z, graphValue E g x z := by
    obtain ⟨D,hD,fd⟩ := hf.1
    exact (hg.1.1 x).mp ((hB x).mpr ((hD x).mp ((fd.1.1 x).mpr ⟨y,p⟩)))
  apply t
  refine ⟨f,hf,?_,?_⟩
  · intro x y p
    obtain ⟨z,q⟩ := total x y p
    exact (h.1.1 y).mpr ⟨z,into x y z p q⟩
  · intro x x' y p p'
    obtain ⟨z,q⟩ := total x y p
    obtain ⟨z',q'⟩ := total x' y p'
    have e := into x y z p q
    obtain rfl := (h.1.2 y ((h.1.1 y).mpr ⟨z,e⟩)).unique e (into x' y z' p' q')
    exact inj x x' y z p p' q q'

theorem domain_small (H : modelsZF E) (h : graphOn E G C)
    (small : injectsInto E G o) : injectsInto E C o := by
  obtain ⟨f,gf,into,inj⟩ := small
  let Q := fun x i => ∃ z, E z G ∧ graphValue E f z i ∧ ∃ y, kuratowski E x y z
  have dq : Reflection.D E (fun s : Bool → M => Q (s true) (s false)) := by
    unfold Q
    apply Reflection.D.ex
    apply Reflection.D.and
    · exact (Reflection.D.mem E true false).sub (fun b => if b then .inl none else .inr G)
    apply Reflection.D.and
    · exact graphDef E f none (some false)
    apply Reflection.D.ex
    exact pairD E (some (some true)) none (some none)
  have total (x) (hx : E x C) : ∃! i, Q x i := by
    obtain ⟨y,hy⟩ := (h.1.1 x).mp hx
    obtain ⟨z,hz,k⟩ := hy
    obtain ⟨i,hi⟩ := (gf.1.1 z).mp hz
    refine ⟨i,⟨z,hz,hi,y,k⟩,?_⟩
    rintro j ⟨w,hw,hj,b,l⟩
    have e := (h.1.2 x hx).unique (y₁ := b) (y₂ := y) ⟨w,hw,l⟩ ⟨z,hz,k⟩
    have eq := (pairEquality E H x b x y w z l k).mpr ⟨rfl,e⟩
    exact (gf.1.2 z hz).unique (eq ▸ hj) hi
  obtain ⟨_,q,v,hq⟩ := Reflection.D.binary (R := Q) dq
  obtain ⟨g,gg,eq⟩ := graphOf H C Q q v hq total
  refine ⟨g,gg,?_,?_⟩
  · intro x i p
    obtain ⟨z,_,hi,_⟩ := ((eq x i).mp p).2
    exact into z i hi
  · intro x y i p r
    obtain ⟨z,_,hi,a,k⟩ := ((eq x i).mp p).2
    obtain ⟨w,_,hj,b,l⟩ := ((eq y i).mp r).2
    exact ((pairEquality E H x a y b z w k l).mp (inj z w i hi hj)).1

theorem memParam (E : M → M → Prop) {α : Type} (i : α) (b : M) :
    Reflection.D E (fun s => E (s i) b) :=
  (Reflection.D.mem E true false).sub (fun t => if t then .inl i else .inr b)

theorem flip (H : modelsZF E) (x j : M) :
    ∃ y, y ≠ x ∧ (∀ i, E i y → E i x ∨ i = j) ∧
      ∀ i, i ≠ j → (E i y ↔ E i x) := by
  by_cases h : E j x
  · obtain ⟨y,hy⟩ := separate H x (fun i => i ≠ j)
      ((eqD E true false).sub (fun t => if t then .inl () else .inr j)).neg
    exact ⟨y,fun e => ((hy j).mp (e.symm ▸ h)).2 rfl,
      fun i p => .inl ((hy i).mp p).1,fun i ne => (hy i).trans (and_iff_left ne)⟩
  · obtain ⟨y,hy⟩ := adjoin (E := E) (H _ (by simp [memZF])) (H _ (by simp [memZF])) x j
    exact ⟨y,fun e => h (e ▸ (hy j).mpr (.inr rfl)),fun i => (hy i).mp,
      fun i ne => (hy i).trans (or_iff_left ne)⟩

theorem freeDigit (H : modelsZF E) (ho : leastInductive E o) (n : M) (hn : E n o) :
    ∃ j, E j o ∧ ¬ E j n ∧ ∀ i, E i o → ¬ Double E i j := by
  obtain ⟨z,hz,vz⟩ := ho.1.1
  obtain ⟨a,ha,na,za⟩ := commonNat H ho hn hz
  obtain ⟨c,hc,d⟩ := plusTotal H ho ha a ha
  obtain ⟨j,hj,s⟩ := ho.1.2 c hc
  have p : Child E a j True := ⟨c,d,fun _ => s,fun e => (e trivial).elim⟩
  have aj := (childLarger H ho ha vz za p).2
  refine ⟨j,hj,fun jn => noLoop H a ?_,?_⟩
  · exact (naturalFacts H ho a ha).2.1 j (na j jn) a aj
  · intro i hi q
    have r : Child E i j False := ⟨j,q,fun e => e.elim,fun _ => rfl⟩
    exact (childDecode H ho ha hi p r).2.mp trivial

theorem avoidsSmall (H : modelsZF E) (ho : leastInductive E o)
    (dom : ∀ x, E x A ↔ setIncl E x o) (small : injectsInto E C o) :
    ∃ K, ClosedPerfect E o (fun x => E x K) ∧ ∀ x, E x K → ¬ E x C := by
  obtain ⟨f,gf,into,inj⟩ := small
  let Q := fun j => ∃ i, E i o ∧ Double E i j ∧ ∃ x, graphValue E f x i ∧ ¬ E j x
  have d : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    unfold Q
    apply Reflection.D.ex
    apply Reflection.D.and
    · exact memParam E none o
    apply Reflection.D.and
    · exact doubleD E none (some ())
    apply Reflection.D.ex
    exact (graphDef E f none (some none)).and (Reflection.D.mem E (some (some ())) none).neg
  obtain ⟨b,hb⟩ := separate H o Q d
  let R := fun x => ∀ i j, E i o → Double E i j → (E j x ↔ E j b)
  have dr : Reflection.D E (fun s : Unit → M => R (s ())) := by
    unfold R
    apply Reflection.D.all
    apply Reflection.D.all
    apply Reflection.D.imp
    · exact memParam E (some none) o
    apply Reflection.D.imp
    · exact doubleD E (some none) none
    have a := Reflection.D.mem E (α := Option (Option Unit)) none (some (some ()))
    have v := memParam E (α := Option (Option Unit)) none b
    exact ((a.imp v).and (v.imp a)).cong fun _ => iff_iff_implies_and_implies.symm
  obtain ⟨K,hK⟩ := separate H A R dr
  have real (x) (hx : E x K) := (dom x).mp ((hK x).mp hx).1
  refine ⟨K,⟨⟨b,(hK b).mpr ⟨(dom b).mpr (fun j h => ((hb j).mp h).1),
    fun _ _ _ _ => Iff.rfl⟩⟩,real,?_,?_⟩,?_⟩
  · intro x dx close
    refine (hK x).mpr ⟨(dom x).mpr dx,?_⟩
    intro i j hi ij
    obtain ⟨m,hm,jm⟩ := ho.1.2 j (plusNat H ho hi hi ij)
    obtain ⟨y,hy,near⟩ := close m hm
    exact (near j ((jm j).mpr (.inr rfl))).trans (((hK y).mp hy).2 i j hi ij)
  · intro x hx n hn
    obtain ⟨j,hj,out,odd⟩ := freeDigit H ho n hn
    obtain ⟨y,ne,sub,keep⟩ := flip H x j
    refine ⟨y,(hK y).mpr ⟨(dom y).mpr ?_,?_⟩,ne,fun i hi =>
      (keep i (fun e => out (e ▸ hi))).symm⟩
    · intro i hi
      exact (sub i hi).elim (real x hx i) (fun e => e.symm ▸ hj)
    · intro i k hi ik
      exact (keep k (fun e => odd i hi (e ▸ ik))).trans (((hK x).mp hx).2 i k hi ik)
  · intro x hx cx
    obtain ⟨i,fi⟩ := (gf.1.1 x).mp cx
    have hi := into x i fi
    obtain ⟨j,hj,ij⟩ := plusTotal H ho hi i hi
    have eq := ((hK x).mp hx).2 i j hi ij
    have no : ¬ E j x := by
      intro h
      obtain ⟨_,k,hk,kj,y,fy,ny⟩ := (hb j).mp (eq.mp h)
      have p : Child E i j False := ⟨j,ij,fun e => e.elim,fun _ => rfl⟩
      have q : Child E k j False := ⟨j,kj,fun e => e.elim,fun _ => rfl⟩
      obtain rfl := (childDecode H ho hi hk p q).1
      exact ny (inj x y i fi fy ▸ h)
    exact no (eq.mpr ((hb j).mpr ⟨hj,i,hi,ij,x,fi,no⟩))

/-- The image of the cylinder about x of length n accumulates at y. -/
def Acc (E : M → M → Prop) (o f y x n : M) :=
  ∀ m, E m o → ∃ a b, graphValue E f a b ∧ Nearby E x a n ∧ Nearby E y b m

theorem accD (E : M → M → Prop) (o f y : M) {α : Type} (x n : α) :
    Reflection.D E (fun s => Acc E o f y (s x) (s n)) := by
  unfold Acc
  apply Reflection.D.all
  apply Reflection.D.imp
  · exact memParam E none o
  apply Reflection.D.ex
  apply Reflection.D.ex
  apply Reflection.D.and
  · exact graphDef E f (some none) none
  apply Reflection.D.and
  · exact nearbyD E (some (some (some x))) (some none) (some (some (some n)))
  exact (nearbyD E (0 : Fin 3) 1 2).sub ![.inr y,.inl none,.inl (some (some none))]

theorem accNext (H : modelsZF E) (ho : leastInductive E o)
    {f y x i j : M} (dx : setIncl E x o) (hi : E i o) (ij : Next E i j)
    (acc : Acc E o f y x i) :
    ∃ z, setIncl E z o ∧ Nearby E x z i ∧ Acc E o f y z j := by
  obtain ⟨w,ne,sub,keep⟩ := flip H x i
  have dw : setIncl E w o := fun k hk => (sub k hk).elim (dx k) (fun e => e.symm ▸ hi)
  have near : Nearby E x w i := fun k hk =>
    (keep k (fun e => noLoop H i (e ▸ hk))).symm
  have diff : ¬ (E i w ↔ E i x) := by
    intro h
    apply ne
    apply (extensionalitySemantics E).mp (H _ (by simp [memZF]))
    intro k
    by_cases e : k = i
    · exact e.symm ▸ h
    exact keep k e
  by_cases c : Acc E o f y x j
  · exact ⟨x,dx,fun _ _ => Iff.rfl,c⟩
  unfold Acc at c
  push Not at c
  obtain ⟨r,hr,bad⟩ := c
  refine ⟨w,dw,near,?_⟩
  intro m hm
  obtain ⟨l,hl,ml,rl⟩ := commonNat H ho hm hr
  obtain ⟨a,b,g,p,q⟩ := acc l hl
  refine ⟨a,b,g,?_,fun k hk => q k (ml k hk)⟩
  intro k hk
  rcases (ij k).mp hk with h|rfl
  · exact (near k h).symm.trans (p k h)
  have d : ¬ (E k x ↔ E k a) := by
    intro e
    exact bad a b g (fun u hu => ((ij u).mp hu).elim (p u) (fun t => t.symm ▸ e))
      (fun u hu => q u ((naturalFacts H ho l hl).2.1 r rl u hu))
  tauto

open private closeZero nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem chain (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) (dom : ∀ x, E x A ↔ setIncl E x o)
    {f y : M} (close : ∀ m, E m o → ∃ a b, graphValue E f a b ∧ Nearby E y b m) :
    ∃ g, graphOn E g o ∧ ∀ j, E j o → ∀ z, graphValue E g j z →
      Acc E o f y z j ∧ ∀ i x, E i j → graphValue E g i x → Nearby E x z i := by
  let T := fun i x z => Acc E o f y x i →
    Nearby E x z i ∧ ∃ j, Next E i j ∧ Acc E o f y z j
  have dt : Reflection.D E (fun v : Fin 3 → M => T (v 0) (v 1) (v 2)) := by
    unfold T
    apply Reflection.D.imp
    · exact accD E o f y 1 0
    apply Reflection.D.and
    · exact nearbyD E 1 2 0
    apply Reflection.D.ex
    exact (nextD E (some 0) none).and (accD E o f y (some 2) none)
  have serial (i) (hi : E i o) (x) (hx : E x A) : ∃ z, E z A ∧ T i x z := by
    by_cases h : Acc E o f y x i
    · obtain ⟨j,_,ij⟩ := ho.1.2 i hi
      obtain ⟨z,dz,p,q⟩ := accNext H ho ((dom x).mp hx) hi ij h
      exact ⟨z,(dom z).mpr dz,fun _ => ⟨p,j,ij,q⟩⟩
    exact ⟨x,hx,fun e => (h e).elim⟩
  obtain ⟨g,gg,_,step⟩ := indexedChoice H ho ac T dt
    ⟨o,(dom o).mpr (fun _ => id)⟩ serial
  refine ⟨g,gg,?_⟩
  apply natInd H ho
  · apply Reflection.D.all
    apply Reflection.D.imp
    · exact graphDef E g (some ()) none
    apply Reflection.D.and
    · exact accD E o f y none (some ())
    apply Reflection.D.all
    apply Reflection.D.all
    apply Reflection.D.imp
    · exact Reflection.D.mem E (some none) (some (some (some ())))
    apply Reflection.D.imp
    · exact graphDef E g (some none) none
    exact nearbyD E none (some (some none)) (some none)
  · intro j empty z _
    refine ⟨?_,fun i _ hi => (empty i hi).elim⟩
    intro m hm
    obtain ⟨a,b,h,k⟩ := close m hm
    exact ⟨a,b,h,fun i hi => (empty i hi).elim,k⟩
  · intro i j hi ij ih z gz
    obtain ⟨w,gw⟩ := (gg.1.1 i).mp hi
    obtain ⟨a,b⟩ := ih w gw
    obtain ⟨near,k,ik,h⟩ := step i j w z hi ij gw gz a
    refine ⟨nextEq H ik ij ▸ h,?_⟩
    intro r x hr gx
    rcases (ij r).mp hr with l|rfl
    · exact fun u hu => (b r x l gx u hu).trans (near u ((naturalFacts H ho i hi).2.1 r l u hu))
    exact (gg.1.2 r hi).unique gw gx ▸ near

theorem imageClosed (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default)
    {f y : M} (map : Map E o f) (dy : setIncl E y o)
    (close : ∀ m, E m o → ∃ a b, graphValue E f a b ∧ Nearby E y b m) :
    ∃ x, graphValue E f x y := by
  obtain ⟨⟨B,dom,gf⟩,into,cont⟩ := map
  obtain ⟨g,gg,props⟩ := chain H ho ac dom close
  let Q := fun k => ∃ i z, graphValue E g i z ∧ E k i ∧ E k z
  have d : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    unfold Q
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact (graphDef E g (some none) none).and
      ((Reflection.D.mem E (some (some ())) (some none)).and (Reflection.D.mem E (some (some ())) none))
  obtain ⟨x,hx⟩ := separate H o Q d
  have dx := (dom x).mpr (fun i hi => ((hx i).mp hi).1)
  obtain ⟨b,fb⟩ := (gf.1.1 x).mp dx
  have db := into x b fb
  have same (k) (hk : E k o) : E k y ↔ E k b := by
    obtain ⟨n,hn,kn⟩ := ho.1.2 k hk
    obtain ⟨i,hi,c⟩ := cont x b fb n hn
    obtain ⟨z,gz⟩ := (gg.1.1 i).mp hi
    obtain ⟨a,u,fa,p,q⟩ := (props i hi z gz).1 n hn
    have near : Nearby E x a i := by
      intro l hl
      refine Iff.trans ?_ (p l hl)
      constructor
      · intro e
        obtain ⟨_,j,w,gw,lj,lw⟩ := (hx l).mp e
        have hj := (gg.1.1 j).mpr ⟨w,gw⟩
        rcases comparable H ho i hi j hj with ji|rfl|ij
        · exact ((props i hi z gz).2 j w ji gw l lj).mp lw
        · exact (gg.1.2 j hj).unique gw gz ▸ lw
        · exact ((props j hj w gw).2 i z ij gz l hl).mpr lw
      · exact fun e => (hx l).mpr ⟨(naturalFacts H ho i hi).1 l hl,i,z,gz,hl,e⟩
    have l := (kn k).mpr (.inr rfl)
    exact (q k l).trans (c a u fa near k l).symm
  have eq : y = b := (extensionalitySemantics E).mp (H _ (by simp [memZF])) y b
    fun k => ⟨fun h => (same k (dy k h)).mp h,fun h => (same k (db k h)).mpr h⟩
  exact ⟨x,eq.symm ▸ fb⟩

theorem thinOfPerfect (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default)
    (avoid : ∀ K, ClosedPerfect E o (fun x => E x K) → ∃ x, E x K ∧ ¬ E x C) :
    Thin E o C := by
  rintro ⟨f,map,into,inj⟩
  obtain ⟨B,dom,gf⟩ := map.1
  obtain ⟨K,hK⟩ := separate H B (fun y => ∃ x, graphValue E f x y) (by
    apply Reflection.D.ex
    exact graphDef E f none (some ()))
  have hit (x y) (p : graphValue E f x y) := (hK y).mpr ⟨(dom y).mpr (map.2.1 x y p),x,p⟩
  have perfect : ClosedPerfect E o (fun x => E x K) := by
    refine ⟨?_,fun y hy => (dom y).mp ((hK y).mp hy).1,?_,?_⟩
    · obtain ⟨y,p⟩ := (gf.1.1 o).mp ((dom o).mpr (fun _ => id))
      exact ⟨y,hit o y p⟩
    · intro y dy close
      apply (hK y).mpr
      refine ⟨(dom y).mpr dy,imageClosed H ho ac map dy ?_⟩
      intro m hm
      obtain ⟨b,hb,q⟩ := close m hm
      obtain ⟨a,p⟩ := ((hK b).mp hb).2
      exact ⟨a,b,p,q⟩
    · intro y hy n hn
      obtain ⟨x,p⟩ := ((hK y).mp hy).2
      obtain ⟨m,hm,c⟩ := map.2.2 x y p n hn
      obtain ⟨w,ne,sub,keep⟩ := flip H x m
      have dx := (dom x).mp ((gf.1.1 x).mpr ⟨y,p⟩)
      have dw : setIncl E w o := fun i h => (sub i h).elim (dx i) (fun e => e.symm ▸ hm)
      obtain ⟨b,q⟩ := (gf.1.1 w).mp ((dom w).mpr dw)
      exact ⟨b,hit w b q,fun e => ne (inj w x y (e ▸ q) p),
        c w b q fun i hi => (keep i (fun e => noLoop H m (e ▸ hi))).symm⟩
  obtain ⟨y,hy,ny⟩ := avoid K perfect
  obtain ⟨x,p⟩ := ((hK y).mp hy).2
  exact ny (into x y p)

def Domain (E : M → M → Prop) (o : M) (t : Bernstein.Test) (r C : M) :=
  ∀ x, E x C ↔ setIncl E x o ∧
    ∃ d f g b, Binary E o d ∧ Binary E o f ∧ Binary E o g ∧ Binary E o b ∧
      Matrix E o t r x d f g b

theorem firstColor (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) (dom : ∀ x, E x A ↔ setIncl E x o)
    {P : Programs} {R : M → M → Prop} {test : Bool → Bernstein.Test} {r : M}
    (result : Result E o P r R test) (color : Domain E o (test false) r C) :
    ¬ injectsInto E C o ∧ Thin E o C := by
  obtain ⟨h,B,_,col,meet,cert⟩ := result
  have same (x) : E x C ↔ E x (B false) := by
    rw [color x]
    constructor
    · exact fun e => ((cert false x e.1).1).mpr e.2
    · intro e
      have dx := ((col false x).mp e).1
      exact ⟨dx,((cert false x dx).1).mp e⟩
  constructor
  · intro small
    obtain ⟨K,hK,disj⟩ := avoidsSmall H ho dom small
    obtain ⟨x,hx,bx⟩ := meet K hK false
    exact disj x hx ((same x).mpr bx)
  · apply thinOfPerfect H ho ac
    intro K hK
    obtain ⟨x,hx,bx⟩ := meet K hK true
    refine ⟨x,hx,fun cx => ?_⟩
    have yes := ((col true x).mp bx).2.mpr rfl
    exact Bool.false_ne_true (((col false x).mp ((same x).mp cx)).2.mp yes)

local macro "thinSolveDef" : tactic => `(tactic|
  (repeat' first
    | with_reducible apply Reflection.D.and
    | with_reducible apply Reflection.D.ex
    | with_reducible apply Reflection.D.all
    | with_reducible apply Reflection.D.neg
    | with_reducible apply Reflection.D.imp
    | with_reducible apply Reflection.D.mem
    | with_reducible apply eqD
    | with_reducible apply graphOnD
    | with_reducible apply Reflection.graphD
    | with_reducible apply inclD
    | with_reducible apply pairD
    | dsimp only [Function.comp_apply]))

section Definability
variable (E : M → M → Prop) {α : Type}

theorem hfD (o x : α) : Reflection.D E (fun s => HF E (s o) (s x)) := by
  unfold HF injectsInto
  thinSolveDef

theorem binaryD (o x : α) : Reflection.D E (fun s => Binary E (s o) (s x)) := by
  unfold Binary
  thinSolveDef

theorem packD (d f g a z : α) :
    Reflection.D E (fun s => Pack E (s d) (s f) (s g) (s a) (s z)) := by
  unfold Pack
  thinSolveDef

theorem holdsD (t : Bernstein.Test) (o r x d f g a y : α) (v : ℕ → α) :
    Reflection.D E (fun s => Bernstein.Test.holds E (s o)
      (Bernstein.Test.oracles E (s r) (s x) (s d) (s f) (s g) (s a) (s y)) (s ∘ v) t) := by
  induction t generalizing α with
  | eq i j => exact eqD E (v i) (v j)
  | mem i j => exact Reflection.D.mem E (v i) (v j)
  | neg _ ih => exact (ih o r x d f g a y v).neg
  | conj _ _ ih jh => exact (ih o r x d f g a y v).and (jh o r x d f g a y v)
  | bit l i j =>
    simp only [Bernstein.Test.holds,Function.comp_apply]
    apply Reflection.D.and (Reflection.D.mem E (v i) o)
    apply Reflection.D.and (Reflection.D.mem E (v j) o)
    fin_cases l
    · exact Reflection.D.mem E (v i) r
    · exact Reflection.D.mem E (v i) x
    · exact Reflection.graphD E d (v i) (v j)
    · exact Reflection.graphD E f (v i) (v j)
    · exact Reflection.graphD E g (v i) (v j)
    · exact Reflection.graphD E a (v i) (v j)
    · exact Reflection.D.mem E (v i) y
  | ex t ih =>
    simp only [Bernstein.Test.holds]
    apply Reflection.D.ex
    apply Reflection.D.and (hfD E (some o) none)
    apply (ih (some o) (some r) (some x) (some d) (some f) (some g) (some a) (some y)
      (fun i => Nat.casesOn i none (some ∘ v))).cong
    intro s
    apply iff_of_eq
    congr 1
    funext i
    cases i <;> rfl

theorem matrixD (t : Bernstein.Test) (o r x d f g a : α) :
    Reflection.D E (fun s => Matrix E (s o) t (s r) (s x) (s d) (s f) (s g) (s a)) := by
  unfold Matrix
  apply Reflection.D.all
  exact (inclD E none (some o)).imp (holdsD E t (some o) (some r) (some x)
    (some d) (some f) (some g) (some a) none (fun _ => some o))


end Definability

theorem relD (E : M → M → Prop) (t : Bernstein.Test) {α : Type} (o r x z : α) :
    Reflection.D E (fun s => ThinTrees.Accept E (s o) t (s r) (s x) (s z)) := by
  unfold ThinTrees.Accept
  thinSolveDef
  all_goals first | apply binaryD | apply packD | apply matrixD


theorem packed (H : modelsZF E) (d f g a : M) : ∃ z, Pack E d f g a z := by
  obtain ⟨u,p,_⟩ := pairExists E H d f
  obtain ⟨v,q,_⟩ := pairExists E H g a
  obtain ⟨z,k,_⟩ := pairExists E H u v
  exact ⟨z,u,v,p,q,k⟩

theorem unpack (H : modelsZF E) {t : Bernstein.Test} {r x z d f g a : M}
    (h : ThinTrees.Accept E o t r x z) (p : Pack E d f g a z) : Matrix E o t r x d f g a := by
  obtain ⟨b,c,i,j,_,_,_,_,⟨u,v,e,l,m⟩,q⟩ := h
  obtain ⟨w,s,k,n,h⟩ := p
  obtain ⟨rfl,rfl⟩ := (pairEquality E H u v w s z z m h).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E H b c d f u u e k).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E H i j g a v v l n).mp rfl
  exact q

theorem domain_iff (H : modelsZF E) {t : Bernstein.Test} {r : M}
    (color : Domain E o t r C) {x} (dx : setIncl E x o) :
    E x C ↔ ∃ z, ThinTrees.Accept E o t r x z := by
  rw [color x, and_iff_right dx]
  constructor
  · rintro ⟨d,f,g,a,bd,bf,bg,ba,m⟩
    obtain ⟨z,h⟩ := packed H d f g a
    exact ⟨z,d,f,g,a,bd,bf,bg,ba,h,m⟩
  · rintro ⟨z,d,f,g,a,bd,bf,bg,ba,_,m⟩
    exact ⟨d,f,g,a,bd,bf,bg,ba,m⟩

def Uniformizes (E : M → M → Prop) (o : M) (t p : Bernstein.Test) (r k : M) :=
  ∀ x, setIncl E x o →
    (∀ z, ThinTrees.Accept E o p k x z → ThinTrees.Accept E o t r x z) ∧
    ((∃ z, ThinTrees.Accept E o t r x z) → ∃! z, ThinTrees.Accept E o p k x z)

theorem buildGraph (H : modelsZF E) {t p : Bernstein.Test} {r k : M}
    (color : Domain E o t r C) (dk : setIncl E k o)
    (sel : Uniformizes E o t p r k) : ∃ G, Selects E o t p r C k G := by
  have d : Reflection.D E (fun s : Bool → M => ThinTrees.Accept E o p k (s true) (s false)) :=
    (relD E p (0 : Fin 4) 1 2 3).sub ![.inr o,.inr k,.inl true,.inl false]
  obtain ⟨_,q,v,hq⟩ := Reflection.D.binary (R := ThinTrees.Accept E o p k) d
  obtain ⟨G,hG,eq⟩ := graphOf H C (ThinTrees.Accept E o p k) q v hq (fun x hx => by
    have dx := ((color x).mp hx).1
    exact (sel x dx).2 ((domain_iff H color dx).mp hx))
  refine ⟨G,dk,hG,?_,?_⟩
  · intro x z g
    obtain ⟨cx,d,f,b,a,bd,bf,bb,ba,pack,_⟩ := (eq x z).mp g
    exact ⟨((color x).mp cx).1,d,f,b,a,bd,bf,bb,ba,pack⟩
  · intro x d f g a z dx bd bf bg ba pack
    refine ⟨⟨fun h => unpack H ((eq x z).mp h).2 pack,?_⟩,
      fun h => unpack H ((sel x dx).1 z ((eq x z).mp h).2) pack⟩
    intro m
    have h : ThinTrees.Accept E o p k x z := ⟨d,f,g,a,bd,bf,bg,ba,pack,m⟩
    exact (eq x z).mpr ⟨(domain_iff H color dx).mpr ⟨z,(sel x dx).1 z h⟩,h⟩

def InternalUniformization : Prop :=
  ∀ t : Bernstein.Test, ∃ p : Bernstein.Test,
    ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), modelsZF F →
      Core.satisfies F Core.choiceAx default →
      ∀ w, leastInductive F w → ∀ r, setIncl F r w →
        ∃ k, setIncl F k w ∧ Uniformizes F w t p r k

theorem ofInternalUniformization (uniform : InternalUniformization.{u}) :
    Expected.thinGraph.{u} := by
  obtain ⟨P,q,c,test,B⟩ := Bernstein.bernstein.{u}
  obtain ⟨p,U⟩ := uniform (test false)
  refine ⟨P,q,c,test,p,?_⟩
  intro N _ F H w hw r dr
  obtain ⟨K,m,ne,v,a,hv,ha,I,R⟩ := B F H w hw r dr
  let S := relativeL F P r
  let J := sub F S
  have Z : modelsZF J := fun σ h => K.2.2 σ ((memZFC σ).mpr (.inr h))
  have ac : Core.satisfies J Core.choiceAx default := K.2.2 _ ((memZFC _).mpr (.inl rfl))
  refine ⟨K,m,ne,v,a,hv,ha,I,R,?_⟩
  intro C color
  obtain ⟨A,_,_,dom,_⟩ := I.2.2.2.2.2.2
  obtain ⟨large,thin⟩ := firstColor Z I.1 ac dom R color
  obtain ⟨k,dk,sel⟩ := U J Z ac v I.1 a I.2.1
  obtain ⟨G,g⟩ := buildGraph Z color dk sel
  exact ⟨large,thin,k,G,g,fun h => large (domain_small Z g.2.1 h),thinProduct_of_thin g.2.1 thin⟩


/-- A choice from each nonempty fiber of a definable relation. -/
theorem chooseEach (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (B : M) (R : M → M → Prop)
    (defn : Reflection.D E (fun s : Bool → M => R (s true) (s false)))
    (total : ∀ i, E i A → ∃ x, E x B ∧ R i x) :
    ∃ g, graphOn E g A ∧ ∀ i x, graphValue E g i x → E x B ∧ R i x := by
  let P := fun i b => ∀ x, E x b ↔ E x B ∧ R i x
  have dp : Reflection.D E (fun s : Bool → M => P (s true) (s false)) := by
    unfold P
    apply Reflection.D.all
    have l := Reflection.D.mem E none (some false)
    have r := (memParam E none B).and
      (defn.sub (fun j => if j then .inl (some true) else .inl none))
    exact ((l.imp r).and (r.imp l)).cong fun _ => iff_iff_implies_and_implies.symm
  have ex (i) (_ : E i A) : ∃! b, P i b := by
    obtain ⟨b,hb⟩ := separate H B (R i) (defn.sub fun j => if j then .inr i else .inl ())
    exact ⟨b,hb,fun c hc => (extensionalitySemantics E).mp (H _ (by simp [memZF]))
      c b fun x => (hc x).trans (hb x).symm⟩
  obtain ⟨_,q,v,hq⟩ := Reflection.D.binary (R := P) dp
  obtain ⟨f,gf,eq⟩ := graphOf H A P q v hq ex
  obtain ⟨g,gg,sel⟩ := (choiceSemantics E).mp ac A f ⟨gf,by
    intro i hi b h
    obtain ⟨x,hx⟩ := total i hi
    exact ⟨x,(((eq i b).mp h).2 x).mpr hx⟩⟩
  refine ⟨g,gg,?_⟩
  intro i x hx
  have hi := (gg.1.1 i).mpr ⟨x,hx⟩
  obtain ⟨b,hb⟩ := (gf.1.1 i).mp hi
  obtain ⟨w,hw,gw⟩ := sel i hi b hb
  rw [(gg.1.2 i hi).unique hx gw]
  exact (((eq i b).mp hb).2 w).mp hw

def MinAt (E : M → M → Prop) (B : M) (L : M → M → M → Prop) (i x : M) :=
  ∀ y, E y B → L i x y

/-- Sectionwise properties of the lexicographic weak rank comparisons.
The sequence in the limit law is a set in the model. -/
structure SectionScale (E : M → M → Prop) (o B : M) (L : M → M → M → Prop) : Prop where
  definable : Reflection.D E (fun s : Fin 3 → M => L (s 0) (s 1) (s 2))
  trans : ∀ i, E i o → ∀ x y z, E x B → E y B → E z B → L i x y → L i y z → L i x z
  minimum : (∃ x, E x B) → ∀ i, E i o → ∃ x, E x B ∧ MinAt E B L i x
  nested : ∀ i j x, E i j → E j o → E x B → MinAt E B L j x → MinAt E B L i x
  separates : ∀ x y, E x B → E y B → (∀ i, E i o → L i x y ∧ L i y x) → x = y
  stable : ∀ g, graphOn E g o → (∀ i x, graphValue E g i x → E x B) →
    (∀ i j x y, E i j → graphValue E g i x → graphValue E g j y → L i x y ∧ L i y x) →
    ∃ x, E x B ∧ ∀ i y, graphValue E g i y → L i x y

theorem simultaneous (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    {B : M} {L : M → M → M → Prop} (s : SectionScale E o B L) (ne : ∃ x, E x B) :
    ∃! x, E x B ∧ ∀ i, E i o → MinAt E B L i x := by
  have d : Reflection.D E (fun v : Bool → M => MinAt E B L (v true) (v false)) := by
    unfold MinAt
    apply Reflection.D.all
    exact (memParam E none B).imp
      (s.definable.sub ![.inl (some true),.inl (some false),.inl none])
  obtain ⟨g,gg,mins⟩ := chooseEach H ac B (MinAt E B L) d (s.minimum ne)
  obtain ⟨x,hx,bound⟩ := s.stable g gg (fun i z h => (mins i z h).1) (by
    intro i j u v ij a b
    obtain ⟨hu,m⟩ := mins i u a
    obtain ⟨hv,n⟩ := mins j v b
    exact ⟨m v hv,s.nested i j v ij ((gg.1.1 j).mpr ⟨v,b⟩) hv n u hu⟩)
  have least (i) (hi : E i o) : MinAt E B L i x := by
    obtain ⟨y,gy⟩ := (gg.1.1 i).mp hi
    obtain ⟨hy,m⟩ := mins i y gy
    exact fun z hz => s.trans i hi x y z hx hy hz (bound i y gy) (m z hz)
  exact ⟨x,⟨hx,least⟩,fun y h => s.separates y x h.1 hx fun i hi =>
    ⟨h.2 i hi x hx,least i hi y h.1⟩⟩

theorem certificateBound (H : modelsZF E) (o : M) :
    ∃ U, ∀ (t : Bernstein.Test) (r x z : M), ThinTrees.Accept E o t r x z → E z U := by
  obtain ⟨D,hD,_⟩ := existsProduct E H o o
  obtain ⟨V,hV⟩ := (powerSetSemantics E).mp (H _ (by simp [memZF])) D
  have bin (d) (bd : Binary E o d) : E d V := by
    apply (hV d).mpr
    intro z hz
    obtain ⟨i,j,hi,hj,k⟩ := bd z hz
    exact (hD z).mpr ⟨i,hi,j,hj,k⟩
  obtain ⟨W,hW,_⟩ := existsProduct E H V V
  obtain ⟨U,hU,_⟩ := existsProduct E H W W
  refine ⟨U,?_⟩
  intro t r x z
  rintro ⟨d,f,g,a,bd,bf,bg,ba,⟨u,v,p,q,k⟩,_⟩
  exact (hU z).mpr ⟨u,(hW u).mpr ⟨d,bin d bd,f,bin f bf,p⟩,
    v,(hW v).mpr ⟨g,bin g bg,a,bin a ba,q⟩,k⟩

theorem sectionSet (H : modelsZF E) (o : M) (t : Bernstein.Test) (r x : M) :
    ∃ B, ∀ z, E z B ↔ ThinTrees.Accept E o t r x z := by
  obtain ⟨U,hu⟩ := certificateBound H o
  obtain ⟨B,hB⟩ := separate H U (ThinTrees.Accept E o t r x)
    ((relD E t (0 : Fin 4) 1 2 3).sub ![.inr o,.inr r,.inr x,.inl ()])
  exact ⟨B,fun z => (hB z).trans (and_iff_right_of_imp (hu t r x z))⟩

/-- Bare selection gives the cardinality and topology, without a complexity bound. -/
theorem internalGraph (H : modelsZF E) (ho : leastInductive E o)
    (ac : Core.satisfies E Core.choiceAx default) (dom : ∀ x, E x A ↔ setIncl E x o)
    {P : Programs} {R : M → M → Prop} {test : Bool → Bernstein.Test} {r : M}
    (result : Result E o P r R test) :
    ∃ C, Domain E o (test false) r C ∧ ¬ injectsInto E C o ∧ Thin E o C ∧
      ∃ G, graphOn E G C ∧ (∀ x z, graphValue E G x z → ThinTrees.Accept E o (test false) r x z) ∧
        ¬ injectsInto E G o ∧ ThinProduct E o G := by
  have res := result
  obtain ⟨_,B,_,col,_,cert⟩ := res
  have color : Domain E o (test false) r (B false) := by
    intro x
    constructor
    · intro h
      have dx := ((col false x).mp h).1
      exact ⟨dx,((cert false x dx).1).mp h⟩
    · exact fun h => ((cert false x h.1).1).mpr h.2
  obtain ⟨large,thin⟩ := firstColor H ho ac dom result color
  obtain ⟨U,hu⟩ := certificateBound H o
  have d : Reflection.D E (fun s : Bool → M => ThinTrees.Accept E o (test false) r (s true) (s false)) :=
    (relD E (test false) (0 : Fin 4) 1 2 3).sub ![.inr o,.inr r,.inl true,.inl false]
  obtain ⟨G,g,sel⟩ := chooseEach H ac (A := B false) U _ d (by
    intro x hx
    obtain ⟨z,h⟩ := (domain_iff H color ((color x).mp hx).1).mp hx
    exact ⟨z,hu _ _ _ _ h,h⟩)
  exact ⟨B false,color,large,thin,G,g,fun x z h => (sel x z h).2,
    fun h => large (domain_small H g h),thinProduct_of_thin g thin⟩

/-- Isolated remaining construction. For the four relation coordinates,
compile the universal weak comparisons with all competitors into p. -/
def ScaleConstruction : Prop :=
  ∀ t : Bernstein.Test, ∃ p : Bernstein.Test,
    ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), modelsZF F →
      Core.satisfies F Core.choiceAx default →
      ∀ w, leastInductive F w → ∀ r, setIncl F r w →
        ∃ k, setIncl F k w ∧ ∀ x, setIncl F x w →
          ∀ B, (∀ z, F z B ↔ ThinTrees.Accept F w t r x z) →
            ∃ L, SectionScale F w B L ∧
              ∀ z, ThinTrees.Accept F w p k x z ↔ F z B ∧ ∀ i, F i w → MinAt F B L i z

theorem uniformizationOfScales (build : ScaleConstruction.{u}) :
    InternalUniformization.{u} := by
  intro t
  obtain ⟨p,compile⟩ := build t
  refine ⟨p,?_⟩
  intro N _ F H ac w hw r dr
  obtain ⟨k,dk,scale⟩ := compile F H ac w hw r dr
  refine ⟨k,dk,?_⟩
  intro x dx
  obtain ⟨B,hB⟩ := sectionSet H w t r x
  obtain ⟨L,s,eq⟩ := scale x dx B hB
  refine ⟨fun z h => (hB z).mp ((eq z).mp h).1,?_⟩
  rintro ⟨z,hz⟩
  obtain ⟨y,hy,unique⟩ := simultaneous H ac s ⟨z,(hB z).mpr hz⟩
  exact ⟨y,(eq y).mpr hy,fun b hb => unique b ((eq b).mp hb)⟩

theorem ofScales (build : ScaleConstruction.{u}) : Expected.thinGraph.{u} :=
  ofInternalUniformization (uniformizationOfScales build)


namespace Coordinates
variable {B : M} {R : M → M → M → Prop}

/-- Weak comparison of the tuples through i. A coordinate is tested
whenever the competitor was no worse at every earlier coordinate. -/
def Lex (E : M → M → Prop) (R : M → M → M → Prop) (i x y : M) :=
  ∀ j, E j i ∨ j = i → (∀ k, E k j → R k y x) → R j x y

def Def (E : M → M → Prop) (R : M → M → M → Prop) :=
  Reflection.D E (fun s : Fin 3 → M => R (s 0) (s 1) (s 2))

theorem lexD (d : Def E R) : Def E (Lex E R) := by
  unfold Def Lex
  apply Reflection.D.all
  apply Reflection.D.imp
  · exact orD (Reflection.D.mem E none (some 0)) (eqD E none (some 0))
  apply Reflection.D.imp
  · apply Reflection.D.all
    exact (Reflection.D.mem E none (some none)).imp
      (Reflection.D.sub d ![.inl none,.inl (some (some 2)),.inl (some (some 1))])
  exact Reflection.D.sub d ![.inl none,.inl (some 1),.inl (some 2)]

theorem minD (d : Def E R) (B : M) {α : Type} (i x : α) :
    Reflection.D E (fun s => MinAt E B R (s i) (s x)) := by
  unfold MinAt
  apply Reflection.D.all
  exact (memParam E none B).imp
    (Reflection.D.sub d ![.inl (some i),.inl (some x),.inl none])

omit [Nonempty M] in
theorem zero {i x y : M} (h : voidSet E i) : Lex E R i x y ↔ R i x y := by
  refine ⟨fun l => l i (.inr rfl) fun k hk => (h k hk).elim,?_⟩
  rintro r j (lt|rfl) _
  · exact (h j lt).elim
  exact r

omit [Nonempty M] in
theorem succ {i j x y : M} (h : Next E i j) :
    Lex E R j x y ↔ Lex E R i x y ∧ ((∀ k, E k j → R k y x) → R j x y) := by
  refine ⟨fun l => ⟨fun k hk => l k (.inl ((h k).mpr hk)),l j (.inr rfl)⟩,?_⟩
  rintro ⟨l,r⟩ k (lt|rfl)
  · exact l k ((h k).mp lt)
  exact r

section Model
variable (H : modelsZF E) (ho : leastInductive E o)
include H ho

theorem restrict {i j x y : M} (ij : E i j) (hj : E j o)
    (h : Lex E R j x y) : Lex E R i x y := by
  rintro k (ki|rfl)
  · exact h k (.inl ((naturalFacts H ho j hj).2.1 i ij k ki))
  exact h k (.inl ij)

theorem tie (d : Def E R) (x y : M) :
    ∀ i, E i o → Lex E R i x y → Lex E R i y x → R i x y ∧ R i y x := by
  have all : ∀ i, E i o → Lex E R i x y → Lex E R i y x →
      ∀ k, E k i ∨ k = i → R k x y ∧ R k y x := by
    apply natInd H ho
    · apply Reflection.D.imp
      · exact Reflection.D.sub (lexD d) ![.inl (),.inr x,.inr y]
      apply Reflection.D.imp
      · exact Reflection.D.sub (lexD d) ![.inl (),.inr y,.inr x]
      apply Reflection.D.all
      apply Reflection.D.imp
      · exact orD (Reflection.D.mem E none (some ())) (eqD E none (some ()))
      exact (Reflection.D.sub d ![.inl none,.inr x,.inr y]).and
        (Reflection.D.sub d ![.inl none,.inr y,.inr x])
    · rintro i hi l r k (lt|rfl)
      · exact (hi k lt).elim
      exact ⟨(zero hi).mp l,(zero hi).mp r⟩
    · intro i j _ ij ih l r
      have prev := ih ((succ ij).mp l).1 ((succ ij).mp r).1
      rintro k (lt|rfl)
      · exact prev k ((ij k).mp lt)
      exact ⟨((succ ij).mp l).2 (fun u hu => (prev u ((ij u).mp hu)).2),
        ((succ ij).mp r).2 (fun u hu => (prev u ((ij u).mp hu)).1)⟩
  exact fun i hi l r => all i hi l r i (.inr rfl)

theorem step {i j x y : M} (hi : E i o) (ij : Next E i j) (d : Def E R) :
    Lex E R j x y ↔ Lex E R i x y ∧ (Lex E R i y x → R j x y) := by
  rw [succ ij]
  apply and_congr_right
  intro l
  refine ⟨fun h r => h ?_,fun h t => h (fun k hk _ => t k ((ij k).mpr hk))⟩
  intro k hk
  rcases (ij k).mp hk with lt|rfl
  · exact (tie H ho d x y k ((naturalFacts H ho i hi).1 k lt)
      (restrict H ho lt hi l) (restrict H ho lt hi r)).2
  exact (tie H ho d x y k hi l r).2

open private closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

def TransOn (E : M → M → Prop) (B : M) (R : M → M → M → Prop) (i : M) :=
  ∀ x y z, E x B → E y B → E z B → R i x y → R i y z → R i x z

theorem transitive (d : Def E R) (tr : ∀ i, E i o → TransOn E B R i) :
    ∀ i, E i o → TransOn E B (Lex E R) i := by
  apply natInd H ho
  · unfold TransOn
    apply Reflection.D.all
    apply Reflection.D.all
    apply Reflection.D.all
    apply Reflection.D.imp
    · exact memParam E (some (some none)) B
    apply Reflection.D.imp
    · exact memParam E (some none) B
    apply Reflection.D.imp
    · exact memParam E none B
    apply Reflection.D.imp
    · exact Reflection.D.sub (lexD d) ![.inl (some (some (some ()))),.inl (some (some none)),.inl (some none)]
    apply Reflection.D.imp
    · exact Reflection.D.sub (lexD d) ![.inl (some (some (some ()))),.inl (some none),.inl none]
    exact Reflection.D.sub (lexD d) ![.inl (some (some (some ()))),.inl (some (some none)),.inl none]
  · intro i hi x y z hx hy hz l r
    exact (zero hi).mpr (tr i (closeZero H ho.1 hi) x y z hx hy hz
      ((zero hi).mp l) ((zero hi).mp r))
  · intro i j hi ij ih x y z hx hy hz l r
    obtain ⟨a,b⟩ := (step H ho hi ij d).mp l
    obtain ⟨c,e⟩ := (step H ho hi ij d).mp r
    refine (step H ho hi ij d).mpr ⟨ih x y z hx hy hz a c,fun back => ?_⟩
    exact tr j (closeNext H ho.1 hi ij) x y z hx hy hz
      (b (ih y z x hy hz hx c back)) (e (ih z x y hz hx hy back a))

/-- Each component has a minimum on every internal nonempty subset. -/
def Minima (E : M → M → Prop) (o B : M) (R : M → M → M → Prop) :=
  ∀ i, E i o → ∀ U, setIncl E U B → (∃ x, E x U) → ∃ x, E x U ∧ MinAt E U R i x

theorem minima (d : Def E R) (tr : ∀ i, E i o → TransOn E B R i)
    (m : Minima E o B R) (ne : ∃ x, E x B) :
    ∀ i, E i o → ∃ x, E x B ∧ MinAt E B (Lex E R) i x := by
  apply natInd H ho
  · apply Reflection.D.ex
    exact (memParam E none B).and (minD (lexD d) B (some ()) none)
  · intro i vi
    obtain ⟨x,hx,p⟩ := m i (closeZero H ho.1 vi) B (fun _ => id) ne
    exact ⟨x,hx,fun y hy => (zero vi).mpr (p y hy)⟩
  · rintro i j hi ij ⟨x,hx,p⟩
    obtain ⟨U,hU⟩ := separate H B (MinAt E B (Lex E R) i)
      ((minD (lexD d) B true false).sub (fun b => if b then .inr i else .inl ()))
    obtain ⟨y,hy,q⟩ := m j (closeNext H ho.1 hi ij) U (fun z hz => ((hU z).mp hz).1)
      ⟨x,(hU x).mpr ⟨hx,p⟩⟩
    obtain ⟨by',r⟩ := (hU y).mp hy
    refine ⟨y,by',fun z hz => (step H ho hi ij d).mpr ⟨r z hz,fun back => ?_⟩⟩
    exact q z ((hU z).mpr ⟨hz,fun w hw =>
      transitive H ho d tr i hi z y w hz by' hw back (r w hw)⟩)

structure Components (E : M → M → Prop) (o B : M) (R : M → M → M → Prop) : Prop where
  definable : Def E R
  trans : ∀ i, E i o → TransOn E B R i
  minimum : Minima E o B R
  separates : ∀ x y, E x B → E y B → (∀ i, E i o → R i x y ∧ R i y x) → x = y
  stable : ∀ g, graphOn E g o → (∀ i x, graphValue E g i x → E x B) →
    (∀ i j x y, E i j → graphValue E g i x → graphValue E g j y → R i x y ∧ R i y x) →
    ∃ x, E x B ∧ ∀ i y, graphValue E g i y → R i x y

theorem scale (s : Components E o B R) : SectionScale E o B (Lex E R) := by
  refine ⟨lexD s.definable,transitive H ho s.definable s.trans,
    minima H ho s.definable s.trans s.minimum,?_,?_,?_⟩
  · exact fun _ _ _ ij hj _ m y hy => restrict H ho ij hj (m y hy)
  · exact fun x y hx hy h => s.separates x y hx hy fun i hi =>
      tie H ho s.definable x y i hi (h i hi).1 (h i hi).2
  · intro g gg into fixed
    have same (i j x y) (ij : E i j) (p : graphValue E g i x) (q : graphValue E g j y) :=
      tie H ho s.definable x y i ((gg.1.1 i).mpr ⟨x,p⟩)
        (fixed i j x y ij p q).1 (fixed i j x y ij p q).2
    obtain ⟨x,hx,lim⟩ := s.stable g gg into same
    refine ⟨x,hx,?_⟩
    rintro i y p k (ki|rfl) _
    · have hk := (naturalFacts H ho i ((gg.1.1 i).mpr ⟨y,p⟩)).1 k ki
      obtain ⟨z,q⟩ := (gg.1.1 k).mp hk
      exact s.trans k hk x z y hx (into k z q) (into i y p) (lim k z q) (same k i z y ki q p).1
    exact lim k y p
end Model
end Coordinates

namespace Simulation
open private relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02

variable {S T U a b c : M}

/-- A simulation only has to answer moves in the left tree. Its code
can therefore be existentially quantified in an analytic comparison. -/
def Forth (E : M → M → Prop) (o S T : M) (P : M → M → Prop) (a b : M) :=
  ∀ i, E i o → graphValue E S i a →
    ∃ j, E j o ∧ graphValue E T j b ∧ P i j

def Le (E : M → M → Prop) (o S T a b : M) :=
  ∃ w, Binary E o w ∧ graphValue E w a b ∧
    ∀ x y, graphValue E w x y → Forth E o S T (graphValue E w) x y

def Lt (E : M → M → Prop) (o S T a b : M) :=
  ∃ j, E j o ∧ graphValue E T j b ∧ Le E o S T a j

set_option maxHeartbeats 1200000 in
theorem leD (E : M → M → Prop) {α : Type} (o S T a b : α) :
    Reflection.D E (fun s => Le E (s o) (s S) (s T) (s a) (s b)) := by
  unfold Le Forth
  thinSolveDef
  all_goals apply binaryD

theorem ltD (E : M → M → Prop) {α : Type} (o S T a b : α) :
    Reflection.D E (fun s => Lt E (s o) (s S) (s T) (s a) (s b)) := by
  unfold Lt
  thinSolveDef
  all_goals apply leD

omit [Nonempty M] in
theorem move (p : Le E o S T a b) : Forth E o S T (Le E o S T) a b := by
  obtain ⟨w,d,h,k⟩ := p
  intro i hi e
  obtain ⟨j,hj,f,l⟩ := k a b h i hi e
  exact ⟨j,hj,f,w,d,l,k⟩

section ZF
variable (H : modelsZF E)
include H

theorem coinduct {P : M → M → Prop}
    (d : Reflection.D E (fun s : Bool → M => P (s true) (s false)))
    (step : ∀ x y, E x o → E y o → P x y → Forth E o S T P x y)
    (ha : E a o) (hb : E b o) (p : P a b) : Le E o S T a b := by
  obtain ⟨_,q,v,hq⟩ := Reflection.D.binary (R := P) d
  obtain ⟨w,typed,eq⟩ := relationOf H o o P q v hq
  refine ⟨w,?_,(eq a b).mpr ⟨ha,hb,p⟩,?_⟩
  · intro z hz
    obtain ⟨i,hi,j,hj,k⟩ := typed z hz
    exact ⟨i,j,hi,hj,k⟩
  · intro x y h i hi ix
    obtain ⟨hx,hy,r⟩ := (eq x y).mp h
    obtain ⟨j,hj,jy,s⟩ := step x y hx hy r i hi ix
    exact ⟨j,hj,jy,(eq i j).mpr ⟨hi,hj,s⟩⟩

theorem refl (S : M) (ha : E a o) : Le E o S S a a := by
  apply coinduct H (P := Eq) (eqD E true false) _ ha ha rfl
  rintro x _ _ _ rfl i hi e
  exact ⟨i,hi,e,rfl⟩

theorem trans (ha : E a o) (hb : E b o) (hc : E c o)
    (p : Le E o S T a b) (q : Le E o T U b c) : Le E o S U a c := by
  let P := fun x y => ∃ z, E z o ∧ Le E o S T x z ∧ Le E o T U z y
  have d : Reflection.D E (fun s : Bool → M => P (s true) (s false)) := by
    unfold P
    apply Reflection.D.ex
    exact (memParam E none o).and
      (((leD E (0 : Fin 5) 1 2 3 4).sub ![.inr o,.inr S,.inr T,.inl (some true),.inl none]).and
       ((leD E (0 : Fin 5) 1 2 3 4).sub ![.inr o,.inr T,.inr U,.inl none,.inl (some false)]))
  refine coinduct H d ?_ ha hc ⟨b,hb,p,q⟩
  rintro x y _ _ ⟨z,_,l,r⟩ i hi e
  obtain ⟨j,hj,f,t⟩ := move l i hi e
  obtain ⟨k,hk,g,u⟩ := move r j hj f
  exact ⟨k,hk,g,j,hj,t,u⟩

theorem fold (ha : E a o) (hb : E b o) (p : Forth E o S T (Le E o S T) a b) :
    Le E o S T a b := by
  let P := fun x y => (x = a ∧ y = b) ∨ Le E o S T x y
  have d : Reflection.D E (fun s : Bool → M => P (s true) (s false)) := by
    apply orD
    · exact ((eqD E true false).sub fun j => if j then .inl true else .inr a).and
        ((eqD E true false).sub fun j => if j then .inl false else .inr b)
    exact (leD E (0 : Fin 5) 1 2 3 4).sub ![.inr o,.inr S,.inr T,.inl true,.inl false]
  refine coinduct H d ?_ ha hb (.inl ⟨rfl,rfl⟩)
  intro x y _ _ h i hi e
  have m : Forth E o S T (Le E o S T) x y := by
    rcases h with ⟨rfl,rfl⟩|l
    · exact p
    exact move l
  obtain ⟨j,hj,f,t⟩ := m i hi e
  exact ⟨j,hj,f,.inr t⟩

open Core.Recursion

theorem minimal (wf : minimalProperty E o T) (P : M → Prop)
    (d : Reflection.D E (fun s : Unit → M => P (s ())))
    (h : ∃ x, E x o ∧ P x) :
    ∃ x, E x o ∧ P x ∧ ∀ y, E y o → graphValue E T y x → ¬ P y := by
  obtain ⟨U,eq⟩ := separate H o P d
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,hz,m⟩ := wf U (fun i hi => ((eq i).mp hi).1) ⟨x,(eq x).mpr hx⟩
  exact ⟨z,((eq z).mp hz).1,((eq z).mp hz).2,fun y hy yz p => m y ((eq y).mpr ⟨hy,p⟩) yz⟩

theorem irreflexive (wf : minimalProperty E o T) (hb : E b o) :
    ¬ Lt E o T T b b := by
  intro bad
  obtain ⟨x,_,⟨y,hy,f,p⟩,m⟩ := minimal H wf (fun i => Lt E o T T i i)
    ((ltD E (0 : Fin 5) 1 2 3 4).sub ![.inr o,.inr T,.inr T,.inl (),.inl ()]) ⟨b,hb,bad⟩
  exact m y hy f (move p y hy f)

/-- The right tree alone needs to be well founded. This matters when
the left input is an arbitrary competitor in the analytic test. -/
theorem alternative (wf : minimalProperty E o T) (ha : E a o) (hb : E b o) :
    Le E o S T a b ∨ Lt E o T S b a := by
  let P := fun y => ∃ x, E x o ∧ ¬ Le E o S T x y ∧ ¬ Lt E o T S y x
  have d : Reflection.D E (fun s : Unit → M => P (s ())) := by
    unfold P
    apply Reflection.D.ex
    apply Reflection.D.and (memParam E none o)
    exact ((leD E (0 : Fin 5) 1 2 3 4).sub
        ![.inr o,.inr S,.inr T,.inl none,.inl (some ())]).neg.and
      ((ltD E (0 : Fin 5) 1 2 3 4).sub
        ![.inr o,.inr T,.inr S,.inl (some ()),.inl none]).neg
  by_contra! bad
  obtain ⟨y,hy,⟨x,hx,nl,nt⟩,m⟩ := minimal H wf P d ⟨b,hb,a,ha,bad⟩
  apply nl
  apply fold H hx hy
  intro i hi ix
  by_contra no
  apply nt
  refine ⟨i,hi,ix,fold H hy hi ?_⟩
  intro j hj jy
  by_contra fail
  exact m j hj jy ⟨i,hi,fun p => no ⟨j,hj,jy,p⟩,fail⟩

theorem lt_iff (wf : minimalProperty E o T) (ha : E a o) (hb : E b o) :
    Lt E o T S b a ↔ ¬ Le E o S T a b := by
  constructor
  · rintro ⟨i,hi,e,p⟩ q
    obtain ⟨j,hj,f,r⟩ := move q i hi e
    exact irreflexive H wf hb ⟨j,hj,f,trans H hb hi hj p r⟩
  exact (alternative H wf ha hb).resolve_left

/-- A global root is an extra vertex above all vertices other than itself. -/
def Root (E : M → M → Prop) (o S a : M) :=
  ∀ i, E i o → i ≠ a → graphValue E S i a

theorem transfer (wf : minimalProperty E o T) (root : Root E o S a)
    (_ha : E a o) (hb : E b o) (p : Le E o S T a b) : minimalProperty E o S := by
  intro X sub ne
  let P := fun y => ∃ x, E x X ∧ Le E o S T x y
  have d : Reflection.D E (fun s : Unit → M => P (s ())) := by
    unfold P
    apply Reflection.D.ex
    exact (memParam E none X).and
      ((leD E (0 : Fin 5) 1 2 3 4).sub ![.inr o,.inr S,.inr T,.inl none,.inl (some ())])
  obtain ⟨x,hx⟩ := ne
  have ex : ∃ y, E y o ∧ P y := by
    by_cases eq : x = a
    · exact ⟨b,hb,x,hx,eq.symm ▸ p⟩
    obtain ⟨j,hj,_,q⟩ := move p x (sub x hx) (root x (sub x hx) eq)
    exact ⟨j,hj,x,hx,q⟩
  obtain ⟨y,_,⟨z,hz,q⟩,m⟩ := minimal H wf P d ex
  refine ⟨z,hz,?_⟩
  intro w hw e
  obtain ⟨k,hk,f,r⟩ := move q w (sub w hw) e
  exact m k hk f ⟨w,hw,r⟩

/-- Pick a least possible right vertex above a member of the family.
A strictly smaller member would give a child of that vertex. -/
theorem minimum {X : M} (P : M → M → Prop)
    (d : Reflection.D E (fun s : Bool → M => P (s true) (s false)))
    (wf : ∀ x V, E x X → P x V → minimalProperty E o V)
    (ne : ∃ x V, E x X ∧ P x V) (ha : E a o) :
    ∃ x V, E x X ∧ P x V ∧ ∀ y W, E y X → P y W → Le E o V W a a := by
  obtain ⟨z,T,hz,t⟩ := ne
  let Q := fun b => ∃ x V, E x X ∧ P x V ∧ Le E o V T a b
  have dq : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    unfold Q
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact (memParam E (some none) X).and
      ((d.sub (fun b => if b then .inl (some none) else .inl none)).and
       ((leD E (0 : Fin 5) 1 2 3 4).sub
          ![.inr o,.inl none,.inr T,.inr a,.inl (some (some ()))]))
  obtain ⟨b,hb,⟨x,V,hx,p,l⟩,m⟩ := minimal H (wf z T hz t) Q dq
    ⟨a,ha,z,T,hz,t,refl H T ha⟩
  refine ⟨x,V,hx,p,?_⟩
  intro y W hy q
  rcases alternative H (wf y W hy q) (S := V) ha ha with h|⟨i,hi,e,r⟩
  · exact h
  obtain ⟨j,hj,f,s⟩ := move l i hi e
  exact (m j hj f ⟨y,W,hy,q,trans H ha hi hj r s⟩).elim

/-- For each vertex x of a limit tree S, use the rank of x in its
own approximant V as an upper bound. Each edge needs just one
approximant witnessing the corresponding strict decrease. -/
theorem diagonal (P : M → M → Prop)
    (d : Reflection.D E (fun s : Bool → M => P (s true) (s false)))
    (decrease : ∀ x i V, E x o → E i o → P x V → graphValue E S i x →
      ∃ W U, P i W ∧ graphValue E U i x ∧ Le E o W U i i ∧ Le E o U V x x)
    (ha : E a o) (p : P a T) : Le E o S T a a := by
  let Q := fun x y => ∃ V, P x V ∧ Le E o V T x y
  have dq : Reflection.D E (fun s : Bool → M => Q (s true) (s false)) := by
    unfold Q
    apply Reflection.D.ex
    exact (d.sub (fun b => if b then .inl (some true) else .inl none)).and
      ((leD E (0 : Fin 5) 1 2 3 4).sub
        ![.inr o,.inl none,.inr T,.inl (some true),.inl (some false)])
  refine coinduct H dq ?_ ha ha ⟨T,p,refl H T ha⟩
  rintro x y hx hy ⟨V,v,l⟩ i hi e
  obtain ⟨W,U,w,u,r,s⟩ := decrease x i V hx hi v e
  obtain ⟨j,hj,f,t⟩ := move (trans H hx hx hy s l) i hi u
  exact ⟨j,hj,f,W,w,trans H hi hi hj r t⟩

end ZF
open Core.Recursion

/-- Section indexed by internal reals, with tree z attached to each.
The tree relation is allowed on nonmembers, too. -/
def Compare (E : M → M → Prop) (o : M) (P : M → M → Prop) (i x y : M) :=
  ∃ S T, P x S ∧ P y T ∧ Le E o S T i i

variable {P : M → M → Prop} {B : M}

structure Family (E : M → M → Prop) (o B : M) (P : M → M → Prop) : Prop where
  defn : Reflection.D E (fun s : Bool → M => P (s true) (s false))
  unique : ∀ x S T, P x S → P x T → S = T
  total : ∀ x, E x B → ∃ S, P x S
  wf : ∀ x S, E x B → P x S → minimalProperty E o S

theorem compareD (o : M) (d : Reflection.D E (fun s : Bool → M => P (s true) (s false))) :
    Coordinates.Def E (Compare E o P) := by
  unfold Coordinates.Def Compare
  apply Reflection.D.ex
  apply Reflection.D.ex
  apply Reflection.D.and
  · exact d.sub (fun b => if b then .inl (some (some 1)) else .inl (some none))
  apply Reflection.D.and
  · exact d.sub (fun b => if b then .inl (some (some 2)) else .inl none)
  exact (leD E (0 : Fin 5) 1 2 3 4).sub
    ![.inr o,.inl (some none),.inl none,.inl (some (some 0)),.inl (some (some 0))]

theorem Family.read (s : Family E o B P) {i x y : M} (p : P x S) (q : P y T)
    (h : Compare E o P i x y) : Le E o S T i i := by
  obtain ⟨V,W,v,w,l⟩ := h
  rwa [s.unique x V S v p,s.unique y W T w q] at l

theorem familyTrans (H : modelsZF E) (s : Family E o B P) :
    ∀ i, E i o → Coordinates.TransOn E B (Compare E o P) i := by
  rintro i hi x y z _ _ _ ⟨S,T,p,q,l⟩ ⟨V,W,v,w,r⟩
  obtain rfl := s.unique y T V q v
  exact ⟨S,W,p,w,trans H hi hi hi l r⟩

theorem familyMin (H : modelsZF E) (s : Family E o B P) :
    Coordinates.Minima E o B (Compare E o P) := by
  rintro i hi X sub ⟨x,hx⟩
  obtain ⟨S,p⟩ := s.total x (sub x hx)
  obtain ⟨y,V,hy,q,m⟩ := minimum H P s.defn (fun z W hz => s.wf z W (sub z hz))
    ⟨x,S,hx,p⟩ hi
  refine ⟨y,hy,?_⟩
  intro z hz
  obtain ⟨W,r⟩ := s.total z (sub z hz)
  exact ⟨V,W,q,r,m z W hz r⟩

def Fixed (E : M → M → Prop) (o g : M) (P : M → M → Prop) :=
  ∀ i j x y, E i j → graphValue E g i x → graphValue E g j y →
    Compare E o P i x y ∧ Compare E o P i y x

def Recurs (E : M → M → Prop) (o g : M) (P : M → M → Prop) (S : M) :=
  ∀ i j, E i o → E j o → graphValue E S i j →
    ∃ n z T, E i n ∧ E j n ∧ graphValue E g n z ∧ P z T ∧ graphValue E T i j

theorem limitBound (H : modelsZF E) (s : Family E o B P)
    {g : M} (gg : graphOn E g o) (into : ∀ i x, graphValue E g i x → E x B)
    (h : Fixed E o g P) (e : Recurs E o g P S) {x : M}
    (gx : graphValue E g a x) (p : P x T) : Le E o S T a a := by
  let Q := fun i V => ∃ z, graphValue E g i z ∧ P z V
  have d : Reflection.D E (fun v : Bool → M => Q (v true) (v false)) := by
    unfold Q
    apply Reflection.D.ex
    exact (graphDef E g (some true) none).and
      (s.defn.sub (fun b => if b then .inl none else .inl (some false)))
  refine diagonal H Q d ?_ ((gg.1.1 a).mpr ⟨x,gx⟩) ⟨x,gx,p⟩
  rintro j i V hj hi ⟨y,gy,py⟩ edge
  obtain ⟨n,z,U,l,r,gz,pz,u⟩ := e i j hi hj edge
  obtain ⟨w,gw⟩ := (gg.1.1 i).mp hi
  obtain ⟨W,pw⟩ := s.total w (into i w gw)
  exact ⟨W,U,⟨w,gw,pw⟩,u,s.read pw pz (h i n w z l gw gz).1,
    s.read pz py (h j n y z r gy gz).2⟩

/-- Structural data for a continuous tree presentation. The vertex
ranks include digit tests (for instance a leaf versus a one-edge tree).
Recurrence only needs to be checked for the edges of the limiting tree. -/
structure Presentation (E : M → M → Prop) (o B : M) (P : M → M → Prop)
    : Prop extends Family E o B P where
  root : ∀ z S, P z S → ∀ i, voidSet E i → Root E o S i
  sound : ∀ z S, P z S → minimalProperty E o S → E z B
  digits : ∀ x y, E x B → E y B →
    (∀ i, E i o → Compare E o P i x y ∧ Compare E o P i y x) → x = y
  limit : ∀ g, graphOn E g o → (∀ i x, graphValue E g i x → E x B) →
    Fixed E o g P → ∃ z S, P z S ∧ Recurs E o g P S

theorem components (H : modelsZF E) (ho : leastInductive E o)
    (s : Presentation E o B P) : Coordinates.Components E o B (Compare E o P) := by
  refine ⟨compareD o s.defn,familyTrans H s.toFamily,familyMin H s.toFamily,s.digits,?_⟩
  intro g gg into h
  obtain ⟨z,V,p,e⟩ := s.limit g gg into h
  obtain ⟨i,hi,vi⟩ := ho.1.1
  obtain ⟨x,gx⟩ := (gg.1.1 i).mp hi
  obtain ⟨W,q⟩ := s.total x (into i x gx)
  have le := limitBound H s.toFamily gg into h e gx q
  have wf := transfer H (s.wf x W (into i x gx) q) (s.root z V p i vi) hi hi le
  refine ⟨z,s.sound z V p wf,?_⟩
  intro j y gy
  obtain ⟨U,r⟩ := s.total y (into j y gy)
  exact ⟨V,U,p,r,limitBound H s.toFamily gg into h e gy r⟩

/-- All the prefix tests and the last strict test share a witness. -/
def Better (E : M → M → Prop) (o T S : M) :=
  ∃ w, Binary E o w ∧
    (∀ x y, graphValue E w x y → Forth E o T S (graphValue E w) x y) ∧
    ∃ k j, E k o ∧ E j o ∧ graphValue E S j k ∧ graphValue E w k j ∧
      ∀ i, E i k → graphValue E w i i

theorem betterIff (H : modelsZF E) (ho : leastInductive E o) :
    Better E o T S ↔ ∃ k, E k o ∧ Lt E o T S k k ∧ ∀ i, E i k → Le E o T S i i := by
  constructor
  · rintro ⟨w,bw,step,k,j,hk,hj,e,v,t⟩
    exact ⟨k,hk,⟨j,hj,e,w,bw,v,step⟩,fun i hi => ⟨w,bw,t i hi,step⟩⟩
  rintro ⟨k,hk,⟨j,hj,e,l⟩,t⟩
  have defn : Reflection.D E (fun s : Bool → M => Le E o T S (s true) (s false)) :=
    (leD E (0 : Fin 5) 1 2 3 4).sub ![.inr o,.inr T,.inr S,.inl true,.inl false]
  obtain ⟨_,q,v,hq⟩ := Reflection.D.binary (R := Le E o T S) defn
  obtain ⟨w,typed,eq⟩ := relationOf H o o _ q v hq
  refine ⟨w,?_,?_,k,j,hk,hj,e,(eq k j).mpr ⟨hk,hj,l⟩,?_⟩
  · intro z hz
    obtain ⟨i,hi,j,hj,p⟩ := typed z hz
    exact ⟨i,j,hi,hj,p⟩
  · intro x y p a ha ax
    obtain ⟨b,hb,by',r⟩ := move ((eq x y).mp p).2.2 a ha ax
    exact ⟨b,hb,by',(eq a b).mpr ⟨ha,hb,r⟩⟩
  · intro i hi
    have h := (naturalFacts H ho k hk).1 i hi
    exact (eq i i).mpr ⟨h,h,t i hi⟩

def Challenge (E : M → M → Prop) (o : M) (P : M → M → Prop) (z : M) :=
  ∃ S y T, P z S ∧ P y T ∧ Better E o T S

theorem competitor (H : modelsZF E) (ho : leastInductive E o)
    (s : Presentation E o B P) {y : M} (p : P y T)
    (wf : minimalProperty E o S) (h : Better E o T S) : E y B := by
  obtain ⟨k,hk,⟨j,hj,_,l⟩,t⟩ := (betterIff H ho).mp h
  obtain ⟨i,hi,vi⟩ := ho.1.1
  apply s.sound y T p
  rcases comparable H ho i hi k hk with ki|rfl|ik
  · exact (vi k ki).elim
  · exact transfer H wf (s.root y T p k vi) hi hj l
  exact transfer H wf (s.root y T p i vi) hi hi (t i ik)

theorem minimumIff (H : modelsZF E) (ho : leastInductive E o)
    (s : Presentation E o B P) {z : M} (hz : E z B) :
    (∀ i, E i o → MinAt E B (Coordinates.Lex E (Compare E o P)) i z) ↔
    ¬ Challenge E o P z := by
  constructor
  · rintro m ⟨V,y,W,p,q,h⟩
    have hy := competitor H ho s q (s.wf z V hz p) h
    obtain ⟨k,hk,l,t⟩ := (betterIff H ho).mp h
    have r := m k hk y hy k (.inr rfl) (fun i hi => ⟨W,V,q,p,t i hi⟩)
    exact (lt_iff H (s.wf y W hy q) hk hk).mp l (s.read p q r)
  · intro no n hn y hy k kn prior
    obtain ⟨V,p⟩ := s.total z hz
    obtain ⟨W,q⟩ := s.total y hy
    have hk : E k o := kn.elim ((naturalFacts H ho n hn).1 k) (fun e => e.symm ▸ hn)
    refine ⟨V,W,p,q,?_⟩
    by_contra bad
    exact no ⟨V,y,W,p,q,(betterIff H ho).mpr ⟨k,hk,
      (lt_iff H (s.wf y W hy q) hk hk).mpr bad,fun i hi => s.read q p (prior i hi)⟩⟩

/-- Only the existential test for a successful challenger needs encoding.
The original coanalytic test checks the proposed point separately. -/
def TreeCoding : Prop :=
  ∀ t : Bernstein.Test, ∃ q : Bernstein.Test,
    ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), modelsZF F →
      Core.satisfies F Core.choiceAx default →
      ∀ w, leastInductive F w → ∀ r, setIncl F r w →
        ∀ x, setIncl F x w → ∀ B, (∀ z, F z B ↔ ThinTrees.Accept F w t r x z) →
          ∃ P, Presentation F w B P ∧
            ∀ d f g a z, Binary F w d → Binary F w f → Binary F w g → Binary F w a →
              Pack F d f g a z → F z B →
              (Matrix F w q r x d f g a ↔ ¬ Challenge F w P z)

omit [Nonempty M] in
theorem andMatrix (t q : Bernstein.Test) (r x d f g a : M) :
    Matrix E o (.conj t q) r x d f g a ↔
      Matrix E o t r x d f g a ∧ Matrix E o q r x d f g a :=
  ⟨fun h => ⟨fun y dy => (h y dy).1,fun y dy => (h y dy).2⟩,
    fun h y dy => ⟨h.1 y dy,h.2 y dy⟩⟩

theorem scalesOfTrees (build : TreeCoding.{u}) : ScaleConstruction.{u} := by
  intro t
  obtain ⟨q,coding⟩ := build t
  refine ⟨.conj t q,?_⟩
  intro N _ F H ac w hw r dr
  refine ⟨r,dr,?_⟩
  intro x dx D hd
  obtain ⟨P,s,c⟩ := coding F H ac w hw r dr x dx D hd
  refine ⟨_,Coordinates.scale H hw (components H hw s),?_⟩
  intro z
  constructor
  · rintro ⟨d,f,g,a,bd,bf,bg,ba,p,m⟩
    obtain ⟨mt,mq⟩ := (andMatrix t q r x d f g a).mp m
    have h := (hd z).mpr ⟨d,f,g,a,bd,bf,bg,ba,p,mt⟩
    exact ⟨h,(minimumIff H hw s h).mpr ((c d f g a z bd bf bg ba p h).mp mq)⟩
  · rintro ⟨h,l⟩
    obtain ⟨d,f,g,a,bd,bf,bg,ba,p,mt⟩ := (hd z).mp h
    exact ⟨d,f,g,a,bd,bf,bg,ba,p,(andMatrix t q r x d f g a).mpr
      ⟨mt,(c d f g a z bd bf bg ba p h).mpr ((minimumIff H hw s h).mp l)⟩⟩

theorem ofTrees (build : TreeCoding.{u}) : Expected.thinGraph.{u} :=
  ofScales (scalesOfTrees build)

theorem bitD (E : M → M → Prop) (l : Fin 4) {α : Type} (z i j : α) :
    Reflection.D E (fun s => ThinTrees.Bit E l (s z) (s i) (s j)) := by
  unfold ThinTrees.Bit
  apply Reflection.D.ex
  apply Reflection.D.ex
  apply Reflection.D.ex
  apply Reflection.D.ex
  apply Reflection.D.and
  · exact packD E (some (some (some none))) (some (some none)) (some none) none
      (some (some (some (some z))))
  fin_cases l
  · exact Reflection.graphD E (some (some (some none))) (some (some (some (some i)))) (some (some (some (some j))))
  · exact Reflection.graphD E (some (some none)) (some (some (some (some i)))) (some (some (some (some j))))
  · exact Reflection.graphD E (some none) (some (some (some (some i)))) (some (some (some (some j))))
  · exact Reflection.graphD E none (some (some (some (some i)))) (some (some (some (some j))))

theorem readBit (H : modelsZF E) {d f g a z : M} (p : Pack E d f g a z)
    (l : Fin 4) (i j : M) : ThinTrees.Bit E l z i j ↔ graphValue E (![d,f,g,a] l) i j := by
  refine ⟨?_,fun h => ⟨d,f,g,a,p,h⟩⟩
  rintro ⟨d',f',g',a',⟨u,v,e,k,m⟩,h⟩
  obtain ⟨w,s,b,c,t⟩ := p
  obtain ⟨rfl,rfl⟩ := (pairEquality E H u v w s z z m t).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E H d' f' d f u u e b).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality E H g' a' g a v v k c).mp rfl
  exact h

theorem binaryEq (H : modelsZF E) {d f : M} (hd : Binary E o d) (hf : Binary E o f)
    (eq : ∀ i j, E i o → E j o → (graphValue E d i j ↔ graphValue E f i j)) :
    d = f := by
  have sub (a b : M) (ha : Binary E o a)
      (l : ∀ i j, E i o → E j o → graphValue E a i j → graphValue E b i j) : setIncl E a b := by
    intro z hz
    obtain ⟨i,j,hi,hj,k⟩ := ha z hz
    obtain ⟨w,hw,p⟩ := l i j hi hj ⟨z,hz,k⟩
    exact (pairEquality E H i j i j w z p k).mpr ⟨rfl,rfl⟩ ▸ hw
  exact (extensionalitySemantics E).mp (H _ (by simp [memZF])) d f fun z =>
    ⟨sub d f hd (fun i j hi hj => (eq i j hi hj).mp) z,
      sub f d hf (fun i j hi hj => (eq i j hi hj).mpr) z⟩

theorem certEq (H : modelsZF E) {x y : M} (dx : ThinTrees.Input E o x) (dy : ThinTrees.Input E o y)
    (eq : ∀ l i j, E i o → E j o → (ThinTrees.Bit E l x i j ↔ ThinTrees.Bit E l y i j)) : x = y := by
  obtain ⟨d,f,g,a,bd,bf,bg,ba,p⟩ := dx
  obtain ⟨r,s,t,b,br,bs,bt,bb,q⟩ := dy
  have same (l i j) (hi : E i o) (hj : E j o) :=
    (readBit H p l i j).symm.trans ((eq l i j hi hj).trans (readBit H q l i j))
  obtain rfl := binaryEq H bd br (same 0)
  obtain rfl := binaryEq H bf bs (same 1)
  obtain rfl := binaryEq H bg bt (same 2)
  obtain rfl := binaryEq H ba bb (same 3)
  obtain ⟨u,v,e,k,m⟩ := p
  obtain ⟨w,z,h,l,n⟩ := q
  exact (pairEquality E H u v w z x y m n).mpr
    ⟨(pairEquality E H d f d f u w e h).mpr ⟨rfl,rfl⟩,
      (pairEquality E H g a g a v z k l).mpr ⟨rfl,rfl⟩⟩

def EventuallyBit (E : M → M → Prop) (o g : M) (l : Fin 4) (i j : M) :=
  ∃ k, E k o ∧ ∀ n z, E k n → graphValue E g n z → ThinTrees.Bit E l z i j

theorem limitColumn (H : modelsZF E) (o g : M) (l : Fin 4) :
    ∃ d, Binary E o d ∧ ∀ i j, E i o → E j o →
      (graphValue E d i j ↔ EventuallyBit E o g l i j) := by
  have d : Reflection.D E (fun s : Bool → M => EventuallyBit E o g l (s true) (s false)) := by
    unfold EventuallyBit
    apply Reflection.D.ex
    apply Reflection.D.and (memParam E none o)
    apply Reflection.D.all
    apply Reflection.D.all
    apply Reflection.D.imp
    · exact Reflection.D.mem E (some (some none)) (some none)
    apply Reflection.D.imp
    · exact graphDef E g (some none) none
    exact bitD E l none (some (some (some true))) (some (some (some false)))
  obtain ⟨_,q,v,hq⟩ := Reflection.D.binary (R := EventuallyBit E o g l) d
  obtain ⟨w,typed,eq⟩ := relationOf H o o _ q v hq
  refine ⟨w,?_,fun i j hi hj => (eq i j).trans ?_⟩
  · intro z hz
    obtain ⟨i,hi,j,hj,p⟩ := typed z hz
    exact ⟨i,j,hi,hj,p⟩
  exact ⟨fun h => h.2.2,fun h => ⟨hi,hj,h⟩⟩

def Converges (E : M → M → Prop) (o g z : M) :=
  ∀ l i j, E i o → E j o → ∃ k, E k o ∧ ∀ n x, E k n → graphValue E g n x →
    (ThinTrees.Bit E l z i j ↔ ThinTrees.Bit E l x i j)

theorem certLimit (H : modelsZF E) (ho : leastInductive E o) {g : M} (gg : graphOn E g o)
    (fixed : ∀ (l : Fin 4) i j, E i o → E j o → ∃ k, E k o ∧ ∀ x n y,
      graphValue E g k x → E k n → graphValue E g n y → (ThinTrees.Bit E l x i j ↔ ThinTrees.Bit E l y i j)) :
    ∃ z, ThinTrees.Input E o z ∧ Converges E o g z := by
  obtain ⟨d,bd,hd⟩ := limitColumn H o g 0
  obtain ⟨f,bf,hf⟩ := limitColumn H o g 1
  obtain ⟨r,br,hr⟩ := limitColumn H o g 2
  obtain ⟨a,ba,ha⟩ := limitColumn H o g 3
  obtain ⟨z,p⟩ := packed H d f r a
  refine ⟨z,⟨d,f,r,a,bd,bf,br,ba,p⟩,?_⟩
  intro l i j hi hj
  have eq : ThinTrees.Bit E l z i j ↔ EventuallyBit E o g l i j := by
    rw [readBit H p]
    fin_cases l
    · exact hd i j hi hj
    · exact hf i j hi hj
    · exact hr i j hi hj
    · exact ha i j hi hj
  obtain ⟨k,hk,h⟩ := fixed l i j hi hj
  obtain ⟨x,gx⟩ := (gg.1.1 k).mp hk
  refine ⟨k,hk,fun n y kn gy => eq.trans (Iff.trans ?_ (h x n y gx kn gy))⟩
  constructor
  · rintro ⟨b,hb,t⟩
    obtain ⟨j',hj',kj⟩ := ho.1.2 k hk
    obtain ⟨u,hu,ju,bu⟩ := commonNat H ho hj' hb
    obtain ⟨v,gv⟩ := (gg.1.1 u).mp hu
    exact (h x u v gx (ju k ((kj k).mpr (.inr rfl))) gv).mpr (t u v bu gv)
  exact fun b => ⟨k,hk,fun m w km gw => (h x m w gx km gw).mp b⟩

def Tail (E : M → M → Prop) (o g : M) (Q : M → Prop) :=
  ∃ k, E k o ∧ ∀ n x, E k n → graphValue E g n x → Q x

section TailBounds
variable (H : modelsZF E) (ho : leastInductive E o)
variable {g : M}
include H ho

theorem tailAnd (gg : graphOn E g o) {Q R : M → Prop}
    (q : Tail E o g Q) (r : Tail E o g R) : Tail E o g (fun x => Q x ∧ R x) := by
  obtain ⟨i,hi,u⟩ := q
  obtain ⟨j,hj,v⟩ := r
  obtain ⟨b,hb,ib⟩ := ho.1.2 i hi
  obtain ⟨k,hk,bk,jk⟩ := commonNat H ho hb hj
  refine ⟨k,hk,?_⟩
  intro n x kn p
  have tr := (naturalFacts H ho n ((gg.1.1 n).mpr ⟨x,p⟩)).2.1 k kn
  exact ⟨u n x (tr i (bk i ((ib i).mpr (.inr rfl)))) p,v n x (tr j jk) p⟩

theorem tailAll (gg : graphOn E g o) (Q : M → M → Prop)
    (d : Reflection.D E (fun s : Bool → M => Q (s true) (s false)))
    (h : ∀ i, E i o → Tail E o g (Q i)) :
    ∀ b, E b o → Tail E o g (fun x => ∀ i, E i b → Q i x) := by
  apply natInd H ho
  · unfold Tail
    apply Reflection.D.ex
    apply Reflection.D.and (memParam E none o)
    apply Reflection.D.all
    apply Reflection.D.all
    apply Reflection.D.imp
    · exact Reflection.D.mem E (some (some none)) (some none)
    apply Reflection.D.imp
    · exact graphDef E g (some none) none
    apply Reflection.D.all
    apply Reflection.D.imp
    · exact Reflection.D.mem E none (some (some (some (some ()))))
    exact d.sub (fun l => if l then .inl none else .inl (some none))
  · intro i vi
    obtain ⟨a,ha,_⟩ := ho.1.1
    exact ⟨a,ha,fun _ _ _ _ j hji => (vi j hji).elim⟩
  · intro i j hi ij ih
    obtain ⟨k,hk,t⟩ := tailAnd H ho gg ih (h i hi)
    refine ⟨k,hk,?_⟩
    intro n x kn p l lj
    rcases (ij l).mp lj with lt|rfl
    · exact (t n x kn p).1 l lt
    exact (t n x kn p).2

def Agree (E : M → M → Prop) (z b x : M) :=
  ∀ (l : Fin 4) i j, E i b → E j b → (ThinTrees.Bit E l z i j ↔ ThinTrees.Bit E l x i j)

omit H ho in
theorem sameBitD (E : M → M → Prop) {α : Type} (l : Fin 4) (z : M) (i j x : α) :
    Reflection.D E (fun s => ThinTrees.Bit E l z (s i) (s j) ↔ ThinTrees.Bit E l (s x) (s i) (s j)) := by
  have a := (bitD E l (0 : Fin 3) 1 2).sub ![.inr z,.inl i,.inl j]
  have b := bitD E l x i j
  exact ((a.imp b).and (b.imp a)).cong fun _ => iff_iff_implies_and_implies.symm

theorem tailSquare (gg : graphOn E g o) {z : M} (c : Converges E o g z)
    {b : M} (hb : E b o) : Tail E o g (Agree E z b) := by
  let Q := fun (l : Fin 4) i j x => (ThinTrees.Bit E l z i j ↔ ThinTrees.Bit E l x i j)
  have one (l : Fin 4) : Tail E o g (fun x => ∀ i, E i b → ∀ j, E j b → Q l i j x) := by
    apply tailAll H ho gg (fun i x => ∀ j, E j b → Q l i j x) _ _ b hb
    · apply Reflection.D.all
      exact (memParam E none b).imp (sameBitD E l z (some true) none (some false))
    intro i hi
    apply tailAll H ho gg (Q l i) _ (fun j hj => c l i j hi hj) b hb
    exact (sameBitD E l z (0 : Fin 3) 1 2).sub ![.inr i,.inl true,.inl false]
  obtain ⟨k,hk,t⟩ := tailAnd H ho gg (tailAnd H ho gg (one 0) (one 1))
    (tailAnd H ho gg (one 2) (one 3))
  refine ⟨k,hk,?_⟩
  intro n x kn p l i j hi hj
  obtain ⟨⟨h0,h1⟩,h2,h3⟩ := t n x kn p
  fin_cases l
  · exact h0 i hi j hj
  · exact h1 i hi j hj
  · exact h2 i hi j hj
  · exact h3 i hi j hj

theorem late (i j k : M) (hi : E i o) (hj : E j o) (hk : E k o) :
    ∃ n, E n o ∧ E i n ∧ E j n ∧ E k n := by
  obtain ⟨b,hb,ib⟩ := ho.1.2 i hi
  obtain ⟨m,hm,bm,jm⟩ := commonNat H ho hb hj
  obtain ⟨n,hn,mn,kn⟩ := commonNat H ho hm hk
  exact ⟨n,hn,mn i (bm i ((ib i).mpr (.inr rfl))),mn j jm,kn⟩
end TailBounds

def HasChild (E : M → M → Prop) (o S i : M) :=
  ∃ j, E j o ∧ graphValue E S j i

/-- A normal form on all packed inputs. Only openness of each
positive edge is needed. Extra vertices record bits by nonemptiness. -/
structure OpenTrees (E : M → M → Prop) (o B : M) (P : M → M → Prop) : Prop where
  defn : Reflection.D E (fun s : Bool → M => P (s true) (s false))
  unique : ∀ x S T, P x S → P x T → S = T
  domain : ∀ x, ThinTrees.Input E o x ↔ ∃ S, P x S
  accepted : ∀ z, E z B ↔ ∃ S, P z S ∧ minimalProperty E o S
  root : ∀ z S, P z S → ∀ i, voidSet E i → Root E o S i
  mark : ∀ l i j, E i o → E j o → ∃ k, E k o ∧
    ∀ x S, P x S → (ThinTrees.Bit E l x i j ↔ HasChild E o S k)
  openEdge : ∀ z S i j, P z S → E i o → E j o → graphValue E S i j →
    ∃ b, E b o ∧ ∀ x T, P x T → Agree E z b x → graphValue E T i j

theorem OpenTrees.family (s : OpenTrees E o B P) : Family E o B P := by
  refine ⟨s.defn,s.unique,?_,?_⟩
  · intro x hx
    obtain ⟨S,p,_⟩ := (s.accepted x).mp hx
    exact ⟨S,p⟩
  · intro x S hx p
    obtain ⟨T,q,wf⟩ := (s.accepted x).mp hx
    exact s.unique x T S q p ▸ wf

omit [Nonempty M] in
theorem child (l : Le E o S T a b) : HasChild E o S a → HasChild E o T b := by
  rintro ⟨i,hi,e⟩
  obtain ⟨j,hj,f,_⟩ := move l i hi e
  exact ⟨j,hj,f⟩

theorem OpenTrees.sameBit (s : OpenTrees E o B P) (l : Fin 4) {i j : M}
    (hi : E i o) (hj : E j o) :
    ∃ k, E k o ∧ ∀ x y, Compare E o P k x y → Compare E o P k y x →
      (ThinTrees.Bit E l x i j ↔ ThinTrees.Bit E l y i j) := by
  obtain ⟨k,hk,e⟩ := s.mark l i j hi hj
  refine ⟨k,hk,?_⟩
  rintro x y ⟨S,T,p,q,h⟩ ⟨U,V,r,t,u⟩
  exact ⟨fun hx => (e y T q).mpr (child h ((e x S p).mp hx)),
    fun hy => (e x V t).mpr (child u ((e y U r).mp hy))⟩

theorem present (H : modelsZF E) (ho : leastInductive E o) (s : OpenTrees E o B P) :
    Presentation E o B P := by
  have mem (x) (hx : E x B) := (s.domain x).mpr (s.family.total x hx)
  refine ⟨s.family,s.root,fun z S p wf => (s.accepted z).mpr ⟨S,p,wf⟩,?_,?_⟩
  · intro x y hx hy h
    apply certEq H (mem x hx) (mem y hy)
    intro l i j hi hj
    obtain ⟨k,hk,v⟩ := s.sameBit l hi hj
    exact v x y (h k hk).1 (h k hk).2
  · intro g gg into fixed
    obtain ⟨z,dz,c⟩ := certLimit H ho gg (by
      intro l i j hi hj
      obtain ⟨k,hk,v⟩ := s.sameBit l hi hj
      exact ⟨k,hk,fun x n y gx kn gy =>
        v x y (fixed k n x y kn gx gy).1 (fixed k n x y kn gx gy).2⟩)
    obtain ⟨S,p⟩ := (s.domain z).mp dz
    refine ⟨z,S,p,?_⟩
    intro i j hi hj e
    obtain ⟨b,hb,test⟩ := s.openEdge z S i j p hi hj e
    obtain ⟨k,hk,h⟩ := tailSquare H ho gg c hb
    obtain ⟨n,hn,l,r,t⟩ := late H ho i j k hi hj hk
    obtain ⟨x,gx⟩ := (gg.1.1 n).mp hn
    obtain ⟨T,q⟩ := s.family.total x (into n x gx)
    exact ⟨n,x,T,l,r,gx,q,test x T q (h n x t gx)⟩

def OpenTreeCoding : Prop :=
  ∀ t : Bernstein.Test, ∃ q : Bernstein.Test,
    ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), modelsZF F →
      Core.satisfies F Core.choiceAx default →
      ∀ w, leastInductive F w → ∀ r, setIncl F r w →
        ∀ x, setIncl F x w → ∀ B, (∀ z, F z B ↔ ThinTrees.Accept F w t r x z) →
          ∃ P, OpenTrees F w B P ∧
            ∀ d f g a z, Binary F w d → Binary F w f → Binary F w g → Binary F w a →
              Pack F d f g a z → F z B →
              (Matrix F w q r x d f g a ↔ ¬ Challenge F w P z)

theorem ofOpenTrees (build : OpenTreeCoding.{u}) : Expected.thinGraph.{u} := by
  apply ofTrees
  intro t
  obtain ⟨q,h⟩ := build t
  refine ⟨q,?_⟩
  intro N _ F H ac w hw r dr x dx D hd
  obtain ⟨p,s,c⟩ := h F H ac w hw r dr x dx D hd
  exact ⟨p,present H hw s,c⟩

namespace Compiler
open Bernstein.Test
open ThinArithmetic (Reader Entry)

/-- Register w contains omega, and registers i and j name naturals. -/
def Reads (E : M → M → Prop) (o : M) (V : Fin 7 → M → M → Prop)
    (t : Reader) (R : M) :=
  ∀ (s : ℕ → M) (w i j : ℕ), s w = o → E (s i) o → E (s j) o →
    (Bernstein.Test.holds E o V s (t w i j) ↔ graphValue E R (s i) (s j))

def defend (t s w : Reader) :=
  allNat 0 (allNat 1 (implies (w 2 1 0)
    (allNat 2 (implies (t 3 0 2) (someNat 3 (.conj (s 4 0 2) (w 4 1 0)))))))

def improve (s w : Reader) :=
  someNat 0 (someNat 1 (.conj (s 2 0 1) (.conj (w 2 1 0)
    (allNat 2 (implies (.mem 0 2) (w 3 0 0))))))

def reject (t s w : Reader) : Bernstein.Test :=
  .neg (.conj (defend t s w) (improve s w))

variable {V : Fin 7 → M → M → Prop} {t s w : Reader} {W : M}
variable (H : modelsZF E) (ho : leastInductive E o)
include H ho

theorem defendIff (rt : Reads E o V t T) (rs : Reads E o V s S)
    (rw' : Reads E o V w W) (bw : Binary E o W) :
    Bernstein.Test.holds E o V (fun _ => o) (defend t s w) ↔
    ∀ x y, graphValue E W x y → Forth E o T S (graphValue E W) x y := by
  have bounds (x y) (e : graphValue E W x y) : E x o ∧ E y o := by
    obtain ⟨z,hz,p⟩ := e
    obtain ⟨i,j,hi,hj,q⟩ := bw z hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H x y i j z z p q).mp rfl
    exact ⟨hi,hj⟩
  suffices h : Bernstein.Test.holds E o V (fun _ => o) (defend t s w) ↔
      ∀ x, E x o → ∀ y, E y o → graphValue E W x y →
        Forth E o T S (graphValue E W) x y by
    exact h.trans ⟨fun p x y e => p x (bounds x y e).1 y (bounds x y e).2 e,
      fun p x _ y _ => p x y⟩
  rw [defend,holds_allNat H ho rfl]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [holds_allNat H ho (show push (fun _ => o) x 1 = o from rfl)]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  set v := push (push (fun _ => o) x) y
  rw [holds_imp,rw' v 2 1 0 rfl hx hy]
  apply imp_congr_right
  intro _
  rw [holds_allNat H ho (show v 2 = o from rfl)]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [holds_imp,rt (push v i) 3 0 2 rfl hi hx]
  apply imp_congr_right
  intro _
  rw [holds_someNat H ho (show push v i 3 = o from rfl)]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  rw [Bernstein.Test.holds,rs (push (push v i) j) 4 0 2 rfl hj hy,rw' (push (push v i) j) 4 1 0 rfl hi hj]
  rfl

theorem improveIff (rs : Reads E o V s S) (rw' : Reads E o V w W) :
    Bernstein.Test.holds E o V (fun _ => o) (improve s w) ↔
      ∃ k j, E k o ∧ E j o ∧ graphValue E S j k ∧ graphValue E W k j ∧
        ∀ i, E i k → graphValue E W i i := by
  rw [improve,holds_someNat H ho rfl]
  apply exists_congr
  intro k
  rw [exists_and_left]
  apply and_congr_right
  intro hk
  rw [holds_someNat H ho (show push (fun _ => o) k 1 = o from rfl)]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  set v := push (push (fun _ => o) k) j
  rw [Bernstein.Test.holds,rs v 2 0 1 rfl hj hk,Bernstein.Test.holds,rw' v 2 1 0 rfl hk hj,
    holds_allNat H ho (show v 2 = o from rfl)]
  apply and_congr_right'
  apply and_congr_right'
  constructor
  · intro h i hi
    have hn := (naturalFacts H ho k hk).1 i hi
    exact (rw' (push v i) 3 0 0 rfl hn hn).mp ((holds_imp _ _).mp (h i hn) hi)
  · intro h i hi
    rw [holds_imp,rw' (push v i) 3 0 0 rfl hi hi]
    exact h i

theorem rejectIff (rt : Reads E o V t T) (rs : Reads E o V s S)
    (rw' : Reads E o V w W) (bw : Binary E o W) :
    Bernstein.Test.holds E o V (fun _ => o) (reject t s w) ↔
      ¬ ((∀ x y, graphValue E W x y → Forth E o T S (graphValue E W) x y) ∧
        ∃ k j, E k o ∧ E j o ∧ graphValue E S j k ∧ graphValue E W k j ∧
        ∀ i, E i k → graphValue E W i i) := by
  rw [reject,Bernstein.Test.holds,Bernstein.Test.holds,defendIff H ho rt rs rw' bw,improveIff H ho rs rw']

def ReadTriple (E : M → M → Prop) (o : M) (V : Fin 7 → M → M → Prop)
    (t s w : Reader) (T S W : M) :=
  Reads E o V t T ∧ Reads E o V s S ∧ Reads E o V w W

def OracleCode (E : M → M → Prop) (o : M) (P : M → M → Prop) (t s w : Reader)
    (r x d f g a S : M) :=
  (∀ y, setIncl E y o → ∃ b T W, P b T ∧ Binary E o W ∧
    ReadTriple E o (oracles E r x d f g a y) t s w T S W) ∧
  ∀ b T W, P b T → Binary E o W → ∃ y, setIncl E y o ∧
    ReadTriple E o (oracles E r x d f g a y) t s w T S W

theorem compiled {r x d f g a z : M}
    (p : P z S) (unique : ∀ x S T, P x S → P x T → S = T)
    (code : OracleCode E o P t s w r x d f g a S) :
    Matrix E o (reject t s w) r x d f g a ↔ ¬ Challenge E o P z := by
  constructor
  · rintro h ⟨U,b,V,p',q,W,bw,step,better⟩
    obtain rfl := unique z S U p p'
    obtain ⟨y,dy,rt,rs,rw'⟩ := code.2 b V W q bw
    exact (rejectIff H ho rt rs rw' bw).mp (h y dy) ⟨step,better⟩
  · intro no y dy
    obtain ⟨b,V,W,q,bw,rt,rs,rw'⟩ := code.1 y dy
    exact (rejectIff H ho rt rs rw' bw).mpr
      (fun h => no ⟨S,b,V,p,q,W,bw,h⟩)

/-- Required tree normal form and the three arithmetic edge readers.
The last real oracle supplies an arbitrary competitor and simulation. -/
def NormalForm : Prop :=
  ∀ test : Bernstein.Test, ∃ t s w : Reader,
    ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), modelsZF F →
      Core.satisfies F Core.choiceAx default →
      ∀ v, leastInductive F v → ∀ r, setIncl F r v →
        ∀ x, setIncl F x v → ∀ B, (∀ z, F z B ↔ ThinTrees.Accept F v test r x z) →
          ∃ P, OpenTrees F v B P ∧
            ∀ d f g a z S, Binary F v d → Binary F v f → Binary F v g → Binary F v a →
              Pack F d f g a z → P z S → OracleCode F v P t s w r x d f g a S

omit H ho in
theorem ofNormalForm (build : NormalForm.{u}) : Expected.thinGraph.{u} := by
  apply ofOpenTrees
  intro test
  obtain ⟨tr,sr,wr,h⟩ := build test
  refine ⟨reject tr sr wr,?_⟩
  intro N _ F Z ac v hv r dr x dx D hd
  obtain ⟨P,family,c⟩ := h F Z ac v hv r dr x dx D hd
  refine ⟨P,family,?_⟩
  intro d f g a z bd bf bg ba pack hz
  obtain ⟨U,p,_⟩ := (family.accepted z).mp hz
  exact compiled Z hv p family.unique (c d f g a z U bd bf bg ba pack p)

/-- Rewrite the four certificate oracles to read the competitor encoded
in the last real. Register w still holds omega under every new binder. -/
def guarded (t : Reader) (w i j : ℕ) : Bernstein.Test :=
  .conj (.mem i w) (.conj (.mem j w) (t w i j))

def replace (u : Fin 4 → Reader) (w : ℕ) : Bernstein.Test → Bernstein.Test
  | .eq i j => .eq i j
  | .mem i j => .mem i j
  | .bit l i j => ![Bernstein.Test.bit 0 i j,.bit 1 i j,guarded (u 0) w i j,
      guarded (u 1) w i j,guarded (u 2) w i j,guarded (u 3) w i j,.bit 6 i j] l
  | .neg p => .neg (replace u w p)
  | .conj p q => .conj (replace u w p) (replace u w q)
  | .ex p => .ex (replace u (w+1) p)

omit H ho [Nonempty M] in
theorem guardIff (s : ℕ → M) {k : ℕ} (sw : s k = o) (rt : Reads E o V t T) (i j : ℕ) :
    Bernstein.Test.holds E o V s (guarded t k i j) ↔
      E (s i) o ∧ E (s j) o ∧ graphValue E T (s i) (s j) := by
  simp only [guarded,Bernstein.Test.holds,sw]
  exact and_congr_right fun hi => and_congr_right fun hj => rt s k i j sw hi hj

def ReadsFour (E : M → M → Prop) (o : M) (V : Fin 7 → M → M → Prop)
    (u : Fin 4 → Reader) (d f g a : M) :=
  ∀ l, Reads E o V (u l) (![d,f,g,a] l)

omit H ho [Nonempty M] in
theorem replaceIff {u : Fin 4 → Reader} {r x d f g a y b c h m : M}
    (read : ReadsFour E o (oracles E r x d f g a y) u b c h m)
    (p : Bernstein.Test) (s : ℕ → M) (k : ℕ) (sw : s k = o) :
    Bernstein.Test.holds E o (oracles E r x d f g a y) s (replace u k p) ↔
    Bernstein.Test.holds E o (oracles E r x b c h m y) s p := by
  induction p generalizing s k with
  | eq => rfl
  | mem => rfl
  | neg p ih => exact not_congr (ih s k sw)
  | conj p q ih jh => exact and_congr (ih s k sw) (jh s k sw)
  | ex p ih =>
    rw [replace,Bernstein.Test.holds,Bernstein.Test.holds]
    exact exists_congr fun z => and_congr_right' (ih (push s z) (k+1) sw)
  | bit l i j =>
    fin_cases l
    · rfl
    · rfl
    · exact guardIff s sw (read 0) i j
    · exact guardIff s sw (read 1) i j
    · exact guardIff s sw (read 2) i j
    · exact guardIff s sw (read 3) i j
    · rfl

/-- A single code for an arbitrary tuple of five binary relations. -/
def Channels (E : M → M → Prop) (o : M) (u : Fin 5 → Reader) :=
  (∀ y, setIncl E y o → ∃ b : Fin 5 → M, (∀ l, Binary E o (b l)) ∧
    ∀ r x d f g a l, Reads E o (oracles E r x d f g a y) (u l) (b l)) ∧
  ∀ b : Fin 5 → M, (∀ l, Binary E o (b l)) → ∃ y, setIncl E y o ∧
    ∀ r x d f g a l, Reads E o (oracles E r x d f g a y) (u l) (b l)

def Edges (E : M → M → Prop) (o r x : M) (P : M → M → Prop) (s : Reader) :=
  ∀ d f g a z S, Binary E o d → Binary E o f → Binary E o g → Binary E o a →
    Pack E d f g a z → P z S → ∀ y, setIncl E y o →
      Reads E o (oracles E r x d f g a y) s S

def other (u : Fin 5 → Reader) (s : Reader) : Reader :=
  fun k i j => replace (fun l => u l.castSucc) k (s k i j)

omit ho in
theorem oracle {u : Fin 5 → Reader} {r x d f g a z : M}
    (ch : Channels E o u) (trees : OpenTrees E o B P) (edge : Edges E o r x P s)
    (bd : Binary E o d) (bf : Binary E o f) (bg : Binary E o g) (ba : Binary E o a)
    (pack : Pack E d f g a z) (p : P z S) :
    OracleCode E o P (other u s) s (u 4) r x d f g a S := by
  have both (y b c h m b' U W : M) (dy : setIncl E y o) (bb : Binary E o b)
      (bc : Binary E o c) (bh : Binary E o h) (bm : Binary E o m)
      (q : Pack E b c h m b') (v : P b' U)
      (read : ∀ l, Reads E o (oracles E r x d f g a y) (u l) (![b,c,h,m,W] l)) :
      ReadTriple E o (oracles E r x d f g a y) (other u s) s (u 4) U S W := by
    refine ⟨?_,edge d f g a z S bd bf bg ba pack p y dy,read 4⟩
    have four : ReadsFour E o (oracles E r x d f g a y) (fun l => u l.castSucc) b c h m := by
      intro l
      fin_cases l
      · exact read 0
      · exact read 1
      · exact read 2
      · exact read 3
    intro v' k i j sw hi hj
    exact (replaceIff four (s k i j) v' k sw).trans
      (edge b c h m b' U bb bc bh bm q v y dy v' k i j sw hi hj)
  constructor
  · intro y dy
    obtain ⟨b,hb,read⟩ := ch.1 y dy
    obtain ⟨b',q⟩ := packed H (b 0) (b 1) (b 2) (b 3)
    obtain ⟨U,v⟩ := (trees.domain b').mp ⟨_,_,_,_,hb 0,hb 1,hb 2,hb 3,q⟩
    refine ⟨b',U,b 4,v,hb 4,both y _ _ _ _ b' U _ dy (hb 0) (hb 1) (hb 2) (hb 3) q v ?_⟩
    intro l
    fin_cases l
    · exact read r x d f g a 0
    · exact read r x d f g a 1
    · exact read r x d f g a 2
    · exact read r x d f g a 3
    · exact read r x d f g a 4
  · intro b' U W v bw
    obtain ⟨b,c,h,m,bb,bc,bh,bm,q⟩ := (trees.domain b').mpr ⟨U,v⟩
    obtain ⟨y,dy,read⟩ := ch.2 ![b,c,h,m,W] (by
      intro l
      fin_cases l
      · exact bb
      · exact bc
      · exact bh
      · exact bm
      · exact bw)
    exact ⟨y,dy,both y b c h m b' U W dy bb bc bh bm q v (read r x d f g a)⟩

abbrev Locator := Fin 5 → ℕ → ℕ → ℕ → ℕ → Bernstein.Test

/-- Addresses need only be disjoint and nonempty. Unused positions
in the witness real have no effect. -/
structure Addresses (E : M → M → Prop) (o : M) (loc : Locator)
    (A : Fin 5 → M → M → M → Prop) : Prop where
  defn : ∀ l, Coordinates.Def E (A l)
  total : ∀ l i j, E i o → E j o → ∃ k, E k o ∧ A l i j k
  disjoint : ∀ l m i j a b k, E i o → E j o → E a o → E b o → E k o →
    A l i j k → A m a b k → l = m ∧ i = a ∧ j = b
  test : ∀ l V (s : ℕ → M) w i j k, s w = o → E (s i) o → E (s j) o → E (s k) o →
    (Bernstein.Test.holds E o V s (loc l w i j k) ↔ A l (s i) (s j) (s k))

def channel (loc : Locator) (l : Fin 5) : Reader := fun w i j =>
  someNat w (.conj (loc l (w+1) (i+1) (j+1) 0) (.bit 6 0 0))

def Cell (E : M → M → Prop) (o : M) (A : M → M → M → Prop) (y i j : M) :=
  ∃ k, E k o ∧ A i j k ∧ E k y

variable {loc : Locator} {addr : Fin 5 → M → M → M → Prop}

theorem readCell (spec : Addresses E o loc addr) {l : Fin 5} {y D : M}
    (eq : ∀ i j, E i o → E j o → (graphValue E D i j ↔ Cell E o (addr l) y i j))
    (r x d f g a : M) : Reads E o (oracles E r x d f g a y) (channel loc l) D := by
  intro v n i j hn hi hj
  rw [channel,holds_someNat H ho hn,eq _ _ hi hj]
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  rw [Bernstein.Test.holds,spec.test l _ (push v k) (n+1) (i+1) (j+1) 0 hn hi hj hk]
  change (addr l (v i) (v j) k ∧ E k o ∧ E k o ∧ E k y) ↔ _
  simp only [hk,true_and]

omit ho in
theorem decodeCell (spec : Addresses E o loc addr) (y : M) (l : Fin 5) :
    ∃ D, Binary E o D ∧ ∀ i j, E i o → E j o →
      (graphValue E D i j ↔ Cell E o (addr l) y i j) := by
  have d : Reflection.D E (fun s : Bool → M => Cell E o (addr l) y (s true) (s false)) := by
    unfold Cell
    apply Reflection.D.ex
    exact (memParam E none o).and
      ((Reflection.D.sub (spec.defn l) ![.inl (some true),.inl (some false),.inl none]).and
        (memParam E none y))
  obtain ⟨_,q,v,hq⟩ := Reflection.D.binary (R := Cell E o (addr l) y) d
  obtain ⟨w,typed,eq⟩ := relationOf H o o _ q v hq
  refine ⟨w,?_,fun i j hi hj => (eq i j).trans ?_⟩
  · intro z hz
    obtain ⟨i,hi,j,hj,p⟩ := typed z hz
    exact ⟨i,j,hi,hj,p⟩
  exact ⟨fun h => h.2.2,fun h => ⟨hi,hj,h⟩⟩

omit H ho in
theorem fiveD {α : Type} {Q : Fin 5 → (α → M) → Prop}
    (d : ∀ l, Reflection.D E (Q l)) : Reflection.D E (fun s => ∃ l, Q l s) := by
  apply (orD (d 0) (orD (d 1) (orD (d 2) (orD (d 3) (d 4))))).cong
  intro s
  constructor
  · rintro (p|p|p|p|p)
    · exact ⟨0,p⟩
    · exact ⟨1,p⟩
    · exact ⟨2,p⟩
    · exact ⟨3,p⟩
    · exact ⟨4,p⟩
  rintro ⟨l,p⟩
  fin_cases l
  · exact .inl p
  · exact .inr (.inl p)
  · exact .inr (.inr (.inl p))
  · exact .inr (.inr (.inr (.inl p)))
  · exact .inr (.inr (.inr (.inr p)))

theorem channels (spec : Addresses E o loc addr) : Channels E o (channel loc) := by
  constructor
  · intro y _
    choose b hb eq using decodeCell H spec y
    exact ⟨b,hb,fun r x d f g a l => readCell H ho spec (eq l) r x d f g a⟩
  intro b _
  let Q := fun (l : Fin 5) k => ∃ i j, E i o ∧ E j o ∧ addr l i j k ∧ graphValue E (b l) i j
  have d (l : Fin 5) : Reflection.D E (fun s : Unit → M => Q l (s ())) := by
    unfold Q
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact (memParam E (some none) o).and ((memParam E none o).and
      ((Reflection.D.sub (spec.defn l) ![.inl (some none),.inl none,.inl (some (some ()))]).and
        (graphDef E (b l) (some none) none)))
  obtain ⟨y,hy⟩ := separate H o (fun k => ∃ l, Q l k) (fiveD (Q := fun l s => Q l (s ())) d)
  refine ⟨y,fun k hk => ((hy k).mp hk).1,?_⟩
  intro r x d f g a l
  apply readCell H ho spec
  intro i j hi hj
  constructor
  · intro e
    obtain ⟨k,hk,p⟩ := spec.total l i j hi hj
    exact ⟨k,hk,p,(hy k).mpr ⟨hk,l,i,j,hi,hj,p,e⟩⟩
  · rintro ⟨k,hk,p,ky⟩
    obtain ⟨_,m,u,v,hu,hv,q,e⟩ := (hy k).mp ky
    obtain ⟨rfl,rfl,rfl⟩ := spec.disjoint l m i j u v k hi hj hu hv hk p q
    exact e


/-- Numerical tags are computed in the model, including when omega
has nonstandard members. -/
def tag : ℕ → ℕ → ℕ → Bernstein.Test
  | 0,w,i => allNat w (.neg (.mem 0 (i+1)))
  | n+1,w,i => someNat w (.conj (tag n (w+1) 0)
      (allNat (w+1) (iffTest (.mem 0 (i+2)) (implies (.neg (.mem 0 1)) (.eq 0 1)))))

theorem tagIff (base : Codes.Grid.Base E o) (n : ℕ)
    (V : Fin 7 → M → M → Prop) (v : ℕ → M) (w i : ℕ) (hw : v w = o) (hi : E (v i) o) :
    Bernstein.Test.holds E o V v (tag n w i) ↔ v i = (base.num n).val := by
  have ext := (extensionalitySemantics E).mp (H _ (by simp [memZF]))
  induction n generalizing v w i with
  | zero =>
    rw [tag,holds_allNat H ho hw]
    change (∀ j, E j o → ¬ E j (v i)) ↔ v i = base.z.val
    exact ⟨fun h => ext _ _ fun j => iff_of_false
      (fun e => h j ((naturalFacts H ho _ hi).1 j e) e) (base.hz j),
      fun e j _ => e.symm ▸ base.hz j⟩
  | succ n ih =>
    rw [tag,holds_someNat H ho hw]
    let a := base.num n
    let b := base.s a
    have eq (j) (hj : E j o) :
        Bernstein.Test.holds E o V (push v j) ((tag n (w+1) 0).conj
          (allNat (w+1) (iffTest (.mem 0 (i+2)) (implies (.neg (.mem 0 1)) (.eq 0 1))))) ↔
        j = a.val ∧ ∀ k, E k o → (E k (v i) ↔ E k j ∨ k = j) := by
      rw [Bernstein.Test.holds]
      refine and_congr (ih (push v j) (w+1) 0 hw hj) ?_
      rw [holds_allNat H ho (show push v j (w+1) = o from hw)]
      apply forall_congr'
      intro k
      apply forall_congr'
      intro _
      rw [holds_iff,holds_imp]
      change (E k (v i) ↔ (¬ E k j → k = j)) ↔ _
      tauto
    constructor
    · rintro ⟨j,hj,p⟩
      obtain ⟨rfl,h⟩ := (eq j hj).mp p
      apply ext
      intro k
      have t := base.hs a k
      exact ⟨fun l => t.mpr ((h k ((naturalFacts H ho _ hi).1 k l)).mp l),
        fun l => (h k ((naturalFacts H ho _ b.property).1 k l)).mpr (t.mp l)⟩
    · intro e
      exact ⟨a.val,a.property,(eq _ a.property).mpr ⟨rfl,fun k _ => by rw [e]; exact base.hs a k⟩⟩

structure Pairing (E : M → M → Prop) (o : M) (p : ThinArithmetic.GridReader)
    (R : M → M → M → Prop) : Prop where
  defn : Coordinates.Def E R
  total : ∀ i j, E i o → E j o → ∃ k, E k o ∧ R i j k
  disjoint : ∀ i j a b k, E i o → E j o → E a o → E b o → E k o →
    R i j k → R a b k → i = a ∧ j = b
  test : ∀ V (s : ℕ → M) w i j k, s w = o → E (s i) o → E (s j) o → E (s k) o →
    (Bernstein.Test.holds E o V s (p w i j k) ↔ R (s i) (s j) (s k))

def tagged (p : ThinArithmetic.GridReader) : Locator := fun l w i j k =>
  someNat w (.conj (tag l.val (w+1) 0)
    (someNat (w+1) (.conj (p (w+2) (i+2) (j+2) 0) (p (w+2) 1 0 (k+2)))))

theorem addressesOfPairing {p : ThinArithmetic.GridReader} {R : M → M → M → Prop}
    (pair : Pairing E o p R) : ∃ A, Addresses E o (tagged p) A := by
  obtain ⟨base⟩ := Codes.Grid.baseExists H ho
  let A := fun (l : Fin 5) i j k =>
    ∃ m, E m o ∧ R i j m ∧ R (base.num l.val).val m k
  refine ⟨A,?_,?_,?_,?_⟩
  · intro l
    unfold Coordinates.Def A
    apply Reflection.D.ex
    exact (memParam E none o).and
      ((Reflection.D.sub pair.defn ![.inl (some 0),.inl (some 1),.inl none]).and
       (Reflection.D.sub pair.defn ![.inr (base.num l.val).val,.inl none,.inl (some 2)]))
  · intro l i j hi hj
    obtain ⟨m,hm,t⟩ := pair.total i j hi hj
    obtain ⟨k,hk,u⟩ := pair.total _ _ (base.num l.val).property hm
    exact ⟨k,hk,m,hm,t,u⟩
  · rintro l n i j a b k hi hj ha hb hk ⟨m,hm,t,u⟩ ⟨v,hv,e,f⟩
    obtain ⟨lq,rfl⟩ := pair.disjoint _ _ _ _ k (base.num l.val).property hm
      (base.num n.val).property hv hk u f
    exact ⟨Fin.ext (base.num_inj (Subtype.ext lq)),pair.disjoint _ _ _ _ _ hi hj ha hb hm t e⟩
  · intro l V v w i j k hw hi hj hk
    rw [tagged,holds_someNat H ho hw]
    let a := base.num l.val
    have spec (u) (hu : E u o) :
        Bernstein.Test.holds E o V (push v u) ((tag l.val (w+1) 0).conj
          (someNat (w+1) (.conj (p (w+2) (i+2) (j+2) 0) (p (w+2) 1 0 (k+2))))) ↔
        u = a.val ∧ ∃ m, E m o ∧ R (v i) (v j) m ∧ R u m (v k) := by
      rw [Bernstein.Test.holds,tagIff H ho base l.val V (push v u) (w+1) 0 hw hu,
        holds_someNat H ho (show push v u (w+1) = o from hw)]
      apply and_congr_right'
      apply exists_congr
      intro m
      apply and_congr_right
      intro hm
      rw [Bernstein.Test.holds,pair.test V (push (push v u) m) (w+2) (i+2) (j+2) 0 hw hi hj hm,
        pair.test V (push (push v u) m) (w+2) 1 0 (k+2) hw hu hm hk]
      rfl
    constructor
    · rintro ⟨u,hu,h⟩
      obtain ⟨rfl,e⟩ := (spec u hu).mp h
      exact e
    exact fun h => ⟨a.val,a.property,(spec _ a.property).mpr ⟨rfl,h⟩⟩

/-- Single uniform arithmetic test for the edge relation of the tree. -/
def EdgeForm : Prop :=
  ∀ test : Bernstein.Test, ∃ s : Reader,
    ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), modelsZF F →
      Core.satisfies F Core.choiceAx default →
      ∀ v, leastInductive F v → ∀ r, setIncl F r v →
        ∀ x, setIncl F x v → ∀ B, (∀ z, F z B ↔ ThinTrees.Accept F v test r x z) →
          ∃ P, OpenTrees F v B P ∧ Edges F v r x P s

def PairForm : Prop :=
  ∃ p : ThinArithmetic.GridReader, ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), modelsZF F →
    ∀ v, leastInductive F v → ∃ R, Pairing F v p R

omit H ho in
theorem assemble (pair : PairForm.{u}) (edge : EdgeForm.{u}) : Expected.thinGraph.{u} := by
  obtain ⟨p,hp⟩ := pair
  apply ofNormalForm
  intro test
  obtain ⟨e,he⟩ := edge test
  let u := channel (tagged p)
  refine ⟨other u e,e,u 4,?_⟩
  intro N _ F Z ac v hv r dr x dx D hd
  obtain ⟨P,trees,read⟩ := he F Z ac v hv r dr x dx D hd
  obtain ⟨R,hr⟩ := hp F Z v hv
  obtain ⟨A,ha⟩ := addressesOfPairing Z hv hr
  exact ⟨P,trees,fun _ _ _ _ _ _ => oracle Z (channels Z hv ha) trees read⟩

namespace Finite
open Codes.Grid
def Small (E : M → M → Prop) (o d : M) := ∃ n, E n o ∧ injectsInto E d n

def Bound (E : M → M → Prop) (o d : M) := Core.transSet E d ∧ Small E o d

theorem addSmall {D x y : M} (h : Small E o D)
    (eq : ∀ t, E t y ↔ E t D ∨ t = x) : Small E o y := by
  by_cases hx : E x D
  · have e := (extensionalitySemantics E).mp (H _ (by simp [memZF])) y D
      fun t => (eq t).trans (or_iff_left_of_imp fun e => e.symm ▸ hx)
    exact e.symm ▸ h
  obtain ⟨n,hn,f,gf,into,inj⟩ := h
  obtain ⟨m,hm,nm⟩ := ho.1.2 n hn
  let R := fun a b => graphValue E f a b ∨ (a = x ∧ b = n)
  have defn : Reflection.D E (fun v : Bool → M => R (v true) (v false)) := by
    apply orD (graphDef E f true false)
    exact ((eqD E true false).sub fun b => if b then .inl true else .inr x).and
      ((eqD E true false).sub fun b => if b then .inl false else .inr n)
  have tot (a) (ha : E a y) : ∃! b, R a b := by
    rcases (eq a).mp ha with p|rfl
    · obtain ⟨b,hb,u⟩ := gf.1.2 a p
      exact ⟨b,.inl hb,fun c h => h.elim (u c) (fun e => (hx (e.1 ▸ p)).elim)⟩
    exact ⟨n,.inr ⟨rfl,rfl⟩,fun c h => h.elim
      (fun v => (hx ((gf.1.1 a).mpr ⟨c,v⟩)).elim) And.right⟩
  obtain ⟨_,q,v,hq⟩ := Reflection.D.binary (R := R) defn
  obtain ⟨g,gg,val⟩ := graphOf H y R q v hq tot
  refine ⟨m,hm,g,gg,?_,?_⟩
  · intro a b p
    exact (nm b).mpr (((val a b).mp p).2.imp (into a b) And.right)
  intro a b c p t
  rcases ((val a c).mp p).2 with u|⟨u,v⟩ <;>
    rcases ((val b c).mp t).2 with w|⟨w,k⟩
  · exact inj a b c u w
  · exact (noLoop H n (k ▸ into a c u)).elim
  · exact (noLoop H n (v ▸ into b c w)).elim
  exact u.trans w.symm

theorem addBound {D x : M} (h : Bound E o D) (s : setIncl E x D) :
    ∃ U, Bound E o U ∧ setIncl E D U ∧ E x U := by
  obtain ⟨U,e⟩ := adjoin (E := E) (H _ (by simp [memZF])) (H _ (by simp [memZF])) D x
  have sub : setIncl E D U := fun t ht => (e t).mpr (.inl ht)
  refine ⟨U,⟨?_,addSmall H ho h.2 e⟩,sub,(e x).mpr (.inr rfl)⟩
  intro t ht a ha
  apply sub a
  rcases (e t).mp ht with p|rfl
  · exact h.1 t p a ha
  exact s a ha

theorem pairBound {D x y z : M} (h : Bound E o D) (hx : E x D) (hy : E y D)
    (p : kuratowski E x y z) : ∃ U, Bound E o U ∧ setIncl E D U ∧ E z U := by
  obtain ⟨a,ha,b,hb,e⟩ := p
  have two {u v w : M} (t : twoSet E u v w) {A : M} (l : E u A) (r : E v A) :
      setIncl E w A := fun i hi => ((t i).mp hi).elim (fun j => j.symm ▸ l) (fun j => j.symm ▸ r)
  obtain ⟨V,hV,dv,av⟩ := addBound H ho h (two ha hx hx)
  obtain ⟨W,hW,vw,bw⟩ := addBound H ho hV (two hb (dv x hx) (dv y hy))
  obtain ⟨U,hU,wu,zu⟩ := addBound H ho hW (two e (vw a av) bw)
  exact ⟨U,hU,fun i hi => wu i (vw i (dv i hi)),zu⟩

/-- The restriction f of a computation graph is built together with
a finite transitive set containing it and all small ordinals. -/
def TraceSegment (E : M → M → Prop) (o h F n : M) :=
  ∃ D f, Bound E o D ∧ setIncl E h D ∧ E f D ∧
    ∀ z, E z f ↔ E z F ∧ ∃ i, E i n ∧ ∃ y, kuratowski E i y z

set_option maxHeartbeats 1200000 in
omit H ho in
theorem segD (E : M → M → Prop) {α : Type} (o h F n : α) :
    Reflection.D E (fun s => TraceSegment E (s o) (s h) (s F) (s n)) := by
  unfold TraceSegment Bound Core.transSet Small injectsInto
  simp only [iff_iff_implies_and_implies]
  thinSolveDef

theorem segment {h F : M} (hh : E h o) (gf : graphOn E F o)
    (small : ∀ i y, E i h → graphValue E F i y →
      ∃ a b, E a h ∧ E b h ∧ kuratowski E a b y) :
    ∀ n, E n o → setIncl E n h → TraceSegment E o h F n := by
  apply natInd H ho
  · apply Reflection.D.imp
    · exact (inclD E true false).sub (fun b => if b then .inl () else .inr h)
    exact (segD E (0 : Fin 4) 1 2 3).sub ![.inr o,.inr h,.inr F,.inl ()]
  · intro n vn _
    have bound : Bound E o h := ⟨(naturalFacts H ho h hh).2.1,h,hh,inclusionInjection H (fun _ => id)⟩
    obtain ⟨U,u,s,t⟩ := addBound H ho bound (x := n) (fun i l => (vn i l).elim)
    exact ⟨U,n,u,s,t,fun z => iff_of_false (vn z) (fun p => by
      obtain ⟨i,hi,_⟩ := p.2
      exact vn i hi)⟩
  · intro i j hi ij ih sub
    have ih' : E i h := sub i ((ij i).mpr (.inr rfl))
    obtain ⟨D,f,b,d,fD,eq⟩ := ih (fun k hk => sub k ((ij k).mpr (.inl hk)))
    obtain ⟨y,p⟩ := (gf.1.1 i).mp hi
    obtain ⟨a,c,ha,hc,k⟩ := small i y ih' p
    obtain ⟨V,bv,dv,yv⟩ := pairBound H ho b (d a ha) (d c hc) k
    obtain ⟨z,hz,t⟩ := p
    obtain ⟨W,bw,vw,zw⟩ := pairBound H ho bv (dv i (d i ih')) yv t
    obtain ⟨g,eg⟩ := adjoin (E := E) (H _ (by simp [memZF])) (H _ (by simp [memZF])) f z
    obtain ⟨U,bu,wu,gu⟩ := addBound H ho bw (x := g) (by
      intro l hl
      rcases (eg l).mp hl with e|rfl
      · exact vw l (dv l (b.1 f fD l e))
      exact zw)
    refine ⟨U,g,bu,fun l hl => wu l (vw l (dv l (d l hl))),gu,?_⟩
    intro r
    rw [eg,eq]
    constructor
    · rintro (⟨hr,l,hl,q⟩|rfl)
      · exact ⟨hr,l,(ij l).mpr (.inl hl),q⟩
      exact ⟨hz,i,(ij i).mpr (.inr rfl),y,t⟩
    · rintro ⟨hr,l,hl,w,q⟩
      rcases (ij l).mp hl with e|rfl
      · exact .inl ⟨hr,l,e,w,q⟩
      exact .inr ((pairEquality E H l w l y r z q t).mpr
        ⟨rfl,(gf.1.2 l hi).unique ⟨r,hr,q⟩ ⟨z,hz,t⟩⟩)

omit H ho [Nonempty M] in
theorem down {x y : M} (h : HF E o x) (p : E y x) : HF E o y := by
  obtain ⟨D,n,a,tr,b,c⟩ := h
  exact ⟨D,n,tr x a y p,tr,b,c⟩

def twoT (a b z : ℕ) : Bernstein.Test :=
  .conj (.mem a z) (.conj (.mem b z)
    (.neg (.ex (.conj (.mem 0 (z+1)) (.conj (.neg (.eq 0 (a+1))) (.neg (.eq 0 (b+1))))))))

omit H ho [Nonempty M] in
theorem twoIff (v : ℕ → M) (a b z : ℕ) (hz : HF E o (v z)) :
    Bernstein.Test.holds E o V v (twoT a b z) ↔ twoSet E (v a) (v b) (v z) := by
  change (E (v a) (v z) ∧ E (v b) (v z) ∧ ¬ ∃ x, HF E o x ∧ E x (v z) ∧
    ¬ x = v a ∧ ¬ x = v b) ↔ _
  constructor
  · rintro ⟨l,r,h⟩ x
    exact ⟨fun t => Classical.byContradiction fun e =>
      h ⟨x,down hz t,t,fun k => e (.inl k),fun k => e (.inr k)⟩,
      fun t => t.elim (fun k => k.symm ▸ l) (fun k => k.symm ▸ r)⟩
  intro h
  refine ⟨(h _).mpr (.inl rfl),(h _).mpr (.inr rfl),?_⟩
  rintro ⟨x,_,p,l,r⟩
  exact ((h x).mp p).elim l r

def pairT (a b z : ℕ) : Bernstein.Test :=
  .ex (.conj (twoT (a+1) (a+1) 0)
    (.ex (.conj (twoT (a+2) (b+2) 0) (twoT 1 0 (z+2)))))

omit H ho [Nonempty M] in
theorem pairIff (v : ℕ → M) (a b z : ℕ) (hz : HF E o (v z)) :
    Bernstein.Test.holds E o V v (pairT a b z) ↔ kuratowski E (v a) (v b) (v z) := by
  constructor
  · rintro ⟨x,hx,p,y,hy,q,t⟩
    exact ⟨x,(twoIff (V := V) (push v x) (a+1) (a+1) 0 hx).mp p,y,
      (twoIff (V := V) (push (push v x) y) (a+2) (b+2) 0 hy).mp q,
      (twoIff (V := V) (push (push v x) y) 1 0 (z+2) hz).mp t⟩
  rintro ⟨x,p,y,q,t⟩
  have hx := down hz ((t x).mpr (.inl rfl))
  have hy := down hz ((t y).mpr (.inr rfl))
  exact ⟨x,hx,(twoIff (V := V) (push v x) (a+1) (a+1) 0 hx).mpr p,y,hy,
    (twoIff (V := V) (push (push v x) y) (a+2) (b+2) 0 hy).mpr q,
    (twoIff (V := V) (push (push v x) y) 1 0 (z+2) hz).mpr t⟩

def entryT (f n i j : ℕ) : Bernstein.Test :=
  .ex (.ex (.conj (.mem 0 (f+2))
    (.conj (pairT (n+2) 1 0) (pairT (i+2) (j+2) 1))))

omit H ho [Nonempty M] in
theorem entryIff (v : ℕ → M) (f n i j : ℕ) (hf : HF E o (v f)) :
    Bernstein.Test.holds E o V v (entryT f n i j) ↔ Entry E (v f) (v n) (v i) (v j) := by
  constructor
  · rintro ⟨u,hu,z,hz,e,p,q⟩
    exact ⟨u,⟨z,e,(pairIff (V := V) (push (push v u) z) (n+2) 1 0 hz).mp p⟩,
      (pairIff (V := V) (push (push v u) z) (i+2) (j+2) 1 hu).mp q⟩
  rintro ⟨u,⟨z,e,p⟩,q⟩
  have hz := down hf e
  have hu : HF E o u := by
    obtain ⟨x,_,y,s,t⟩ := p
    exact down (down hz ((t y).mpr (.inr rfl))) ((s u).mpr (.inr rfl))
  exact ⟨u,hu,z,hz,e,(pairIff (V := V) (push (push v u) z) (n+2) 1 0 hz).mpr p,
    (pairIff (V := V) (push (push v u) z) (i+2) (j+2) 1 hu).mpr q⟩

def nextT (w i j : ℕ) : Bernstein.Test :=
  allNat w (iffTest (.mem 0 (j+1)) (implies (.neg (.mem 0 (i+1))) (.eq 0 (i+1))))

theorem nextIff (v : ℕ → M) (w i j : ℕ) (hw : v w = o) (hi : E (v i) o) (hj : E (v j) o) :
    Bernstein.Test.holds E o V v (nextT w i j) ↔ Next E (v i) (v j) := by
  rw [nextT,holds_allNat H ho hw]
  suffices h : (∀ k, E k o → Bernstein.Test.holds E o V (push v k)
      (iffTest (.mem 0 (j+1)) (implies (.neg (.mem 0 (i+1))) (.eq 0 (i+1))))) ↔
      ∀ k, E k o → (E k (v j) ↔ E k (v i) ∨ k = v i) by
    refine h.trans ⟨fun p k => ⟨fun t => (p k ((naturalFacts H ho _ hj).1 k t)).mp t,?_⟩,fun p k _ => p k⟩
    intro t
    exact (p k (t.elim ((naturalFacts H ho _ hi).1 k) (fun e => e.symm ▸ hi))).mpr t
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  rw [holds_iff,holds_imp]
  change (E k (v j) ↔ (¬ E k (v i) → k = v i)) ↔ _
  tauto

def moveT (w i j a b : ℕ) : Bernstein.Test :=
  .conj (implies (.mem i j)
    (.conj (implies (nextT w i j) (.conj (.eq a j) (tag 0 w b)))
      (implies (.neg (nextT w i j)) (.conj (nextT w i a) (.eq b j)))))
    (implies (.neg (.mem i j))
      (.conj (implies (.eq i j) (.conj (tag 0 w a) (nextT w j b)))
        (implies (.neg (.eq i j)) (.conj (.eq a i) (nextT w j b)))))

variable (base : Codes.Grid.Base E o)

theorem moveIff (v : ℕ → M) (w i j a b : ℕ) (hw : v w = o)
    (hi : E (v i) o) (hj : E (v j) o) (ha : E (v a) o) (hb : E (v b) o) :
    Bernstein.Test.holds E o V v (moveT w i j a b) ↔
      base.move ⟨v i,hi⟩ ⟨v j,hj⟩ = (⟨v a,ha⟩,⟨v b,hb⟩) := by
  have ne (x y : ℕ) (hx : E (v x) o) (hy : E (v y) o) :
      Bernstein.Test.holds E o V v (nextT w x y) ↔
        (base.s ⟨v x,hx⟩).val = v y :=
    (nextIff H ho v w x y hw hx hy).trans
      ⟨fun e => nextEq H (base.hs _) e,fun e => e ▸ base.hs ⟨v x,hx⟩⟩
  simp only [moveT,Bernstein.Test.holds,holds_imp,ne i j hi hj,ne i a hi ha,ne j b hj hb,
    tagIff H ho base 0 V v w a hw ha,tagIff H ho base 0 V v w b hw hb,
    Codes.Grid.Base.move,Subtype.ext_iff]
  rw [show base.num 0 = base.z from rfl]
  clear ne
  split_ifs <;> simp only [Prod.mk.injEq,Subtype.ext_iff] at * <;> grind

theorem allI {v : ℕ → M} {w : ℕ} (hw : v w = o) (p : Bernstein.Test) :
    Bernstein.Test.holds E o V v (allNat w p) ↔
      ∀ n : Num E o, Bernstein.Test.holds E o V (push v n.val) p := by
  rw [holds_allNat H ho hw]
  exact ⟨fun h n => h _ n.property,fun h n hn => h ⟨n,hn⟩⟩

theorem exI {v : ℕ → M} {w : ℕ} (hw : v w = o) (p : Bernstein.Test) :
    Bernstein.Test.holds E o V v (someNat w p) ↔
      ∃ n : Num E o, Bernstein.Test.holds E o V (push v n.val) p := by
  rw [holds_someNat H ho hw]
  exact ⟨fun ⟨n,hn,h⟩ => ⟨⟨n,hn⟩,h⟩,fun ⟨n,h⟩ => ⟨_,n.property,h⟩⟩

def Trace (B : Base E o) (f : M) :=
  ∀ n i j : Num E o, Entry E f n.val i.val j.val →
    (n.val = B.z.val → i.val = B.z.val ∧ j.val = B.z.val) ∧
    ∀ m : Num E o, Next E m.val n.val → ∃ a b : Num E o,
      Entry E f m.val a.val b.val ∧ B.move a b = (i,j)

def traceT (w f : ℕ) : Bernstein.Test :=
  allNat w (allNat (w+1) (allNat (w+2) (implies (entryT (f+3) 2 1 0)
    (.conj (implies (tag 0 (w+3) 2) (.conj (tag 0 (w+3) 1) (tag 0 (w+3) 0)))
      (allNat (w+3) (implies (nextT (w+4) 0 3)
        (someNat (w+4) (someNat (w+5)
          (.conj (entryT (f+6) 2 1 0) (moveT (w+6) 1 0 4 3))))))))))

theorem traceIff (v : ℕ → M) (w f : ℕ) (hw : v w = o) (hf : HF E o (v f)) :
    Bernstein.Test.holds E o V v (traceT w f) ↔ Trace base (v f) := by
  rw [traceT,allI H ho hw]
  apply forall_congr'
  intro n
  set v1 := push v n.val
  rw [allI H ho (show v1 (w+1) = o from hw)]
  apply forall_congr'
  intro i
  set v2 := push v1 i.val
  rw [allI H ho (show v2 (w+2) = o from hw)]
  apply forall_congr'
  intro j
  set v3 := push v2 j.val
  rw [holds_imp,entryIff v3 (f+3) 2 1 0 hf]
  apply imp_congr_right
  intro _
  rw [Bernstein.Test.holds]
  apply and_congr
  · rw [holds_imp,tagIff H ho base 0 V v3 (w+3) 2 hw n.property,Bernstein.Test.holds,
      tagIff H ho base 0 V v3 (w+3) 1 hw i.property,tagIff H ho base 0 V v3 (w+3) 0 hw j.property]
    rfl
  rw [allI H ho (show v3 (w+3) = o from hw)]
  apply forall_congr'
  intro m
  set v4 := push v3 m.val
  rw [holds_imp,nextIff H ho v4 (w+4) 0 3 hw m.property n.property]
  apply imp_congr_right
  intro _
  rw [exI H ho (show v4 (w+4) = o from hw)]
  apply exists_congr
  intro a
  set v5 := push v4 a.val
  rw [exI H ho (show v5 (w+5) = o from hw)]
  apply exists_congr
  intro b
  set v6 := push v5 b.val
  rw [Bernstein.Test.holds,entryIff v6 (f+6) 2 1 0 hf,
    moveIff H ho base v6 (w+6) 1 0 4 3 hw a.property b.property i.property j.property]
  rfl

variable {base} (U : Codes.Grid.Enumeration base)

omit H ho in
theorem entryD (E : M → M → Prop) {α : Type} (f : M) (n i j : α) :
    Reflection.D E (fun s => Entry E f (s n) (s i) (s j)) := by
  unfold Entry
  apply Reflection.D.ex
  exact (graphDef E f (some n) none).and (pairD E (some i) (some j) none)

omit H ho in
theorem entryGrid (n i j : Num E o) :
    Entry E U.f n.val i.val j.val ↔ U.atN n = (i,j) := by
  constructor
  · rintro ⟨u,p,q⟩
    have e := (pairExists E base.Z _ _).unique q (base.kp_spec i j)
    exact U.equalAt n i j (e ▸ p)
  intro h
  have p := U.val n
  rw [h] at p
  exact ⟨_,p,base.kp_spec i j⟩

omit H ho in
theorem traceSound {f : M} (trace : Trace base f) (n i j : Num E o)
    (h : Entry E f n.val i.val j.val) : U.atN n = (i,j) := by
  let Q := fun k => ∀ a b, E a o → E b o → Entry E f k a b → Entry E U.f k a b
  have d : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    unfold Q
    apply Reflection.D.all
    apply Reflection.D.all
    exact (memParam E (some none) o).imp ((memParam E none o).imp
      ((entryD E f (some (some ())) (some none) none).imp
        (entryD E U.f (some (some ())) (some none) none)))
  obtain ⟨_,q,v,hq⟩ := Reflection.one (P := Q) d
  apply (entryGrid U n i j).mp
  refine indN base (fun k => Q k.val) q v (fun k => hq k.val) ?_ ?_ n i.val j.val
    i.property j.property h
  · intro a b ha hb e
    obtain ⟨l,r⟩ := (trace _ ⟨a,ha⟩ ⟨b,hb⟩ e).1 rfl
    exact (entryGrid U base.z ⟨a,ha⟩ ⟨b,hb⟩).mpr
      (U.start.trans (Prod.ext (Subtype.ext l.symm) (Subtype.ext r.symm)))
  · intro k ih a b ha hb e
    obtain ⟨x,y,p,m⟩ := (trace (base.s k) ⟨a,ha⟩ ⟨b,hb⟩ e).2 k (base.hs k)
    have l := (entryGrid U k x y).mp (ih _ _ x.property y.property p)
    apply (entryGrid U (base.s k) ⟨a,ha⟩ ⟨b,hb⟩).mpr
    rw [U.succ,l]
    exact m

theorem traceComplete (n : Num E o) :
    ∃ f, HF E o f ∧ Trace base f ∧ Entry E f n.val (U.atN n).1.val (U.atN n).2.val := by
  let h := base.s n
  have small (i y) (l : E i h.val) (p : graphValue E U.f i y) :
      ∃ a b, E a h.val ∧ E b h.val ∧ kuratowski E a b y := by
    have hi := (U.hist.1.1.1 i).mpr ⟨y,p⟩
    let j : Num E o := ⟨i,hi⟩
    have eq := (U.hist.1.1.2 i hi).unique p (U.val j)
    have bound (a : Num E o) (le : ¬ E j.val a.val) : E a.val h.val := by
      rcases base.cmp a j with lt|e|gt
      · exact (naturalFacts H ho h.val h.property).2.1 j.val l _ lt
      · exact e.symm ▸ l
      exact (le gt).elim
    rw [eq]
    exact ⟨_,_,bound _ (U.bound j).1,bound _ (U.bound j).2,base.kp_spec _ _⟩
  obtain ⟨D,f,⟨tr,m,hm,inj⟩,_,fd,res⟩ := segment H ho h.property U.hist.1 small h.val h.property
    (fun _ => id)
  have read (k i j : Num E o) :
      Entry E f k.val i.val j.val ↔ E k.val h.val ∧ U.atN k = (i,j) := by
    rw [← entryGrid U]
    constructor
    · rintro ⟨u,⟨z,p,t⟩,q⟩
      obtain ⟨e,b,hb,w,v⟩ := (res z).mp p
      obtain ⟨eq,_⟩ := (pairEquality E H _ _ _ _ _ _ t v).mp rfl
      exact ⟨eq.symm ▸ hb,u,⟨z,e,t⟩,q⟩
    rintro ⟨l,u,⟨z,p,t⟩,q⟩
    exact ⟨u,⟨z,(res z).mpr ⟨p,_,l,_,t⟩,t⟩,q⟩
  refine ⟨f,⟨D,m,fd,tr,hm,inj⟩,?_,(read n _ _).mpr ⟨base.self n,rfl⟩⟩
  intro k i j p
  obtain ⟨kh,eq⟩ := (read k i j).mp p
  constructor
  · intro e
    have h' : k = base.z := Subtype.ext e
    rw [h',U.start] at eq
    exact ⟨congrArg Subtype.val (congrArg Prod.fst eq.symm),congrArg Subtype.val (congrArg Prod.snd eq.symm)⟩
  intro r rk
  have h' : k = base.s r := Subtype.ext (nextEq H rk (base.hs r))
  have rh := (naturalFacts H ho h.val h.property).2.1 k.val kh r.val ((rk _).mpr (.inr rfl))
  rw [h',U.succ] at eq
  exact ⟨_,_,(read r _ _).mpr ⟨rh,rfl⟩,eq⟩

def gridT : ThinArithmetic.GridReader := fun w i j k =>
  .ex (.conj (entryT 0 (k+1) (i+1) (j+1)) (traceT (w+1) 0))

theorem gridIff (v : ℕ → M) (w i j k : ℕ) (hw : v w = o)
    (hi : E (v i) o) (hj : E (v j) o) (hk : E (v k) o) :
    Bernstein.Test.holds E o V v (gridT w i j k) ↔ Entry E U.f (v k) (v i) (v j) := by
  let n : Num E o := ⟨v k,hk⟩
  let a : Num E o := ⟨v i,hi⟩
  let b : Num E o := ⟨v j,hj⟩
  constructor
  · rintro ⟨f,hf,p,q⟩
    have tr := (traceIff H ho base (V := V) (push v f) (w+1) 0 hw hf).mp q
    exact (entryGrid U n a b).mpr (traceSound U tr n a b
      ((entryIff (V := V) (push v f) 0 (k+1) (i+1) (j+1) hf).mp p))
  intro e
  obtain ⟨f,hf,tr,p⟩ := traceComplete H ho U n
  rw [(entryGrid U n a b).mp e] at p
  exact ⟨f,hf,(entryIff (V := V) (push v f) 0 (k+1) (i+1) (j+1) hf).mpr p,
    (traceIff H ho base (V := V) (push v f) (w+1) 0 hw hf).mpr tr⟩

omit H ho in
theorem pairing : PairForm.{u} := by
  refine ⟨gridT,?_⟩
  intro N _ F Z v hv
  obtain ⟨B⟩ := Codes.Grid.baseExists Z hv
  obtain ⟨G⟩ := Codes.Grid.enumerate B
  refine ⟨fun i j k => Entry F G.f k i j,
    entryD F G.f 2 0 1,?_,?_,fun V s w i j k hw hi hj hk => gridIff Z hv G s w i j k hw hi hj hk⟩
  · intro i j hi hj
    obtain ⟨n,e⟩ := G.onto (⟨i,hi⟩,⟨j,hj⟩)
    exact ⟨n.val,n.property,(entryGrid G n ⟨i,hi⟩ ⟨j,hj⟩).mpr e⟩
  intro i j a b k hi hj ha hb hk p q
  have e := ((entryGrid G ⟨k,hk⟩ ⟨i,hi⟩ ⟨j,hj⟩).mp p).symm.trans
    ((entryGrid G ⟨k,hk⟩ ⟨a,ha⟩ ⟨b,hb⟩).mp q)
  exact ⟨congrArg Subtype.val (congrArg Prod.fst e),congrArg Subtype.val (congrArg Prod.snd e)⟩
end Finite

omit H ho in
theorem ofEdgeForm (edge : EdgeForm.{u}) : Expected.thinGraph.{u} :=
  assemble Finite.pairing edge
end Compiler
end Simulation

namespace Simulation.Compiler.Finite
open Codes.Grid
open ThinArithmetic (Entry Arrows UniverseHF)
variable (H : modelsZF E) (ho : leastInductive E o)
include H ho

/-- Collect finitely many lower bounds inside the model. -/
theorem collect (Q : M → M → Prop)
    (d : Reflection.D E (fun s : Bool → M => Q (s true) (s false)))
    (mono : ∀ i b c, setIncl E b c → Q i b → Q i c)
    (tot : ∀ i, E i o → ∃ b, E b o ∧ Q i b) :
    ∀ n, E n o → ∃ b, E b o ∧ ∀ i, E i n → Q i b := by
  apply natInd H ho
  · apply Reflection.D.ex
    apply Reflection.D.and (memParam E none o)
    apply Reflection.D.all
    apply Reflection.D.imp (Reflection.D.mem E none (some (some ())))
    exact d.sub fun j => if j then .inl none else .inl (some none)
  · intro n vn
    obtain ⟨z,hz,_⟩ := ho.1.1
    exact ⟨z,hz,fun i hi => (vn i hi).elim⟩
  intro i j hi ij ih
  obtain ⟨a,ha,u⟩ := ih
  obtain ⟨b,hb,v⟩ := tot i hi
  obtain ⟨c,hc,ac,bc⟩ := commonNat H ho ha hb
  refine ⟨c,hc,?_⟩
  intro k hk
  rcases (ij k).mp hk with l|rfl
  · exact mono k a c ac (u k l)
  exact mono k b c ((naturalFacts H ho c hc).2.1 b bc) v

variable {base : Base E o} (U : Enumeration base)

theorem squareBound {n} (hn : E n o) :
    ∃ h, E h o ∧ ∀ i, E i n → ∀ j, E j n → ∃ k, E k h ∧ Entry E U.f k i j := by
  apply collect H ho (fun i b => ∀ j, E j n → ∃ k, E k b ∧ Entry E U.f k i j) _ _ _ n hn
  · apply Reflection.D.all
    apply Reflection.D.imp (memParam E none n)
    apply Reflection.D.ex
    exact (Reflection.D.mem E none (some (some false))).and
      (entryD E U.f none (some (some true)) (some none))
  · rintro i b c bc q j hj
    obtain ⟨k,hk,p⟩ := q j hj
    exact ⟨k,bc k hk,p⟩
  intro i hi
  apply collect H ho (fun j b => ∃ k, E k b ∧ Entry E U.f k i j) _ _ _ n hn
  · apply Reflection.D.ex
    exact (Reflection.D.mem E none (some false)).and
      ((entryD E U.f (0 : Fin 3) 1 2).sub ![.inl none,.inr i,.inl (some true)])
  · rintro j b c bc ⟨k,hk,p⟩
    exact ⟨k,bc k hk,p⟩
  intro j hj
  obtain ⟨k,e⟩ := U.onto (⟨i,hi⟩,⟨j,hj⟩)
  obtain ⟨b,hb,s⟩ := ho.1.2 k.val k.property
  exact ⟨b,hb,k.val,(s _).mpr (.inr rfl),(entryGrid U k ⟨i,hi⟩ ⟨j,hj⟩).mpr e⟩

omit H ho in
theorem arrowsD (E : M → M → Prop) {α : Type} (f i j : α) :
    Reflection.D E (fun s => Arrows E (s f) (s i) (s j)) := by
  unfold Arrows
  thinSolveDef

set_option maxHeartbeats 1800000 in
omit H ho in
theorem diagramD (E : M → M → Prop) {α : Type} (o F k x : α) :
    Reflection.D E (fun s => ThinArithmetic.Diagram E (s o) (s F) (s k) (s x)) := by
  unfold ThinArithmetic.Diagram Core.transSet Entry Arrows
  simp only [iff_iff_implies_and_implies]
  thinSolveDef
  all_goals apply prefixD

omit ho in
theorem entryUnique {k a b c d : M} (p : Entry E U.f k a b) (q : Entry E U.f k c d) :
    a = c ∧ b = d := by
  obtain ⟨u,g,t⟩ := p
  obtain ⟨v,h,s⟩ := q
  exact (pairEquality E H a b c d u v t s).mp
    ((U.hist.1.1.2 k ((U.hist.1.1.1 k).mpr ⟨u,g⟩)).unique g h)

theorem diagramTotal {x : M} (hx : HF E o x) :
    ∃ k, E k o ∧ ThinArithmetic.Diagram E o U.f k x := by
  obtain ⟨d,n,xd,tr,hn,f,g,into,inj⟩ := hx
  obtain ⟨i,xi⟩ := (g.1.1 x).mp xd
  have hi := (naturalFacts H ho n hn).1 i (into x i xi)
  obtain ⟨h,hh,cover⟩ := squareBound H ho U hn
  let Q := fun l => ∃ a b, Entry E U.f l a b ∧ Arrows E f a b
  obtain ⟨t,ht⟩ := separate H h Q (by
    unfold Q
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact (entryD E U.f (some (some ())) (some none) none).and
      ((arrowsD E (0 : Fin 3) 1 2).sub ![.inr f,.inl (some none),.inl none]))
  obtain ⟨p,hp,pr⟩ := prefixTotal H ho t h hh
  obtain ⟨k,e⟩ := U.onto (⟨i,hi⟩,⟨p,hp⟩)
  refine ⟨k.val,k.property,d,n,f,i,p,h,t,xd,tr,hn,g,into,inj,xi,hp,
    (entryGrid U k ⟨i,hi⟩ ⟨p,hp⟩).mpr e,hh,fun l hl => ((ht l).mp hl).1,pr,?_⟩
  intro a b
  constructor
  · rintro ⟨u,v,r,s,m⟩
    obtain ⟨l,lh,w⟩ := cover a (into u a r) b (into v b s)
    exact ⟨l,(ht l).mpr ⟨lh,a,b,w,u,v,r,s,m⟩,w⟩
  rintro ⟨l,lt,w⟩
  obtain ⟨c,b',j,r⟩ := ((ht l).mp lt).2
  obtain ⟨rfl,rfl⟩ := entryUnique H U w j
  exact r

omit ho in
theorem collapseUnique {d e f g : M}
    (td : Core.transSet E d) (te : Core.transSet E e) (gf : graphOn E f d) (gg : graphOn E g e)
    (fi : ∀ a b j, graphValue E f a j → graphValue E f b j → a = b)
    (gi : ∀ a b j, graphValue E g a j → graphValue E g b j → a = b)
    (same : ∀ a b, Arrows E f a b ↔ Arrows E g a b)
    {x y i} (p : graphValue E f x i) (q : graphValue E g y i) : x = y := by
  let bad := fun a => ∃ b j, graphValue E f a j ∧ graphValue E g b j ∧ ¬ a = b
  obtain ⟨s,hs⟩ := separate H d bad (by
    unfold bad
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact (graphDef E f (some (some ())) none).and
      ((graphDef E g (some none) none).and (eqD E (some (some ())) (some none)).neg))
  by_contra ne
  have xs := (hs x).mpr ⟨(gf.1.1 x).mpr ⟨i,p⟩,y,i,p,q,ne⟩
  obtain ⟨a,ha,m⟩ := (foundationSemantics E).mp (H _ (by simp [memZF])) s ⟨x,xs⟩
  obtain ⟨ad,b,j,aj,bj,ab⟩ := (hs a).mp ha
  have be := (gg.1.1 b).mpr ⟨j,bj⟩
  have step (u v l) (ua : E u a) (ul : graphValue E f u l) (vl : graphValue E g v l) : u = v := by
    by_contra uv
    exact m u ua ((hs u).mpr ⟨td a ad u ua,v,l,ul,vl,uv⟩)
  apply ab
  apply (extensionalitySemantics E).mp (H _ (by simp [memZF]))
  intro u
  constructor
  · intro ua
    obtain ⟨l,ul⟩ := (gf.1.1 u).mp (td a ad u ua)
    obtain ⟨v,w,vl,wj,vw⟩ := (same l j).mp ⟨u,a,ul,aj,ua⟩
    rwa [step u v l ua ul vl,← gi w b j wj bj]
  intro ub
  obtain ⟨l,ul⟩ := (gg.1.1 u).mp (te b be u ub)
  obtain ⟨v,w,vl,wj,vw⟩ := (same l j).mpr ⟨u,b,ul,bj,ub⟩
  obtain rfl := fi w a j wj aj
  rwa [← step v u l vw vl ul]

theorem diagramUnique {k x y} (p : ThinArithmetic.Diagram E o U.f k x) (q : ThinArithmetic.Diagram E o U.f k y) : x = y := by
  obtain ⟨d,_,f,i,a,h,t,_,td,_,gf,_,fi,xi,_,ki,hh,th,pr,r⟩ := p
  obtain ⟨e,_,g,j,b,l,u,_,te,_,gg,_,gi,yj,_,kj,hl,ul,ps,s⟩ := q
  obtain ⟨rfl,rfl⟩ := entryUnique H U ki kj
  obtain ⟨rfl,near⟩ := decodePrefix H ho h hh l t u a hl pr ps
  have eq := (extensionalitySemantics E).mp (H _ (by simp [memZF])) t u fun w =>
    ⟨fun wt => (near w (th w wt)).mp wt,fun wu => (near w (ul w wu)).mpr wu⟩
  subst u
  exact collapseUnique H td te gf gg fi gi (fun a b => (r a b).trans (s a b).symm) xi yj

omit H ho [Nonempty M] in
theorem diagramHF {F k x} (p : ThinArithmetic.Diagram E o F k x) : HF E o x := by
  obtain ⟨d,n,f,_,_,_,_,xd,tr,hn,g,into,inj,_⟩ := p
  exact ⟨d,n,xd,tr,hn,f,g,into,inj⟩

/-- All hereditarily finite sets in the model, including nonstandard
finite ones, occur in a single internally countable list. -/
theorem enumerateHF : ∃ f, graphOn E f o ∧
    ∀ x, HF E o x ↔ ∃ i, graphValue E f i x := by
  obtain ⟨B⟩ := baseExists H ho
  obtain ⟨G⟩ := enumerate B
  obtain ⟨z,hz,_⟩ := ho.1.1
  let R := fun i x => ThinArithmetic.Diagram E o G.f i x ∨ (¬ ∃ y, ThinArithmetic.Diagram E o G.f i y) ∧ x = z
  have d : Reflection.D E (fun s : Bool → M => R (s true) (s false)) := by
    apply orD
    · exact (diagramD E (0 : Fin 4) 1 2 3).sub ![.inr o,.inr G.f,.inl true,.inl false]
    apply Reflection.D.and
    · apply Reflection.D.neg
      apply Reflection.D.ex
      exact (diagramD E (0 : Fin 4) 1 2 3).sub ![.inr o,.inr G.f,.inl (some true),.inl none]
    exact (eqD E true false).sub fun b => if b then .inl false else .inr z
  have tot : ∀ i, E i o → ∃! x, R i x := by
    intro i _
    by_cases h : ∃ y, ThinArithmetic.Diagram E o G.f i y
    · obtain ⟨y,p⟩ := h
      exact ⟨y,.inl p,fun x q => q.elim (fun r => diagramUnique H ho G r p)
        (fun r => (r.1 ⟨y,p⟩).elim)⟩
    exact ⟨z,.inr ⟨h,rfl⟩,fun x q => q.elim (fun r => (h ⟨x,r⟩).elim) And.right⟩
  obtain ⟨_,q,v,hq⟩ := Reflection.D.binary (R := R) d
  obtain ⟨f,g,val⟩ := graphOf H o R q v hq tot
  refine ⟨f,g,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨k,hk,p⟩ := diagramTotal H ho G hx
    exact ⟨k,(val k x).mpr ⟨hk,.inl p⟩⟩
  rintro ⟨k,p⟩
  rcases ((val k x).mp p).2 with a|⟨_,rfl⟩
  · exact diagramHF a
  exact Bernstein.Test.natHF H ho hz


omit H ho in
theorem smallD (E : M → M → Prop) {α : Type} (o d : α) :
    Reflection.D E (fun s => Small E (s o) (s d)) := by
  unfold Small injectsInto
  thinSolveDef

theorem joinBound {a b} (ha : Bound E o a) (hb : Bound E o b) :
    ∃ d, Bound E o d ∧ setIncl E a d ∧ setIncl E b d := by
  obtain ⟨tr,n,hn,f,g,into,inj⟩ := hb
  let Q := fun i => ∃ d, Small E o d ∧
    ∀ x, E x d ↔ E x a ∨ ∃ j, E j i ∧ graphValue E f x j
  have defn : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    unfold Q
    apply Reflection.D.ex
    apply Reflection.D.and ((smallD E true false).sub fun j => if j then .inr o else .inl none)
    apply Reflection.D.all
    simp only [iff_iff_implies_and_implies]
    have p : Reflection.D E (fun v : Option (Option Unit) → M =>
        E (v none) a ∨ ∃ j, E j (v (some (some ()))) ∧ graphValue E f (v none) j) := by
      apply orD (memParam E none a)
      apply Reflection.D.ex
      exact (Reflection.D.mem E none (some (some (some ())))).and (graphDef E f (some none) none)
    exact ((Reflection.D.mem E none (some none)).imp p).and (p.imp (Reflection.D.mem E none (some none)))
  have all : ∀ i, E i o → Q i := by
    apply natInd H ho Q defn
    · intro i vi
      exact ⟨a,ha.2,fun x => (or_iff_left (fun h => by
        obtain ⟨j,hj,_⟩ := h
        exact vi j hj)).symm⟩
    intro i j _ ij ih
    obtain ⟨d,sd,eq⟩ := ih
    by_cases q : ∃ x, graphValue E f x i
    · obtain ⟨u,ui⟩ := q
      obtain ⟨v,hv⟩ := adjoin (E := E) (H _ (by simp [memZF])) (H _ (by simp [memZF])) d u
      refine ⟨v,addSmall H ho sd hv,fun x => ?_⟩
      rw [hv,eq]
      constructor
      · rintro (h|rfl)
        · exact h.imp_right fun ⟨l,li,xl⟩ => ⟨l,(ij l).mpr (.inl li),xl⟩
        exact .inr ⟨i,(ij i).mpr (.inr rfl),ui⟩
      rintro (xa|⟨l,lj,xl⟩)
      · exact .inl (.inl xa)
      rcases (ij l).mp lj with li|rfl
      · exact .inl (.inr ⟨l,li,xl⟩)
      exact .inr (inj x u l xl ui)
    refine ⟨d,sd,fun x => ?_⟩
    rw [eq]
    apply or_congr_right
    exact exists_congr fun l => and_congr_left fun xl =>
      ⟨fun li => (ij l).mpr (.inl li),fun lj =>
        ((ij l).mp lj).resolve_right (fun e => q ⟨x,e ▸ xl⟩)⟩
  obtain ⟨d,sd,eq⟩ := all n hn
  have ad : setIncl E a d := fun x h => (eq x).mpr (.inl h)
  have bd : setIncl E b d := by
    intro x h
    obtain ⟨i,xi⟩ := (g.1.1 x).mp h
    exact (eq x).mpr (.inr ⟨i,into x i xi,xi⟩)
  refine ⟨d,⟨?_,sd⟩,ad,bd⟩
  intro x h y yx
  rcases (eq x).mp h with xa|⟨j,_,xj⟩
  · exact ad y (ha.1 x xa y yx)
  exact bd y (tr x ((g.1.1 x).mpr ⟨j,xj⟩) y yx)


omit H ho in
theorem boundD (E : M → M → Prop) {α : Type} (o d : α) :
    Reflection.D E (fun s => Bound E (s o) (s d)) := by
  unfold Bound Core.transSet Small injectsInto
  thinSolveDef

omit H ho [Nonempty M] in
theorem boundHF {d x} (h : Bound E o d) (p : E x d) : HF E o x := by
  obtain ⟨tr,n,hn,j⟩ := h
  exact ⟨d,n,p,tr,hn,j⟩

theorem subsetHF {x d} (h : Bound E o d) (s : setIncl E x d) : HF E o x := by
  obtain ⟨_,b,_,p⟩ := addBound H ho h s
  exact boundHF b p

theorem pairHF {x y z} (hx : HF E o x) (hy : HF E o y) (p : kuratowski E x y z) :
    HF E o z := by
  obtain ⟨a,n,xa,tr,hn,inj⟩ := hx
  obtain ⟨b,m,yb,ts,hm,ins⟩ := hy
  obtain ⟨d,h,ad,bd⟩ := joinBound H ho (a := a) (b := b) ⟨tr,n,hn,inj⟩ ⟨ts,m,hm,ins⟩
  obtain ⟨_,u,_,v⟩ := pairBound H ho h (ad x xa) (bd y yb) p
  exact boundHF u v

theorem coverHF (R : M → M → Prop)
    (defn : Reflection.D E (fun s : Bool → M => R (s true) (s false)))
    (uniq : ∀ i x y, R i x → R i y → x = y)
    (small : ∀ i x, R i x → HF E o x) :
    ∀ n, E n o → ∃ d, Bound E o d ∧ ∀ i, E i n → ∀ x, R i x → E x d := by
  apply natInd H ho
  · apply Reflection.D.ex
    apply Reflection.D.and ((boundD E true false).sub fun j => if j then .inr o else .inl none)
    apply Reflection.D.all
    apply Reflection.D.imp (Reflection.D.mem E none (some (some ())))
    apply Reflection.D.all
    exact (defn.sub fun j => if j then .inl (some none) else .inl none).imp
      (Reflection.D.mem E none (some (some none)))
  · intro i vi
    obtain ⟨z,hz,_⟩ := ho.1.1
    exact ⟨z,⟨(naturalFacts H ho z hz).2.1,z,hz,inclusionInjection H (fun _ => id)⟩,
      fun j h => (vi j h).elim⟩
  intro i j _ ij ih
  obtain ⟨d,h,r⟩ := ih
  by_cases ex : ∃ x, R i x
  · obtain ⟨x,px⟩ := ex
    obtain ⟨a,n,xa,tr,hn,inj⟩ := small i x px
    obtain ⟨u,b,du,au⟩ := joinBound H ho h (b := a) ⟨tr,n,hn,inj⟩
    refine ⟨u,b,?_⟩
    intro l lj y py
    rcases (ij l).mp lj with li|rfl
    · exact du y (r l li y py)
    exact uniq l x y px py ▸ au x xa
  exact ⟨d,h,fun l lj x p => r l (((ij l).mp lj).resolve_right fun e => ex ⟨x,e ▸ p⟩) x p⟩

theorem smallHF {s} (h : Small E o s) (mem : ∀ x, E x s → HF E o x) : HF E o s := by
  obtain ⟨n,hn,f,g,into,inj⟩ := h
  obtain ⟨d,b,q⟩ := coverHF H ho (fun i x => graphValue E f x i) (graphDef E f false true)
    (fun i x y => inj x y i) (fun i x p => mem x ((g.1.1 x).mpr ⟨i,p⟩)) n hn
  apply subsetHF H ho b
  intro x hx
  obtain ⟨i,p⟩ := (g.1.1 x).mp hx
  exact q i (into x i p) x p


theorem graphHF {d f} (hd : HF E o d) (gf : graphOn E f d)
    (vals : ∀ x y, graphValue E f x y → HF E o y) : HF E o f := by
  obtain ⟨a,n,da,tr,hn,j,g,into,inj⟩ := hd
  let R := fun i z => ∃ x y, graphValue E j x i ∧ E z f ∧ kuratowski E x y z
  have defn : Reflection.D E (fun s : Bool → M => R (s true) (s false)) := by
    unfold R
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact (graphDef E j (some none) (some (some true))).and
      ((memParam E (some (some false)) f).and (pairD E (some none) none (some (some false))))
  have uniq : ∀ i z w, R i z → R i w → z = w := by
    rintro i z w ⟨x,y,xi,zf,k⟩ ⟨u,v,ui,wf,l⟩
    obtain rfl := inj x u i xi ui
    have xd := (gf.1.1 x).mpr ⟨y,z,zf,k⟩
    exact (pairEquality E H x y x v z w k l).mpr
      ⟨rfl,(gf.1.2 x xd).unique ⟨z,zf,k⟩ ⟨w,wf,l⟩⟩
  have small : ∀ i z, R i z → HF E o z := by
    rintro i z ⟨x,y,xi,zf,k⟩
    exact pairHF H ho ⟨a,n,(g.1.1 x).mpr ⟨i,xi⟩,tr,hn,j,g,into,inj⟩ (vals x y ⟨z,zf,k⟩) k
  obtain ⟨b,h,r⟩ := coverHF H ho R defn uniq small n hn
  apply subsetHF H ho h
  intro z zf
  obtain ⟨x,xd,y,k⟩ := gf.2 z zf
  obtain ⟨i,xi⟩ := (g.1.1 x).mp (tr d da x xd)
  exact r i (into x i xi) z ⟨x,y,xi,zf,k⟩

open private closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

open Bernstein.Test

omit H ho [Nonempty M] in
theorem hereditary : Down E (UniverseHF E o) := fun _ _ p h => down h p

theorem valuesNat {n d f} (hn : E n o) (nd : Next E n d) (g : graphOn E f d)
    (start : ∀ i y, voidSet E i → graphValue E f i y → E y o)
    (step : ∀ i j x y, E i n → Next E i j → graphValue E f i x →
      graphValue E f j y → E x o → E y o) :
    ∀ i y, graphValue E f i y → E y o := by
  have hd := closeNext H ho.1 hn nd
  suffices t : ∀ i, E i o → ∀ y, graphValue E f i y → E y o from
    fun i y iy => t i ((naturalFacts H ho d hd).1 i ((g.1.1 i).mpr ⟨y,iy⟩)) y iy
  apply natInd H ho
  · apply Reflection.D.all
    exact (graphDef E f (some ()) none).imp (memParam E none o)
  · exact fun i vi y => start i y vi
  intro i j _ ij ih y jy
  have jd := (g.1.1 j).mpr ⟨y,jy⟩
  have iN : E i n := by
    have l := (ij i).mpr (.inr rfl)
    rcases (nd j).mp jd with jn|rfl
    · exact (naturalFacts H ho n hn).2.1 j jn i l
    exact l
  obtain ⟨x,ix⟩ := (g.1.1 i).mp ((nd i).mpr (.inl iN))
  exact step i j x y iN ij ix jy (ih x ix)

local notation "A" => UniverseHF E o
local notation "J" => sub E (UniverseHF E o)

theorem doubleDown {a b : A} (ha : E a.val o) (t : Double E a.val b.val) : Double J a b := by
  obtain ⟨d,f,s,g,v,z,r⟩ := t
  have hd := natHF H ho (closeNext H ho.1 ha s)
  have val := valuesNat H ho ha s g (fun i y vi iy => by
    rwa [(g.1.2 i ((g.1.1 i).mpr ⟨y,iy⟩)).unique iy (z i vi)])
    (fun i j x y h u p q hx => closeNext H ho.1 hx (r i j x y h u p q))
  have hf := graphHF H ho hd g fun i y p => natHF H ho (val i y p)
  let D : A := ⟨d,hd⟩
  let F : A := ⟨f,hf⟩
  have dn : Down E A := hereditary
  refine ⟨D,F,nextDown s,(graphIff dn F D).mpr g,(valueIff dn F a b).mpr v,?_,?_⟩
  · intro i vi
    exact (valueIff dn F i a).mpr (z i.val (fun x hx => vi ⟨x,dn _ _ hx i.property⟩ hx))
  intro i j x y h u p q
  exact nextDown (r i.val j.val x.val y.val h (nextUp dn u)
    ((valueIff dn F i x).mp p) ((valueIff dn F j y).mp q))

theorem prefixDown {x n k : A} (hn : E n.val o) (p : Prefix E x.val n.val k.val) :
    Prefix J x n k := by
  obtain ⟨d,f,s,g,v,z,r⟩ := p
  have hd := natHF H ho (closeNext H ho.1 hn s)
  have val : ∀ i y, graphValue E f i y → E y o := by
    apply valuesNat H ho hn s g
    · intro i y vi iy
      obtain ⟨j,ij,t⟩ := z i vi
      rw [(g.1.2 i ((g.1.1 i).mpr ⟨y,iy⟩)).unique iy t]
      exact closeNext H ho.1 (closeZero H ho.1 vi) ij
    intro i j a b h u t q ha
    obtain ⟨c,l,m,w⟩ := r i j a b h u t q
    have hc := plusNat H ho ha ha l
    by_cases e : E i x.val
    · exact closeNext H ho.1 hc (m e)
    exact w e ▸ hc
  have hf := graphHF H ho hd g fun i y p => natHF H ho (val i y p)
  let D : A := ⟨d,hd⟩
  let F : A := ⟨f,hf⟩
  have dn : Down E A := hereditary
  refine ⟨D,F,nextDown s,(graphIff dn F D).mpr g,(valueIff dn F n k).mpr v,?_,?_⟩
  · intro i vi
    obtain ⟨j,ij,t⟩ := z i.val (fun y hy => vi ⟨y,dn _ _ hy i.property⟩ hy)
    let b : A := ⟨j,natHF H ho (val i.val j t)⟩
    exact ⟨b,nextDown ij,(valueIff dn F i b).mpr t⟩
  intro i j a b h u t q
  have t' := (valueIff dn F i a).mp t
  have ha := val i.val a.val t'
  obtain ⟨c,l,m,w⟩ := r i.val j.val a.val b.val h (nextUp dn u) t' ((valueIff dn F j b).mp q)
  let C : A := ⟨c,natHF H ho (plusNat H ho ha ha l)⟩
  exact ⟨C,doubleDown H ho ha l,fun e => nextDown (m e),fun e => Subtype.ext (w e)⟩

theorem hfClosure : ThinArithmetic.Closure E o :=
  ⟨graphHF H ho, subsetHF H ho, prefixDown H ho⟩

/-- Restrict the naming relation to natural indices. Several indices may
name the same object, but the diagram at a given index has a unique value. -/
theorem diagramNames {R : ThinArithmetic.Reader}
    (read : ThinArithmetic.Reads E o (ThinArithmetic.Diagram E o U.f) R) :
    ThinArithmetic.Names E o (fun k x => E k o ∧ ThinArithmetic.Diagram E o U.f k x) R := by
  refine ⟨?_, fun _ _ h => ⟨h.1, diagramHF h.2⟩,
    fun _ _ _ h p => diagramUnique H ho U h.2 p.2, fun _ h => diagramTotal H ho U h, ?_⟩
  · exact (memParam E true o).and
      ((diagramD E (0 : Fin 4) 1 2 3).sub ![.inr o, .inr U.f, .inl true, .inl false])
  intro V v w k x hw hk hx
  exact (read V v w k x hw hk hx).trans (and_iff_right hk).symm

omit H ho in
/-- Choose the syntax before the model. Inside each model the same grid
enumeration supplies both the pairing test and the indices for diagrams. -/
theorem uniformResources (arithmetic : ThinArithmetic.Expected.diagramReader.{u}) :
    ∃ R : ThinArithmetic.Reader, ∀ {N : Type u} [Nonempty N] (F : N → N → Prop),
      modelsZF F → ∀ v, leastInductive F v → ThinArithmetic.Resources F v gridT R := by
  obtain ⟨R, read⟩ := arithmetic gridT
  refine ⟨R, ?_⟩
  intro N _ F Z v hv
  obtain ⟨B⟩ := baseExists Z hv
  obtain ⟨G⟩ := enumerate B
  have grid : ThinArithmetic.ReadsGrid F v G.f gridT :=
    fun V => gridIff Z hv G (V := V)
  have names := diagramNames Z hv G (read F Z v hv (hfClosure Z hv) G grid)
  refine ⟨pairHF Z hv, ?_, enumerateHF Z hv, ⟨B, G, grid⟩, ⟨_, names⟩⟩
  intro x n hn sub
  exact subsetHF Z hv ⟨(naturalFacts Z hv n hn).2.1, n, hn,
    inclusionInjection Z (fun _ => id)⟩ sub

end Simulation.Compiler.Finite

namespace Simulation.Compiler

/-- The tree family uses the same packed certificates and bit tests as
the scale. Its edge reader works also when the final oracle varies. -/
theorem edgeFormOfStages (arithmetic : ThinArithmetic.Expected.diagramReader.{u})
    (tableau : ThinTableau.Expected.tableau.{u}) (trees : ThinTrees.Expected.trees.{u}) :
    EdgeForm.{u} := by
  obtain ⟨R, resources⟩ := Finite.uniformResources arithmetic
  intro t
  obtain ⟨Q, stage⟩ := tableau t Finite.gridT R
  obtain ⟨s, family⟩ := trees t Q Finite.gridT R stage
  refine ⟨s, ?_⟩
  intro N _ F Z ac v hv r hr x hx B hB
  obtain ⟨P, h⟩ := family F Z ac v hv (resources F Z v hv) r x hr hx B hB
  exact ⟨P, ⟨h.defn, h.unique, h.domain, h.accepted, h.root, h.mark, h.openEdge⟩, h.edges⟩

end Simulation.Compiler

/-- Internal thin graph construction conditional on the three uniform
compilation theorems, all at the universe of the ambient models. -/
theorem thinGraph_conditional (arithmetic : ThinArithmetic.Expected.diagramReader.{u})
    (tableau : ThinTableau.Expected.tableau.{u}) (trees : ThinTrees.Expected.trees.{u}) :
    Expected.thinGraph.{u} :=
  Simulation.Compiler.ofEdgeForm (Simulation.Compiler.edgeFormOfStages arithmetic tableau trees)

end PC2D1.FND06.ThinGraph

universe v8_closure_6317894beb7733f0_u0
theorem _root_.«PC2D1».«FND06».«ThinGraph».«thinGraph» : _root_.«PC2D1».«FND06».«ThinGraph».«Expected».«thinGraph».{v8_closure_6317894beb7733f0_u0} :=
  @_root_.«PC2D1».«FND06».«ThinGraph».«thinGraph_conditional».{v8_closure_6317894beb7733f0_u0} (@_root_.«PC2D1».«FND06».«ThinArithmetic».«diagramReader».{v8_closure_6317894beb7733f0_u0}) (@_root_.«PC2D1».«FND06».«ThinTableau».«tableau».{v8_closure_6317894beb7733f0_u0}) (@_root_.«PC2D1».«FND06».«ThinTrees».«trees».{v8_closure_6317894beb7733f0_u0})
